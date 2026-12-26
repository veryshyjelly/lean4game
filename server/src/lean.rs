//! Single-owner Lean transport: exactly one RPC is outstanding at a time.
use anyhow::{Context, Result, ensure};
use lean4game_core::{Check, lsp};
use serde_json::{Value, json};
use std::{env, path::PathBuf, process::Stdio};
use tokio::{
    fs,
    io::{AsyncBufRead, AsyncWrite, BufReader},
    process::{Child, ChildStdin, ChildStdout, Command},
    sync::oneshot,
};
use url::Url;

struct Level {
    world: String,
    number: u32,
    source: String,
    method_candidates: Vec<String>,
    uri: Url,
    text: String,
    version: u64,
    rpc_session: Option<Value>,
}
pub struct Lean {
    root: PathBuf,
    mount: PathBuf,
    game: String,
    document: Option<Level>,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
    serial: u64,
}

fn runner(source: &str, game: &str, c: &Check) -> Result<(String, usize, Vec<usize>)> {
    let inventory = c
        .inventory
        .iter()
        .map(serde_json::to_string)
        .collect::<Result<Vec<_>, _>>()?
        .join(", ");
    let mut text = format!(
        "import GameServer\n{source}\n\nRunner {} {} {} (difficulty := {}) (inventory := [{inventory}]) := by\n",
        serde_json::to_string(game)?,
        serde_json::to_string(&c.world)?,
        c.level,
        c.difficulty
    );
    let start = text.bytes().filter(|&b| b == b'\n').count();
    let mut counts = vec![];
    for tactic in &c.tactics {
        let step = tactic.trim_end();
        if step.is_empty() {
            continue;
        }
        let mut n = 0;
        for line in step.lines() {
            text.push_str("  ");
            text.push_str(line);
            text.push('\n');
            n += 1;
        }
        counts.push(n)
    }
    if counts.is_empty() {
        text.push('\n')
    }
    Ok((text, start, counts))
}
async fn json_file(path: PathBuf) -> Result<Value> {
    Ok(serde_json::from_slice(&fs::read(path).await?)?)
}
impl Lean {
    pub async fn spawn(root: PathBuf) -> Result<(Child, Self)> {
        let root = fs::canonicalize(root).await?;
        let data = json_file(root.join(".lake/gamedata/game.json")).await?;
        let game = data["name"]
            .as_str()
            .context("Missing game name")?
            .to_owned();
        // Only the compiled TestGame in the isolated checks container can opt out.
        let cwd = env::current_dir()?;
        let fixture = root == cwd.join("tests/fixtures/testgame");
        // Lean runs `lake setup-file` for each opened document, including its
        // package options and import artifacts. Prebuilt games don't need a
        // second workspace load or the dependency-wide .ilean reference index
        // that `lake serve` enables. Keep custom launch args for external games.
        let prebuilt = fixture || root.parent() == Some(cwd.join("server/bundled-games").as_path());
        let direct = fixture
            && env::var("LEAN4GAME_TEST_GAME").as_deref() == Ok("true")
            && env::var("NODE_ENV").as_deref() == Ok("development");
        let mut cmd = if direct {
            let mut lean = Command::new("lean");
            lean.current_dir(&root);
            lean
        } else {
            let mut bwrap = Command::new("server/scripts/bubblewrap.sh");
            bwrap.arg(&root);
            if fixture {
                bwrap.arg("--ro-bind").arg(cwd.join("lean")).arg("/lean");
            }
            bwrap.arg("--").arg(if prebuilt { "lean" } else { "lake" });
            bwrap
        };
        if prebuilt {
            cmd.arg("--server");
        } else {
            cmd.args(["serve", "--"]);
        }
        let mut child = cmd
            .arg("-Dserver.reportDelayMs=0")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .kill_on_drop(true)
            .process_group(0)
            .spawn()?;
        let mount = if direct { root.clone() } else { "/game".into() };
        let input = child.stdin.take().unwrap();
        let output = BufReader::new(child.stdout.take().unwrap());
        Ok((
            child,
            Self {
                root,
                mount,
                game,
                document: None,
                input,
                output,
                serial: 0,
            },
        ))
    }
    async fn notify(&mut self, method: &str, params: Value) -> Result<()> {
        lsp::write(
            &mut self.input,
            &json!({"jsonrpc":"2.0","method":method,"params":params}),
        )
        .await
    }
    async fn rpc(&mut self, method: &str, params: Value) -> Result<Value> {
        let msg = self
            .request(method, params, std::future::pending())
            .await?
            .context("Unexpected RPC cancellation")?;
        rpc_result(msg, method)
    }
    async fn request(
        &mut self,
        method: &str,
        params: Value,
        cancel: impl Future<Output = ()>,
    ) -> Result<Option<Value>> {
        self.serial += 1;
        let id = self.serial;
        lsp::write(
            &mut self.input,
            &json!({"jsonrpc":"2.0","id":id,"method":method,"params":params}),
        )
        .await?;
        response(&mut self.input, &mut self.output, id, cancel).await
    }
    pub async fn initialize(&mut self) -> Result<()> {
        self.rpc(
            "initialize",
            json!({"processId":std::process::id(),"rootUri":null,"capabilities":{}}),
        )
        .await?;
        self.notify("initialized", json!({})).await
    }
    async fn load(&self, c: &Check) -> Result<Level> {
        let data = json_file(self.root.join(format!(
            ".lake/gamedata/level__{}__{}.json",
            c.world, c.level
        )))
        .await?;
        let name = data["module"].as_str().context("Missing level module")?;
        ensure!(
            !name.contains(['/', '\\']) && name.split('.').all(|p| !p.is_empty()),
            "Invalid module"
        );
        let path = format!("{}.lean", name.replace('.', "/"));
        let real = fs::canonicalize(self.root.join(&path)).await?;
        ensure!(real.starts_with(&self.root), "Level outside game");
        let source = fs::read_to_string(real).await?;
        let uri = Url::from_file_path(self.mount.join(path))
            .ok()
            .context("Invalid URI")?;
        let method_candidates = ["theorems", "definitions"]
            .into_iter()
            .flat_map(|key| data[key].as_array().into_iter().flatten())
            .filter_map(|tile| tile["name"].as_str())
            .filter(|name| name.contains('.'))
            .map(str::to_owned)
            .collect();
        Ok(Level {
            method_candidates,
            world: c.world.clone(),
            number: c.level,
            uri,
            source,
            text: String::new(),
            version: 0,
            rpc_session: None,
        })
    }
    pub async fn check<T>(
        &mut self,
        c: &Check,
        reply: &mut oneshot::Sender<T>,
    ) -> Result<Option<Value>> {
        let mut doc = match self.document.take() {
            Some(d) if d.number == c.level && d.world == c.world => d,
            old => {
                if let Some(d) = old {
                    self.notify(
                        "textDocument/didClose",
                        json!({"textDocument":{"uri":d.uri.as_str()}}),
                    )
                    .await?
                }
                self.load(c).await?
            }
        };
        let (text, start, counts) = runner(&doc.source, &self.game, c)?;
        let uri = doc.uri.as_str();
        if text != doc.text {
            doc.version += 1;
            let version = doc.version;
            if version == 1 {
                self.notify("textDocument/didOpen",json!({"textDocument":{"uri":uri,"languageId":"lean4","version":version,"text":text},"dependencyBuildMode":"never"})).await?
            } else {
                self.notify("textDocument/didChange",json!({"textDocument":{"uri":uri,"version":version},"contentChanges":[{"text":text}]})).await?
            }
            doc.text = text;
            // Finish this barrier even on disconnect: the next check may
            // reuse the same document version.
            self.rpc(
                "textDocument/waitForDiagnostics",
                json!({"uri":uri,"version":version}),
            )
            .await?;
        }
        // The Lean worker scans all unexpired RPC sessions on every message.
        // Reuse this file's session; Game.checkProof returns plain JSON, not
        // remote object references. Only reconnect on Lean's explicit signal.
        let result = loop {
            if reply.is_closed() {
                break None;
            }
            let cached = doc.rpc_session.is_some();
            if !cached {
                let session = self.rpc("$/lean/rpc/connect", json!({"uri":uri})).await?;
                // Lean may encode a UInt64 as a string. Echo the wire value.
                doc.rpc_session = Some(
                    session
                        .get("sessionId")
                        .context("Missing Lean RPC session ID")?
                        .clone(),
                );
            }
            let params = json!({
                "textDocument":{"uri":uri}, "position":{"line":start,"character":0},
                "sessionId":doc.rpc_session, "method":"Game.checkProof",
                "params":{"gameId":self.game, "worldId":c.world, "levelId":c.level,
                    "proofStartLine":start, "stepLines":counts, "hovers":c.hovers, "trace":c.trace,
                    "methodCandidates":if c.trace && c.tactics.iter().any(|s| s.contains('.')) {
                        doc.method_candidates.as_slice()
                    } else { &[] }}
            });
            let Some(msg) = self
                .request("$/lean/rpc/call", params, reply.closed())
                .await?
            else {
                break None;
            };
            if let Some(proof) = proof_result(msg, cached)? {
                break Some(proof);
            }
            doc.rpc_session = None;
        };
        self.document = Some(doc);
        Ok(result)
    }
}

// None means reconnect once. Lean rejects an expired session before running
// the handler, so this is the only error that is safe to retry.
fn proof_result(msg: Value, cached: bool) -> Result<Option<Value>> {
    const RPC_NEEDS_RECONNECT: i64 = -32900;
    if cached && msg["error"]["code"] == RPC_NEEDS_RECONNECT {
        return Ok(None);
    }
    rpc_result(msg, "$/lean/rpc/call").map(Some)
}

fn rpc_result(mut msg: Value, method: &str) -> Result<Value> {
    ensure!(msg.get("result").is_some(), "Lean RPC {method} failed");
    Ok(msg["result"].take())
}

// Never abandon a partial Content-Length frame. Send at most one cancellation,
// then drain this ID (including a racing success) before allowing another RPC.
async fn response(
    input: &mut (impl AsyncWrite + Unpin),
    output: &mut (impl AsyncBufRead + Unpin),
    id: u64,
    cancel: impl Future<Output = ()>,
) -> Result<Option<Value>> {
    tokio::pin!(cancel);
    let mut cancelled = false;
    loop {
        let frame = lsp::read(output);
        tokio::pin!(frame);
        let msg = tokio::select! {
            msg = &mut frame => msg?,
            _ = &mut cancel, if !cancelled => {
                cancelled = true;
                lsp::write(input, &json!({
                    "jsonrpc":"2.0", "method":"$/cancelRequest", "params":{"id":id}
                })).await?;
                frame.await?
            }
        };
        if msg.get("method").is_some() {
            if let Some(id) = msg.get("id") {
                lsp::write(input, &json!({
                    "jsonrpc":"2.0", "id":id, "error":{"code":-32601,"message":"Method not found"}
                })).await?
            }
            continue;
        }
        ensure!(msg["id"] == id, "Unexpected response ID");
        return Ok((!cancelled).then_some(msg));
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reconnect_only_for_expired_cached_session() -> Result<()> {
        let expired = json!({"error":{"code":-32900}});
        assert_eq!(proof_result(expired.clone(), true)?, None);
        assert!(proof_result(expired, false).is_err());
        assert!(proof_result(json!({"error":{"code":-32603}}), true).is_err());
        let failed = json!({"completed":false});
        assert_eq!(proof_result(json!({"result":failed}), true)?, Some(failed));
        Ok(())
    }

    #[tokio::test]
    async fn cancel_during_frame_drains_only_the_abandoned_id() -> Result<()> {
        use tokio::io::{AsyncWriteExt, duplex};
        let (mut input, requests) = duplex(256);
        // A one-byte pipe forces the reader into the partial header before cancel.
        let (mut replies, output) = duplex(1);
        let mut output = BufReader::new(output);
        let mut requests = BufReader::new(requests);
        let (mut cancel, gone) = oneshot::channel::<()>();
        let peer = async {
            let mut bytes = vec![];
            lsp::write(&mut bytes, &json!({"method":"status"})).await?;
            replies.write_all(&bytes[..10]).await?;
            drop(gone);
            let msg = lsp::read(&mut requests).await?;
            assert_eq!(msg["method"], "$/cancelRequest");
            assert_eq!(msg["params"]["id"], 7);
            replies.write_all(&bytes[10..]).await?;
            lsp::write(&mut replies, &json!({"id":7,"error":{"code":-32800}})).await?;
            lsp::write(&mut replies, &json!({"id":8,"result":true})).await
        };
        let reader = async {
            let result = response(&mut input, &mut output, 7, cancel.closed()).await?;
            assert!(result.is_none());
            let next = response(&mut input, &mut output, 8, std::future::pending()).await?;
            assert_eq!(rpc_result(next.unwrap(), "check")?, json!(true));
            Ok(())
        };
        tokio::try_join!(peer, reader)?;
        Ok(())
    }

    #[test]
    fn multiline_and_offsets() -> Result<()> {
        let check = Check {
            world: "世界".into(),
            level: 1,
            difficulty: 2,
            inventory: vec!["rw".into(), "a\"b".into()],
            tactics: vec![
                "have h := by\r\n  simp".into(),
                " ".into(),
                "exact h\n".into(),
            ],
            hovers: false,
            trace: false,
        };
        let (text, n, counts) = runner("import A\n", "G", &check)?;
        let lines: Vec<_> = text.lines().collect();
        assert_eq!(
            lines[n - 1],
            r#"Runner "G" "世界" 1 (difficulty := 2) (inventory := ["rw", "a\"b"]) := by"#
        );
        assert_eq!(counts, [2, 1]);
        assert_eq!(&lines[n..], ["  have h := by", "    simp", "  exact h"]);
        Ok(())
    }
}
