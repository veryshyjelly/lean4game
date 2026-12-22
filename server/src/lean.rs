//! Single-owner Lean transport: exactly one RPC is outstanding at a time.
use anyhow::{Context, Result, ensure};
use lean4game_core::{Check, lsp};
use serde_json::{Value, json};
use std::{env, path::PathBuf, process::Stdio};
use tokio::{
    fs,
    io::BufReader,
    process::{Child, ChildStdin, ChildStdout, Command},
};
use url::Url;

struct Level {
    world: String,
    number: u32,
    source: String,
    uri: Url,
    text: String,
    version: u64,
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
        self.serial += 1;
        let id = self.serial;
        lsp::write(
            &mut self.input,
            &json!({"jsonrpc":"2.0","id":id,"method":method,"params":params}),
        )
        .await?;
        loop {
            let mut msg = lsp::read(&mut self.output).await?;
            if msg.get("method").is_some() {
                if let Some(id) = msg.get("id") {
                    lsp::write(&mut self.input,&json!({"jsonrpc":"2.0","id":id,"error":{"code":-32601,"message":"Method not found"}})).await?
                }
                continue;
            }
            ensure!(msg["id"] == id, "Unexpected response ID");
            ensure!(msg.get("result").is_some(), "Lean RPC {method} failed");
            return Ok(msg["result"].take());
        }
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
        Ok(Level {
            world: c.world.clone(),
            number: c.level,
            uri,
            source,
            text: String::new(),
            version: 0,
        })
    }
    pub async fn check(&mut self, c: &Check) -> Result<Value> {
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
            self.rpc(
                "textDocument/waitForDiagnostics",
                json!({"uri":uri,"version":version}),
            )
            .await?;
        }
        let session = self.rpc("$/lean/rpc/connect", json!({"uri":uri})).await?;
        let result=self.rpc("$/lean/rpc/call",json!({"textDocument":{"uri":uri},"position":{"line":start,"character":0},"sessionId":session["sessionId"],"method":"Game.checkProof","params":{"gameId":self.game,"worldId":c.world,"levelId":c.level,"proofStartLine":start,"stepLines":counts,"hovers":c.hovers,"trace":c.trace}})).await?;
        self.document = Some(doc);
        Ok(result)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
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
