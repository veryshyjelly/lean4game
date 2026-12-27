//! Full document sync for registered proofs only. Never send arbitrary file URIs to Lean.
use crate::{
    api::Api,
    coordinator::{COMMANDS, Client},
    goals, highlighting, language,
    player::Checked,
    terminal::neighbor,
    workspace::{Workspace, question},
};
use anyhow::{Context, Result, ensure};
use lean4game_core::lsp;
use serde_json::{Value, json};
use std::collections::HashMap;
use tokio::{
    io::{BufReader, Stdout},
    sync::mpsc,
    time::{Duration, Instant},
};
use url::Url;

struct Doc {
    uri: String,
    version: i64,
    text: String,
    checked: Option<Checked>,
}
// Only opted-in clients receive game state. Keep replay frames, proof text and
// progress in the CLI; the editor only needs the summary and one cursor target.
async fn proof_state(out: &mut Stdout, doc: &Doc, event: &Value) -> Result<()> {
    let mut params = json!({"uri":doc.uri, "version":doc.version});
    if let Some(error) = event["error"].as_str() {
        params["error"] = error.into();
    } else if event["checked"].is_null() {
        params["checking"] = true.into();
    } else if let Some(c) = &doc.checked {
        params["world"] = json!(c.file.world);
        params["level"] = c.file.level.into();
        params["remaining"] = c.result.current().map_or(0, |(_, s)| s.goals.len()).into();
        params["solved"] = c.result.solved().into();
        params["unsaved"] = c.unsaved.into();
        let (hints, more) = c.hints();
        params["hints"] = json!(hints.iter().map(|h| &h.text).collect::<Vec<_>>());
        params["moreHints"] = more.into();
        params["revealed"] = (event["revealed"] == true).into();
        params["statement"] = ["descrFormat", "descrText", "introduction"]
            .iter()
            .filter_map(|key| c.data[*key].as_str())
            .find(|s| !s.trim().is_empty())
            .unwrap_or("No level statement available.")
            .into();
    }
    lsp::write(
        out,
        &json!({"jsonrpc":"2.0","method":"lean4game/proofState","params":params}),
    )
    .await
}

fn target(doc: &Doc, point: lean4game_core::Point) -> Value {
    // Completion can use the previous check during typing; a goal cannot.
    let Some(c) = doc.checked.as_ref().filter(|c| c.text == doc.text) else {
        return Value::Null;
    };
    let goal = goals::local_goal(c, point).or_else(|| c.result.current()?.1.goals.first());
    json!({"version":doc.version, "target":goal.map(|g| &g.ty)})
}

// The picker gets display data and stable game coordinates, not filenames.
// Re-read progress on selection: opening a picker never grants an unlock.
fn levels(ws: &Workspace, current: &str) -> Result<Value> {
    let progress = ws.progress()?;
    let rows = ws
        .manifest
        .files
        .iter()
        .map(|f| {
            json!({"world":f.world, "level":f.level, "title":f.title,
            "current":f.path == current, "completed":progress.done(f),
            "locked":!progress.available(&ws.manifest, f)})
        })
        .collect();
    Ok(Value::Array(rows))
}

fn destination<'a>(ws: &'a Workspace, doc: &Doc, target: &Value) -> Result<&'a str> {
    let f = match target.as_str() {
        Some(direction @ ("next" | "previous")) => {
            let c = doc.checked.as_ref().context("Waiting for Lean")?;
            neighbor(ws, c, direction == "next")?
        }
        _ => ws
            .manifest
            .files
            .iter()
            .find(|f| target["world"] == f.world && target["level"] == f.level)
            .context("Unknown level")?,
    };
    ensure!(ws.progress()?.available(&ws.manifest, f), "Level is locked");
    Ok(&f.path)
}

async fn publish(out: &mut Stdout, doc: &Doc, clear: bool) -> Result<()> {
    let mut diagnostics = vec![];
    if !clear && let Some(c) = &doc.checked {
        for d in c.result.steps.iter().flat_map(|s| &s.diagnostics) {
            let (line, character) = c.document.position(d).unwrap_or_default();
            let pos = json!({"line":line,"character":character});
            diagnostics.push(json!({"range":{"start":pos,"end":pos},"source":"Lean4Game","severity":d.severity,"message":d.message}));
        }
    }
    lsp::write(out,&json!({"jsonrpc":"2.0","method":"textDocument/publishDiagnostics","params":{"uri":doc.uri,"version":doc.version,"diagnostics":diagnostics}})).await
}
fn full_change(params: &Value) -> Option<&str> {
    let change = params["contentChanges"].as_array()?.last()?;
    if change["range"].is_null() {
        change["text"].as_str()
    } else {
        None
    }
}
fn path(ws: &Workspace, uri: &str) -> Option<String> {
    let url = Url::parse(uri).ok()?;
    if url.query().is_some() || url.fragment().is_some() {
        return None;
    }
    let path = url.to_file_path().ok()?;
    let f = ws.registered(path.strip_prefix(&ws.root).ok()?).ok()?;
    Some(f.path.clone())
}
pub async fn documentation(ws: &Workspace, kind: &str, name: &str) -> Result<Value> {
    Api::new(&ws.manifest.server)?
        .get(&["data", &ws.manifest.game, "doc", kind, name])
        .await
}
async fn request(doc: Option<&Doc>, method: &str, p: &Value, ws: &Workspace) -> Value {
    let Some(doc) = doc else { return Value::Null };
    let pos = &p["position"];
    let line = pos["line"].as_u64().unwrap_or_default() as usize;
    let col = pos["character"].as_u64().unwrap_or_default() as usize;
    if method == "textDocument/onTypeFormatting" {
        if p["ch"] != " " {
            return json!([]);
        }
        return json!(language::expand_on_space(&doc.text, line, col).as_slice());
    }
    let Some(c) = &doc.checked else {
        return Value::Null;
    };
    if method == "textDocument/semanticTokens/full" {
        let data = highlighting::tokens(&doc.text, &highlighting::tactics(c));
        return json!({"data":data});
    }
    if method == "textDocument/codeAction" {
        if doc.text.trim_start().starts_with("--")
            || p["context"]["only"].as_array().is_some_and(|a| {
                !a.iter()
                    .any(|k| matches!(k.as_str(), Some("refactor" | "refactor.rewrite")))
            })
        {
            return json!([]);
        }
        let start = json!({"line":0,"character":0});
        return json!([{"title":"Insert level question","kind":"refactor.rewrite","edit":{"documentChanges":[{"textDocument":{"uri":doc.uri,"version":doc.version},"edits":[{"range":{"start":start,"end":start},"newText":question(&c.file,&c.data)}]}]}}]);
    }
    let text = match language::hover(c, &doc.text, line, col) {
        Some(Ok(s)) => s,
        Some(Err((kind, name))) => match tokio::time::timeout(
            std::time::Duration::from_secs(2),
            documentation(ws, kind, &name),
        )
        .await
        {
            Ok(Ok(doc)) => ["statement", "content"]
                .iter()
                .filter_map(|k| doc[*k].as_str())
                .collect::<Vec<_>>()
                .join("\n\n"),
            _ => return Value::Null,
        },
        None => return Value::Null,
    };
    json!({"contents":{"kind":"plaintext","value":text}})
}
// The dot trigger normally arrives between didChange and its proof result.
// Keep only the active request, without blocking input or starting another check.
struct PendingDot {
    id: Value,
    path: String,
    version: i64,
    line: usize,
    col: usize,
    deadline: Instant,
}

async fn finish_dot(
    out: &mut Stdout,
    pending: &mut Option<PendingDot>,
    doc: Option<&Doc>,
) -> Result<()> {
    if let Some(req) = pending.take() {
        let result = match doc {
            Some(d) if d.version == req.version => {
                language::complete(d.checked.as_ref(), &d.text, req.line, req.col, false)
            }
            _ => json!([]),
        };
        lsp::write(out, &json!({"jsonrpc":"2.0","id":req.id,"result":result})).await?;
    }
    Ok(())
}

async fn refresh_tokens(out: &mut Stdout, serial: &mut u64) -> Result<()> {
    *serial += 1;
    lsp::write(
        out,
        &json!({"jsonrpc":"2.0","id":*serial,"method":"workspace/semanticTokens/refresh"}),
    )
    .await
}

pub async fn run(ws: &mut Workspace, client: &mut Client) -> Result<()> {
    // A read must never be cancelled part-way through a Content-Length frame.
    let (tx, mut messages) = mpsc::channel(16);
    tokio::spawn(async move {
        let mut input = BufReader::new(tokio::io::stdin());
        while let Ok(m) = lsp::read(&mut input).await {
            let end = m["method"] == "exit";
            if tx.send(m).await.is_err() || end {
                break;
            }
        }
    });
    let mut out = tokio::io::stdout();
    let mut docs = HashMap::<String, Doc>::new();
    // Inactive buffers stay entirely local. Their relative paths can be identical
    // across games, so key them by URI and verify their original pin on return.
    let mut parked = HashMap::<String, (std::path::PathBuf, Doc)>::new();
    let mut game_updates = false;
    let mut proof_updates = false;
    let mut snippets = false;
    let mut show = false;
    let mut refresh = false;
    let mut serial = 0u64;
    let mut shutdown = false;
    let mut pending: Option<PendingDot> = None;
    loop {
        let message = tokio::select! {
            _=async { tokio::time::sleep_until(pending.as_ref().unwrap().deadline).await }, if pending.is_some()=>{
                finish_dot(&mut out, &mut pending, None).await?;
                continue;
            }
            m=messages.recv()=>if let Some(m)=m{m}else{break},
            event=client.events.recv()=>{
                let v=event.context("Coordinator disconnected")?;
                if let Some(id) = v["gameChanged"].as_str() {
                    finish_dot(&mut out, &mut pending, None).await?;
                    for (_, mut doc) in docs.drain() {
                        doc.checked = None;
                        publish(&mut out, &doc, true).await?;
                        if proof_updates { proof_state(&mut out, &doc, &v).await?; }
                        parked.insert(doc.uri.clone(), (ws.pin.clone(), doc));
                    }
                    client.changed(ws, id)?;
                    if game_updates {
                        let files: Vec<_> = ws.manifest.files.iter().map(|f| &f.path).collect();
                        lsp::write(&mut out, &json!({"jsonrpc":"2.0", "method":"lean4game/gameChanged",
                            "params":{"root":ws.root,"files":files}})).await?;
                    }
                    let returning: Vec<_> = parked.iter().filter(|(_, (pin,_))| *pin == ws.pin)
                        .map(|(uri,_)| uri.clone()).collect();
                    for uri in returning {
                        let (_, doc) = parked.remove(&uri).unwrap();
                        if let Some(file) = path(ws, &uri) && ws.read(ws.registered(file.as_ref())?).is_ok() {
                            client.send(json!({"path":file,"text":doc.text,"version":doc.version,"restore":true})).await?;
                            docs.insert(file, doc);
                        }
                    }
                    client.send(json!({"retry":true})).await?;
                    if refresh {refresh_tokens(&mut out, &mut serial).await?;}
                    continue;
                }
                if v["refresh"] == true {
                    finish_dot(&mut out, &mut pending, None).await?;
                    *ws=ws.reload()?;
                    for doc in docs.values_mut() {
                        doc.checked=None;
                        if proof_updates {proof_state(&mut out, doc, &v).await?;}
                        publish(&mut out,doc,true).await?;
                    }
                    if refresh {refresh_tokens(&mut out, &mut serial).await?;}
                    continue;
                }
                if let Some(error)=v["error"].as_str(){lsp::write(&mut out,&json!({"jsonrpc":"2.0","method":"window/showMessage","params":{"type":1,"message":error}})).await?;}
                if show && let Some(f)=v["show"].as_str() && let Ok(uri)=Url::from_file_path(ws.root.join(f)){
                    serial+=1;lsp::write(&mut out,&json!({"jsonrpc":"2.0","id":serial,"method":"window/showDocument","params":{"uri":uri.as_str(),"takeFocus":true}})).await?;
                }
                if let Some(doc)=v["path"].as_str().and_then(|path|docs.get_mut(path)) && v["version"]==doc.version {
                    let waiting = pending.as_ref().is_some_and(|req| v["path"] == req.path);
                    if v["checked"].is_null() {
                        if waiting && v["error"].is_string() {finish_dot(&mut out, &mut pending, None).await?;}
                        if proof_updates {proof_state(&mut out, doc, &v).await?;}
                        continue;
                    }
                    let next = serde_json::from_value(v["checked"].clone())?;
                    // Zed may have requested tokens before the first check returned.
                    let changed = refresh && doc.checked.as_ref().is_none_or(|prev|
                        highlighting::tactics(prev) != highlighting::tactics(&next));
                    doc.checked=Some(next);
                    if waiting {finish_dot(&mut out, &mut pending, Some(doc)).await?;}
                    publish(&mut out,doc,false).await?;
                    if proof_updates {proof_state(&mut out, doc, &v).await?;}
                    if changed {refresh_tokens(&mut out, &mut serial).await?;}
                }
                continue
            }
        };
        let Some(method) = message["method"].as_str() else {
            continue;
        };
        if method == "exit" {
            break;
        }
        if shutdown {
            continue;
        }
        let p = &message["params"];
        let id = &message["id"];
        let td = &p["textDocument"];
        let uri = td["uri"].as_str().unwrap_or_default();
        let file = path(ws, uri);
        if file.is_none()
            && let Some((_, doc)) = parked.get_mut(uri)
        {
            if method == "textDocument/didClose" {
                parked.remove(uri);
            } else if method == "textDocument/didChange"
                && let Some(version) = td["version"].as_i64().filter(|&v| v > doc.version)
                && let Some(text) = full_change(p)
            {
                if text.len() > 102400 {
                    parked.remove(uri);
                } else {
                    doc.text = text.into();
                    doc.version = version;
                }
            }
        }
        let value = match method {
            "initialize" => {
                let caps = &p["capabilities"];
                snippets =
                    caps["textDocument"]["completion"]["completionItem"]["snippetSupport"] == true;
                show = caps["window"]["showDocument"]["support"] == true;
                refresh = caps["workspace"]["semanticTokens"]["refreshSupport"] == true;
                let mut response = json!({"capabilities": {
                    "textDocumentSync": {"openClose":true,"change":1,"save":true},
                    "hoverProvider": true,
                    "documentHighlightProvider": client.cursor_support,
                    "semanticTokensProvider": {"legend":{"tokenTypes":["function"],"tokenModifiers":[]},"full":true},
                    "completionProvider": {"triggerCharacters":language::symbol_triggers()},
                    "documentOnTypeFormattingProvider": {"firstTriggerCharacter":" "},
                    "codeActionProvider": {"codeActionKinds":["refactor.rewrite"]},
                    "executeCommandProvider": {"commands":COMMANDS.iter().map(|s|format!("lean4game.{s}")).collect::<Vec<_>>()}
                }});
                if caps["experimental"]["lean4gameSpaceAliases"] == true {
                    response["capabilities"]["experimental"] =
                        json!({"lean4gameSpaceAliases": language::space_aliases()});
                }
                game_updates = caps["experimental"]["lean4gameGames"] == true;
                if game_updates {
                    response["capabilities"]["experimental"]["lean4gameGames"] = true.into();
                }
                proof_updates = caps["experimental"]["lean4gameProof"] == true;
                if proof_updates {
                    response["capabilities"]["experimental"]["lean4gameProof"] = true.into();
                }
                response
            }
            "$/cancelRequest" => {
                if pending.as_ref().is_some_and(|req| p["id"] == req.id) {
                    finish_dot(&mut out, &mut pending, None).await?;
                }
                continue;
            }
            "shutdown" => {
                finish_dot(&mut out, &mut pending, None).await?;
                shutdown = true;
                Value::Null
            }
            "textDocument/didOpen" | "textDocument/didChange" => {
                let Some(path) = file else { continue };
                let Some(version) = td["version"].as_i64() else {
                    continue;
                };
                let text = if method == "textDocument/didOpen" {
                    if ws.read(ws.registered(path.as_ref())?).is_err() {
                        continue;
                    }
                    td["text"].as_str()
                } else {
                    if !docs
                        .get(&path)
                        .is_some_and(|d| version > d.version && d.uri == uri)
                    {
                        continue;
                    }
                    full_change(p)
                };
                let Some(text) = text else { continue };
                finish_dot(&mut out, &mut pending, None).await?;
                let previous = docs.remove(&path).and_then(|d| d.checked);
                if text.len() > 102400 {
                    client.send(json!({"path":path,"close":true})).await?;
                    continue;
                }
                let doc = Doc {
                    uri: uri.into(),
                    version,
                    text: text.into(),
                    checked: previous,
                };
                if doc.checked.is_some() {
                    publish(&mut out, &doc, true).await?;
                }
                client
                    .send(json!({"path":path,"text":text,"version":version}))
                    .await?;
                docs.insert(path, doc);
                continue;
            }
            // Returning to an already-open proof sends neither didOpen nor didChange.
            // Select that editor buffer without a disk save or a showDocument echo.
            "lean4game/didFocus" => {
                if let Some(path) = file
                    && let Some(doc) = docs.get(&path).filter(|d| d.uri == uri)
                {
                    client
                        .send(json!({"path":path,"activate":true,"version":doc.version}))
                        .await?;
                }
                continue;
            }
            "textDocument/didClose" | "textDocument/didSave" => {
                let Some(path) = file else { continue };
                if !docs.contains_key(&path) {
                    continue;
                }
                let close = method.ends_with("Close");
                if close && let Some(doc) = docs.remove(&path) {
                    if pending.as_ref().is_some_and(|req| req.path == path) {
                        finish_dot(&mut out, &mut pending, None).await?;
                    }
                    publish(&mut out, &doc, true).await?;
                }
                client.send(json!({"path":path,"close":close})).await?;
                continue;
            }
            "lean4game/levels" | "lean4game/navigate" if proof_updates && show => {
                let source = file.as_ref().and_then(|path| {
                    docs.get(path)
                        .filter(|doc| doc.uri == uri && td["version"] == doc.version)
                        .map(|doc| (path, doc))
                });
                let response = match source {
                    Some((path, _)) if method == "lean4game/levels" => levels(ws, path),
                    Some((path, doc)) => match destination(ws, doc, &p["target"]) {
                        Ok(dest) => {
                            if dest != path {
                                client
                                    .send(json!({"focus":dest,"path":path,"version":doc.version}))
                                    .await?;
                            }
                            Ok(Value::Null)
                        }
                        Err(err) => Err(err),
                    },
                    None => Err(anyhow::anyhow!("Proof changed")),
                };
                match response {
                    Ok(result) => result,
                    Err(err) => {
                        lsp::write(
                            &mut out,
                            &json!({"jsonrpc":"2.0","id":id,
                            "error":{"code":-32602,"message":err.to_string()}}),
                        )
                        .await?;
                        continue;
                    }
                }
            }
            "lean4game/revealHint" if proof_updates => {
                if let Some(path) = file
                    && let Some(doc) = docs.get(&path)
                    && doc.uri == uri
                    && td["version"] == doc.version
                {
                    client
                        .send(json!({"hint":true,"path":path,"version":doc.version}))
                        .await?;
                }
                Value::Null
            }
            "workspace/executeCommand" => {
                if let Some(cmd) = p["command"]
                    .as_str()
                    .and_then(|v| v.strip_prefix("lean4game."))
                    .filter(|c| COMMANDS.contains(c))
                {
                    client.send(json!({"command":cmd})).await?;
                } else {
                    lsp::write(&mut out,&json!({"jsonrpc":"2.0","id":id,"error":{"code":-32602,"message":"Unknown command"}})).await?;
                    continue;
                }
                Value::Null
            }
            // Zed asks for document highlights at the selection head. This is a
            // best-effort cursor signal; don't highlight unrelated occurrences.
            "textDocument/documentHighlight" | "lean4game/goal" => {
                let preview = method == "lean4game/goal";
                let mut result = if preview { Value::Null } else { json!([]) };
                if let Some(path) = file
                    && let Some(doc) = docs.get(&path).filter(|d| d.uri == uri)
                    && (!preview || (proof_updates && td["version"] == doc.version))
                    && let Some(line) = p["position"]["line"].as_u64()
                    && let Some(col) = p["position"]["character"].as_u64()
                    && language::cursor(&doc.text, line as usize, col as usize).is_some()
                {
                    if client.cursor_support {
                        client
                            .send(json!({"path":path,"version":doc.version,"cursor":[line,col]}))
                            .await?;
                    }
                    if preview {
                        result = target(doc, (line as usize, col as usize));
                    }
                }
                result
            }
            "textDocument/completion" => {
                finish_dot(&mut out, &mut pending, None).await?;
                if let Some(path) = file
                    && let Some(doc) = docs.get(&path).filter(|d| d.uri == uri)
                {
                    let line = p["position"]["line"].as_u64().unwrap_or_default() as usize;
                    let col = p["position"]["character"].as_u64().unwrap_or_default() as usize;
                    let field = language::cursor(&doc.text, line, col)
                        .is_some_and(|(before, _)| language::field_prefix(before).is_some());
                    // Other punctuation triggers only expand Unicode abbreviations.
                    let checked = if field || p["context"]["triggerKind"] != 2 {
                        doc.checked.as_ref()
                    } else {
                        None
                    };
                    let items = language::complete(checked, &doc.text, line, col, snippets);
                    if field
                        && items.as_array().is_some_and(Vec::is_empty)
                        && checked.is_none_or(|c| c.text != doc.text)
                        && !id.is_null()
                    {
                        pending = Some(PendingDot {
                            id: id.clone(),
                            path,
                            version: doc.version,
                            line,
                            col,
                            deadline: Instant::now() + Duration::from_secs(2),
                        });
                        continue;
                    }
                    items
                } else {
                    Value::Null
                }
            }
            "textDocument/hover"
            | "textDocument/onTypeFormatting"
            | "textDocument/codeAction"
            | "textDocument/semanticTokens/full" => {
                request(file.as_ref().and_then(|path| docs.get(path)), method, p, ws).await
            }
            _ => {
                if !id.is_null() {
                    lsp::write(&mut out,&json!({"jsonrpc":"2.0","id":id,"error":{"code":-32601,"message":"Unknown method"}})).await?;
                }
                continue;
            }
        };
        if !id.is_null() {
            lsp::write(&mut out, &json!({"jsonrpc":"2.0","id":id,"result":value})).await?;
        }
    }
    Ok(())
}
