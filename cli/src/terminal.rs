use crate::{
    clean,
    coordinator::Client,
    inventory_search::Search,
    player::Checked,
    workspace::{Level, Workspace},
};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::path::Path;
use tokio::io::{AsyncBufReadExt, BufReader};

fn available(c: &Checked, tile: &Value, hidden_tactics: bool) -> bool {
    let Some(name) = tile["name"].as_str() else {
        return false;
    };
    tile["disabled"] != true
        && (hidden_tactics || tile["hidden"] != true)
        && (tile["locked"] != true
            || c.progress.difficulty == 0
            || c.progress.inventory.iter().any(|s| s == name))
}

// Structural projections need not have inventory tiles. Where a game does
// declare a receiver or field, apply the same restrictions as normal names.
pub fn field_available(c: &Checked, name: &str) -> bool {
    c.data["statementName"] != name
        && ["theorems", "definitions"]
            .iter()
            .flat_map(|key| c.data[*key].as_array().into_iter().flatten())
            .filter(|tile| tile["name"] == name)
            .all(|tile| available(c, tile, false))
}

pub fn inventory(c: &Checked, completion: bool) -> Vec<(&'static str, &Value)> {
    let mut out = vec![];
    for kind in ["tactic", "theorem", "definition"] {
        for tile in c.data[format!("{kind}s")].as_array().into_iter().flatten() {
            if available(c, tile, completion && kind == "tactic") {
                out.push((kind, tile));
            }
        }
    }
    out
}
pub(crate) fn label(f: &Level) -> String {
    format!(
        "{} · {} {}",
        f.world,
        f.level,
        f.title.as_deref().unwrap_or("")
    )
}
fn levels(ws: &Workspace, c: &Checked) -> Vec<String> {
    ws.manifest
        .files
        .iter()
        .enumerate()
        .map(|(i, f)| {
            let mark = if c.progress.done(f) {
                "✓"
            } else if !c.progress.available(&ws.manifest, f) {
                "×"
            } else {
                "·"
            };
            format!(
                "{} {:>3} {mark} {}",
                if c.file.path == f.path { "›" } else { " " },
                i + 1,
                label(f)
            )
        })
        .collect()
}
pub(crate) fn neighbor<'a>(ws: &'a Workspace, c: &Checked, next: bool) -> Result<&'a Level> {
    let m = &ws.manifest;
    let f = &c.file;
    let number = if next { f.level + 1 } else { f.level - 1 };
    if let Some(other) = m
        .files
        .iter()
        .find(|l| l.world == f.world && l.level == number)
    {
        ensure!(
            c.progress.available(m, other),
            "Complete prerequisites first"
        );
        return Ok(other);
    }
    ensure!(next, "First level");
    let mut options = m.files.iter().filter(|l| {
        l.level == 1
            && m.edges.contains(&(f.world.clone(), l.world.clone()))
            && c.progress.available(m, l)
    });
    let first = options.next().context("No unlocked successor")?;
    ensure!(options.next().is_none(), "Choose a world on the map");
    Ok(first)
}
const HELP: &str = "games · game NAME · levels · focus NUMBER · inventory [filter] · intro · hint · next · prev · retry · quit";
pub async fn switch_game(ws: &Workspace, client: &mut Client, id: &str) -> Result<()> {
    let server = &ws.manifest.server;
    if let Some(next) = Workspace::lookup(ws.library(), ws.trust(), server, id)? {
        let (editor, terminal) = tokio::time::timeout(
            std::time::Duration::from_secs(1),
            crate::coordinator::attached(&next),
        )
        .await
        .context("Destination game not responding")??;
        ensure!(!editor && !terminal, "Game already open in another session");
    }
    Workspace::open_mapped(ws.library(), ws.trust(), server, id).await?;
    client.send(json!({"switchGame":id})).await
}
async fn command(
    ws: &Workspace,
    client: &mut Client,
    checked: Option<&Checked>,
    index: &mut Search,
    cmd: &str,
) -> Result<()> {
    let (action, arg) = cmd.trim().split_once(' ').unwrap_or((cmd.trim(), ""));
    match action {
        "help" | "?" => println!("{HELP}"),
        "games" => println!(
            "{}",
            crate::api::Api::new(&ws.manifest.server)?
                .games()
                .await?
                .join("\n")
        ),
        "game" => {
            let id = lean4game_core::game_id(arg.trim())?;
            ensure!(
                crate::api::Api::new(&ws.manifest.server)?
                    .games()
                    .await?
                    .iter()
                    .any(|name| lean4game_core::game_id(name).ok() == Some(id)),
                "Game not listed"
            );
            if id != ws.manifest.game {
                switch_game(ws, client, id).await?;
            }
        }
        "retry" | "hint" => client.send(json!({action:true})).await?,
        "focus" => {
            let f = match arg.parse::<usize>() {
                Ok(index) => ws
                    .manifest
                    .files
                    .get(index.wrapping_sub(1))
                    .context("No such level")?,
                Err(_) => ws.registered(Path::new(arg))?,
            };
            client.send(json!({"focus":f.path})).await?;
        }
        _ => {
            let c = checked.context("Waiting for Lean")?;
            match action {
                "" | "goals" | "chat" => println!("{}", c.transcript()),
                "intro" | "guide" => println!(
                    "{}",
                    clean(c.data["introduction"].as_str().unwrap_or_default())
                ),
                "levels" | "map" => println!("{}", clean(&levels(ws, c).join("\n"))),
                "inventory" => {
                    if !arg.trim().is_empty() {
                        index.start(ws, c);
                        index.finish().await;
                    }
                    for hit in index.items(c, arg) {
                        let name = hit.tile["name"].as_str().unwrap();
                        println!("{}  {}", hit.kind, clean(name))
                    }
                }
                "next" | "prev" | "previous" => {
                    client
                        .send(json!({"focus":neighbor(ws,c,action=="next")?.path}))
                        .await?
                }
                _ => println!("{HELP}"),
            }
        }
    }
    Ok(())
}
pub fn interactive() -> bool {
    use std::io::IsTerminal;
    std::io::stdin().is_terminal()
        && std::io::stdout().is_terminal()
        && std::env::var("TERM").as_deref() != Ok("dumb")
}
pub async fn run(ws: &mut Workspace, client: &mut Client, file: Option<&Path>) -> Result<()> {
    if let Some(path) = file {
        client
            .send(json!({"focus":ws.registered(path)?.path}))
            .await?;
    }
    if interactive() {
        return crate::dock::run(ws, client).await;
    }
    let mut lines = BufReader::new(tokio::io::stdin()).lines();
    let mut checked = None;
    let mut index = Search::default();
    loop {
        let cmd = tokio::select! {
            event=client.events.recv()=>{let msg=event.context("Session disconnected")?;
                if let Some(id) = msg["gameChanged"].as_str() {
                    client.changed(ws, id)?;
                    checked=None;
                    index=Search::default();
                    println!("Game: {id}");
                    continue;
                }
                if msg["refresh"] == true { *ws=ws.reload()?;checked=None;index=Search::default();continue; }
                if msg.get("checked").is_none() && msg.get("cursor").is_some() {continue;}
                if let Some(name)=msg["command"].as_str(){name.to_owned()}else{
                    if let Some(e)=msg["error"].as_str(){eprintln!("{}",clean(e));continue}
                    checked=serde_json::from_value::<Option<Checked>>(msg["checked"].clone())?;
                    if let Some(c)=&checked{if c.unsaved{println!("Unsaved preview");}println!("{}",c.transcript())}else{println!("Checking {}",clean(msg["path"].as_str().unwrap_or("")))}continue
                }
            },
            line=lines.next_line()=>{let Some(line)=line? else {break};line},
        };
        if matches!(cmd.trim(), "quit" | "q") {
            break;
        }
        if let Err(e) = command(ws, client, checked.as_ref(), &mut index, &cmd).await {
            eprintln!("{}", clean(&e.to_string()))
        }
    }
    Ok(())
}
