mod api;
mod workspace;
use anyhow::{Context, Result, ensure};
use api::{Api, server_root};
use clap::{Parser, Subcommand};
use std::{
    env, fs,
    path::PathBuf,
    process::{Command, ExitCode},
};
use workspace::{Workspace, atomic, mkdir};
#[derive(Parser)]
#[command(version)]
struct Args {
    #[command(subcommand)]
    cmd: Action,
}
#[derive(Subcommand)]
enum Action {
    /// List installed short names.
    Ls {
        #[arg(long)]
        server: Option<String>,
    },
    /// Open or resume a trusted local proof library.
    Open {
        game: String,
        #[arg(long)]
        server: Option<String>,
        #[arg(long)]
        workspace: Option<PathBuf>,
        #[arg(long)]
        no_editor: bool,
    },
    /// View or change the default library and API server.
    #[command(alias = "configure")]
    Config {
        #[arg(long)]
        workspace: Option<PathBuf>,
        #[arg(long)]
        server: Option<String>,
    },
}
fn clean(text: &str) -> String {
    text.chars()
        .filter(|c| !c.is_control() || matches!(c, '\n' | '\t'))
        .collect()
}
#[tokio::main(flavor = "current_thread")]
async fn main() -> ExitCode {
    match run(Args::parse().cmd).await {
        Ok(code) => code,
        Err(e) => {
            eprintln!("{}", clean(&format!("{e:#}")));
            ExitCode::from(2)
        }
    }
}
async fn run(cmd: Action) -> Result<ExitCode> {
    let home = PathBuf::from(env::var_os("HOME").context("HOME required")?);
    ensure!(home.is_absolute(), "Invalid HOME");
    let trust = home.join(".lean4game");
    let config = env::var_os("XDG_CONFIG_HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| home.join(".config"))
        .join("lean4game");
    ensure!(config.is_absolute(), "Invalid XDG_CONFIG_HOME");
    let path = config.join("settings");
    let (dir, base) = if path.try_exists()? {
        let raw = fs::read_to_string(&path)?;
        let mut lines = raw.lines();
        (
            PathBuf::from(lines.next().context("Missing workspace")?),
            lines.next().context("Missing server")?.to_owned(),
        )
    } else {
        (
            home.join("Lean4GameProofs"),
            "https://lean4game.veryshyjelly.in".into(),
        )
    };
    let (server, workspace) = match &cmd {
        Action::Ls { server } => (server, None),
        Action::Open {
            server, workspace, ..
        }
        | Action::Config { server, workspace } => (server, workspace.as_ref()),
    };
    let library = workspace.unwrap_or(&dir);
    ensure!(
        library.is_absolute() && !library.to_string_lossy().contains(char::is_control),
        "Expected an absolute workspace directory"
    );
    let save = server.is_some() || workspace.is_some();
    let server = server_root(server.as_deref().unwrap_or(&base))?;
    match cmd {
        Action::Config { .. } => {
            if save {
                mkdir(&config)?;
                atomic(&path, &format!("{}\n{server}\n", library.display()))?;
            }
            println!("Workspace: {}\nServer:    {server}", library.display());
        }
        Action::Ls { .. } => {
            let mut names: Vec<String> = Api::new(&server)?.get(&["games"]).await?;
            names.sort();
            ensure!(
                !names.windows(2).any(|w| w[0] == w[1]),
                "Duplicate game name"
            );
            for n in &names {
                lean4game_core::game_id(n)?;
            }
            if names.is_empty() {
                println!("No games listed on this server.")
            } else {
                println!("{}", names.join("\n"));
            }
        }
        Action::Open {
            ref game,
            no_editor,
            ..
        } => {
            let ws = Workspace::open(library, &trust, &server, game).await?;
            let last = fs::read_to_string(ws.pin.with_extension("sock.last")).unwrap_or_default();
            let first = ws
                .manifest
                .files
                .iter()
                .find(|f| f.path == last)
                .or_else(|| {
                    ws.manifest
                        .files
                        .iter()
                        .find(|f| !ws.manifest.edges.iter().any(|(_, to)| to == &f.world))
                })
                .context("No starting world")?;
            ws.materialize(first, &Api::new(&server)?).await?;
            println!(
                "Workspace: {}\nProof:     {}",
                ws.root.display(),
                first.path
            );
            if !no_editor {
                match Command::new("zed")
                    .arg(&ws.root)
                    .arg(ws.root.join(&first.path))
                    .status()
                {
                    Ok(status) => ensure!(status.success(), "Editor failed"),
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                    Err(e) => return Err(e.into()),
                }
            }
        }
    }
    Ok(ExitCode::SUCCESS)
}
