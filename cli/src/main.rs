mod api;
mod coordinator;
mod dock;
mod editor;
mod goals;
mod highlighting;
mod inventory_search;
mod inventory_view;
mod language;
mod player;
mod progress;
mod prose;
mod terminal;
mod workspace;
mod world_map;
use anyhow::{Context, Result, ensure};
use api::{Api, server_root};
use clap::{Parser, Subcommand, ValueEnum};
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
    cmd: Option<Action>,
}
#[derive(Clone, Copy, ValueEnum)]
enum Editor {
    Zed,
    Nvim,
}
#[derive(Subcommand)]
enum Action {
    #[command(hide = true)]
    Coordinator { root: PathBuf },
    /// Serve full-document LSP for a trusted proof workspace.
    Lsp { root: Option<PathBuf> },
    /// Follow the editor and display the active proof.
    Tui { file: Option<PathBuf> },
    /// Select a registered proof in the running workspace.
    Focus { file: PathBuf },
    /// Send a named action to the terminal.
    Send { command: String },
    /// Check a registered proof and save its progress.
    Check { file: PathBuf },
    /// Print trusted proof and workspace paths as JSON without starting a session.
    Inspect { file: PathBuf },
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
        /// Open the proof in Zed (default) or Neovim with the game dock.
        #[arg(long, value_enum, conflicts_with = "no_editor")]
        editor: Option<Editor>,
        #[arg(long)]
        no_editor: bool,
        /// Return trusted paths as JSON instead of launching an editor.
        #[arg(long, conflicts_with = "editor")]
        json: bool,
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
    let mut args: Vec<_> = env::args_os().collect();
    if args
        .first()
        .and_then(|arg| std::path::Path::new(arg).file_name())
        .is_some_and(|name| name == "lean4game-lsp")
    {
        args.insert(1, "lsp".into());
    }
    match run(Args::parse_from(args)
        .cmd
        .unwrap_or(Action::Tui { file: None }))
    .await
    {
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
    if let Action::Coordinator { root } = cmd {
        return coordinator::host(Workspace::load(&root, &trust)?)
            .await
            .map(|_| ExitCode::SUCCESS);
    }
    match &cmd {
        Action::Lsp { root } => {
            let mut ws = if let Some(path) = root {
                Workspace::load(path, &trust)?
            } else {
                Workspace::find(&trust)?
            };
            let mut c = coordinator::attach(&ws, "editor").await?;
            let result = editor::run(&mut ws, &mut c).await;
            c.detach().await?;
            result?;
            return Ok(ExitCode::SUCCESS);
        }
        Action::Tui { file } => {
            let mut ws = Workspace::find(&trust)?;
            let mut c = coordinator::attach(&ws, "terminal").await?;
            let result = terminal::run(&mut ws, &mut c, file.as_deref()).await;
            c.detach().await?;
            result?;
            return Ok(ExitCode::SUCCESS);
        }
        Action::Inspect { file } => {
            // Match World/proof.leangame lexically, just like the editor.
            // Resolving the file instead would silently follow links.
            let path = env::current_dir()?.join(file);
            let root = path.ancestors().nth(2).context("Invalid proof path")?;
            let ws = Workspace::load(root, &trust)?;
            let level = ws.registered(&path)?;
            ws.read(level)?;
            print_proof(&ws, &level.path);
            return Ok(ExitCode::SUCCESS);
        }
        Action::Send { .. } | Action::Focus { file: _ } => {
            let ws = Workspace::find(&trust)?;
            let msg = match &cmd {
                Action::Send { command } => serde_json::json!({"command":command}),
                Action::Focus { file } => serde_json::json!({"focus":ws.registered(file)?.path}),
                _ => unreachable!(),
            };
            coordinator::control(&ws, msg).await?;
            return Ok(ExitCode::SUCCESS);
        }
        _ => {}
    }
    if let Action::Check { file } = cmd {
        let ws = Workspace::find(&trust)?;
        let level = ws.registered(&file)?;
        let mut player = player::Player::new(&ws, false)?;
        let pending = player
            .check(&ws, level, None, || true, std::future::pending())
            .await;
        let closed = player.close().await;
        let checked = pending?;
        closed?;
        println!("{}", checked.transcript());
        return Ok(if checked.result.solved() {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        });
    }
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
        (home.join("Lean4GameProofs"), "http://127.0.0.1:8000".into())
    };
    let (server, workspace) = match &cmd {
        Action::Coordinator { .. }
        | Action::Lsp { .. }
        | Action::Tui { .. }
        | Action::Focus { .. }
        | Action::Send { .. }
        | Action::Inspect { .. }
        | Action::Check { .. } => {
            unreachable!()
        }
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
        Action::Coordinator { .. }
        | Action::Lsp { .. }
        | Action::Tui { .. }
        | Action::Focus { .. }
        | Action::Send { .. }
        | Action::Inspect { .. }
        | Action::Check { .. } => {
            unreachable!()
        }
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
            editor,
            no_editor,
            json,
            ..
        } => {
            let (ws, path) = Workspace::open(library, &trust, &server, game).await?;
            if coordinator::refresh(&ws).await.is_err() {
                eprintln!(
                    "Restart the running editor language server and terminal to use the updated workspace."
                );
            }
            if json {
                print_proof(&ws, &path);
                return Ok(ExitCode::SUCCESS);
            }
            println!("Workspace: {}\nProof:     {path}", ws.root.display());
            if matches!(editor, Some(Editor::Nvim)) {
                open_neovim(&ws, &path)?;
            } else if !no_editor {
                match Command::new("zed")
                    .arg(&ws.root)
                    .arg(ws.root.join(&path))
                    .status()
                {
                    Ok(status) => ensure!(status.success(), "Editor failed"),
                    Err(e) if editor.is_none() && e.kind() == std::io::ErrorKind::NotFound => (),
                    Err(e) => return Err(e.into()),
                }
            }
        }
    }
    Ok(ExitCode::SUCCESS)
}

// Only return paths registered in the pinned workspace. Editors use this
// allowlist for subsequent buffers and window/showDocument requests.
fn print_proof(ws: &Workspace, path: &str) {
    let files: Vec<_> = ws.manifest.files.iter().map(|f| &f.path).collect();
    let info = serde_json::json!({"root":ws.root,"proof":ws.root.join(path),"files":files});
    println!("{info}");
}

// Use the exact binary which opened this game, even outside PATH. Keep the
// adapter out of the proof folder, the user's config and the command string.
fn open_neovim(ws: &Workspace, path: &str) -> Result<()> {
    use std::io::Write;
    let mut init = tempfile::NamedTempFile::new()?;
    init.write_all(include_bytes!("nvim.lua"))?;
    let status = Command::new("nvim")
        .env("LEAN4GAME_INIT", init.path())
        .env("LEAN4GAME_CLI", env::current_exe()?)
        .env("LEAN4GAME_ROOT", &ws.root)
        .args(["-c", "lua dofile(vim.env.LEAN4GAME_INIT)", "--"])
        .arg(ws.root.join(path))
        .status()
        .context("Could not start Neovim; install nvim or use --no-editor")?;
    ensure!(status.success(), "Neovim exited with {status}");
    Ok(())
}
