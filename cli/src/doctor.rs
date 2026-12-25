//! Installation and connectivity checks. Do not create directories, refresh
//! workspace routing, start an editor or submit a proof here.
use crate::{
    Api, Workspace, coordinator, server_root, settings, validate_library, version, workspace,
};
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use std::{
    env,
    ffi::CString,
    os::unix::ffi::OsStrExt,
    path::{Path, PathBuf},
    process::ExitCode,
    time::Duration,
};
use tokio::time::timeout;

#[derive(Serialize)]
struct Check {
    name: &'static str,
    status: &'static str,
    detail: String,
}

#[derive(Default, Serialize)]
struct Report {
    checks: Vec<Check>,
}
impl Report {
    fn add(&mut self, name: &'static str, status: &'static str, detail: impl AsRef<str>) {
        let detail = detail
            .as_ref()
            .chars()
            .filter(|c| !c.is_control())
            .collect();
        self.checks.push(Check {
            name,
            status,
            detail,
        });
    }
    fn required(&mut self, name: &'static str, result: Result<String>) {
        match result {
            Ok(msg) => self.add(name, "ok", msg),
            Err(e) => self.add(name, "fail", format!("{e:#}")),
        }
    }
    fn print(self, json: bool) -> ExitCode {
        let ok = self.checks.iter().all(|c| c.status != "fail");
        if json {
            println!("{}", serde_json::json!({"ok":ok, "checks":self.checks}));
        } else {
            for c in self.checks {
                println!("{:<4}  {:<10} {}", c.status, c.name, c.detail);
            }
        }
        if ok {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        }
    }
}

fn accessible(path: &Path, mode: libc::c_int) -> bool {
    let Ok(path) = CString::new(path.as_os_str().as_bytes()) else {
        return false;
    };
    // SAFETY: the live CString is NUL-terminated. access does not mutate the path.
    unsafe { libc::access(path.as_ptr(), mode) == 0 }
}

fn directory(path: &Path) -> Result<String> {
    validate_library(path)?;
    let present = workspace::exists(path, true)?;
    let parent = path
        .ancestors()
        .find(|p| p.exists())
        .context("No accessible parent")?;
    ensure!(
        parent.is_dir() && accessible(parent, libc::R_OK | libc::W_OK | libc::X_OK),
        "{}: expected a readable, writable directory",
        parent.display()
    );
    Ok(format!(
        "{}{}",
        path.display(),
        if present {
            ""
        } else {
            " (created on first open)"
        }
    ))
}
fn executable(name: &str) -> Option<PathBuf> {
    env::split_paths(&env::var_os("PATH")?)
        .map(|dir| dir.join(name))
        .find(|p| p.is_file() && accessible(p, libc::X_OK))
}
fn client(report: &mut Report) -> Result<()> {
    let exe = env::current_exe()?;
    report.add(
        "client",
        "ok",
        format!(
            "{} · {}-{} · {}",
            version(),
            env::consts::OS,
            env::consts::ARCH,
            exe.display()
        ),
    );
    if executable("lean4game").and_then(|p| p.canonicalize().ok()) != Some(exe.clone()) {
        report.add(
            "PATH",
            "warn",
            format!(
                "Put {} first on PATH so the editor uses this CLI",
                exe.parent().unwrap().display()
            ),
        );
    }
    let editors: Vec<_> = ["nvim", "zed"]
        .into_iter()
        .filter(|name| executable(name).is_some())
        .collect();
    if editors.is_empty() {
        report.add(
            "editors",
            "warn",
            "No nvim or zed on PATH; use open --no-editor or install an editor CLI",
        );
    } else {
        report.add("editors", "ok", editors.join(", "));
    }
    if editors.contains(&"nvim") {
        let runtime = exe
            .parent()
            .and_then(Path::parent)
            .context("Missing install prefix")?
            .join("share/lean4game/nvim");
        if runtime.join("plugin/lean4game.lua").is_file()
            && runtime.join("lua/lean4game/init.lua").is_file()
        {
            report.add("plugin", "ok", runtime.display().to_string());
        } else {
            report.add(
                "plugin",
                "warn",
                "No installed Neovim plugin; open --editor nvim still uses the embedded plugin",
            );
        }
    }
    Ok(())
}

async fn server_check(url: &str, game: Option<&str>) -> Result<String> {
    let api = Api::new(url)?;
    let names = timeout(Duration::from_secs(5), api.games())
        .await
        .context("Catalog timed out after 5s")??;
    ensure!(!names.is_empty(), "No games listed; check the server image");
    if let Some(game) = game {
        ensure!(
            names
                .iter()
                .any(|name| lean4game_core::game_id(name).ok() == Some(game)),
            "The server does not list {game}"
        );
    }
    let noun = if names.len() == 1 { "game" } else { "games" };
    Ok(format!("{url} · {} {noun}", names.len()))
}

pub async fn run(home: &Path, server: Option<&str>, offline: bool, json: bool) -> Result<ExitCode> {
    let mut report = Report::default();
    client(&mut report)?;
    let trust = home.join(".lean4game");
    let permissions = directory(&trust).and_then(|detail| {
        if trust.exists() {
            coordinator::check_trust(&trust)?;
        }
        Ok(detail)
    });
    let trusted = permissions.is_ok();
    report.required("trust", permissions);
    let mut current = None;
    if trusted {
        match Workspace::current(&trust) {
            Ok(Some(ws)) => {
                report.add(
                    "workspace",
                    "ok",
                    format!("{} · {}", ws.manifest.game, ws.root.display()),
                );
                match timeout(Duration::from_secs(1), coordinator::attached(&ws)).await {
                    Ok(Ok((editor, dock))) => {
                        let state = match (editor, dock) {
                            (true, true) => {
                                "Editor and dock connected; close them before switching editors"
                            }
                            (true, false) => "Editor connected; close it before switching editors",
                            (false, true) => "Dock connected; editor available",
                            (false, false) => "No editor or dock connected",
                        };
                        report.add("session", "ok", state);
                    }
                    Ok(Err(e)) => report.add("session", "warn", e.to_string()),
                    Err(_) => report.add(
                        "session",
                        "warn",
                        "Coordinator not responding; restart the editor and dock",
                    ),
                }
                current = Some(ws.manifest);
            }
            Ok(None) => (),
            Err(e) => report.add(
                "workspace",
                "fail",
                format!("{e:#}; check the manifest and trust record before reopening"),
            ),
        }
    }
    match settings(home) {
        Err(e) => report.add(
            "settings",
            "fail",
            format!("Check lean4game/settings: {e:#}"),
        ),
        Ok((_, library, default)) => {
            report.required("library", directory(&library));
            let url = server
                .or_else(|| current.as_ref().map(|m| m.server.as_str()))
                .unwrap_or(&default);
            match server_root(url) {
                Err(e) => report.add(
                    "server",
                    "fail",
                    format!("Invalid server; check lean4game config: {e}"),
                ),
                Ok(url) if offline => report.add("server", "skip", format!("{url} (offline)")),
                Ok(url) => {
                    let game = current.as_ref().map(|m| m.game.as_str());
                    report.required(
                        "server",
                        server_check(&url, game).await.with_context(|| {
                            format!("Check {url}, network access and the server configuration")
                        }),
                    );
                }
            }
        }
    }
    Ok(report.print(json))
}
