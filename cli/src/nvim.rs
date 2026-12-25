use anyhow::{Context, Result, ensure};
use std::{env, fs, path::Path, process::Command};

pub fn has_plugin(dir: &Path) -> bool {
    dir.join("plugin/lean4game.lua").is_file() && dir.join("lua/lean4game/init.lua").is_file()
}

// A standalone binary must still work without an installed runtime. Load the
// same plugin after init.lua, without adding files to the user's configuration.
pub fn open(proof: &Path) -> Result<()> {
    let runtime = tempfile::tempdir()?;
    macro_rules! bundled {
        ($path:literal) => {
            ($path, include_str!(concat!("../nvim/", $path)))
        };
    }
    for (name, contents) in [
        bundled!("lua/lean4game/init.lua"),
        bundled!("lua/lean4game/session.lua"),
        bundled!("lua/lean4game/dock.lua"),
        bundled!("lua/lean4game/completion.lua"),
        bundled!("lua/lean4game/proof.lua"),
        bundled!("lua/lean4game/picker.lua"),
        bundled!("syntax/leangame.vim"),
    ] {
        let path = runtime.path().join(name);
        fs::create_dir_all(path.parent().unwrap())?;
        fs::write(path, contents)?;
    }
    let status = Command::new("nvim")
        .env("LEAN4GAME_NVIM", runtime.path())
        .env("LEAN4GAME_CLI", env::current_exe()?)
        .args([
            "-c",
            "lua vim.opt.runtimepath:append(vim.env.LEAN4GAME_NVIM); require('lean4game').launch()",
            "--",
        ])
        .arg(proof)
        .status()
        .context("Could not start Neovim; install nvim or use --no-editor")?;
    ensure!(status.success(), "Neovim exited with {status}");
    Ok(())
}
