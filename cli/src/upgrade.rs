//! Upgrade the installer-managed client only. The proof server is never a
//! source of executable code. Pin both downloads to the same GitHub release.
use crate::nvim::has_plugin;
use anyhow::{Context, Result, ensure};
use flate2::read::GzDecoder;
use reqwest::Client;
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::{self, Read},
    os::unix::fs::{MetadataExt, PermissionsExt},
    path::{Component, Path, PathBuf},
    process::Command,
    time::Duration,
};

const LATEST: &str = "https://api.github.com/repos/veryshyjelly/lean4game/releases/latest";
const DOWNLOAD: &str = "https://github.com/veryshyjelly/lean4game/releases/download";
const LIMIT: usize = 32 * 1024 * 1024;

fn archive() -> Result<&'static str> {
    match (env::consts::OS, env::consts::ARCH) {
        ("linux", "x86_64") if cfg!(target_env = "gnu") => Ok("lean4game-linux-amd64.tar.gz"),
        ("linux", "aarch64") if cfg!(target_env = "gnu") => Ok("lean4game-linux-arm64.tar.gz"),
        ("macos", "aarch64") => Ok("lean4game-darwin-arm64.tar.gz"),
        _ => anyhow::bail!("Upgrades require Apple Silicon or x86-64/ARM64 Linux with glibc"),
    }
}

#[derive(Deserialize)]
struct Release {
    tag_name: String,
    assets: Vec<Asset>,
}
#[derive(Deserialize)]
struct Asset {
    name: String,
    digest: Option<String>,
}
impl Release {
    fn asset(&self, name: &str) -> Result<&Asset> {
        self.assets
            .iter()
            .find(|a| a.name == name)
            .with_context(|| format!("Release {} does not include {name}", self.tag_name))
    }
    async fn download(
        &self,
        client: &Client,
        root: &str,
        name: &str,
        limit: usize,
    ) -> Result<Vec<u8>> {
        let asset = self.asset(name)?;
        let url = format!("{root}/{}/{name}", self.tag_name);
        let bytes = get(client, &url, limit)
            .await
            .with_context(|| format!("Downloading {name}"))?;
        if let Some(digest) = &asset.digest {
            ensure!(
                *digest == format!("sha256:{:x}", Sha256::digest(&bytes)),
                "GitHub digest mismatch for {name}"
            );
        }
        Ok(bytes)
    }
}
async fn get(client: &Client, url: &str, limit: usize) -> Result<Vec<u8>> {
    let mut response = client
        .get(url)
        .send()
        .await?
        .error_for_status()
        .map_err(|e| e.without_url())?;
    let mut bytes = Vec::new();
    while let Some(chunk) = response.chunk().await? {
        ensure!(
            bytes.len() + chunk.len() <= limit,
            "Release response exceeds size limit"
        );
        bytes.extend_from_slice(&chunk);
    }
    Ok(bytes)
}
async fn latest(client: &Client, url: &str, name: &str) -> Result<Release> {
    let bytes = get(client, url, 1024 * 1024)
        .await
        .context("Checking GitHub Releases")?;
    parse_release(&bytes, name)
}
fn parse_release(bytes: &[u8], name: &str) -> Result<Release> {
    let release: Release = serde_json::from_slice(bytes)?;
    ensure!(
        release
            .tag_name
            .strip_prefix("build-")
            .is_some_and(|v| v.len() == 12
                && v.bytes()
                    .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())),
        "Unexpected GitHub release tag"
    );
    release.asset(name)?;
    release.asset("SHA256SUMS")?;
    Ok(release)
}

fn verify(sums: &[u8], name: &str, bytes: &[u8]) -> Result<()> {
    let mut hashes = std::str::from_utf8(sums)?.lines().filter_map(|line| {
        let (hash, file) = line.split_once("  ")?;
        (file == name).then_some(hash)
    });
    let expected = hashes.next().context("Missing archive checksum")?;
    ensure!(hashes.next().is_none(), "Duplicate archive checksum");
    ensure!(
        expected == format!("{:x}", Sha256::digest(bytes)),
        "SHA256SUMS mismatch for {name}"
    );
    Ok(())
}

// Only create ordinary files under a new private directory. Never unpack links,
// inherit ownership or execute the archive's install.sh.
fn stage(dir: &Path, bytes: &[u8], tag: &str) -> Result<()> {
    let decoder = GzDecoder::new(bytes).take(2 * LIMIT as u64);
    let mut archive = tar::Archive::new(decoder);
    for (i, entry) in archive.entries()?.enumerate() {
        ensure!(i < 256, "Too many files in release archive");
        let mut entry = entry?;
        let name = entry.path()?.into_owned();
        ensure!(
            name.components()
                .all(|part| matches!(part, Component::Normal(_))),
            "Invalid archive path"
        );
        let kind = entry.header().entry_type();
        if kind.is_dir() {
            continue;
        }
        ensure!(
            kind.is_file(),
            "Unexpected link or special file in release archive"
        );
        if name != Path::new("lean4game") && !name.starts_with("nvim") {
            continue;
        }
        let path = dir.join(name);
        fs::create_dir_all(path.parent().unwrap())?;
        let mut file = fs::File::create_new(path)?;
        let size = entry.size();
        ensure!(
            io::copy(&mut entry, &mut file)? == size,
            "Truncated release file"
        );
    }
    // Read through gzip's trailer as tar may stop at the first empty block.
    let mut decoder = archive.into_inner();
    io::copy(&mut decoder, &mut io::sink())?;
    ensure!(decoder.limit() > 0, "Expanded release exceeds size limit");
    let exe = dir.join("lean4game");
    ensure!(
        has_plugin(&dir.join("nvim")),
        "Incomplete Neovim plugin in release"
    );
    fs::set_permissions(&exe, fs::Permissions::from_mode(0o755))?;
    let output = Command::new(exe)
        .arg("--version")
        .output()
        .context("Cannot run the downloaded client on this system")?;
    ensure!(
        output.status.success() && output.stdout == format!("lean4game {tag}\n").as_bytes(),
        "Downloaded client does not match release {tag}"
    );
    Ok(())
}
fn install(exe: &Path, tag: &str, bytes: &[u8]) -> Result<PathBuf> {
    let bin = exe.parent().context("Missing bin directory")?;
    let prefix = bin.parent().context("Missing install prefix")?;
    let share = prefix.join("share/lean4game");
    let plugin = share.join("nvim");
    ensure!(
        exe.ends_with("bin/lean4game")
            && crate::workspace::exists(exe, false)?
            && fs::read_link(bin.join("lean4game-lsp")).is_ok_and(|p| p == Path::new("lean4game"))
            && crate::workspace::exists(&prefix.join("share"), true)?
            && crate::workspace::exists(&share, true)?
            && crate::workspace::exists(&plugin, true)?
            && has_plugin(&plugin),
        "Not an installer-managed client; use your package manager or the standalone installer"
    );
    let lock = fs::File::open(exe)?;
    lock.try_lock().context("Another upgrade is running")?;
    let staging = tempfile::tempdir_in(bin)?;
    stage(staging.path(), bytes, tag)?;
    ensure!(
        lock.metadata()?.ino() == exe.metadata()?.ino(),
        "Installation changed during upgrade"
    );
    activate(exe, &share, staging.path())
}

fn activate(exe: &Path, share: &Path, stage: &Path) -> Result<PathBuf> {
    let plugin = share.join("nvim");
    let backup = tempfile::Builder::new()
        .prefix("backup-")
        .tempdir_in(share)?;
    fs::copy(exe, backup.path().join("lean4game"))?;
    let old = backup.path().join("nvim");
    let new = stage.join("nvim");
    fs::rename(&plugin, &old)?;
    // From this point the backup contains the player's original plugin. Never
    // let automatic tempdir cleanup remove it, even if rollback itself fails.
    let backup = backup.keep();
    let swap = || -> Result<()> {
        if let Err(e) = fs::rename(&new, &plugin) {
            fs::rename(&old, &plugin)?;
            return Err(e.into());
        }
        // Commit last, atomically, on the executable's own filesystem.
        if let Err(e) = fs::rename(stage.join("lean4game"), exe) {
            fs::rename(&plugin, &new)?;
            fs::rename(&old, &plugin)?;
            return Err(e.into());
        }
        Ok(())
    };
    swap()
        .with_context(|| format!("Could not replace the client; backup: {}", backup.display()))?;
    Ok(backup)
}

async fn update(
    client: &Client,
    release: &Release,
    root: &str,
    exe: &Path,
    name: &str,
) -> Result<PathBuf> {
    let sums = release
        .download(client, root, "SHA256SUMS", 64 * 1024)
        .await?;
    let bytes = release.download(client, root, name, LIMIT).await?;
    verify(&sums, name, &bytes)?;
    install(exe, &release.tag_name, &bytes)
}

pub async fn run(check: bool, json: bool) -> Result<()> {
    let name = archive()?;
    let current = crate::version();
    let client = Client::builder()
        .https_only(true)
        .user_agent(format!("lean4game/{current}"))
        .connect_timeout(Duration::from_secs(10))
        .timeout(Duration::from_secs(90))
        .build()?;
    let release = latest(&client, LATEST, name).await?;
    let tag = &release.tag_name;
    let backup = if !check && current != tag {
        Some(update(&client, &release, DOWNLOAD, &env::current_exe()?, name).await?)
    } else {
        None
    };
    if json {
        println!(
            "{}",
            serde_json::json!({"current":current,"latest":tag,"updated":backup.is_some(),"backup":backup})
        );
    } else if let Some(path) = backup {
        println!(
            "Updated Lean4Game {current} → {tag}. Restart your editor and dock.\nBackup: {}\nDocker server and Zed extension unchanged.",
            path.display()
        );
    } else if current == tag {
        println!("Lean4Game {current} is up to date.");
    } else {
        println!("Lean4Game {current} → {tag} available. Run lean4game upgrade to install.");
    }
    Ok(())
}

#[cfg(test)]
#[path = "upgrade_tests.rs"]
mod tests;
