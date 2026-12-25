use super::*;
use flate2::{Compression, write::GzEncoder};
use serde_json::json;
use std::os::unix::fs::symlink;
use tempfile::{TempDir, tempdir};
use tokio::{
    io::{AsyncBufReadExt, AsyncWriteExt, BufReader},
    net::TcpListener,
};

const TAG: &str = "build-0123456789ab";
const PLUGIN: &str = "nvim/plugin/lean4game.lua";
const INIT: &str = "nvim/lua/lean4game/init.lua";

fn fixture() -> Result<(TempDir, PathBuf, PathBuf)> {
    let home = tempdir()?;
    let prefix = home.path().join("prefix #1");
    let exe = prefix.join("bin/lean4game");
    let share = prefix.join("share/lean4game");
    fs::create_dir_all(exe.parent().unwrap())?;
    fs::write(&exe, "old client")?;
    symlink("lean4game", exe.with_file_name("lean4game-lsp"))?;
    for file in [PLUGIN, INIT] {
        let path = share.join(file);
        fs::create_dir_all(path.parent().unwrap())?;
        fs::write(path, "old plugin")?;
    }
    Ok((home, exe, share))
}

fn package(link: bool) -> Result<Vec<u8>> {
    let mut tar = tar::Builder::new(GzEncoder::new(Vec::new(), Compression::fast()));
    let cmd = format!("#!/bin/sh\ntest \"$1\" = --version && echo lean4game {TAG}\n");
    for (name, text) in [
        ("lean4game", cmd.as_str()),
        (PLUGIN, "new plugin"),
        (INIT, "new init"),
        ("install.sh", "exit 1"),
    ] {
        let mut h = tar::Header::new_gnu();
        h.set_size(text.len() as u64);
        tar.append_data(&mut h, name, text.as_bytes())?;
    }
    if link {
        let mut h = tar::Header::new_gnu();
        h.set_entry_type(tar::EntryType::Symlink);
        h.set_size(0);
        tar.append_link(&mut h, "nvim/link", "..")?;
    }
    Ok(tar.into_inner()?.finish()?)
}

#[test]
fn rejects_ambiguous_or_wrong_checksums() {
    let name = archive().unwrap();
    let sum = format!("{:x}  {name}\n", Sha256::digest(b"cli"));
    assert!(verify(sum.as_bytes(), name, b"cli").is_ok());
    assert!(verify(sum.as_bytes(), name, b"corrupt").is_err());
    assert!(verify(sum.repeat(2).as_bytes(), name, b"cli").is_err());
    assert!(verify(sum.as_bytes(), "lean4game-kit.tar.gz", b"cli").is_err());
}

#[test]
fn only_accept_pinned_releases_with_matching_assets() {
    let name = archive().unwrap();
    let metadata = |tag: &str| {
        json!({"tag_name":tag,"assets":[{"name":name},{"name":"SHA256SUMS"}]}).to_string()
    };
    assert!(parse_release(metadata(TAG).as_bytes(), name).is_ok());
    for tag in [
        "latest",
        "build-0123456789ab/..",
        "build-typo",
        "build-00000000000g",
    ] {
        assert!(parse_release(metadata(tag).as_bytes(), name).is_err());
    }
    assert!(parse_release(metadata(TAG).as_bytes(), "another.tar.gz").is_err());
}

#[test]
fn rejected_install_never_displaces_original_files() -> Result<()> {
    let (_home, exe, share) = fixture()?;
    let bytes = package(false)?;
    assert!(install(&exe, TAG, &package(true)?).is_err());
    assert!(install(&exe, TAG, &bytes[..bytes.len() - 4]).is_err());
    assert!(install(&exe, "build-deadbeef0123", &bytes).is_err());
    let lock = fs::File::open(&exe)?;
    lock.try_lock()?;
    assert!(install(&exe, TAG, &bytes).is_err());
    drop(lock);
    fs::remove_file(exe.with_file_name("lean4game-lsp"))?;
    assert!(install(&exe, TAG, &bytes).is_err());
    assert_eq!(fs::read_to_string(exe)?, "old client");
    assert_eq!(fs::read_to_string(share.join(PLUGIN))?, "old plugin");
    assert_eq!(share.read_dir()?.count(), 1);
    Ok(())
}

#[test]
fn failed_binary_rename_restores_the_original_plugin() -> Result<()> {
    let (_home, exe, share) = fixture()?;
    let stage = tempdir()?;
    fs::create_dir(stage.path().join("nvim"))?;
    // The staged binary is missing at the final rename.
    assert!(activate(&exe, &share, stage.path()).is_err());
    assert_eq!(fs::read_to_string(exe)?, "old client");
    assert_eq!(fs::read_to_string(share.join(PLUGIN))?, "old plugin");
    Ok(())
}

#[tokio::test]
async fn pinned_download_replaces_the_client_and_keeps_a_backup() -> Result<()> {
    let (_home, exe, share) = fixture()?;
    let name = archive()?;
    let bytes = package(false)?;
    let hash = format!("{:x}", Sha256::digest(&bytes));
    let sums = format!("{hash}  {name}\n");
    let meta = json!({"tag_name":TAG,"assets":[{"name":name,"digest":format!("sha256:{hash}")},{"name":"SHA256SUMS"}]}).to_string();
    let listener = TcpListener::bind("127.0.0.1:0").await?;
    let root = format!("http://{}", listener.local_addr()?);
    let service = tokio::spawn(async move {
        for (path, body) in [
            ("latest".to_owned(), meta.into_bytes()),
            (format!("{TAG}/SHA256SUMS"), sums.into_bytes()),
            (format!("{TAG}/{name}"), bytes),
        ] {
            let (mut socket, _) = listener.accept().await?;
            let mut lines = BufReader::new(&mut socket).lines();
            assert_eq!(
                lines.next_line().await?.unwrap(),
                format!("GET /{path} HTTP/1.1")
            );
            while lines.next_line().await?.is_some_and(|l| !l.is_empty()) {}
            socket
                .write_all(
                    format!(
                        "HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: {}\r\n\r\n",
                        body.len()
                    )
                    .as_bytes(),
                )
                .await?;
            socket.write_all(&body).await?;
        }
        io::Result::Ok(())
    });
    let client = Client::builder()
        .no_proxy()
        .timeout(Duration::from_secs(5))
        .build()?;
    let release = latest(&client, &format!("{root}/latest"), name).await?;
    let backup = update(&client, &release, &root, &exe, name).await?;
    service.await??;
    assert_eq!(fs::read_to_string(share.join(PLUGIN))?, "new plugin");
    assert_eq!(fs::read_to_string(backup.join(PLUGIN))?, "old plugin");
    assert_eq!(fs::read_to_string(backup.join("lean4game"))?, "old client");
    assert!(fs::read_to_string(exe.with_file_name("lean4game-lsp"))?.contains(TAG));
    Ok(())
}
