use crate::api::{Api, server_root};
use anyhow::{Context, Result, ensure};
use lean4game_core::{game_id, previous_id, valid_world};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::{HashMap, HashSet},
    fs::{self, DirBuilder, OpenOptions},
    io::{ErrorKind, Write},
    os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
};
use tempfile::NamedTempFile;

#[derive(Debug, Serialize, Deserialize, Clone)]
pub struct Level {
    pub path: String,
    pub world: String,
    pub level: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub title: Option<String>,
}
#[derive(Debug, Serialize, Deserialize)]
pub struct Manifest {
    version: u8,
    // Routing for this library after the last successful open, not part of its identity.
    pub server: String,
    pub game: String,
    pub files: Vec<Level>,
    #[serde(default)]
    pub edges: Vec<(String, String)>,
}
pub struct Workspace {
    pub root: PathBuf,
    pub manifest: Manifest,
    pub pin: PathBuf,
}

pub fn exists(path: &Path, dir: bool) -> Result<bool> {
    let stat = match path.symlink_metadata() {
        Ok(s) => s,
        Err(e) if e.kind() == ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(e.into()),
    };
    ensure!(
        if dir {
            stat.is_dir()
        } else {
            stat.is_file() && stat.nlink() == 1
        },
        "Unsafe workspace path: {}",
        path.display()
    );
    Ok(true)
}
pub fn mkdir(path: &Path) -> Result<()> {
    if !exists(path, true)? {
        DirBuilder::new().recursive(true).mode(0o700).create(path)?;
    }
    Ok(())
}
pub fn atomic(path: &Path, text: &str) -> Result<()> {
    let mut file = NamedTempFile::new_in(path.parent().context("Missing directory")?)?;
    file.write_all(text.as_bytes())?;
    file.persist(path)?;
    Ok(())
}
pub(super) fn pin(root: &Path, trust: &Path) -> Result<PathBuf> {
    let key = format!("{}:{}", root.display(), root.metadata()?.ino());
    Ok(trust.join(format!("{:x}.json", Sha256::digest(key))))
}
fn has_manifest(root: &Path) -> Result<bool> {
    Ok(exists(&root.join(".lean4game"), true)?
        && exists(&root.join(".lean4game/manifest.json"), false)?)
}
fn library_folder(dir: &Path, game: &str) -> Result<PathBuf> {
    let root = dir.join(game_id(game)?);
    if exists(&root, true)? {
        ensure!(
            has_manifest(&root)? || root.read_dir()?.next().is_none(),
            "Refusing to adopt an unrelated directory"
        );
    } else if let Some(old) = previous_id(game) {
        let previous = dir.join(old);
        if exists(&previous, true)? && has_manifest(&previous)? {
            return Ok(previous);
        }
    }
    Ok(root)
}
// Match encodeURIComponent; folders are part of the persistent proof format.
fn folder(name: &str) -> Result<String> {
    ensure!(
        valid_world(name) && !name.starts_with('.') && !name.ends_with('.'),
        "Unsafe world identifier"
    );
    let mut out = String::new();
    for b in name.bytes() {
        if b.is_ascii_alphanumeric() || b"-_.!~*'()".contains(&b) {
            out.push(b as char)
        } else {
            out.push_str(&format!("%{b:02X}"))
        }
    }
    ensure!(out.len() <= 240, "World folder is too long");
    Ok(out)
}
fn field<'a>(v: &'a Value, key: &str) -> &'a str {
    v[key].as_str().unwrap_or("").trim()
}
fn files(data: &Value) -> Result<Vec<Level>> {
    let mut files = Vec::new();
    let mut folders = HashSet::new();
    for (world, size) in data["worldSize"]
        .as_object()
        .context("Missing world sizes")?
    {
        let folder = folder(world)?;
        ensure!(
            folders.insert(folder.to_lowercase()),
            "Colliding world folders"
        );
        let size = size.as_u64().context("Invalid level count")?;
        ensure!(size <= 10000 - files.len() as u64, "Too many levels");
        for level in 1..=size as u32 {
            let title = field(
                &data["worlds"]["nodes"][world]["levels"][level as usize - 1],
                "title",
            );
            let slug = title
                .to_lowercase()
                .split(|c: char| !c.is_ascii_alphanumeric())
                .filter(|p| !p.is_empty())
                .collect::<Vec<_>>()
                .join("_");
            let slug = slug[..slug.len().min(56)].trim_end_matches('_');
            let sep = if slug.is_empty() { "" } else { "_" };
            files.push(Level {
                path: format!("{folder}/{level:02}{sep}{slug}.leangame"),
                title: (!title.is_empty()).then(|| title.to_owned()),
                world: world.clone(),
                level,
            });
        }
    }
    ensure!(!files.is_empty(), "No playable levels");
    Ok(files)
}
pub fn question(level: &Level, data: &Value) -> String {
    let mut heading = format!("Level {} · {}", level.level, level.world);
    let title = field(data, "title");
    if !title.is_empty() {
        heading.push_str(" — ");
        heading.push_str(title);
    }
    let statement = field(data, "descrFormat");
    let mut desc = field(data, "descrText");
    if desc.is_empty() && statement.is_empty() {
        desc = field(data, "introduction")
    }
    let header = [&heading, desc, statement]
        .into_iter()
        .filter(|s| !s.is_empty())
        .collect::<Vec<_>>()
        .join("\n\n")
        .replace("\r\n", "\n")
        .split(['\r', '\n', '\u{2028}', '\u{2029}'])
        .map(|line| {
            let clean = line.replace(
                |c: char| {
                    c.is_control() || matches!(c,'\u{202a}'..='\u{202e}'|'\u{2066}'..='\u{2069}')
                },
                " ",
            );
            format!("-- {clean}").trim_end().to_owned()
        })
        .collect::<Vec<_>>()
        .join("\n");
    if header.len() > 16384 {
        format!("-- Level {}\n\n", level.level)
    } else {
        format!("{header}\n\n")
    }
}
impl Workspace {
    pub fn load(dir: &Path, trust: &Path) -> Result<Self> {
        let root = dir.canonicalize()?;
        ensure!(has_manifest(&root)?, "No game manifest; run open first");
        let pin = pin(&root, trust)?;
        let raw = fs::read(root.join(".lean4game/manifest.json"))?;
        ensure!(
            exists(&pin, false)? && raw == fs::read(&pin)?,
            "Untrusted workspace or modified manifest"
        );
        let mut manifest: Manifest = serde_json::from_slice(&raw)?;
        if manifest.version == 1 {
            let legacy = manifest.game.to_lowercase();
            let (owner, id) = legacy.split_once('/').context("Invalid old ID")?;
            game_id(owner)?;
            manifest.game = id.into();
            manifest.version = 2;
        }
        ensure!(manifest.version == 2, "Unsupported manifest version");
        manifest.game = game_id(&manifest.game)?.into();
        server_root(&manifest.server)?;
        for file in &manifest.files {
            let (dir, name) = file.path.split_once('/').context("Invalid proof path")?;
            ensure!(
                dir == folder(&file.world)? && !name.contains('/') && name.ends_with(".leangame"),
                "Invalid proof path"
            );
        }
        Ok(Self {
            root,
            manifest,
            pin,
        })
    }
    // Library navigation stores only a game ID, outside the checkout. A remembered
    // choice is not authority: reload the sibling and verify its pin every time.
    pub fn last_game(dir: &Path, trust: &Path) -> Option<String> {
        let key = pin(&dir.canonicalize().ok()?, trust)
            .ok()?
            .with_extension("lastgame");
        if !exists(&key, false).ok()? {
            return None;
        }
        let id = fs::read_to_string(key).ok()?;
        game_id(&id).ok().map(str::to_owned)
    }
    pub fn remember(&self) -> Result<()> {
        let key = pin(self.library(), self.trust())?.with_extension("lastgame");
        atomic(&key, &self.manifest.game)
    }
    pub fn library(&self) -> &Path {
        self.root.parent().expect("game directory")
    }
    pub fn trust(&self) -> &Path {
        self.pin.parent().expect("trust directory")
    }
    // Read-only lookup for the map. Never change another workspace's endpoint
    // (or forward unsaved buffers to it) as a side effect of browsing.
    pub fn lookup(dir: &Path, trust: &Path, server: &str, id: &str) -> Result<Option<Self>> {
        let root = library_folder(dir, id)?;
        if !has_manifest(&root)? {
            return Ok(None);
        }
        let ws = Self::load(&root, trust)?;
        ensure!(
            ws.manifest.game == id,
            "This workspace belongs to another game"
        );
        ensure!(
            server_root(&ws.manifest.server)? == server_root(server)?,
            "Different server; use open {id} explicitly"
        );
        Ok(Some(ws))
    }
    pub fn sibling(&self, id: &str) -> Result<Self> {
        Self::lookup(self.library(), self.trust(), &self.manifest.server, id)?
            .context("Game not open")
    }
    pub fn from_library(dir: &Path, trust: &Path) -> Result<Self> {
        let id =
            Self::last_game(dir, trust).context("No game selected; run lean4game open first")?;
        let ws = Self::load(&library_folder(dir, &id)?, trust)?;
        ensure!(ws.manifest.game == id, "Unexpected game in library");
        Ok(ws)
    }
    pub fn at_root(dir: &Path, trust: &Path) -> Result<Self> {
        if has_manifest(dir)? {
            Self::load(dir, trust)
        } else {
            Self::from_library(dir, trust)
        }
    }
    pub fn resume_path(&self) -> Result<String> {
        let last = fs::read_to_string(self.pin.with_extension("sock.last")).unwrap_or_default();
        Ok(self.progress()?.resume(&self.manifest, &last)?.path.clone())
    }
    pub fn reload(&self) -> Result<Self> {
        let next = Self::load(
            &self.root,
            self.pin.parent().context("Missing trust directory")?,
        )?;
        ensure!(
            next.pin == self.pin && next.manifest.game == self.manifest.game,
            "Workspace changed"
        );
        Ok(next)
    }
    pub async fn open(dir: &Path, trust: &Path, server: &str, id: &str) -> Result<(Self, String)> {
        Self::prepare(dir, trust, server, id, true).await
    }
    pub async fn open_mapped(
        dir: &Path,
        trust: &Path,
        server: &str,
        id: &str,
    ) -> Result<(Self, String)> {
        tokio::time::timeout(
            std::time::Duration::from_secs(10),
            Self::prepare(dir, trust, server, id, false),
        )
        .await
        .context("Opening game timed out")?
    }
    async fn prepare(
        dir: &Path,
        trust: &Path,
        server: &str,
        id: &str,
        allow_reroute: bool,
    ) -> Result<(Self, String)> {
        let server = server_root(server)?;
        let game = game_id(id)?.to_string();
        let root = library_folder(dir, &game)?;
        let mut registered = HashMap::new();
        let existing = has_manifest(&root)?;
        if existing {
            let prev = Self::load(&root, trust)?.manifest;
            ensure!(prev.game == game, "This workspace belongs to another game");
            ensure!(
                allow_reroute || server_root(&prev.server)? == server,
                "Different server; use open {game} explicitly"
            );
            for f in prev.files {
                registered.insert((f.world, f.level), f.path);
            }
        }
        let api = Api::new(&server)?;
        let data: Value = api.get(&["data", &game, "game"]).await?;
        let mut files = files(&data)?;
        for f in &mut files {
            let old = registered.remove(&(f.world.clone(), f.level));
            let known = old.is_some();
            if let Some(path) = old {
                f.path = path;
            }
            let path = root.join(&f.path);
            if exists(path.parent().unwrap(), true)? && exists(&path, false)? {
                ensure!(known, "Refusing to adopt an existing file");
            }
        }
        let edges = match &data["worlds"]["edges"] {
            Value::Null => vec![],
            v => serde_json::from_value(v.clone())?,
        };
        let manifest = Manifest {
            version: 2,
            game,
            server,
            files,
            edges,
        };
        mkdir(&root)?;
        let root = root.canonicalize()?;
        let ws = Self {
            pin: pin(&root, trust)?,
            root,
            manifest,
        };
        // Finish all fallible server requests before switching the trusted endpoint.
        ensure!(
            ws.manifest.files.iter().any(|f| !ws
                .manifest
                .edges
                .iter()
                .any(|(_, to)| to == &f.world)),
            "No starting world"
        );
        // A failed first level fetch must not leave a half-initialized metadata
        // folder that would prevent the next open from retrying.
        let path = if existing {
            ws.resume_path()?
        } else {
            crate::progress::Progress::empty()?
                .resume(&ws.manifest, "")?
                .path
                .clone()
        };
        ws.materialize(ws.registered(Path::new(&path))?, &api)
            .await?;
        let raw = serde_json::to_string_pretty(&ws.manifest)? + "\n";
        mkdir(&ws.root.join(".lean4game"))?;
        mkdir(trust)?;
        atomic(&ws.pin, &raw)?;
        atomic(&ws.root.join(".lean4game/manifest.json"), &raw)?;
        Ok((ws, path))
    }
    pub async fn materialize(&self, file: &Level, api: &Api) -> Result<()> {
        let p = self.root.join(&file.path);
        let dir = p.parent().unwrap();
        if exists(dir, true)? && exists(&p, false)? {
            return Ok(());
        }
        let data: Value = api
            .get(&[
                "data",
                &self.manifest.game,
                "level",
                &file.world,
                &file.level.to_string(),
            ])
            .await?;
        mkdir(dir)?;
        OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .open(p)?
            .write_all(question(file, &data).as_bytes())?;
        Ok(())
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    #[test]
    fn names() {
        assert_eq!(folder("a bλ").unwrap(), "a%20b%CE%BB");
        for name in [".", "..", ".a", "a/b", "a\\b"] {
            assert!(folder(name).is_err())
        }
        assert!(files(&json!({"worldSize":{"A":1,"a":2}})).is_err());
        assert!(files(&json!({"worldSize":{"A":10001}})).is_err());
    }
    #[test]
    fn statements() {
        let f=&files(&json!({"worldSize":{"A":1},"worlds":{"nodes":{"A":{"levels":[{"title":"Hello, world!"}]}}}})).unwrap()[0];
        assert_eq!(f.path, "A/01_hello_world.leangame");
        let q = question(
            f,
            &json!({"title":"Title\rmalicious","descrFormat":"x = 1","template":"sorry"}),
        );
        assert_eq!(q, "-- Level 1 · A — Title\n-- malicious\n--\n-- x = 1\n\n");
    }
    #[test]
    fn trust_before_migration() -> Result<()> {
        let home = tempfile::tempdir()?;
        let trust = home.path().join("pins");
        mkdir(&trust)?;
        let dir = home.path().join("linearalgebragame");
        mkdir(&dir.join(".lean4game"))?;
        let root = dir.canonicalize()?;
        let path = root.join(".lean4game/manifest.json");
        let raw =
            r#"{"version":1,"game":"owner/LinearAlgebraGame","files":[],"server":"https://test"}"#;
        fs::write(&path, raw)?;
        assert!(Workspace::load(&root, &trust).is_err());
        atomic(&pin(&root, &trust)?, raw)?;
        assert_eq!(Workspace::load(&root, &trust)?.manifest.game, "linalg");
        assert_eq!(library_folder(home.path(), "linalg")?, dir);
        fs::write(&path, raw.replace("test", "other"))?;
        assert!(Workspace::load(&root, &trust).is_err());
        Ok(())
    }
}
