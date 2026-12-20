use anyhow::{Result, ensure};
use lean4game_core::{game_id, previous_id};
use serde::{Deserialize, de::DeserializeOwned};
use std::{
    collections::BTreeSet,
    env,
    io::ErrorKind,
    path::{Path, PathBuf},
};
use tokio::fs;

pub struct Catalog {
    games: PathBuf,
    config: PathBuf,
    bundled: BTreeSet<String>,
    fixture: bool,
}
#[derive(Default, Deserialize)]
#[serde(default, rename_all = "camelCase")]
struct Config {
    featured_games: Vec<String>,
    list_imported_games: bool,
}
async fn optional<T: Default + DeserializeOwned>(path: &Path) -> Result<T> {
    match fs::read(path).await {
        Ok(bytes) => Ok(serde_json::from_slice(&bytes)?),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(T::default()),
        Err(e) => Err(e.into()),
    }
}
impl Catalog {
    pub async fn load() -> Result<Self> {
        let root = env::current_dir()?.join("server");
        let names: Vec<String> = optional(&root.join("bundled-games/community.json")).await?;
        let mut bundled = BTreeSet::new();
        for n in names {
            ensure!(
                game_id(&n)? == n && bundled.insert(n),
                "Invalid or duplicate bundled ID"
            );
        }
        Ok(Self {
            games: root.join(env::var_os("GAMES_DIR").unwrap_or("../games".into())),
            config: root.join(env::var_os("CONFIG_PATH").unwrap_or("config.json".into())),
            bundled,
            fixture: env::var("LEAN4GAME_TEST_GAME").as_deref() == Ok("true"),
        })
    }
    pub async fn game(&self, name: &str) -> Option<PathBuf> {
        let lower = name.to_ascii_lowercase();
        let name = game_id(&lower).ok()?;
        let dir = match name {
            "compfiles-olympiad" => return None,
            "testgame" if !self.fixture => return None,
            "testgame" => env::current_dir().ok()?.join("tests/fixtures/testgame"),
            _ if self.bundled.contains(name) => env::current_dir()
                .ok()?
                .join("server/bundled-games")
                .join(name),
            _ => {
                let mut d = self.games.join(name);
                if let Some(old) = previous_id(name)
                    && !fs::try_exists(&d).await.ok()?
                {
                    d = self.games.join(old)
                }
                d
            }
        };
        if !fs::symlink_metadata(&dir).await.ok()?.is_dir()
            || !fs::metadata(dir.join(".lake/gamedata/game.json"))
                .await
                .ok()?
                .is_file()
        {
            return None;
        }
        Some(dir)
    }
    pub async fn list(&self) -> Result<Vec<String>> {
        let config: Config = optional(&self.config).await?;
        let mut names = config.featured_games;
        names.extend(self.bundled.iter().cloned());
        if self.fixture {
            names.push("testgame".into())
        }
        if config.list_imported_games && fs::try_exists(&self.games).await? {
            let mut dirs = fs::read_dir(&self.games).await?;
            while let Some(entry) = dirs.next_entry().await? {
                if entry.file_type().await?.is_dir()
                    && let Ok(name) = entry.file_name().into_string()
                {
                    names.push(name)
                }
            }
        }
        let mut selected = BTreeSet::new();
        for name in names {
            if let Ok(id) = game_id(&name)
                && self.game(id).await.is_some()
            {
                selected.insert(id.to_string());
            }
        }
        Ok(selected.into_iter().collect())
    }
}
