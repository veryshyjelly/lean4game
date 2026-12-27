use crate::{
    api::Api,
    clean,
    progress::Progress,
    workspace::{Level, Workspace, exists},
};
use anyhow::{Context, Result, ensure};
use lean4game_core::{Check, Document, Proof};
use reqwest::StatusCode;
use serde_json::Value;
use std::{
    fs::OpenOptions,
    io::Read,
    os::unix::fs::{MetadataExt, OpenOptionsExt},
    path::Path,
};

impl Workspace {
    pub fn find(trust: &Path) -> Result<Self> {
        Self::current(trust)?.context("Not inside a trusted workspace")
    }
    pub fn current(trust: &Path) -> Result<Option<Self>> {
        let cwd = std::env::current_dir()?;
        for root in cwd.ancestors() {
            if root.join(".lean4game/manifest.json").try_exists()? {
                return Self::load(root, trust).map(Some);
            }
        }
        // Zed runs at the library root, while the dock can also be launched
        // inside a single game. Never inherit a selection from an arbitrary parent.
        if Self::last_game(&cwd, trust).is_some() {
            return Self::from_library(&cwd, trust).map(Some);
        }
        Ok(None)
    }
    pub fn registered(&self, path: &Path) -> Result<&Level> {
        // `find` and shell completion often supply ./World/file. Match the
        // registered path lexically; never resolve parent components or links.
        let input = path.strip_prefix(&self.root).unwrap_or(path);
        let input = input.strip_prefix(".").unwrap_or(input);
        self.manifest
            .files
            .iter()
            .find(|f| Path::new(&f.path) == input)
            .context("Unregistered proof")
    }
    pub fn read(&self, f: &Level) -> Result<String> {
        let path = self.root.join(&f.path);
        ensure!(
            exists(path.parent().unwrap(), true)? && exists(&path, false)?,
            "Missing proof"
        );
        let file = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(path)?;
        let meta = file.metadata()?;
        ensure!(
            meta.is_file() && meta.nlink() == 1 && meta.len() <= 102400,
            "Unsafe or oversized proof"
        );
        let mut text = String::new();
        file.take(102401).read_to_string(&mut text)?;
        ensure!(text.len() <= 102400, "Proof too large");
        Ok(text)
    }
}
pub struct Player {
    api: Api,
    id: Option<String>,
    game: String,
    metadata: Option<(String, Value)>,
    preview: Option<(Check, Proof)>,
    trace: bool,
}
#[derive(serde::Serialize, serde::Deserialize)]
pub struct Checked {
    pub data: Value,
    pub unsaved: bool,
    pub text: String,
    pub result: Proof,
    pub document: Document,
    pub progress: Progress,
    pub file: Level,
}
impl Player {
    pub fn new(ws: &Workspace, trace: bool) -> Result<Self> {
        Ok(Self {
            api: Api::new(&ws.manifest.server)?,
            id: None,
            game: ws.manifest.game.clone(),
            metadata: None,
            preview: None,
            trace,
        })
    }
    async fn verify(&mut self, check: &Check, cancel: impl Future<Output = ()>) -> Result<Proof> {
        tokio::pin!(cancel);
        if let Some((key, result)) = &self.preview
            && check == key
        {
            return Ok(result.clone());
        }
        for attempt in 0..=1 {
            if self.id.is_none() {
                let r = self
                    .api
                    .client
                    .post(self.api.url(&["lean", "start", &self.game])?)
                    .send()
                    .await?;
                ensure!(r.status().is_success(), "Cannot start Lean: {}", r.status());
                let data: Value = r.json().await?;
                self.id = Some(data["id"].as_str().context("Missing session ID")?.into())
            }
            // Always collect a started session's ID before cancelling. Stop can then
            // retire Lean immediately, even if this check hasn't returned yet.
            let request = self
                .api
                .client
                .post(
                    self.api
                        .url(&["lean", "instances", self.id.as_ref().unwrap(), "check"])?,
                )
                .json(check);
            // Keep the response body inside the race, not just the headers.
            let response = async {
                let r = request.send().await?;
                if r.status() == StatusCode::NOT_FOUND && attempt == 0 {
                    return Ok(None);
                }
                ensure!(r.status().is_success(), "Lean returned {}", r.status());
                Ok::<_, anyhow::Error>(Some(r.json::<Proof>().await?))
            };
            let Some(result) = (tokio::select! {
                biased;
                _ = &mut cancel => anyhow::bail!("Superseded"),
                result = response => result?,
            }) else {
                self.id = None;
                continue;
            };
            ensure!(!result.steps.is_empty(), "No proof state returned");
            self.preview = Some((check.clone(), result.clone()));
            return Ok(result);
        }
        unreachable!()
    }
    pub async fn close(&mut self) -> Result<()> {
        if let Some(id) = self.id.take() {
            let r = self
                .api
                .client
                .post(self.api.url(&["lean", "instances", &id, "stop"])?)
                .send()
                .await?;
            ensure!(
                r.status().is_success() || r.status() == StatusCode::NOT_FOUND,
                "Failed to release Lean session"
            );
        }
        Ok(())
    }
    pub async fn keep_alive(&mut self) -> Result<()> {
        if let Some(id) = self.id.as_deref() {
            let res = self
                .api
                .client
                .post(self.api.url(&["lean", "instances", id, "keepalive"])?)
                .send()
                .await?;
            if res.status() == StatusCode::NOT_FOUND {
                self.id = None;
                self.preview = None;
            } else {
                res.error_for_status()?;
            }
        }
        Ok(())
    }
    pub async fn check(
        &mut self,
        ws: &Workspace,
        f: &Level,
        buffer: Option<&str>,
        current: impl Fn() -> bool,
        cancel: impl Future<Output = ()>,
    ) -> Result<Checked> {
        let disk = ws.read(f)?;
        let text = buffer.unwrap_or(&disk);
        ensure!(text.len() <= 102400, "Proof too large");
        let document = Document::parse(text, true);
        let snapshot = ws.progress()?;
        let data = match &self.metadata {
            Some((path, data)) if path == &f.path => data.clone(),
            _ => {
                let data: Value = self
                    .api
                    .get(&["data", &self.game, "level", &f.world, &f.level.to_string()])
                    .await?;
                self.metadata = Some((f.path.clone(), data.clone()));
                data
            }
        };
        ensure!(current(), "Superseded");
        let input = Check {
            world: f.world.clone(),
            level: f.level,
            difficulty: snapshot.difficulty,
            inventory: snapshot.inventory.clone(),
            tactics: document.tactics.clone(),
            hovers: false,
            trace: self.trace,
        };
        let result = self.verify(&input, cancel).await?;
        ensure!(current(), "Superseded");
        let unsaved = buffer.is_some() && disk != text;
        let progress = if unsaved {
            snapshot
        } else {
            ws.update(|p| {
                ensure!(
                    current()
                        && ws.read(f)? == text
                        && p.difficulty == input.difficulty
                        && p.inventory == input.inventory,
                    "Proof or inventory changed during check; retry"
                );
                p.save(f, document.tactics.clone(), result.solved(), &data);
                Ok(())
            })?
        };
        Ok(Checked {
            data,
            unsaved,
            text: text.into(),
            file: f.clone(),
            document,
            result,
            progress,
        })
    }
}
impl Checked {
    // Reveal records belong to the first goal of the current step. Keep
    // unrevealed text out of editor notifications as well as the dock.
    pub fn hints(&self) -> (Vec<&str>, bool) {
        let mut visible = Vec::new();
        let mut more = false;
        if let Some((index, step)) = self.result.current() {
            let mut left = self.revealed(index);
            for (i, goal) in step.goals.iter().enumerate() {
                for hint in &goal.hints {
                    if hint.hidden {
                        if i != 0 {
                            continue;
                        }
                        if left == 0 {
                            more = true;
                            continue;
                        }
                        left -= 1;
                    }
                    visible.push(hint.text.as_str());
                }
            }
        }
        (visible, more)
    }
    fn revealed(&self, index: usize) -> usize {
        self.progress
            .record(&self.file)
            .map_or(0, |r| r.help.iter().filter(|&&i| i == index).count())
    }
    pub fn transcript(&self) -> String {
        let f = &self.file;
        let mut lines = vec![format!("{} · Level {}", f.world, f.level)];
        for d in self.result.steps.iter().flat_map(|s| &s.diagnostics) {
            let loc = self
                .document
                .position(d)
                .map(|(l, c)| format!(":{}:{}", l + 1, c + 1))
                .unwrap_or_default();
            lines.push(format!("{}{loc}: {}", f.path, d.message));
        }
        if let Some((index, step)) = self.result.current() {
            let mut left = self.revealed(index);
            for (i, goal) in step.goals.iter().enumerate() {
                for h in &goal.hyps {
                    lines.push(format!("{} : {}", h.names.join(" "), h.ty));
                }
                lines.push(format!("⊢ {}", goal.ty));
                for hint in &goal.hints {
                    if hint.hidden {
                        if i != 0 || left == 0 {
                            continue;
                        }
                        left -= 1;
                    }
                    lines.push(format!("Hint: {}", hint.text));
                }
            }
        }
        lines.push(
            if self.result.solved() {
                "Completed"
            } else if self.result.completed_with_warnings {
                "Warnings: not completed"
            } else {
                "Incomplete"
            }
            .into(),
        );
        clean(&lines.join("\n"))
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    #[test]
    fn links() -> Result<()> {
        let d = tempfile::tempdir()?;
        let root = d.path();
        fs::create_dir(root.join("A"))?;
        let ws = Workspace {
            root: root.into(),
            manifest: serde_json::from_str(
                r#"{"version":2,"game":"test","files":[{"world":"A","level":1,"path":"A/01.leangame"}],"server":"http://localhost"}"#,
            )?,
            pin: root.into(),
        };
        let p = root.join("A/01.leangame");
        let f = ws.registered(&p)?;
        for path in ["A/01.leangame", "./A/01.leangame", "././A/01.leangame"] {
            assert_eq!(ws.registered(Path::new(path))?.path, f.path);
        }
        for path in [
            "./../A/01.leangame",
            "A/../A/01.leangame",
            "./other",
            "/A/01.leangame",
        ] {
            assert!(ws.registered(Path::new(path)).is_err());
        }
        fs::write(&p, "rw [g]")?;
        assert_eq!(ws.read(f)?, "rw [g]");
        fs::hard_link(&p, root.join("other"))?;
        assert!(ws.read(f).is_err());
        fs::remove_file(&p)?;
        std::os::unix::fs::symlink(root.join("other"), &p)?;
        assert!(ws.read(f).is_err());
        assert!(ws.registered(Path::new("../other")).is_err());
        Ok(())
    }
}
