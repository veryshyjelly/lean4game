//! Save compatibility and stable world graph order. A proof never revokes past rewards.
use crate::workspace::{Level, Manifest, Workspace, atomic, exists};
use anyhow::{Context, Result, ensure};
use lean4game_core::Document;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{
    collections::{BTreeMap, HashSet},
    fs,
    path::PathBuf,
};
fn hard() -> u8 {
    2
}
#[derive(Serialize, Deserialize, Clone, Debug)]
#[serde(rename_all = "camelCase")]
pub struct Progress {
    data: BTreeMap<String, World>,
    #[serde(default)]
    pub inventory: Vec<String>,
    #[serde(default = "hard")]
    pub difficulty: u8,
    #[serde(default)]
    read_intro: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    typewriter_mode: Option<bool>,
}
#[derive(Serialize, Deserialize, Clone, Default, Debug)]
struct World {
    #[serde(default, rename = "readIntro")]
    read_intro: bool,
    #[serde(flatten)]
    levels: BTreeMap<String, Record>,
}
#[derive(Serialize, Deserialize, Clone, Default, Debug)]
pub struct Record {
    pub proof: Vec<String>,
    #[serde(default)]
    pub completed: bool,
    #[serde(default)]
    pub help: Vec<usize>,
    #[serde(default)]
    selections: Vec<Selection>,
}
#[derive(Serialize, Deserialize, Clone, Debug)]
#[serde(rename_all = "camelCase")]
struct Selection {
    selection_start_line_number: u32,
    selection_start_column: u32,
    position_line_number: u32,
    position_column: u32,
}
impl Progress {
    pub fn empty() -> Result<Self> {
        Self::parse(r#"{"data":{}}"#)
    }
    fn parse(text: &str) -> Result<Self> {
        let mut v: Value = serde_json::from_str(text)?;
        for world in v["data"]
            .as_object_mut()
            .context("Missing world data")?
            .values_mut()
        {
            for (id, r) in world.as_object_mut().context("Invalid world")? {
                if id == "readIntro" {
                    continue;
                }
                ensure!(
                    !id.is_empty() && id.bytes().all(|c| c.is_ascii_digit()),
                    "Invalid level number"
                );
                if r.get("proof").is_none()
                    && let Some(code) = r["code"].as_str()
                {
                    r["proof"] = serde_json::to_value(Document::parse(code, false).tactics)?;
                }
            }
        }
        let p: Self = serde_json::from_value(v)?;
        ensure!(p.difficulty <= 2, "Invalid difficulty");
        Ok(p)
    }
    pub fn record(&self, level: &Level) -> Option<&Record> {
        self.data
            .get(&level.world)?
            .levels
            .get(&level.level.to_string())
    }
    pub fn reveal(&mut self, c: &crate::player::Checked) -> Result<()> {
        let (index, step) = c.result.current().context("No proof state")?;
        let count = step
            .goals
            .first()
            .into_iter()
            .flat_map(|g| &g.hints)
            .filter(|h| h.hidden)
            .count();
        let r = self
            .data
            .get_mut(&c.file.world)
            .and_then(|w| w.levels.get_mut(&c.file.level.to_string()))
            .context("Save first")?;
        ensure!(r.proof == c.document.tactics, "Proof changed");
        ensure!(
            r.help.iter().filter(|&&i| i == index).count() < count,
            "No more hints for this step"
        );
        r.help.push(index);
        Ok(())
    }
    pub fn done(&self, f: &Level) -> bool {
        self.record(f).is_some_and(|r| r.completed)
    }
    pub fn available(&self, m: &Manifest, f: &Level) -> bool {
        if self.difficulty < 2 || self.done(f) {
            return true;
        }
        if f.level > 1 {
            return self
                .data
                .get(&f.world)
                .and_then(|w| w.levels.get(&(f.level - 1).to_string()))
                .is_some_and(|r| r.completed);
        }
        m.edges
            .iter()
            .filter(|(_, to)| to == &f.world)
            .all(|(from, _)| {
                let mut levels = m.files.iter().filter(|l| &l.world == from).peekable();
                levels.peek().is_some() && levels.all(|l| self.done(l))
            })
    }
    pub fn resume<'a>(&self, m: &'a Manifest, last: &str) -> Result<&'a Level> {
        if let Some(f) = m
            .files
            .iter()
            .find(|f| f.path == last && self.available(m, f))
        {
            return Ok(f);
        }
        let mut seen = HashSet::new();
        let mut queue: Vec<_> = m
            .files
            .iter()
            .filter(|l| l.level == 1 && !m.edges.iter().any(|(_, to)| *to == l.world))
            .map(|l| &l.world)
            .collect();
        let mut i = 0;
        while i < queue.len() {
            let id = queue[i];
            i += 1;
            if !seen.insert(id) {
                continue;
            }
            if let Some(f) = m
                .files
                .iter()
                .find(|f| f.world == *id && !self.done(f) && self.available(m, f))
            {
                return Ok(f);
            }
            for (_, to) in m.edges.iter().filter(|(src, _)| src == id) {
                if m.edges
                    .iter()
                    .filter(|(_, dst)| dst == to)
                    .all(|(src, _)| seen.contains(src))
                {
                    queue.push(to)
                }
            }
        }
        m.files
            .iter()
            .find(|l| !self.done(l) && self.available(m, l))
            .or_else(|| m.files.iter().find(|l| self.available(m, l)))
            .context("No accessible starting level")
    }
    pub fn save(&mut self, f: &Level, tactics: Vec<String>, completed: bool, level: &Value) {
        let record = self
            .data
            .entry(f.world.clone())
            .or_default()
            .levels
            .entry(f.level.to_string())
            .or_default();
        record.proof = tactics;
        record.completed |= completed;
        if record.completed {
            for kind in ["tactics", "theorems", "definitions"] {
                for tile in level[kind].as_array().into_iter().flatten() {
                    if (tile["new"] == true
                        || (kind == "theorems" && tile["name"] == level["statementName"]))
                        && let Some(name) = tile["name"].as_str()
                        && !self.inventory.iter().any(|n| n == name)
                    {
                        self.inventory.push(name.to_string());
                    }
                }
            }
        }
    }
}
struct Lock(PathBuf);
impl Drop for Lock {
    fn drop(&mut self) {
        let _ = fs::remove_dir(&self.0);
    }
}
impl Workspace {
    pub fn progress(&self) -> Result<Progress> {
        let dir = self.root.join(".lean4game");
        ensure!(exists(&dir, true)?, "Missing workspace metadata");
        let p = dir.join("progress.json");
        if exists(&p, false)? {
            Progress::parse(&fs::read_to_string(p)?).context("Invalid progress; not overwriting")
        } else {
            Progress::empty()
        }
    }
    pub fn update(&self, change: impl FnOnce(&mut Progress) -> Result<()>) -> Result<Progress> {
        let path = self.root.join(".lean4game/progress.json");
        ensure!(
            exists(path.parent().unwrap(), true)?,
            "Missing workspace metadata"
        );
        let lock = path.with_extension("json.lock");
        fs::create_dir(&lock).context("Save in use")?;
        let _guard = Lock(lock);
        let mut p = self.progress()?;
        change(&mut p)?;
        atomic(&path, &(serde_json::to_string_pretty(&p)? + "\n"))?;
        Ok(p)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    #[test]
    fn legacy_and_invalid() {
        let p =
            Progress::parse(r#"{"data":{"A":{"1":{"code":"  have := by\n    simp"}}}}"#).unwrap();
        assert_eq!(p.data["A"].levels["1"].proof, ["have := by\n  simp"]);
        for bad in [
            r#"{"data":{"A":{"1":{}}}}"#,
            r#"{"data":{},"difficulty":5}"#,
            r#"{"data":{"A":{"oops":{"proof":[]}}}}"#,
        ] {
            assert!(Progress::parse(bad).is_err())
        }
    }
    #[test]
    fn joins_and_rewards() {
        let mut p = Progress::parse(r#"{"data":{}}"#).unwrap();
        let m:Manifest=serde_json::from_value(json!({"files":[{"world":"C","path":"c","level":1},{"world":"A","path":"a","level":1},{"world":"B","path":"b","level":1}],"edges":[["A","C"],["B","C"]],"game":"game","server":"http://server","version":2})).unwrap();
        let rewards = json!({"tactics":[{"name":"rw","new":true}],"theorems":[{"name":"t"}],"statementName":"t"});
        for i in [1, 2] {
            assert_eq!(p.resume(&m, "c").unwrap().path, m.files[i].path);
            p.save(&m.files[i], vec![], true, &rewards);
            p.save(&m.files[i], vec![], false, &rewards);
        }
        assert_eq!(p.resume(&m, "c").unwrap().path, "c");
        assert_eq!(p.inventory, ["rw", "t"]);
    }
}
