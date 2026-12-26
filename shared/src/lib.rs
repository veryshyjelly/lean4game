//! Stable wire contracts. Proof semantics belong to Lean, not to the transport.
pub mod lsp;
use anyhow::{Result, ensure};
use serde::{Deserialize, Serialize};

use std::{collections::BTreeMap, sync::LazyLock};
static RENAMES: LazyLock<BTreeMap<&str, &str>> = LazyLock::new(|| {
    serde_json::from_str(include_str!("../../catalog/aliases.json")).expect("bundled game aliases")
});

pub fn game_id(id: &str) -> Result<&str> {
    let valid = |b: u8| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_';
    ensure!(
        id.bytes().next().is_some_and(valid)
            && id.bytes().all(|b| valid(b) || matches!(b, b'.' | b'-')),
        "Expected a short game name"
    );
    Ok(RENAMES.get(id).copied().unwrap_or(id))
}
pub fn previous_id(id: &str) -> Option<&'static str> {
    RENAMES
        .iter()
        .find(|(_, short)| **short == id)
        .map(|p| *p.0)
}
pub fn valid_world(s: &str) -> bool {
    !s.trim().is_empty() && !s.contains(['/', '\\', '"']) && !s.contains(char::is_control)
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Check {
    pub world: String,
    pub level: u32,
    pub difficulty: u8,
    pub inventory: Vec<String>,
    pub tactics: Vec<String>,
    #[serde(default)]
    pub hovers: bool,
    #[serde(default)]
    pub trace: bool,
}
impl Check {
    pub fn valid(&self) -> bool {
        valid_world(&self.world)
            && self.level > 0
            && self.difficulty <= 2
            && self.inventory.iter().all(|s| !s.contains(char::is_control))
    }
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Proof {
    pub steps: Vec<Step>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub trace: Option<ProofTrace>,
    pub completed: bool,
    pub completed_with_warnings: bool,
}
/// Half-open runner ranges, with zero-based relative lines and UTF-16 columns.
pub type Point = (usize, usize);
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct TacticFrame {
    pub start: Point,
    pub stop: Point,
    pub before: Vec<usize>,
    pub after: Vec<usize>,
}
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct ProofTrace {
    pub goals: Vec<Goal>,
    pub frames: Vec<TacticFrame>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dots: Vec<DotCompletion>,
}
/// A Lean field-completion site, immediately after the receiver's dot.
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct DotCompletion {
    pub start: Point,
    pub receiver: Option<String>,
    pub members: Vec<String>,
}
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Step {
    pub tactic: String,
    pub goals: Vec<Goal>,
    pub diagnostics: Vec<Diagnostic>,
}
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Diagnostic {
    pub severity: u8,
    pub message: String,
    pub line: i64,
    pub character: usize,
}
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Goal {
    pub hyps: Vec<Hyp>,
    #[serde(rename = "type")]
    pub ty: String,
    pub hints: Vec<Hint>,
    #[serde(rename = "userName")]
    pub name: Option<String>,
}
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct Hyp {
    pub names: Vec<String>,
    #[serde(rename = "type")]
    pub ty: String,
    pub value: Option<String>,
}
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Hint {
    pub text: String,
    pub hidden: bool,
}
impl Proof {
    pub fn current(&self) -> Option<(usize, &Step)> {
        let mut i = self.steps.len().checked_sub(1)?;
        if i > 0 && self.steps[i].diagnostics.iter().any(|d| d.severity == 1) {
            i -= 1
        }
        Some((i, &self.steps[i]))
    }
    pub fn solved(&self) -> bool {
        // Lean also sets completedWithWarnings for clean successes.
        self.completed && !self.steps.is_empty()
    }
}

/// Preserve physical line numbers and UTF-16 offsets even after stripping the question.
#[derive(Debug, Serialize, Deserialize)]
pub struct Document {
    pub tactics: Vec<String>,
    lines: Vec<(usize, usize, usize)>,
}
impl Document {
    pub fn parse(source: &str, question: bool) -> Self {
        let mut lines = Vec::new();
        let mut tactics: Vec<String> = Vec::new();
        let mut base = None;
        for (i, line) in source.split('\n').enumerate() {
            let trimmed = line.trim_start();
            if trimmed.is_empty() || (question && base.is_none() && trimmed.starts_with("--")) {
                continue;
            }
            let indent = line.chars().count() - trimmed.chars().count();
            let start = *base.get_or_insert(indent);
            let removed = start.min(indent);
            let offset = line.char_indices().nth(removed).unwrap().0;
            let text = line[offset..].trim_end();
            lines.push((i, removed, text.encode_utf16().count()));
            if indent > start {
                let step = tactics.last_mut().unwrap();
                step.push('\n');
                step.push_str(text)
            } else {
                tactics.push(text.into())
            }
        }
        Self { lines, tactics }
    }
    pub fn position(&self, d: &Diagnostic) -> Option<(usize, usize)> {
        self.source_point((usize::try_from(d.line).ok()?, d.character))
    }
    pub fn source_point(&self, (row, col): Point) -> Option<Point> {
        let &(line, indent, width) = self.lines.get(row)?;
        Some((line, indent + col.saturating_sub(2).min(width)))
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn ids() {
        for bad in ["", "a/b", "-x", "..", "a\n", "Hello"] {
            assert!(game_id(bad).is_err())
        }
        for (&old, &id) in RENAMES.iter() {
            assert_eq!(game_id(old).unwrap(), id);
            assert_eq!(previous_id(id), Some(old))
        }
    }
    #[test]
    fn completion_flags() {
        let mut proof: Proof = serde_json::from_str(r#"{"completed":true,"completedWithWarnings":true,"steps":[{"tactic":"","goals":[],"diagnostics":[]}]}"#).unwrap();
        assert!(proof.solved());
        proof.completed = false;
        assert!(!proof.solved());
    }
    #[test]
    fn source_positions() {
        let doc = Document::parse("-- Level 1\n\n  have h := by\r\n    simp\n  exact 𝕏", true);
        assert_eq!(doc.tactics, ["have h := by\n  simp", "exact 𝕏"]);
        let mut d = Diagnostic {
            severity: 1,
            message: String::new(),
            line: 2,
            character: 999,
        };
        assert_eq!(doc.position(&d), Some((4, 10)));
        d.line = -1;
        assert!(doc.position(&d).is_none())
    }
}
