//! The game decides which tactics exist. Scan the live buffer, not the text of
//! the last completed Lean check: Zed can request colors between keystrokes.
use crate::{language::ident, player::Checked, terminal::inventory};
use std::collections::HashSet;

pub fn tactics(c: &Checked) -> HashSet<&str> {
    inventory(c, true)
        .into_iter()
        .filter(|(kind, _)| *kind == "tactic")
        .filter_map(|(_, tile)| tile["name"].as_str())
        .collect()
}

// LSP full semantic tokens: [deltaLine, deltaStart, UTF-16 length, function, no modifiers].
// Tree-sitter handles the base syntax. Never paint over strings, quoted
// identifiers, or comments (including nested Lean block comments).
pub fn tokens(text: &str, names: &HashSet<&str>) -> Vec<u32> {
    let mut out = Vec::new();
    let (mut last_line, mut last_col) = (0, 0);
    let mut depth = 0;
    let mut quote = None;
    for (line, row) in text.split('\n').enumerate() {
        let line = line as u32;
        let mut col = 0;
        let mut chars = row.char_indices().peekable();
        while let Some((start, ch)) = chars.next() {
            let at = col;
            col += ch.len_utf16() as u32;
            if let Some(end) = quote {
                if ch == end {
                    quote = None;
                } else if ch == '\\'
                    && end == '"'
                    && let Some((_, escaped)) = chars.next()
                {
                    col += escaped.len_utf16() as u32;
                }
            } else if ch == '/' && chars.next_if(|&(_, c)| c == '-').is_some() {
                depth += 1;
                col += 1;
            } else if depth > 0 {
                if ch == '-' && chars.next_if(|&(_, c)| c == '/').is_some() {
                    depth -= 1;
                    col += 1;
                }
            } else if ch == '-' && chars.next_if(|&(_, c)| c == '-').is_some() {
                break;
            } else if ch == '"' || ch == '«' {
                quote = Some(if ch == '«' { '»' } else { ch });
            } else if ident(ch) {
                while let Some((_, c)) = chars.next_if(|&(_, c)| ident(c)) {
                    col += c.len_utf16() as u32;
                }
                let stop = chars.peek().map_or(row.len(), |&(i, _)| i);
                if names.contains(&row[start..stop]) {
                    let delta = line - last_line;
                    out.extend([
                        delta,
                        if delta == 0 { at - last_col } else { at },
                        col - at,
                        0,
                        0,
                    ]);
                    (last_line, last_col) = (line, at);
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dynamic_names_unicode_offsets_and_nested_proofs() {
        let names = HashSet::from(["symm", "my_game'", "Δ?", "Game.solve"]);
        let text = "-- symm\n  symm at h <;> my_game'\n  have 𝕏 := by Δ?\nGame.solve";
        let data = tokens(text, &names);
        assert_eq!(
            data.chunks_exact(5).collect::<Vec<_>>(),
            [
                &[1, 2, 4, 0, 0],
                &[0, 14, 8, 0, 0],
                &[1, 16, 2, 0, 0],
                &[1, 0, 10, 0, 0],
            ]
        );
        assert!(tokens(text, &HashSet::from(["different_game"])).is_empty());
    }

    #[test]
    fn comments_strings_and_longer_identifiers_are_not_tactics() {
        let text = r#"symmetry symm' foo.symm symm₂ «symm» "\"symm" -- symm
/- symm /- symm -/
   symm -/ symm -- symm"#;
        assert_eq!(tokens(text, &HashSet::from(["symm"])), [2, 11, 4, 0, 0]);
    }
}
