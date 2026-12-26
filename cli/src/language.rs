//! Local language features. All offsets crossing the LSP boundary use UTF-16.
use crate::{
    player::Checked,
    terminal::{field_available, inventory},
};
use lean4game_core::Document;
use serde_json::{Value, json};
use std::{collections::BTreeSet, sync::LazyLock};

static ALIASES: LazyLock<Vec<(String, String)>> = LazyLock::new(|| {
    let table: serde_json::Map<String, Value> =
        serde_json::from_str(include_str!("../unicode/abbreviations.json")).unwrap();
    let mut aliases = table
        .into_iter()
        .map(|(a, v)| (a, v.as_str().unwrap().to_owned()))
        .collect::<Vec<_>>();
    aliases.sort_by_key(|(key, _)| key.len());
    aliases
});

// Zed requests word completions itself, but punctuation needs an explicit
// trigger even when the preceding completion list was incomplete.
pub fn symbol_triggers() -> BTreeSet<char> {
    ALIASES
        .iter()
        .flat_map(|(key, _)| key.chars())
        .filter(|&c| c.is_ascii_punctuation() && c != '_')
        .chain(['\\', '.'])
        .collect()
}

pub(crate) fn cursor(text: &str, line: usize, column: usize) -> Option<(&str, &str)> {
    let row = text.split('\n').nth(line)?;
    let mut used = 0;
    for (i, c) in row.char_indices() {
        if used == column {
            return Some(row.split_at(i));
        }
        used += c.len_utf16();
    }
    (used == column).then_some((row, ""))
}
fn abbreviation(before: &str) -> Option<(&str, &str)> {
    let (left, alias) = before.rsplit_once('\\')?;
    Some(if let Some(s) = left.strip_suffix('\\') {
        (s, &before[s.len() + 1..])
    } else {
        (left, alias)
    })
}

fn plain_symbol(template: &str) -> String {
    template.replace("$CURSOR", "")
}

// Editors with synchronous input mappings can negotiate the same symbols
// once instead of waiting for a formatting round trip on every space.
pub fn space_aliases() -> Value {
    Value::Object(
        ALIASES
            .iter()
            .map(|(key, value)| (key.clone(), Value::String(plain_symbol(value))))
            .collect(),
    )
}

pub fn expand_on_space(text: &str, line: usize, column: usize) -> Option<Value> {
    // The client has already inserted the space. Leave it (and the cursor) alone.
    let (before, _) = cursor(text, line, column)?;
    let (left, alias) = abbreviation(before.strip_suffix(' ')?)?;
    let (_, value) = ALIASES.iter().find(|(key, _)| key == alias)?;
    // Formatting edits are plain text, not completion snippets.
    Some(json!({
        "range": {
            "start": {"line": line, "character": left.encode_utf16().count()},
            "end": {"line": line, "character": column - 1}
        },
        "newText": plain_symbol(value)
    }))
}

fn symbols(before: &str, line: usize, column: usize, snippets: bool) -> Option<Value> {
    let (left, alias) = abbreviation(before)?;
    let start = left.encode_utf16().count();
    let mut items = vec![];
    for (key, value) in ALIASES
        .iter()
        .filter(|(key, _)| key.starts_with(alias))
        .take(40)
    {
        let plain = plain_symbol(value);
        let paired = snippets && value.contains("$CURSOR");
        let replacement = if paired {
            value
                .split("$CURSOR")
                .map(|s| {
                    s.replace('\\', "\\\\")
                        .replace('$', "\\$")
                        .replace('}', "\\}")
                })
                .collect::<Vec<_>>()
                .join("$0")
        } else {
            plain.clone()
        };
        items.push(json!({"label":format!("\\{key}  {plain}"),"filterText":format!("\\{key}"),"sortText":format!("{:02}",items.len()),"kind":12,"insertTextFormat":if paired{2}else{1},"textEdit":{"range":{"start":{"line":line,"character":start},"end":{"line":line,"character":column}},"newText":replacement}}));
    }
    (!items.is_empty()).then(|| json!({"isIncomplete":true,"items":items}))
}
fn snippet(template: &str) -> String {
    let mut chars = template.chars().peekable();
    let mut out = String::new();
    let mut index = 0;
    while let Some(c) = chars.next() {
        match c {
            '$' if matches!(chars.peek(), Some('_' | ',' | '+' | ';')) => {
                chars.next();
                index += 1;
                out.push_str(&format!("${index}"))
            }
            '$' => {
                chars.next_if_eq(&'$');
                out.push_str("\\$")
            }
            '}' | '\\' => {
                out.push('\\');
                out.push(c)
            }
            _ => out.push(c),
        }
    }
    out
}
fn locals<'a>(c: &'a Checked, text: &str, line: usize, col: usize) -> Vec<(&'a str, &'a str)> {
    let nested = (text == c.text)
        .then(|| crate::goals::local_goal(c, (line, col)))
        .flatten();
    nested
        .or_else(|| {
            let prefix = text.split('\n').take(line).collect::<Vec<_>>().join("\n");
            let d = Document::parse(&prefix, true);
            let index = d
                .tactics
                .iter()
                .zip(&c.document.tactics)
                .take_while(|(a, b)| a == b)
                .count()
                .min(c.result.steps.len().saturating_sub(1));
            c.result.steps.get(index).and_then(|s| s.goals.first())
        })
        .into_iter()
        .flat_map(|g| &g.hyps)
        .flat_map(|h| h.names.iter().map(|name| (name.as_str(), h.ty.as_str())))
        .collect()
}
pub(crate) fn ident(c: char) -> bool {
    c.is_alphanumeric() || "_'.!?".contains(c)
}
fn namespace(name: &str) -> &str {
    name.rsplit_once('.').map_or("", |(s, _)| s)
}
// Match the field, not the entire dotted expression. A standalone ASCII
// tactic bullet, a decimal point and a Unicode abbreviation are not fields.
pub fn field_prefix(before: &str) -> Option<&str> {
    let (term, prefix) = before.rsplit_once('.')?;
    let last = term.chars().next_back()?;
    if !prefix.chars().all(ident) || last == '.' || !(ident(last) || ")]⟩}".contains(last)) {
        return None;
    }
    let token = term.rsplit(|ch| !ident(ch)).next()?;
    // Check the whole path so `h.1.` remains a receiver but `1.2.` does not.
    if token.as_bytes().first().is_some_and(u8::is_ascii_digit) {
        return None;
    }
    Some(prefix)
}

fn fields(c: &Checked, line: usize, col: usize, prefix: &str) -> Option<Value> {
    let start = col - prefix.encode_utf16().count();
    let site = c
        .result
        .trace
        .as_ref()?
        .dots
        .iter()
        .find(|site| c.document.source_point(site.start) == Some((line, start)))?;
    if site
        .receiver
        .as_deref()
        .is_some_and(|n| !field_available(c, n))
    {
        return Some(json!([]));
    }
    let mut seen = BTreeSet::new();
    let mut out = vec![];
    for name in &site.members {
        let Some((_, field)) = name.rsplit_once('.') else {
            continue;
        };
        if !field.starts_with(prefix) || !field_available(c, name) || !seen.insert(field) {
            continue;
        }
        out.push(json!({
            "label":field, "kind":5, "detail":name,
            "textEdit":{"newText":field,"range":{
                "start":{"line":line,"character":start}, "end":{"line":line,"character":col}
            }}
        }));
    }
    Some(Value::Array(out))
}

pub fn complete(c: Option<&Checked>, text: &str, line: usize, col: usize, snippets: bool) -> Value {
    let Some((before, _)) = cursor(text, line, col) else {
        return json!([]);
    };
    if let Some(items) = symbols(before, line, col, snippets) {
        return items;
    }
    let Some(c) = c else { return json!([]) };
    let qualifier = namespace(before.rsplit(|ch| !ident(ch)).next().unwrap_or(""));
    if let Some(prefix) = field_prefix(before) {
        if text == c.text
            && let Some(items) = fields(c, line, col, prefix)
        {
            return items;
        }
        // An application such as `(lemma x).` has no namespace fallback.
        if qualifier.is_empty() {
            return json!([]);
        }
    } else if before.ends_with('.') {
        return json!([]);
    }
    let items = inventory(c, true);
    let local = locals(c, text, line, col);
    let mut out = vec![];
    if qualifier.is_empty() {
        for (name, ty) in &local {
            out.push(json!({"label":name,"detail":ty,"kind":6}));
        }
    }
    let mut ns = namespace(c.data["statementName"].as_str().unwrap_or_default());
    if c.data["statementName"] == "[anonymous]" {
        let mut names = items
            .iter()
            .filter(|(k, _)| *k == "theorem")
            .map(|(_, t)| namespace(t["name"].as_str().unwrap()));
        if let Some(first) = names.next()
            && names.all(|n| n == first)
        {
            ns = first;
        }
    }
    let mut counts = std::collections::HashMap::new();
    for (_, t) in &items {
        let s = t["name"].as_str().unwrap().rsplit('.').next().unwrap();
        *counts.entry(s).or_insert(0) += 1;
    }
    for (kind, t) in items {
        let name = t["name"].as_str().unwrap();
        let tactic = kind == "tactic";
        let insert = t["insert"].as_str();
        let short = name.rsplit('.').next().unwrap();
        if !qualifier.is_empty() {
            if !tactic && let Some(s) = name.strip_prefix(&format!("{qualifier}.")) {
                out.push(json!({"label":s,"kind":3,"detail":name,"insertText":s}));
            }
            continue;
        }
        if !tactic
            && !ns.is_empty()
            && namespace(name) == ns
            && insert.is_none()
            && t["displayName"] == short
            && counts[short] == 1
            && !local.iter().any(|(n, _)| *n == short)
        {
            out.push(json!({"label":short,"detail":name,"kind":3,"insertText":short}));
            continue;
        }
        let mut value = json!({"label":name,"kind":if tactic{14}else{3},"insertText":if tactic{name}else{insert.unwrap_or(name)},"detail":t["altTitle"].as_str().unwrap_or(kind)});
        if tactic
            && snippets
            && let Some(template) = insert
        {
            value["insertText"] = snippet(template).into();
            value["insertTextFormat"] = 2.into()
        }
        out.push(value);
    }
    Value::Array(out)
}
pub fn hover(
    c: &Checked,
    text: &str,
    line: usize,
    col: usize,
) -> Option<Result<String, (&'static str, String)>> {
    let (before, after) = cursor(text, line, col)?;
    let name = format!(
        "{}{}",
        before.rsplit(|c| !ident(c)).next()?,
        after.split(|c| !ident(c)).next()?
    );
    if name.is_empty() {
        return None;
    }
    if let Some((_, ty)) = locals(c, text, line, col)
        .into_iter()
        .find(|(n, _)| *n == name)
    {
        return Some(Ok(format!("{name} : {ty}")));
    }
    inventory(c, false)
        .into_iter()
        .find(|(_, tile)| tile["name"] == name || tile["displayName"] == name)
        .map(|(kind, t)| Err((kind, t["name"].as_str().unwrap().to_owned())))
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn space_expands_only_exact_aliases_at_the_cursor() {
        for (alias, expected) in [
            (r"\N", "ℕ"),
            (r"\forall", "∀"),
            (r"\le", "≤"),
            (r"\<=", "≤"),
            (r"\<", "⟨"),
            (r"\->", "→"),
            (r"\<>", "⟨⟩"),
        ] {
            let text = format!("-- Test\n𝕏 {alias} rest");
            let end = 3 + alias.encode_utf16().count();
            let edit = expand_on_space(&text, 1, end + 1).unwrap();
            assert_eq!(edit["newText"], expected);
            assert_eq!(edit["range"]["start"], json!({"line":1,"character":3}));
            assert_eq!(edit["range"]["end"], json!({"line":1,"character":end}));
        }
        for text in [
            "rw ",
            "x < ",
            r"\unknown ",
            r"\foral ",
            r"\N",
            r"\N  ",
            r"\\N ",
            r"\ ",
        ] {
            assert!(expand_on_space(text, 0, text.len()).is_none(), "{text:?}");
        }
        assert!(expand_on_space("𝕏", 0, 1).is_none());
    }

    #[test]
    fn dot_edits_respect_field_and_receiver_locks() {
        let text = "-- Question\n\n  exact 𝕏.l";
        let mut c: Checked = serde_json::from_value(json!({
            "file":{"world":"Logic","path":"Logic/01.leangame","level":1},
            "unsaved":true,"text":text,"document":Document::parse(text, true),
            "data":{"theorems":[{"name":"And.left","locked":true},
                {"name":"And.last","hidden":true}, {"name":"And.less","disabled":true},
                {"name":"Logic.both","locked":true}]},
            "progress":{"data":{}},
            "result":{"completed":false,"completedWithWarnings":false,"steps":[],
                "trace":{"goals":[],"frames":[],"dots":[{
                    "start":[0,11],"receiver":"Logic.both",
                    "members":["And.left","And.right","And.last","And.less"]
                }]}}
        }))
        .unwrap();
        let options = |c: &Checked| complete(Some(c), text, 2, 12, true);
        assert_eq!(options(&c), json!([]));
        c.progress.inventory.push("And.left".to_owned());
        assert_eq!(options(&c), json!([]));
        c.progress.inventory.push("Logic.both".to_owned());
        let items = options(&c);
        assert_eq!(items.as_array().unwrap().len(), 1);
        assert_eq!(
            items[0]["textEdit"],
            json!({"newText":"left","range":{
                "start":{"line":2,"character":11},"end":{"line":2,"character":12}
            }})
        );
        // Equal offsets in a different proof must not reuse this receiver.
        assert_eq!(
            complete(Some(&c), "-- Question\n\n  exact 𝕐.l", 2, 12, true),
            json!([])
        );
        c.progress.difficulty = 0;
        c.progress.inventory.clear();
        assert_eq!(options(&c), items);
    }

    #[test]
    fn dot_triggers_distinguish_bullets_and_unicode_from_fields() {
        for text in [".", "  .", "exact .", "1.", "1.2.", "\\.", "..", "h. foo"] {
            assert_eq!(field_prefix(text), None, "{text}");
        }
        assert!(symbol_triggers().contains(&'.'));
        assert_eq!(field_prefix("exact h.1."), Some(""));
        assert_eq!(field_prefix("exact h.left.ri"), Some("ri"));
        assert_eq!(field_prefix("exact (lemma x)."), Some(""));
        assert_eq!(
            complete(None, "\\.", 0, 2, true)["items"][0]["textEdit"]["newText"],
            "·"
        );
    }

    #[test]
    fn input() {
        let result = complete(None, "𝕏 \\N", 0, 5, true);
        let first = &result["items"][0]["textEdit"];
        assert_eq!(first["newText"], "ℕ");
        assert_eq!(first["range"]["start"]["character"], 3);
        assert_eq!(
            complete(None, "\\<>", 0, 3, true)["items"][0]["textEdit"]["newText"],
            "⟨$0⟩"
        );
        assert_eq!(snippet("rw [$_, $_]"), "rw [$1, $2]");
        assert!(cursor("𝕏", 0, 1).is_none());
    }
}
