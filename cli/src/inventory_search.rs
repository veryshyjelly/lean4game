//! Local search over the current level's available items. The cache belongs to
//! one terminal workspace, not to player progress or the Lean session.
use crate::{
    api::Api,
    inventory_view::{display_name, summary},
    player::Checked,
    prose,
    terminal::inventory,
    workspace::Workspace,
};
use serde_json::Value;
use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
    time::Duration,
};
use tokio::{sync::Semaphore, task::JoinSet};

type Key = (&'static str, String);
struct Doc {
    raw: Value,
    text: String,
    terms: Vec<String>,
}
impl Doc {
    fn new(raw: Value) -> Self {
        let content = raw["content"]
            .as_str()
            .filter(|s| *s != "(missing)")
            .unwrap_or_default();
        let text = prose::title(content);
        let mut terms: Vec<_> = tokens(&text.to_lowercase()).map(str::to_owned).collect();
        terms.sort_unstable();
        Self { raw, text, terms }
    }
    fn weight(&self, term: &str) -> f64 {
        // A sorted vocabulary lets an unfinished word match all its continuations.
        let start = self.terms.partition_point(|word| word.as_str() < term);
        let count = self.terms[start..].partition_point(|word| matches_term(word, term));
        if count == 0 {
            return 0.0;
        }
        // Sublinear TF with a length penalty for long tutorial docstrings.
        (1.0 + (count as f64).ln()) / (1.0 + self.terms.len() as f64 / 150.0)
    }
}
#[derive(Default)]
pub struct Search {
    docs: HashMap<Key, Doc>,
    jobs: JoinSet<(Key, Option<Doc>)>,
    ready: Vec<(Key, Doc)>,
    incomplete: bool,
}

impl Search {
    pub fn status(&self) -> &'static str {
        if self.loading() {
            " · indexing docs…"
        } else if self.incomplete {
            " · partial docs"
        } else {
            ""
        }
    }
    pub fn loading(&self) -> bool {
        !self.jobs.is_empty()
    }
    // Start on entering search, never on an individual keystroke. Share the
    // HTTP pool and bound concurrent requests even for large inventories.
    pub fn start(&mut self, ws: &Workspace, c: &Checked) {
        if self.loading() {
            return;
        }
        let Ok(api) = Api::new(&ws.manifest.server) else {
            self.incomplete = true;
            return;
        };
        self.incomplete = false;
        let api = Arc::new(api);
        let slots = Arc::new(Semaphore::new(4));
        let mut seen = HashSet::new();
        for (kind, item) in inventory(c, false) {
            let name = item["name"].as_str().unwrap();
            let key = (kind, name.to_owned());
            if self.docs.contains_key(&key) || !seen.insert((kind, name)) {
                continue;
            }
            let (api, slots, game) = (api.clone(), slots.clone(), ws.manifest.game.clone());
            self.jobs.spawn(async move {
                let _slot = slots.acquire().await.unwrap();
                let path = ["data", &game, "doc", kind, &key.1];
                let get = api.get(&path);
                let doc = tokio::time::timeout(Duration::from_secs(2), get)
                    .await
                    .ok()
                    .and_then(Result::ok)
                    .map(Doc::new);
                (key, doc)
            });
        }
    }
    // select! may cancel this future between jobs. Publish one complete batch
    // so rows don't shuffle under the mouse for every individual response.
    pub async fn finish(&mut self) {
        while let Some(result) = self.jobs.join_next().await {
            match result {
                Ok((key, Some(doc))) => self.ready.push((key, doc)),
                _ => self.incomplete = true,
            }
        }
        self.docs.extend(self.ready.drain(..));
    }
    pub fn doc(&self, kind: &'static str, name: &str) -> Option<&Value> {
        self.docs.get(&(kind, name.to_owned())).map(|d| &d.raw)
    }
    pub fn items<'a>(&self, c: &'a Checked, filter: &str) -> Vec<Hit<'a>> {
        // Filter before scoring: locked/hidden docs from a previous level
        // must not affect even the document frequencies of this one.
        let entries = inventory(c, false);
        let q = filter.trim().to_lowercase();
        let mut hits = Vec::new();
        if q.is_empty() {
            return entries
                .into_iter()
                .map(|(kind, tile)| Hit {
                    kind,
                    tile,
                    excerpt: None,
                })
                .collect();
        }
        let mut terms = tokens(&q).collect::<Vec<_>>();
        terms.sort_unstable();
        terms.dedup();
        let n = entries.len() as f64;
        let mut df = vec![0; terms.len()];
        for (kind, tile) in entries {
            let id = tile["name"].as_str().unwrap();
            let doc = self.docs.get(&(kind, id.to_owned()));
            let name = name_rank(id, &q).max(name_rank(display_name(tile), &q));
            let fields = [
                id,
                display_name(tile),
                kind,
                summary(kind, tile),
                tile["category"].as_str().unwrap_or_default(),
                doc.and_then(|d| d.raw["statement"].as_str())
                    .unwrap_or_default(),
            ]
            .join("\n")
            .to_lowercase();
            let phrase = fields.contains(&q);
            let mut tf = Vec::with_capacity(terms.len());
            let mut body_match = None;
            // Count each term across the *whole* visible inventory, even in
            // entries that won't match all of the user's other search words.
            for (&term, freq) in terms.iter().zip(&mut df) {
                let weight = if tokens(&fields).any(|word| matches_term(word, term)) {
                    4.0
                } else {
                    let weight = doc.map_or(0.0, |d| d.weight(term));
                    if weight > 0.0 {
                        body_match.get_or_insert(term);
                    }
                    weight
                };
                if weight > 0.0 {
                    *freq += 1;
                }
                tf.push(weight);
            }
            if phrase || (!terms.is_empty() && tf.iter().all(|&t| t > 0.0)) {
                let excerpt = body_match.zip(doc).map(|(term, d)| snippet(&d.text, term));
                hits.push((
                    (name, phrase),
                    tf,
                    Hit {
                        kind,
                        tile,
                        excerpt,
                    },
                ));
            }
        }
        // Smoothed inverse document frequency. Preserve the original order
        // for ties and always prefer a literal name over incidental mentions.
        let idf: Vec<_> = df
            .iter()
            .map(|d| 1.0 + ((n + 1.0) / (*d as f64 + 1.0)).ln())
            .collect();
        let mut ranked: Vec<_> = hits
            .into_iter()
            .map(|(rank, tf, hit)| {
                let score: f64 = tf.iter().zip(&idf).map(|(t, i)| t * i).sum();
                (rank, score, hit)
            })
            .collect();
        ranked.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.total_cmp(&a.1)));
        ranked.into_iter().map(|(_, _, hit)| hit).collect()
    }
}

pub struct Hit<'a> {
    pub kind: &'static str,
    pub tile: &'a Value,
    pub excerpt: Option<String>,
}

fn name_rank(name: &str, q: &str) -> u8 {
    let name = name.to_lowercase();
    if name == q {
        3
    } else if name.starts_with(q) {
        2
    } else {
        u8::from(name.contains(q))
    }
}
fn matches_term(word: &str, term: &str) -> bool {
    word == term || (term.chars().nth(1).is_some() && word.starts_with(term))
}

// Split Lean identifiers but retain operators, including adjacent a+b.
fn tokens(text: &str) -> impl Iterator<Item = &str> {
    let mut rest = text;
    std::iter::from_fn(move || {
        rest = rest.trim_start_matches(|c: char| c.is_whitespace() || "_.,:;()[]{}\"`".contains(c));
        let first = rest.chars().next()?;
        let len = if first.is_alphanumeric() {
            rest.find(|c: char| !c.is_alphanumeric())
                .unwrap_or(rest.len())
        } else {
            first.len_utf8()
        };
        let (token, tail) = rest.split_at(len);
        rest = tail;
        Some(token)
    })
}
fn snippet(text: &str, term: &str) -> String {
    let words: Vec<_> = text.split_whitespace().collect();
    let i = words
        .iter()
        .position(|word| tokens(&word.to_lowercase()).any(|w| matches_term(w, term)))
        .unwrap_or_default();
    let (start, end) = (i.saturating_sub(4), (i + 7).min(words.len()));
    format!(
        "{}{}{}",
        if start > 0 { "… " } else { "" },
        words[start..end].join(" "),
        if end < words.len() { " …" } else { "" }
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn checked(data: Value) -> Checked {
        serde_json::from_value(json!({
            "file":{"world":"Divisors","path":"Divisors/01.leangame","level":1},
            "unsaved":false,"text":"", "document":{"tactics":[],"lines":[]},
            "data":data,"progress":{"data":{}},
            "result":{"completed":false,"completedWithWarnings":false,"steps":[]}
        }))
        .unwrap()
    }
    fn ids<'a>(index: &Search, c: &'a Checked, q: &str) -> Vec<&'a str> {
        index
            .items(c, q)
            .into_iter()
            .map(|h| h.tile["name"].as_str().unwrap())
            .collect()
    }

    #[test]
    fn local_search_handles_statements_categories_glosses_and_names() {
        let c = checked(json!({"tactics":[{"name":"rw"}],"theorems":[
            {"name":"Int.dvd_trans","displayName":"dvd_trans","category":"Divisibility","altTitle":"(x y z : ℤ) (h : x ∣ y) : x ∣ z"},
            {"name":"dvd","altTitle":"x ∣ y"}
        ],"definitions":[{"name":"Dvd","displayName":"∣"}]}));
        let index = Search::default();
        assert_eq!(ids(&index, &c, " "), ["rw", "Int.dvd_trans", "dvd", "Dvd"]);
        for q in ["INT.DVD", "trans dvd", "Divisib", "x∣z", "ℤ z", "dvd_trans"] {
            assert_eq!(ids(&index, &c, q), ["Int.dvd_trans"], "{q}");
        }
        assert_eq!(ids(&index, &c, "equality rewri"), ["rw"]);
        assert_eq!(ids(&index, &c, "∣")[0], "Dvd");
        assert_eq!(ids(&index, &c, "dvd")[0], "dvd");
    }

    #[test]
    fn rare_terms_outrank_repeated_common_terms_but_not_names() {
        let c = checked(
            json!({"tactics":[{"name":"first"},{"name":"second"},{"name":"third"},{"name":"proof"},{"name":"factor"}]}),
        );
        let mut index = Search::default();
        for (id, content) in [
            ("first", "proof proof factor"),
            ("second", "proof **factor** factor"),
            ("third", "proof"),
            ("factor", "unrelated"),
        ] {
            index
                .docs
                .insert(("tactic", id.into()), Doc::new(json!({"content":content})));
        }
        assert_eq!(ids(&index, &c, "factor")[0], "factor");
        assert_eq!(ids(&index, &c, "proof fact"), ["second", "first"]);
        assert_eq!(
            index.items(&c, "factor proof")[0].excerpt.as_deref(),
            Some("proof factor factor")
        );
        assert!(ids(&index, &c, "proof absent").is_empty());
    }

    #[test]
    fn cache_does_not_override_visibility_or_mix_item_kinds() {
        let mut c = checked(json!({"tactics":[{"name":"secret"}], "theorems":[
            {"name":"secret","locked":true},{"name":"hidden","hidden":true},{"name":"disabled","disabled":true}]}));
        let mut index = Search::default();
        for name in ["secret", "hidden", "disabled"] {
            index.docs.insert(
                ("theorem", name.into()),
                Doc::new(json!({"content":"transitivity of divisibility"})),
            );
        }
        assert!(ids(&index, &c, "transitivity").is_empty());
        c.progress.inventory.push("secret".into());
        let hits = index.items(&c, "divisibility trans");
        assert_eq!(hits.len(), 1);
        assert_eq!(hits[0].kind, "theorem");
    }
}
