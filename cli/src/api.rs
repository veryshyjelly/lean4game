use anyhow::{Result, ensure};
use reqwest::{Client, Url, redirect::Policy};
use serde::de::DeserializeOwned;
use std::time::Duration;

pub fn server_root(input: &str) -> Result<String> {
    let u = Url::parse(input)?;
    ensure!(
        matches!(u.scheme(), "http" | "https")
            && u.has_host()
            && u.username().is_empty()
            && u.password().is_none()
            && u.fragment().is_none()
            && u.query().is_none()
            && !input.contains(char::is_whitespace),
        "Expected an HTTP(S) server root without credentials, query or fragment"
    );
    Ok(u.as_str().trim_end_matches('/').into())
}
pub struct Api {
    pub client: Client,
    base: Url,
}
impl Api {
    pub fn new(server: &str) -> Result<Self> {
        let client = Client::builder()
            .redirect(Policy::none())
            .timeout(Duration::from_secs(125))
            .build()?;
        Ok(Self {
            client,
            base: Url::parse(&format!("{}/api", server_root(server)?))?,
        })
    }
    pub fn url(&self, path: &[&str]) -> Result<Url> {
        let mut url = self.base.clone();
        for part in path {
            ensure!(!matches!(*part, "" | "." | ".."), "Invalid API segment");
            url.path_segments_mut().unwrap().push(part);
        }
        Ok(url)
    }
    pub async fn games(&self) -> Result<Vec<String>> {
        let mut names: Vec<String> = self.get(&["games"]).await?;
        names.sort();
        ensure!(
            !names.windows(2).any(|w| w[0] == w[1]),
            "Duplicate game name"
        );
        for n in &names {
            lean4game_core::game_id(n)?;
        }
        Ok(names)
    }
    pub async fn get<T: DeserializeOwned>(&self, path: &[&str]) -> Result<T> {
        let r = self.client.get(self.url(path)?).send().await?;
        ensure!(r.status().is_success(), "API returned {}", r.status());
        Ok(r.json().await?)
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn origins() {
        for bad in [
            "https://x@server",
            "http://server?x",
            "file:///tmp",
            "http://host/#x",
            "http://host\n",
        ] {
            assert!(server_root(bad).is_err())
        }
        assert_eq!(
            server_root("https://server/path///").unwrap(),
            "https://server/path"
        );
    }
}
