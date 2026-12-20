use zed_extension_api as zed;

struct LeanGame;

impl zed::Extension for LeanGame {
    fn new() -> Self {
        Self
    }

    fn language_server_command(
        &mut self,
        _: &zed::LanguageServerId,
        worktree: &zed::Worktree,
    ) -> zed::Result<zed::Command> {
        let command = worktree.which("lean4game")
            .ok_or("Install lean4game on PATH and reopen the proof workspace")?;
        Ok(zed::Command {
            command,
            args: vec!["lsp".into(), worktree.root_path()],
            env: Default::default(),
        })
    }
}

zed::register_extension!(LeanGame);
