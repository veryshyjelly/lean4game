local api = vim.api
local dock = require('lean4game.dock')
local proof = require('lean4game.proof')
local modern = vim.fn.has('nvim-0.11') == 1
local Session = {}
Session.__index = Session

local keys = {
  g = 'games', l = 'levels', i = 'inline', s = 'statement', H = 'hints',
  d = 'dock', t = 'toggle', ['1'] = 'goals', ['2'] = 'inventory', ['3'] = 'map', ['4'] = 'guide',
  n = 'next', p = 'previous', h = 'hint', o = 'outline', a = 'pin', r = 'retry',
}
local actions = vim.tbl_values(keys)
table.sort(actions)

function Session:has_proof_window()
  local win = self.proof_win
  if not win or not api.nvim_win_is_valid(win) then return false end
  local buf = api.nvim_win_get_buf(win)
  return self.proofs[api.nvim_buf_get_name(buf)] or (self.client and vim.lsp.buf_is_attached(buf, self.client))
end

-- Keep the PTY intact during navigation. Don't replace the user's existing
-- work when :LeanGameOpen is run from another file (even with 'hidden' set).
function Session:show(path)
  vim.cmd.stopinsert()
  if not self:has_proof_window() then
    if self.terminal and api.nvim_get_current_buf() == self.terminal then
      vim.cmd('aboveleft new')
    elseif vim.bo.modified or vim.bo.buftype ~= '' or api.nvim_buf_get_name(0) ~= '' then
      vim.cmd.tabnew()
    end
    self.proof_win = api.nvim_get_current_win()
  end
  -- Changing the buffer first avoids sending didFocus for the old proof.
  api.nvim_win_set_buf(self.proof_win, vim.fn.bufadd(path))
  api.nvim_set_current_win(self.proof_win)
end

local function symbol_input(buf, aliases)
  -- Leave an existing insert-mode Space binding (including a prefix) alone.
  if api.nvim_buf_call(buf, function() return vim.fn.mapcheck(' ', 'i') end) ~= '' then return end
  -- Expression mappings can run before typeahead reaches the buffer. Read
  -- the line at execution time and put the edit ahead of any queued input.
  local backspace = vim.keycode('<BS>')
  vim.keymap.set('i', '<Space>', function()
    local col = api.nvim_win_get_cursor(0)[2]
    local before = api.nvim_get_current_line():sub(1, col)
    -- Treat doubled backslashes as one escape, just like expand_on_space.
    local key = before:match('\\(\\?[^\\]*)$')
    local symbol = key and aliases[key]
    -- Escape literal UTF-8 (including K_SPECIAL bytes), not the backspaces.
    api.nvim_feedkeys((symbol or '') .. ' ', 'ni', true)
    if symbol then api.nvim_feedkeys(backspace:rep(vim.fn.strchars(key) + 1), 'ni', false) end
  end, { buffer = buf, desc = 'Lean4Game: expand exact Lean symbol' })
end

function Session:attach(client, buf)
  -- didOpen precedes on_attach, so the terminal joins the live proof rather
  -- than briefly resuming a different one from disk.
  if self.opts.auto_dock and not self.started then
    vim.schedule(function()
      if not self.started and self:has_proof_window() and self.proof_win == api.nvim_get_current_win() then
        self.started = true
        dock.open(self, false)
      end
    end)
  end
  -- Scope callbacks to this proof and replace them on an LSP restart.
  local group = api.nvim_create_augroup('Lean4GameProof' .. buf, { clear = true })
  api.nvim_create_autocmd('BufEnter', {
    group = group, buffer = buf,
    callback = function()
      if not vim.lsp.buf_is_attached(buf, client.id) then return end
      local params = { textDocument = { uri = vim.uri_from_bufnr(buf) } }
      if modern then client:notify('lean4game/didFocus', params)
      else client.notify('lean4game/didFocus', params) end
    end,
  })
  local view = proof.attach(client, buf, group, self.opts)
  local aliases = vim.tbl_get(client.server_capabilities, 'experimental', 'lean4gameSpaceAliases')
  if aliases then symbol_input(buf, aliases) end
  vim.bo[buf].omnifunc = 'v:lua.vim.lsp.omnifunc'
  local function action(name)
    self.proof_win = api.nvim_get_current_win()
    if name == '' or name == 'dock' then return dock.open(self, true) end
    if name == 'games' then
      if not self.terminal then return require('lean4game').open() end
      dock.open(self, true)
    end
    if name == 'inline' then
      view.inline = not view.inline
      return view:cursor()
    end
    if name == 'statement' or name == 'hints' or name == 'hint' then return view:preview(name) end
    if name == 'levels' or ((name == 'next' or name == 'previous') and not dock.visible(self)) then
      return require('lean4game.picker').navigate(view, name, self.opts.picker)
    end
    if name == 'toggle' then return dock.toggle(self) end
    if not vim.tbl_contains(actions, name) then return vim.notify('Unknown Lean4Game action: ' .. name) end
    if not self.terminal then return vim.notify('Open the dock with :LeanGame first') end
    if not dock.visible(self) then dock.open(self, false) end
    view:request('workspace/executeCommand', { command = 'lean4game.' .. name })
  end
  api.nvim_buf_create_user_command(buf, 'LeanGame', function(cmd) action(cmd.args) end, {
    nargs = '?', desc = 'Focus the game dock or send an action',
    complete = function(prefix)
      return vim.tbl_filter(function(name) return vim.startswith(name, prefix) end, actions)
    end,
  })
  if self.opts.keymaps then
    local lhs = '<C-x><C-g>'
    if api.nvim_buf_call(buf, function() return vim.fn.mapcheck(vim.keycode(lhs), 'i') end) == '' then
      vim.keymap.set('i', lhs, require('lean4game').complete,
        { buffer = buf, desc = 'Lean4Game: complete from game LSP' })
    end
    for key, name in pairs(keys) do
      vim.keymap.set('n', '<LocalLeader>g' .. key, function() action(name) end,
        { buffer = buf, desc = 'Lean4Game: ' .. name })
    end
  end
end

function Session:enter(buf)
  if not self.proofs[api.nvim_buf_get_name(buf)] then return end
  self.proof_win = api.nvim_get_current_win()
  if self.client and vim.lsp.buf_is_attached(buf, self.client) then return end
  vim.bo[buf].filetype = 'leangame'
  vim.bo[buf].bufhidden = 'hide'
  vim.bo[buf].commentstring = '-- %s'
  vim.bo[buf].expandtab = true
  vim.bo[buf].shiftwidth = 2
  vim.bo[buf].softtabstop = 2
  if self.client and vim.lsp.get_client_by_id(self.client) then
    vim.lsp.buf_attach_client(buf, self.client)
  else
    self.client = vim.lsp.start(self.config, { bufnr = buf })
  end
end

local function new(root, cli, opts, register)
  local session = setmetatable({ root = root, cli = cli, opts = opts }, Session)
  local capabilities = require('lean4game.completion').capabilities(opts.completion)
  capabilities.window.showDocument = { support = true }
  capabilities.experimental = { lean4gameProof = true, lean4gameGames = true }
  if opts.unicode and opts.keymaps then
    capabilities.experimental.lean4gameSpaceAliases = true
  end
  session.config = {
    name = 'lean4game', root_dir = root, cmd = { cli, 'lsp', root },
    capabilities = capabilities,
    on_attach = function(client, buf) session:attach(client, buf) end,
    handlers = {
      ['lean4game/proofState'] = proof.update,
      ['lean4game/gameChanged'] = function(_, params)
        -- The CLI has revalidated the destination pin. Replace, never merge,
        -- the allowlist before accepting the following showDocument request.
        session.root, session.proofs = params.root, {}
        for _, path in ipairs(params.files) do session.proofs[params.root .. '/' .. path] = true end
        session.config.root_dir, session.config.cmd[3] = params.root, params.root
        register(session, params.root)
      end,
      ['window/showDocument'] = function(_, params)
        local path = vim.uri_to_fname(params.uri)
        if not session.proofs[path] then return { success = false } end
        session:show(path)
        return { success = true }
      end,
    },
  }
  return session
end

return { new = new }
