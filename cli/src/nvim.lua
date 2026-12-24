-- Loaded only by `lean4game open --editor nvim`, after the user's init.lua.
local api = vim.api
local cli, root = vim.env.LEAN4GAME_CLI, vim.env.LEAN4GAME_ROOT
vim.env.LEAN4GAME_CLI, vim.env.LEAN4GAME_ROOT, vim.env.LEAN4GAME_INIT = nil, nil, nil
if vim.fn.has('nvim-0.10') ~= 1 then
  vim.notify('Lean4Game needs Neovim 0.10 or newer', vim.log.levels.ERROR)
  return
end

local manifest = vim.json.decode(table.concat(vim.fn.readfile(root .. '/.lean4game/manifest.json'), '\n'))
local proofs = {}
for _, level in ipairs(manifest.files) do
  proofs[root .. '/' .. level.path] = true
end

local modern = vim.fn.has('nvim-0.11') == 1
local proof_win, terminal
local function in_proof(win)
  return win and api.nvim_win_is_valid(win) and proofs[api.nvim_buf_get_name(api.nvim_win_get_buf(win))]
end

local function return_to_proof()
  if in_proof(proof_win) then
    vim.cmd.stopinsert()
    api.nvim_set_current_win(proof_win)
  end
end

-- Run the native dock in a PTY. Hiding a split must not launch a second player.
local function dock(focus)
  local win = terminal and vim.fn.bufwinid(terminal) or -1
  if win ~= -1 then
    api.nvim_set_current_win(win)
  else
    if vim.o.columns >= 105 then
      vim.cmd('botright ' .. math.floor(vim.o.columns * 0.4) .. 'vsplit')
    else
      vim.cmd('botright ' .. math.max(6, math.floor(vim.o.lines * 0.4)) .. 'split')
    end
    if terminal and api.nvim_buf_is_valid(terminal) then
      api.nvim_win_set_buf(0, terminal)
    else
      vim.cmd.enew()
      local buf = api.nvim_get_current_buf()
      terminal = buf
      local opts = {
        cwd = root,
        on_exit = vim.schedule_wrap(function(_, code)
          if terminal == buf then terminal = nil end
          if code == 0 and api.nvim_buf_is_valid(buf) then
            api.nvim_buf_delete(buf, { force = true })
          end
        end),
      }
      if modern then
        opts.term = true
        vim.fn.jobstart({ cli, 'tui' }, opts)
      else
        vim.fn.termopen({ cli, 'tui' }, opts)
      end
      vim.bo[buf].buflisted = false
      vim.bo[buf].bufhidden = 'hide'
      vim.keymap.set('t', '<C-g>', return_to_proof, { buffer = buf, desc = 'Return to proof' })
    end
    vim.wo.number = false
    vim.wo.relativenumber = false
    vim.wo.signcolumn = 'no'
  end
  if focus then vim.cmd.startinsert() else api.nvim_set_current_win(proof_win) end
end

-- Neovim's default showDocument handler would replace the terminal when the
-- player selects Next or a map entry from terminal mode. Never force an edit.
local function show_document(_, params)
  local path = vim.uri_to_fname(params.uri)
  if not proofs[path] then return { success = false } end
  vim.cmd.stopinsert()
  if not in_proof(proof_win) then
    vim.cmd('aboveleft new')
    proof_win = api.nvim_get_current_win()
  end
  -- Replace the buffer before focusing its window. Entering the old proof
  -- first would send didFocus and undo the dock's level selection.
  api.nvim_win_set_buf(proof_win, vim.fn.bufadd(path))
  api.nvim_set_current_win(proof_win)
  return { success = true }
end

local started = false
local function attach(client, buf)
  -- on_attach follows didOpen. A later terminal connection will join the
  -- selected proof rather than resuming a different level from disk.
  if not started then
    started = true
    vim.schedule(function()
      if in_proof(api.nvim_get_current_win()) then dock(false) end
    end)
  end
  api.nvim_create_autocmd('BufEnter', {
    buffer = buf,
    callback = function()
      local params = { textDocument = { uri = vim.uri_from_bufnr(buf) } }
      if modern then client:notify('lean4game/didFocus', params)
      else client.notify('lean4game/didFocus', params) end
    end,
  })
  local function report(err)
    if err then vim.notify(err.message, vim.log.levels.WARN) end
  end
  local function request(method, params)
    if modern then client:request(method, params, report, buf)
    else client.request(method, params, report, buf) end
  end
  -- Send the latest UTF-16 position after movement settles. This inspects
  -- existing replay frames, never a hover, edit or additional proof check.
  local generation = 0
  local function cursor()
    generation = generation + 1
    local ticket = generation
    vim.defer_fn(function()
      if ticket == generation and buf == api.nvim_get_current_buf() and vim.lsp.buf_is_attached(buf, client.id) then
        request('textDocument/documentHighlight', vim.lsp.util.make_position_params(0, 'utf-16'))
      end
    end, 100)
  end
  if client.server_capabilities.documentHighlightProvider then
    api.nvim_create_autocmd({ 'CursorMoved', 'CursorMovedI', 'BufEnter', 'TextChanged', 'TextChangedI' }, {
      buffer = buf, callback = cursor,
    })
    cursor()
  end
  vim.bo[buf].omnifunc = 'v:lua.vim.lsp.omnifunc'
  local function map(key, action, desc)
    vim.keymap.set('n', '<LocalLeader>g' .. key, action, { buffer = buf, desc = 'Lean4Game: ' .. desc })
  end
  local function focus_dock()
    proof_win = api.nvim_get_current_win()
    dock(true)
  end
  map('d', focus_dock, 'focus dock')
  for key, action in pairs({
    ['1'] = 'goals', ['2'] = 'inventory', ['3'] = 'map', ['4'] = 'guide',
    n = 'next', p = 'previous', h = 'hint', o = 'outline', a = 'pin', r = 'retry',
  }) do
    map(key, function()
      if not terminal then return vim.notify('Open the dock with :LeanGame first') end
      request('workspace/executeCommand', { command = 'lean4game.' .. action })
    end, action)
  end
  api.nvim_buf_create_user_command(buf, 'LeanGame', focus_dock, {})
end

local capabilities = vim.lsp.protocol.make_client_capabilities()
capabilities.window.showDocument = { support = true }
local config = {
  name = 'lean4game', root_dir = root, cmd = { cli, 'lsp', root },
  capabilities = capabilities, on_attach = attach,
  handlers = { ['window/showDocument'] = show_document },
}
local function enter(buf)
  if not proofs[api.nvim_buf_get_name(buf)] or vim.bo[buf].buftype ~= '' then return end
  proof_win = api.nvim_get_current_win()
  if vim.bo[buf].filetype == 'leangame' and vim.b[buf].lean4game then return end
  vim.b[buf].lean4game = true
  vim.bo[buf].filetype = 'leangame'
  vim.bo[buf].bufhidden = 'hide'
  vim.bo[buf].commentstring = '-- %s'
  vim.bo[buf].expandtab = true
  vim.bo[buf].shiftwidth = 2
  vim.bo[buf].softtabstop = 2
  vim.cmd([[syntax match Comment /--.*/]])
  vim.cmd([[syntax keyword Keyword by have let fun match with if then else]])
  vim.lsp.start(config, { bufnr = buf })
end
api.nvim_create_autocmd('BufEnter', { pattern = '*.leangame', callback = function(ev) enter(ev.buf) end })
enter(api.nvim_get_current_buf())
