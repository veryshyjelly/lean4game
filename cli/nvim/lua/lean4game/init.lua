local api = vim.api
local M = {}
local config = {
  completion = 'auto', picker = 'auto',
  cli = 'lean4game', auto_dock = true, layout = 'auto', keymaps = true, unicode = true, inline_goals = true,
}
local sessions, pending = {}, {}
local initialized = false

local function warn(message)
  vim.notify('Lean4Game: ' .. message, vim.log.levels.WARN)
end

-- Never run a shell or take an executable or server address from a proof.
local function run(args, callback, quiet)
  local cli = vim.fn.exepath(config.cli)
  if cli == '' then
    warn('Cannot find ' .. config.cli .. ' on PATH')
    return callback(nil)
  end
  local command = vim.list_extend({ cli }, args)
  vim.system(command, { text = true }, vim.schedule_wrap(function(result)
    if result.code ~= 0 then
      if not quiet then warn(vim.trim(result.stderr)) end
      return callback(nil)
    end
    callback(result.stdout, cli)
  end))
end

local function workspace(output, cli)
  local ok, info = pcall(vim.json.decode, output)
  if not ok or type(info) ~= 'table' or type(info.root) ~= 'string'
      or type(info.proof) ~= 'string' or type(info.files) ~= 'table' then
    return warn('Invalid workspace response; update the lean4game CLI')
  end
  local session = sessions[info.root]
  if not session or session.root ~= info.root then
    session = require('lean4game.session').new(info.root, cli, config, function(next_session, root)
      -- Keep BufEnter on a parked proof from starting another game LSP.
      sessions[root] = next_session
    end)
    sessions[info.root] = session
  end
  session.proofs = {}
  for _, path in ipairs(info.files) do session.proofs[info.root .. '/' .. path] = true end
  return session, info.proof
end

local function enter(buf)
  if vim.bo[buf].buftype ~= '' or buf ~= api.nvim_get_current_buf() then return end
  local path = api.nvim_buf_get_name(buf)
  if not path:match('%.leangame$') then return end
  local root = vim.fs.dirname(vim.fs.dirname(path))
  local session = sessions[root]
  if session then return session:enter(buf) end
  if pending[buf] or not vim.uv.fs_stat(root .. '/.lean4game/manifest.json') then return end
  -- Don't parse manifests in Lua. The CLI checks the external pin, proof
  -- registration and file safety before we set a filetype or start an LSP.
  pending[buf] = true
  run({ 'inspect', path }, function(output, cli)
    pending[buf] = nil
    if not output or buf ~= api.nvim_get_current_buf() or api.nvim_buf_get_name(buf) ~= path then return end
    local trusted = workspace(output, cli)
    if trusted then trusted:enter(buf) end
  end, true)
end

function M.open(game)
  if not game or game == '' then
    local root = vim.fs.dirname(vim.fs.dirname(api.nvim_buf_get_name(0)))
    local session = sessions[root]
    if session and session.terminal and api.nvim_buf_get_commands(0, {}).LeanGame then
      return vim.cmd('LeanGame games')
    end
    return run({ 'ls', '--json' }, function(output)
      if not output then return end
      local games = vim.json.decode(output)
      if #games == 0 then return warn('No games available') end
      vim.ui.select(games, { prompt = 'Open Lean4Game' }, function(choice)
        if choice then M.open(choice) end
      end)
    end)
  end
  run({ 'open', '--json', '--', game }, function(output, cli)
    if not output then return end
    local session, path = workspace(output, cli)
    if not session or not session.proofs[path] then return end
    session:show(path)
  end)
end

function M.complete()
  return require('lean4game.completion').complete(config.completion)
end

function M.statusline(buf)
  return require('lean4game.proof').statusline(buf)
end

function M.setup(opts)
  if vim.fn.has('nvim-0.10') ~= 1 then return warn('Neovim 0.10 or newer is required') end
  if opts then
    if opts.picker and not vim.tbl_contains({ 'auto', 'native', 'snacks', 'telescope' }, opts.picker) then
      error('Lean4Game picker must be auto, native, snacks or telescope')
    end
    if opts.completion and not vim.tbl_contains({ 'auto', 'native', 'blink', 'cmp' }, opts.completion) then
      error('Lean4Game completion must be auto, native, blink or cmp')
    end
    if opts.layout and not vim.tbl_contains({ 'auto', 'right', 'bottom' }, opts.layout) then
      error('Lean4Game layout must be auto, right or bottom')
    end
    config = vim.tbl_extend('force', config, opts)
  end
  if initialized then return end
  initialized = true
  api.nvim_create_user_command('LeanGameOpen', function(cmd) M.open(cmd.args) end,
    { nargs = '?', desc = 'Pick or resume a Lean4Game game' })
  api.nvim_create_autocmd('BufEnter', {
    group = api.nvim_create_augroup('Lean4Game', { clear = true }),
    pattern = '*.leangame',
    callback = function(ev)
      -- The CLI launcher will supply its own executable after startup.
      if not vim.env.LEAN4GAME_NVIM then enter(ev.buf) end
    end,
  })
  if not vim.env.LEAN4GAME_NVIM then enter(api.nvim_get_current_buf()) end
end

-- The bundled launcher and an installed plugin can both be present. Reuse
-- the same module, user settings, commands, sessions and BufEnter handler.
function M.launch()
  M.setup({ cli = vim.env.LEAN4GAME_CLI })
  vim.env.LEAN4GAME_CLI, vim.env.LEAN4GAME_NVIM = nil, nil
  if initialized then enter(api.nvim_get_current_buf()) end
end

return M
