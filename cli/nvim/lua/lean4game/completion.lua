-- Use the existing game client. Registering another source would duplicate
-- items and make it easy to disagree about inventory locks or cursor scope.
local M = {}

local function backend(name)
  if name == 'auto' then
    -- Don't load either plugin on behalf of users who haven't enabled it.
    if package.loaded['blink.cmp'] then return 'blink' end
    if package.loaded.cmp and package.loaded.cmp_nvim_lsp then return 'cmp' end
  elseif name == 'blink' and pcall(require, 'blink.cmp') then
    return 'blink'
  elseif name == 'cmp' and pcall(require, 'cmp') and pcall(require, 'cmp_nvim_lsp') then
    return 'cmp'
  end
  return 'native'
end

function M.capabilities(name)
  local caps = vim.lsp.protocol.make_client_capabilities()
  local engine = backend(name)
  if engine == 'blink' then
    return vim.tbl_deep_extend('force', caps, require('blink.cmp').get_lsp_capabilities())
  elseif engine == 'cmp' then
    return vim.tbl_deep_extend('force', caps, require('cmp_nvim_lsp').default_capabilities())
  end
  return caps
end

-- Restrict this invocation, not normal typing or other buffers, to the LSP.
-- Re-evaluate on InsertEnter-style lazy loads after the client was started.
function M.complete(name)
  if #vim.lsp.get_clients({ bufnr = 0, name = 'lean4game' }) == 0 then return false end
  local engine = backend(name)
  if engine == 'blink' then
    require('blink.cmp').show({ providers = { 'lsp' } })
  elseif engine == 'cmp' then
    require('cmp').complete({ config = { sources = { { name = 'nvim_lsp' } } } })
  else
    vim.api.nvim_feedkeys(vim.keycode('<C-x><C-o>'), 'in', false)
  end
  return true
end

return M
