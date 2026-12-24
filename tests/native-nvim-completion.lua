-- Run in an actual Insert loop. vim.wait does not process queued keystrokes.
local api = vim.api
local engine = vim.env.L4G_COMPLETION or 'native'
local function test()
  if engine == 'blink' then
    require('blink.cmp').setup({ fuzzy = { implementation = 'lua' }, sources = { default = { 'buffer' } } })
  elseif engine == 'cmp' then
    -- The manual game invocation should work even without global LSP sources.
    require('cmp').setup({ sources = {} })
  end
  local game = require('lean4game')
  game.setup({ auto_dock = false })
  assert(not game.complete(), 'must not intercept other filetypes')
  vim.cmd('LeanGameOpen testgame')
  assert(vim.wait(12000, function() return game.statusline():find('1 goal') end, 20), game.statusline())
  api.nvim_buf_set_lines(0, 0, -1, false, { '' })
  api.nvim_input('i<C-x><C-g>')
end

local function items()
  if engine == 'blink' then
    local blink = require('blink.cmp')
    if blink.is_menu_visible() then return blink.get_items() end
  elseif engine == 'cmp' then
    local cmp = require('cmp')
    if cmp.visible() then
      return vim.tbl_map(function(entry) return entry.completion_item end, cmp.get_entries())
    end
  elseif vim.fn.pumvisible() == 1 then
    return vim.fn.complete_info({ 'items' }).items
  end
end

local accepting = false
local function check()
  if accepting then
    if api.nvim_get_current_line() ~= 'rw []' then return false end
    assert(api.nvim_win_get_cursor(0)[2] == 4)
    print(engine .. ': accepted tactic and placed cursor inside brackets')
    return true
  end
  assert(#vim.lsp.get_clients({ name = 'lean4game' }) == 1)
  local labels, index = {}, nil
  for i, item in ipairs(items() or {}) do
    local label = item.label or item.abbr or item.word
    assert(not labels[label], 'duplicated ' .. label)
    labels[label] = item
    if label == 'rw' then index = i end
  end
  if not labels.rw then return false end
  assert(labels.h and labels['Nat.add_comm'] and not labels.exact and not labels.have, vim.inspect(labels))
  if engine ~= 'native' then assert(labels.rw.insertText == 'rw [$1]', vim.inspect(labels.rw)) end
  print(engine .. ': game completion, local hypothesis and locked inventory filtering passed')
  if engine == 'native' then return true end
  accepting = true
  if engine == 'blink' then
    assert(require('blink.cmp').accept({ index = index }))
  else
    local cmp = require('cmp')
    for _ = 1, #cmp.get_entries() + 1 do
      local entry = cmp.get_selected_entry()
      if entry and entry.completion_item.label == 'rw' then break end
      cmp.select_next_item({ behavior = cmp.SelectBehavior.Select })
    end
    assert(cmp.confirm())
  end
  return false
end

local function attempt(fn)
  local ok, result = xpcall(fn, debug.traceback)
  if not ok then
    print(result)
    vim.cmd('cquit!')
  end
  return result
end
vim.schedule(function()
  attempt(test)
  local remaining = 200
  local function poll()
    if attempt(check) then return vim.cmd('qa!') end
    remaining = remaining - 1
    if remaining == 0 then
      print(engine, 'no game completion in', vim.fn.mode(), api.nvim_get_current_line(), vim.inspect(items()))
      vim.cmd('cquit!')
    end
    vim.defer_fn(poll, 25)
  end
  vim.defer_fn(poll, 25)
end)
