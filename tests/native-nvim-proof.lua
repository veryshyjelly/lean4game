local api = vim.api
local function wait(label, predicate)
  assert(vim.wait(12000, predicate, 20), 'Timed out: ' .. label)
end
local function mark()
  local ns = api.nvim_get_namespaces()['lean4game.goals']
  if not ns then return end
  local marks = api.nvim_buf_get_extmarks(0, ns, 0, -1, { details = true })
  assert(#marks <= 1, 'duplicate goal previews')
  if marks[1] then return marks[1][4].virt_text[1][1], marks[1][2] + 1 end
end
local function expect(line, text)
  api.nvim_win_set_cursor(0, { line, 0 })
  api.nvim_exec_autocmds('CursorMoved', { buffer = 0 })
  wait(text, function()
    local target, row = mark()
    return target == text and row == line
  end)
end
local function test()
  local status = require('lean4game').statusline
  local previous = vim.o.statusline
  assert(status() == '')
  vim.cmd('LeanGameOpen testgame')
  wait('proof attached', function() return api.nvim_buf_get_commands(0, {}).LeanGame ~= nil end)
  expect(1, '⊢ x + x = y')
  assert(status() == 'HelloWorld / 01 · 1 goal', status())
  local stl = api.nvim_eval_statusline([[%{v:lua.require'lean4game'.statusline()}]], {})
  assert(stl.str == status(), stl.str)
  assert(vim.o.statusline == previous)
  vim.cmd('LeanGame inline')
  assert(not mark())
  vim.cmd([[normal \gi]])
  api.nvim_buf_set_lines(0, 0, -1, false, { 'rw [h]' })
  api.nvim_buf_set_lines(0, 0, -1, false, { 'rw [g]', 'rw [h]', '' })
  expect(2, '⊢ x + x = 4')
  assert(status(0) == 'HelloWorld / 01 · Solved · save to finish', status())
  expect(1, '⊢ x + x = y')
  expect(3, '✓ No goals')
  print('Native inline goals, replay, rapid edits and toggle passed')
  assert(status(api.nvim_create_buf(false, true)) == '')
  vim.cmd.write()
  wait('saved completion', function() return status() == 'HelloWorld / 01 · ✓ Completed' end)
  print('Native statusline, isolated buffers, saved and unsaved completion passed')
  for _, buf in ipairs(api.nvim_list_bufs()) do assert(vim.bo[buf].buftype ~= 'terminal') end
  assert(#vim.lsp.get_clients({ name = 'lean4game' }) == 1)
end
vim.schedule(function()
  local ok, err = xpcall(test, debug.traceback)
  if not ok then
    print(err, 'last target:', mark())
    vim.cmd('cquit!')
  end
  vim.cmd('qa!')
end)
