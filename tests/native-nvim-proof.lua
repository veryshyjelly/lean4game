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
local function preview(action, text, hidden, keep_open)
  local proof = api.nvim_get_current_buf()
  vim.cmd('LeanGame ' .. action)
  wait(text, function()
    for _, win in ipairs(api.nvim_tabpage_list_wins(0)) do
      if api.nvim_win_get_config(win).relative ~= '' then
        local lines = api.nvim_buf_get_lines(api.nvim_win_get_buf(win), 0, -1, false)
        local body = table.concat(lines, '\n')
        if hidden then assert(not body:find(hidden, 1, true), body) end
        if body:find(text, 1, true) then
          if not keep_open then api.nvim_win_close(win, true) end
          return true
        end
      end
    end
  end)
  assert(api.nvim_get_current_buf() == proof)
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
  preview('statement', 'theorem MyLevel1')
  preview('hints', 'You can either start')
  api.nvim_buf_set_lines(0, 0, -1, false, { 'rw [h]' })
  wait('first unsaved step', function() return status():find('Unsaved') end)
  preview('hint', 'Save before revealing', 'Hidden Hint')
  vim.cmd.write()
  wait('saved step', function() return status() == 'HelloWorld / 01 · 1 goal' end)
  -- Keep the old preview open. A reveal must replace it, not focus stale text.
  preview('hints', 'You should use', 'Hidden Hint', true)
  preview('hint', 'Hidden Hint 1', 'Hidden Hint 2')
  preview('hints', 'Hidden Hint 1', 'Hidden Hint 2', true)
  local progress = vim.json.decode(table.concat(vim.fn.readfile(vim.env.L4G_LIBRARY .. '/testgame/.lean4game/progress.json')))
  assert(vim.deep_equal(progress.data.HelloWorld['1'].help, { 1 }))
  preview('hint', 'Hidden Hint 2')
  print('Level statement, visible hints and one saved reveal per request passed')
  vim.cmd('LeanGame inline')
  assert(not mark())
  vim.cmd([[normal \gi]])
  api.nvim_buf_set_lines(0, 0, -1, false, { 'invalidTactic' })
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
