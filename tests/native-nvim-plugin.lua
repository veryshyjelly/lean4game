local api = vim.api
local function wait(label, predicate)
  assert(vim.wait(12000, predicate, 20), 'Timed out: ' .. label)
end
local function dock()
  for _, win in ipairs(api.nvim_tabpage_list_wins(0)) do
    local buf = api.nvim_win_get_buf(win)
    if vim.bo[buf].buftype == 'terminal' then return buf end
  end
end
local function contains(buf, text)
  return table.concat(api.nvim_buf_get_lines(buf, 0, -1, false), '\n'):find(text, 1, true) ~= nil
end
local function test()
  assert(vim.fn.exists(':LeanGameOpen') == 2, 'plugin was not loaded')
  local direct = api.nvim_buf_get_name(0) ~= ''
  local previous = api.nvim_get_current_buf()
  if not direct then
    api.nvim_buf_set_name(0, vim.env.HOME .. '/draft.lean')
    api.nvim_buf_set_lines(0, 0, -1, false, { 'unsaved Lean file' })
    assert(not api.nvim_buf_get_commands(0, {}).LeanGame and #vim.lsp.get_clients() == 0)
    vim.ui.select = function(games, _, choose)
      assert(vim.deep_equal(games, { 'testgame' }))
      choose(games[1])
    end
    vim.cmd('LeanGameOpen')
  end
  wait('registered proof', function() return api.nvim_buf_get_commands(0, {}).LeanGame ~= nil end)
  local proof = api.nvim_get_current_buf()
  assert(api.nvim_buf_get_name(proof) == vim.env.L4G_LIBRARY .. '/testgame/HelloWorld/01_proof_api_fixture.leangame')
  assert(vim.bo[proof].filetype == 'leangame')
  assert(vim.b[proof].current_syntax == 'leangame')
  assert(#vim.lsp.get_clients({ name = 'lean4game' }) == 1)
  if direct then
    assert(proof == previous and not dock())
    assert(vim.fn.maparg([[\gd]], 'n') == '')
    vim.cmd('LeanGame toggle')
    assert(vim.fn.winlayout()[1] == 'col')
  else
    assert(proof ~= previous and vim.bo[previous].modified and contains(previous, 'unsaved Lean file'))
    assert(#api.nvim_list_tabpages() == 2)
    assert(vim.fn.maparg([[\gt]], 'n') ~= '')
  end
  wait('CLI terminal', dock)
  local terminal = dock()
  wait('shared goal', function() return contains(terminal, '⊢ x + x = y') end)
  vim.cmd('LeanGame toggle')
  assert(not dock() and api.nvim_get_current_buf() == proof)
  vim.cmd('LeanGame inventory')
  wait('reopened inventory', function() return dock() == terminal and contains(terminal, 'Search') end)
  assert(api.nvim_get_current_buf() == proof)
  if direct then
    assert(vim.fn.maparg(' ', 'i') == '')
    assert(vim.fn.maparg('<C-x><C-g>', 'i') == '')
  else
    -- Exercise real insert input, including suffix text, escaped aliases,
    -- UTF-8 before the abbreviation, and consecutive expansions in one undo.
    local client = vim.lsp.get_clients({ name = 'lean4game' })[1]
    assert(vim.tbl_get(client.server_capabilities, 'experimental', 'lean4gameSpaceAliases', 'N') == 'ℕ', 'missing aliases')
    assert(vim.fn.maparg(' ', 'i', false, true).buffer == 1, 'no buffer-local Space mapping')
    local line = '𝕏: rest'
    api.nvim_buf_set_lines(proof, 0, -1, false, { line })
    api.nvim_win_set_cursor(0, { 1, #'𝕏: ' })
    local input = [[i\forall \N \<= \<> \foral \\N ]] .. string.char(27)
    api.nvim_feedkeys(input, 'mxt', false)
    local actual = api.nvim_get_current_line()
    assert(actual == [[𝕏: ∀ ℕ ≤ ⟨⟩ \foral \\N rest]], actual)
    vim.cmd.undo()
    assert(api.nvim_get_current_line() == line, 'symbol input broke undo')
    print('Local Unicode input, escapes and undo passed')
    api.nvim_buf_set_lines(proof, 0, -1, false, { 'rw [g]', 'rw [h]' })
    vim.cmd('LeanGame goals')
    wait('live preview', function() return contains(terminal, 'Solved · save to finish') end)
    vim.cmd.tabprevious()
    assert(api.nvim_get_current_buf() == previous)
    vim.cmd('LeanGameOpen testgame')
    wait('resume existing workspace', function() return api.nvim_get_current_buf() == proof end)
    assert(#api.nvim_list_tabpages() == 2)
    assert(vim.bo[proof].modified and contains(proof, 'rw [h]'))
  end
  assert(#vim.lsp.get_clients({ name = 'lean4game' }) == 1 and dock() == terminal)
  print(direct and 'Direct open, manual dock and custom settings passed' or 'Picker, editor isolation and dock toggle passed')
end
vim.schedule(function()
  local ok, err = xpcall(test, debug.traceback)
  if not ok then
    print(err)
    vim.cmd('cquit!')
  end
  vim.cmd('qa!')
end)
