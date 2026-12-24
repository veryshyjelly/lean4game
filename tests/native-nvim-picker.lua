local api = vim.api
local backend = vim.env.L4G_PICKER
local game = require('lean4game')
local function wait(label, predicate)
  assert(vim.wait(10000, predicate, 20), 'Timed out: ' .. label .. ' (' .. game.statusline() .. ')')
end

-- Pick the second entry using each menu's own selection action. Only the
-- built-in vim.ui.select callback is substituted to avoid an inputlist prompt.
local function menu(cancel)
  local rows, choose
  if backend == 'native' then
    vim.ui.select = function(items, opts, callback)
      assert(opts.kind == 'lean4game_levels')
      assert(opts.format_item(items[2]):find('Second Proof Fixture', 1, true))
      rows, choose = items, function() callback(not cancel and items[2] or nil) end
    end
  end
  vim.cmd([[normal \gl]])
  if backend == 'telescope' then
    local state, actions = require('telescope.actions.state'), require('telescope.actions')
    local picker, prompt
    wait('Telescope menu', function()
      prompt = api.nvim_get_current_buf()
      if vim.bo[prompt].filetype ~= 'TelescopePrompt' then return false end
      picker = state.get_current_picker(prompt)
      return picker and picker.manager and picker.manager:num_results() == 2
    end)
    picker:set_selection(picker:get_row(1))
    local first = state.get_selected_entry().value
    picker:set_selection(picker:get_row(2))
    rows = { first, state.get_selected_entry().value }
    choose = function()
      if cancel then actions.close(prompt) else actions.select_default(prompt) end
    end
  elseif backend == 'snacks' then
    local picker
    wait('Snacks menu', function()
      picker = Snacks.picker.get({ source = 'select' })[1]
      return picker and #picker:items() == 2
    end)
    picker.list:move(1, true)
    local first = picker:current().item
    picker.list:move(2, true)
    rows = { first, picker:current().item }
    choose = function()
      if cancel then picker:close() else picker:action('confirm') end
    end
  end
  wait('level choices', function() return rows ~= nil end)
  assert(rows[1].current and rows[1].level == 1 and rows[2].level == 2, vim.inspect(rows))
  assert(rows[2].locked == cancel and rows[1].completed == not cancel, vim.inspect(rows))
  choose()
end

local function test()
  if backend == 'telescope' then require('telescope').setup({}) end
  if backend == 'snacks' then require('snacks').setup({ picker = { enabled = true, ui_select = false } }) end
  game.setup({ auto_dock = false, picker = backend })
  vim.cmd('LeanGameOpen testgame')
  wait('first proof', function() return game.statusline():find('01 · 1 goal') end)
  local proof, win = api.nvim_get_current_buf(), api.nvim_get_current_win()
  local path = api.nvim_buf_get_name(proof)
  api.nvim_buf_set_lines(proof, 0, -1, false, { 'rw [g]', 'rw [h]' })
  wait('preview only', function() return game.statusline():find('save to finish') end)
  menu(true)
  wait('cancel', function() return api.nvim_get_current_buf() == proof end)
  assert(vim.bo.modified and #vim.fn.glob(vim.fs.dirname(path) .. '/02_*') == 0)
  vim.cmd.write()
  wait('unlock', function() return game.statusline():find('Completed') end)
  api.nvim_buf_set_lines(proof, 0, -1, false, { 'rw [g]' })
  wait('unsaved revision', function() return game.statusline():find('Unsaved') end)
  menu(false)
  wait('selected second proof', function() return game.statusline():find('02 · 1 goal') end)
  assert(api.nvim_get_current_win() == win and vim.bo[proof].modified)
  assert(#vim.fn.readfile(path) == 2, 'navigation overwrote saved proof')
  vim.cmd('LeanGame previous')
  wait('restored unsaved proof', function() return api.nvim_get_current_buf() == proof and game.statusline():find('Unsaved') end)
  assert(api.nvim_get_current_line() == 'rw [g]' and vim.bo.modified)
  vim.cmd('LeanGame next')
  wait('next level', function() return game.statusline():find('02 · 1 goal') end)
  assert(#vim.lsp.get_clients({ name = 'lean4game' }) == 1)
  for _, buf in ipairs(api.nvim_list_bufs()) do assert(vim.bo[buf].buftype ~= 'terminal') end
  print(backend .. ': cancel, unlock on save, pick, previous/next and unsaved buffer restoration passed')
end
vim.schedule(function()
  local ok, err = xpcall(test, debug.traceback)
  if not ok then
    print(err)
    vim.cmd('cquit!')
  end
  vim.cmd('qa!')
end)
