-- The CLI owns progression and file creation. Pickers only submit a choice.
local function label(row)
  local mark = row.current and '›' or ' '
  local title = type(row.title) == 'string' and row.title:gsub('%s+', ' ') or ''
  local state = row.completed and '  ✓' or row.locked and '  [locked]' or ''
  return ('%s %s / %02d  %s%s'):format(mark, row.world, row.level, title, state)
end

local function telescope(pickers, rows, opts, choose)
  local actions = require('telescope.actions')
  local state = require('telescope.actions.state')
  pickers.new({}, {
    prompt_title = opts.prompt,
    finder = require('telescope.finders').new_table({
      results = rows,
      entry_maker = function(row)
        local text = label(row)
        return { value = row, display = text, ordinal = text }
      end,
    }),
    sorter = require('telescope.config').values.generic_sorter({}),
    attach_mappings = function(prompt)
      actions.select_default:replace(function()
        local entry = state.get_selected_entry()
        actions.close(prompt)
        if entry then vim.schedule(function() choose(entry.value) end) end
      end)
      return true
    end,
  }):find()
end

local function pick(name, rows, choose)
  local opts = { prompt = 'Lean4Game levels', kind = 'lean4game_levels', format_item = label }
  if name == 'snacks' or (name == 'auto' and package.loaded['snacks.picker']) then
    local ok, snacks = pcall(require, 'snacks')
    if ok and snacks.picker then return snacks.picker.select(rows, opts, choose) end
  elseif name == 'telescope' or (name == 'auto' and package.loaded.telescope) then
    local ok, pickers = pcall(require, 'telescope.pickers')
    if ok then return telescope(pickers, rows, opts, choose) end
  end
  vim.ui.select(rows, opts, choose)
end

local function navigate(view, action, picker)
  local doc = { uri = view.uri, version = vim.lsp.util.buf_versions[view.buf] }
  local function current()
    return vim.api.nvim_get_current_buf() == view.buf and vim.lsp.util.buf_versions[view.buf] == doc.version
      and vim.lsp.buf_is_attached(view.buf, view.client.id)
  end
  local function go(target)
    if current() then view:request('lean4game/navigate', { textDocument = doc, target = target }) end
  end
  if action ~= 'levels' then return go(action) end
  view:request('lean4game/levels', { textDocument = doc }, function(rows)
    if not current() then return end
    pick(picker, rows, function(row)
      if not row or row.current then return end
      if row.locked then return vim.notify('Complete prerequisites first', vim.log.levels.WARN) end
      go({ world = row.world, level = row.level })
    end)
  end)
end

return { navigate = navigate }
