-- Buffer-local view of the last check. Neither moving nor drawing runs Lean.
local api = vim.api
local modern = vim.fn.has('nvim-0.11') == 1
local namespace = api.nvim_create_namespace('lean4game.goals')
local views = {}
local View = {}
View.__index = View

function View:request(method, params, callback)
  local function handle(err, result)
    if views[self.buf] ~= self then return end
    if err then return vim.notify(err.message, vim.log.levels.WARN) end
    if callback then callback(result) end
  end
  if modern then self.client:request(method, params, handle, self.buf)
  else self.client.request(method, params, handle, self.buf) end
end

function View:clear()
  self.generation = self.generation + 1
  api.nvim_buf_clear_namespace(self.buf, namespace, 0, -1)
end

function View:cursor()
  local buf = self.buf
  self:clear()
  local ticket = self.generation
  local function current()
    return self.generation == ticket and buf == api.nvim_get_current_buf()
      and vim.lsp.buf_is_attached(buf, self.client.id)
  end
  vim.defer_fn(function()
    if not current() then return end
    local params = vim.lsp.util.make_position_params(0, 'utf-16')
    local state = self.state
    if not self.inline or not state or state.checking or state.error then
      -- Older CLIs and disabled previews still drive the terminal inspector.
      if self.client.server_capabilities.documentHighlightProvider then
        self:request('textDocument/documentHighlight', params)
      end
      return
    end
    params.textDocument.version = state.version
    self:request('lean4game/goal', params, function(result)
      if not current() or not result or result.version ~= vim.lsp.util.buf_versions[buf] then return end
      local text, hl
      if type(result.target) == 'string' then
        text, hl = '⊢ ' .. result.target:gsub('%s+', ' '), 'DiagnosticVirtualTextHint'
      elseif state.solved then
        text, hl = '✓ No goals', 'DiagnosticOk'
      else
        return
      end
      api.nvim_buf_set_extmark(buf, namespace, params.position.line, 0, {
        virt_text = { { text, hl } }, virt_text_pos = 'eol', priority = 50,
      })
    end)
  end, 90)
end

local function float(title, text, syntax, refresh)
  vim.lsp.util.open_floating_preview(vim.split(text, '\n', { plain = true }), syntax, {
    title = ' ' .. title .. ' ', border = 'rounded', focus_id = 'lean4game_' .. title,
    -- A reveal must replace an open preview, not jump into its old contents.
    focus = not refresh,
    max_width = math.min(90, math.floor(vim.o.columns * 0.8)), max_height = math.floor(vim.o.lines * 0.6),
  })
end

function View:preview(name, refresh)
  local state = self.state
  if not state or state.checking or state.version ~= vim.lsp.util.buf_versions[self.buf] then
    return vim.notify('Waiting for Lean4Game to check this proof')
  end
  if state.error then return vim.notify(state.error, vim.log.levels.WARN) end
  if name == 'statement' then return float('Statement', state.statement, 'leangame') end
  local text = table.concat(state.hints, '\n\n')
  if state.moreHints then
    if state.unsaved then
      text = text .. '\n\nSave before revealing another hint.'
    elseif name == 'hint' then
      return self:request('lean4game/revealHint', { textDocument = { uri = self.uri, version = state.version } })
    else
      text = text .. '\n\nUse `:LeanGame hint` to reveal one more hint.'
    end
  end
  float('Hints', text == '' and 'No hints for this step.' or vim.trim(text), 'markdown', refresh)
end

local function update(_, state, ctx)
  for buf, view in pairs(views) do
    if ctx.client_id == view.client.id and state.uri == view.uri and state.version == vim.lsp.util.buf_versions[buf] then
      view.state = state
      if state.world then view.label = ('%s / %02d · '):format(state.world, state.level) end
      view:cursor()
      vim.cmd.redrawstatus()
      if state.revealed and api.nvim_get_current_buf() == buf then view:preview('hints', true) end
      return
    end
  end
end

-- Called during redraw: never schedule work or request a check from here.
local function statusline(buf)
  if type(buf) ~= 'number' then
    local win = vim.g.statusline_winid
    buf = win and api.nvim_win_is_valid(win) and api.nvim_win_get_buf(win) or 0
  end
  if buf == 0 then buf = api.nvim_get_current_buf() end
  local view = views[buf]
  if not view then return '' end
  local label = view.label or 'Lean4Game · '
  local state = view.state
  if not state or state.version ~= vim.lsp.util.buf_versions[buf] or state.checking then
    return label .. 'Checking…'
  end
  if state.error then return label .. 'Check failed' end
  if state.solved then return label .. (state.unsaved and 'Solved · save to finish' or '✓ Completed') end
  local remaining = state.remaining
  local info = remaining == 0 and 'Incomplete' or remaining .. (remaining == 1 and ' goal' or ' goals')
  return label .. info .. (state.unsaved and ' · Unsaved' or '')
end

local function attach(client, buf, group, opts)
  local view = setmetatable({
    buf = buf, uri = vim.uri_from_bufnr(buf), client = client, generation = 0, inline = opts.inline_goals,
  }, View)
  views[buf] = view
  api.nvim_create_autocmd({ 'CursorMoved', 'CursorMovedI', 'BufEnter', 'TextChanged', 'TextChangedI', 'TextChangedP' }, {
    group = group, buffer = buf, callback = function() view:cursor() end,
  })
  api.nvim_create_autocmd({ 'LspDetach', 'BufWipeout' }, {
    group = group, buffer = buf, callback = function(ev)
      if ev.event == 'LspDetach' and ev.data.client_id ~= client.id then return end
      view:clear()
      views[buf] = nil
      api.nvim_clear_autocmds({ group = group, buffer = buf })
    end,
  })
  view:cursor()
  return view
end

return { attach = attach, update = update, statusline = statusline }
