-- One PTY per workspace. Hiding its window must not launch a second player.
local api = vim.api
local M = {}

function M.visible(session)
  local buf = session.terminal
  return buf and api.nvim_buf_is_valid(buf) and vim.fn.bufwinid(buf) ~= -1
end

local function start(session)
  vim.cmd.enew()
  local buf = api.nvim_get_current_buf()
  local opts = {
    cwd = session.root,
    on_exit = vim.schedule_wrap(function(_, code)
      if session.terminal == buf then session.terminal = nil end
      if code == 0 and api.nvim_buf_is_valid(buf) then
        api.nvim_buf_delete(buf, { force = true })
      end
    end),
  }
  local cmd = { session.cli, 'tui' }
  local id
  if vim.fn.has('nvim-0.11') == 1 then
    opts.term = true
    id = vim.fn.jobstart(cmd, opts)
  else
    id = vim.fn.termopen(cmd, opts)
  end
  if id <= 0 then
    vim.cmd.close()
    return vim.notify('Could not start the Lean4Game dock', vim.log.levels.ERROR)
  end
  session.terminal = buf
  vim.bo[buf].buflisted = false
  vim.bo[buf].bufhidden = 'hide'
  if session.opts.keymaps then
    vim.keymap.set('t', '<C-g>', function()
      if session:has_proof_window() then
        vim.cmd.stopinsert()
        api.nvim_set_current_win(session.proof_win)
      end
    end, { buffer = buf, desc = 'Lean4Game: return to proof' })
  end
end

function M.open(session, focus)
  if M.visible(session) then
    if focus then api.nvim_set_current_win(vim.fn.bufwinid(session.terminal)) end
  else
    local layout = session.opts.layout
    if layout == 'right' or (layout == 'auto' and vim.o.columns >= 105) then
      vim.cmd('botright ' .. math.floor(vim.o.columns * 0.4) .. 'vsplit')
    else
      vim.cmd('botright ' .. math.max(6, math.floor(vim.o.lines * 0.4)) .. 'split')
    end
    if session.terminal and api.nvim_buf_is_valid(session.terminal) then
      api.nvim_win_set_buf(0, session.terminal)
    else
      start(session)
      if not session.terminal then return end
    end
    vim.wo.number = false
    vim.wo.relativenumber = false
    vim.wo.signcolumn = 'no'
  end
  if focus then vim.cmd.startinsert() else api.nvim_set_current_win(session.proof_win) end
end

function M.toggle(session)
  if M.visible(session) then
    api.nvim_win_close(vim.fn.bufwinid(session.terminal), false)
  else
    M.open(session, false)
  end
end

return M
