import { PassThrough } from 'node:stream'

export type Mouse = { button: number; x: number; y: number }

// Node's keypress decoder would interpret SGR mouse coordinates as hotkeys.
// Split out reports first, including those fragmented by the Docker PTY.
export function mouseInput(onMouse: (mouse: Mouse) => void) {
  const keys = new PassThrough()
  let pending = ''
  let timeout: NodeJS.Timeout | undefined
  function feed(chunk: string) {
    clearTimeout(timeout)
    let input = pending + chunk
    pending = ''
    while (input) {
      const start = input.indexOf('\x1b')
      if (start < 0) {
        keys.write(input)
        break
      }
      if (start) keys.write(input.slice(0, start))
      input = input.slice(start)
      const report = /^\x1b\[<(\d+);(\d+);(\d+)([Mm])/.exec(input)
      if (report) {
        if (report[4] === 'M')
          onMouse({
            button: Number(report[1]),
            x: Number(report[2]),
            y: Number(report[3]),
          })
        input = input.slice(report[0].length)
      } else if (
        input.length < 48 &&
        (/^\x1b\[<[\d;]*$/.test(input) || '\x1b[<'.startsWith(input))
      ) {
        pending = input
        timeout = setTimeout(() => {
          if (pending === '\x1b') keys.write(pending)
          pending = ''
        }, 80)
        break
      } else {
        keys.write(input[0])
        input = input.slice(1)
      }
    }
  }
  return {
    keys,
    feed,
    close() {
      clearTimeout(timeout)
      keys.destroy()
    },
  }
}
