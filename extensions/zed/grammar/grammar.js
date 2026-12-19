// Proof files are tactic fragments, not Lean modules. Keep incomplete edits
// tokenizable; the remote Lean instance is the authority on valid syntax.
module.exports = grammar({
  name: 'leangame',
  rules: {
    proof: $ =>
      repeat(
        choice(
          $.line_comment,
          $.block_comment,
          $.string,
          $.number,
          $.identifier,
          $.delimiter,
          $.operator,
          $.other,
        ),
      ),
    line_comment: () => token(prec(3, /--[^\n]*/)),
    block_comment: $ =>
      seq('/-', repeat(choice($.block_comment, /[^/\-]+/, /-/, /\//)), '-/'),
    string: () => /"([^"\\\n]|\\.)*"/,
    number: () => /[0-9]+/,
    identifier: () => /[\p{L}_][\p{L}\p{M}\p{N}_'!?]*/,
    delimiter: () => /[()\[\]{},;⟨⟩]/,
    operator: () =>
      choice(
        ':=',
        '=>',
        '<;>',
        '←',
        '→',
        '↔',
        '∧',
        '∨',
        '¬',
        '·',
        '=',
        '+',
        '-',
        '*',
        '/',
        ':',
        '|',
        '<',
        '>',
        '≤',
        '≥',
      ),
    other: () => token(prec(-1, /[^\s]/)),
  },
})
