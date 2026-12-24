" The game language server highlights the tactics available at this level.
if exists('b:current_syntax')
  finish
endif
syntax keyword leanGameKeyword by have let fun match with if then else where do show from at in case calc suffices
syntax match leanGameNumber /\<\d\+\>/
syntax match leanGameOperator /:=\|=>\|<;>\|[=+*^<>|∣←→↔≤≥≠∧∨¬∀∃∈⊢]/
syntax region leanGameString start=/"/ skip=/\\./ end=/"/
syntax region leanGameQuotedName start=/«/ end=/»/
syntax match leanGameComment /--.*/
syntax region leanGameBlockComment start=+/-+ end=+-/+ contains=leanGameBlockComment
highlight default link leanGameKeyword Keyword
highlight default link leanGameNumber Number
highlight default link leanGameOperator Operator
highlight default link leanGameString String
highlight default link leanGameQuotedName Identifier
highlight default link leanGameComment Comment
highlight default link leanGameBlockComment Comment
let b:current_syntax = 'leangame'
