(line_comment) @comment
(block_comment) @comment
(string) @string
(number) @number
(delimiter) @punctuation.bracket
(operator) @operator
((identifier) @keyword
 (#any-of? @keyword "by" "have" "let" "show" "from" "with" "at" "using" "calc" "fun" "match" "if" "then" "else"))
((identifier) @function
 (#any-of? @function
   "intro" "intros" "apply" "exact" "assumption" "constructor" "cases" "induction"
   "repeat" "nth_rewrite" "nth_rw"
   "rw" "rwa" "rewrite" "rfl" "simp" "simp_all" "simpa" "dsimp" "unfold" "change"
   "refine" "use" "obtain" "rcases" "rintro" "left" "right" "ext" "congr" "trivial"
   "linarith" "norm_num" "omega" "ring" "aesop" "contradiction" "decide" "sorry"))
