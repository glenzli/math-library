import MathLibrary.MathematicalComputerScience.ColoredDyckGrammar

/-! First returns and the open-then-close palindrome example, with an actual color stack. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {A : Type u} [DecidableEq A]

theorem readColored_frame {word : List (ColoredBracket A)} {before after : List A}
    (success : readColored word before = some after) (suffix : List A) :
    readColored word (before++suffix) = some (after++suffix) := by
  induction word generalizing before with
  | nil =>
    have equality : before = after := Option.some.inj success
    subst after
    rfl
  | cons head rest ih =>
    cases head with
    | opening a => exact ih success
    | closing color =>
      cases before with
      | nil => contradiction
      | cons top tail =>
        by_cases matchColor : color = top
        · have next : readColored rest tail = some after := by
            simpa only [readColored,if_pos matchColor] using success
          simpa only [List.cons_append,readColored,if_pos matchColor] using ih next
        · simp only [readColored,if_neg matchColor,reduceCtorEq] at success

theorem colored_tree_open_prefix_nonempty (color : A) (inside : Tree A) (n : ℕ) :
    readColored (.opening color :: (coloredTreeWord inside).take n) [] ≠ some [] := by
  have good : readColored ((coloredTreeWord inside).take n ++ (coloredTreeWord inside).drop n) [] = some [] := by
    rw [List.take_append_drop]
    exact read_colored_tree_word _ []
  rw [readColored_append] at good
  cases scan : readColored ((coloredTreeWord inside).take n) [] with
  | none => simp [scan] at good
  | some stack =>
    have framed := readColored_frame scan [color]
    change readColored ((coloredTreeWord inside).take n) [color] = some (stack ++ [color]) at framed
    change readColored ((coloredTreeWord inside).take n) [color] ≠ some []
    rw [framed]
    simp

theorem colored_tree_outer_close (color : A) (inside : Tree A) :
    readColored (.opening color :: (coloredTreeWord inside ++ [.closing color])) [] = some [] := by
  change readColored (coloredTreeWord inside ++ [.closing color]) [color] = some []
  rw [readColored_append,read_colored_tree_word]
  simp [readColored]

/-- Math Workspace anchor: h-df30c6c9f219dc76 (colored_first_return). -/
theorem colored_first_return (word : List (ColoredBracket A)) (nonempty : word ≠ [])
    (scan : readColored word [] = some []) :
    ∃ color inside outside, word = .opening color :: (inside ++ .closing color :: outside) ∧
      readColored inside [] = some [] ∧ readColored outside [] = some [] ∧
      (∀ k, k ≤ inside.length → readColored (.opening color :: inside.take k) [] ≠ some []) ∧
      readColored (.opening color :: (inside ++ [.closing color])) [] = some [] := by
  obtain ⟨tree,rfl⟩ := colored_word_has_tree word scan
  cases tree with
  | nil => exact (nonempty rfl).elim
  | node color inside outside =>
    exact ⟨color,coloredTreeWord inside,coloredTreeWord outside,rfl,read_colored_tree_word inside [],
      read_colored_tree_word outside [],fun k _ => colored_tree_open_prefix_nonempty color inside k,
      colored_tree_outer_close color inside⟩

def bracketColor : ColoredBracket A → A
  | .opening a | .closing a => a

theorem read_open_list (colors stack : List A) :
    readColored (colors.map ColoredBracket.opening) stack = some (colors.reverse ++ stack) := by
  induction colors generalizing stack with
  | nil => rfl
  | cons first rest ih =>
    change readColored (rest.map ColoredBracket.opening) (first::stack) = some ((first::rest).reverse ++ stack)
    rw [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem read_close_list_iff (colors stack : List A) :
    readColored (colors.map ColoredBracket.closing) stack = some [] ↔ colors = stack := by
  induction colors generalizing stack with
  | nil => simp [readColored]
  | cons first rest ih =>
    cases stack with
    | nil => simp [readColored]
    | cons top tail =>
      by_cases same : first = top
      · subst top
        simp [readColored,ih]
      · simp [readColored,same]

omit [DecidableEq A] in
@[simp] theorem map_open_bracket_color (colors : List A) :
    (colors.map ColoredBracket.opening).map bracketColor = colors := by
  induction colors with
  | nil => rfl
  | cons first rest ih => exact congrArg (List.cons first) ih

omit [DecidableEq A] in
@[simp] theorem map_close_bracket_color (colors : List A) :
    (colors.map ColoredBracket.closing).map bracketColor = colors := by
  induction colors with
  | nil => rfl
  | cons first rest ih => exact congrArg (List.cons first) ih

def opensThenCloses (word : List (ColoredBracket A)) : Prop :=
  ∃ opens closes : List A, word = opens.map ColoredBracket.opening ++ closes.map ColoredBracket.closing

def evenPalindromeWords (A : Type u) : Set (List A) :=
  {word | ∃ half : List A, word = half ++ half.reverse}

/-- Math Workspace anchor: h-6476ff0ffe911925 (colored_open_close_palindromes). -/
theorem colored_open_close_palindromes :
    (List.map bracketColor) '' {word : List (ColoredBracket A) |
      readColored word [] = some [] ∧ opensThenCloses word} = evenPalindromeWords A := by
  ext word
  constructor
  · rintro ⟨colored,⟨good,opens,closes,rfl⟩,rfl⟩
    rw [readColored_append,read_open_list,List.append_nil,Option.bind_some,read_close_list_iff] at good
    exact ⟨opens,by rw [List.map_append,map_open_bracket_color,map_close_bracket_color,good]⟩
  · rintro ⟨half,rfl⟩
    let colored := half.map ColoredBracket.opening ++ half.reverse.map ColoredBracket.closing
    refine ⟨colored,⟨?_,half,half.reverse,rfl⟩,?_⟩
    · dsimp only [colored]
      rw [readColored_append,read_open_list,List.append_nil,Option.bind_some,read_close_list_iff]
    · simp only [colored,List.map_append,map_open_bracket_color,map_close_bracket_color]

end MathLibrary.MathematicalComputerScience.ContextFree
