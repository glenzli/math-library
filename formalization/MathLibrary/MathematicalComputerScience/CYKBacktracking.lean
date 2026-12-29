import MathLibrary.MathematicalComputerScience.CYKIntervalTable

/-!
# Certified CYK backpointers

A successful one-letter interval stores one lexical production. A longer
success stores an actual binary production and a strictly interior cut,
with two successful child cells. Restoration reads only those stored
records and returns the ordered complete parse for the interval.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}
variable [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T]

abbrev chartSuccess (word : List T) (i length : ℕ) (a : g.NT) :=
  cykFill word word.length i length a = true

inductive CellBackpointer (g : ContextFreeGrammar T) [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T]
    (word : List T) (i length : ℕ) (a : g.NT) : Type u
  | lexical (letter : T) (rule : lexicalProduction g a letter ∈ g.rules)
      (reads : slice word i length = [letter])
  | binary (cut : ℕ) (b c : g.NT) (leftNonempty : 0 < cut) (rightNonempty : cut < length)
      (rule : binaryProduction g a b c ∈ g.rules)
      (left : chartSuccess word i cut b) (right : chartSuccess word (i + cut) (length - cut) c)

theorem chart_has_backpointer (normal : InChomskyNormalForm g) (word : List T) {i length : ℕ} {a : g.NT}
    (nonempty : 0 < length) (inside : i + length ≤ word.length) (success : chartSuccess word i length a) :
    Nonempty (CellBackpointer g word i length a) := by
  have accepted := (cykFill_spec normal word word.length a nonempty (by omega) inside).mp success
  by_cases smallest : length = 1
  · subst length
    obtain ⟨letter, reads⟩ := List.length_eq_one_iff.mp (slice_length word inside)
    rw [reads] at accepted
    exact ⟨.lexical letter ((parses_singleton_iff normal a letter).mp accepted) reads⟩
  · have exactLength := slice_length word inside
    obtain ⟨cut,positive,shorter,b,c,rule,left,right⟩ :=
      (parses_long_iff_split normal a (slice word i length) (by omega)).mp accepted
    have proper : cut < length := by omega
    have leftOK := (cykFill_spec normal word word.length b positive (by omega) (by omega)).mpr
      ((slice_take word proper.le) ▸ left)
    have rightOK := (cykFill_spec normal word word.length c (by omega) (by omega) (by omega)).mpr
      ((slice_drop word i length cut) ▸ right)
    exact ⟨.binary cut b c positive proper rule leftOK rightOK⟩

abbrev BackpointerChart (g : ContextFreeGrammar T) [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T]
    (word : List T) :=
  ∀ i length a, 0 < length → i + length ≤ word.length → chartSuccess word i length a →
    CellBackpointer g word i length a

noncomputable def makeBackpointers (normal : InChomskyNormalForm g) (word : List T) :
    BackpointerChart g word :=
  fun _ _ _ nonempty inside success =>
    Classical.choice (chart_has_backpointer normal word nonempty inside success)

/-- Math Workspace anchor: h-1fa0eb1eaaebf942 (restoreTree). -/
def restoreTree (word : List T) (table : BackpointerChart g word)
    (i length : ℕ) (a : g.NT) (nonempty : 0 < length) (inside : i + length ≤ word.length)
    (success : chartSuccess word i length a) : {tree : ParseTree g (.nonterminal a) //
      tree.yield = slice word i length} :=
  match table i length a nonempty inside success with
  | .lexical _ rule reads => ⟨lexicalTree rule, (lexicalTree_yield rule).trans reads.symm⟩
  | .binary cut b c positive shorter rule left right =>
    let l := restoreTree word table i cut b positive (by omega) left
    let r := restoreTree word table (i + cut) (length - cut) c (by omega) (by omega) right
    ⟨binaryTree rule l.val r.val, by
      rw [binaryTree_yield, l.property, r.property, ← slice_take word shorter.le, ← slice_drop]
      exact List.take_append_drop cut _⟩
termination_by length
decreasing_by all_goals omega

/-- Math Workspace anchor: h-1fa0eb1eaaebf942 (restored tree rule count). -/
theorem restored_tree_rule_count (word : List T) (table : BackpointerChart g word)
    (i length : ℕ) (a : g.NT) (nonempty : 0 < length) (inside : i + length ≤ word.length)
    (success : chartSuccess word i length a) :
    (restoreTree word table i length a nonempty inside success).val.rules.length = 2 * length - 1 := by
  induction length using Nat.strong_induction_on generalizing i a with
  | h length previous =>
    rw [restoreTree]
    split
    next letter rule reads _branch =>
      have one := congrArg List.length reads
      rw [slice_length word inside, List.length_singleton] at one
      change 1 = 2 * length - 1
      omega
    next cut b c positive shorter rule left right _branch =>
      simp only [binaryTree_rules, List.length_cons, List.length_append]
      rw [previous cut shorter i b positive (by omega) left,
        previous (length-cut) (by omega) (i+cut) c (by omega) (by omega) right]
      omega

end MathLibrary.MathematicalComputerScience.ContextFree
