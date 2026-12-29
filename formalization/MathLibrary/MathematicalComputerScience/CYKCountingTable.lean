import MathLibrary.MathematicalComputerScience.CYKParseCardinality

/-! The bottom-up executable counting table on the same intervals as CYK membership. -/

set_option autoImplicit false

open scoped BigOperators

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}
variable [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T]

abbrev CYKCountingTable (g : ContextFreeGrammar T) := ℕ → ℕ → g.NT → ℕ

def cykCountCell (word : List T) (earlier : CYKCountingTable g) (i length : ℕ) (a : g.NT) : ℕ :=
  if i + length ≤ word.length then
    match length with
    | 0 => 0
    | 1 => match (slice word i 1).head? with
      | some letter => if lexicalProduction g a letter ∈ g.rules then 1 else 0
      | none => 0
    | n + 2 =>
      ∑ pair ∈ binaryChoices g a, ∑ cut ∈ cykCutSet (n+2),
        earlier i cut pair.1 * earlier (i+cut) (n+2-cut) pair.2
  else 0

def cykCountFill (word : List T) : ℕ → CYKCountingTable g
  | 0 => fun _ _ _ => 0
  | depth + 1 =>
    let earlier := cykCountFill word depth
    fun i length a => if length = depth + 1 then cykCountCell word earlier i length a else earlier i length a

theorem cykCountCell_spec (normal : InChomskyNormalForm g) (word : List T) (earlier : CYKCountingTable g)
    {i length : ℕ} (a : g.NT) (positive : 0 < length) (within : i + length ≤ word.length)
    (lookup : ∀ j span b, 0 < span → span < length → j + span ≤ word.length →
      earlier j span b = parseCount g b (slice word j span)) :
    cykCountCell word earlier i length a = parseCount g a (slice word i length) := by
  cases length with
  | zero => exact (Nat.lt_irrefl 0 positive).elim
  | succ n =>
    cases n with
    | zero =>
      obtain ⟨letter,single⟩ := List.length_eq_one_iff.mp (slice_length word within)
      simp [cykCountCell,within,single,cnf_parse_count_singleton normal]
    | succ n =>
      have lengthEq := slice_length word within
      have long : 2 ≤ (slice word i (n+1+1)).length := by rw [lengthEq]; omega
      simp only [cykCountCell,if_pos within]
      rw [cnf_parse_count_split normal a _ long,lengthEq]
      apply Finset.sum_congr rfl
      intro pair _
      apply Finset.sum_congr rfl
      intro cut valid
      obtain ⟨afterStart,beforeEnd⟩ := mem_cykCutSet.mp valid
      rw [slice_take word beforeEnd.le,slice_drop,
        lookup i cut pair.1 afterStart beforeEnd (by omega),
        lookup (i+cut) (n+1+1-cut) pair.2 (by omega) (by omega) (by omega)]

/-- Math Workspace anchor: h-ee4dce619dd27252 (cykCountFill_spec). -/
theorem cykCountFill_spec (normal : InChomskyNormalForm g) (word : List T) (depth : ℕ)
    {i length : ℕ} (a : g.NT) (positive : 0 < length) (available : length ≤ depth)
    (within : i + length ≤ word.length) :
    cykCountFill word depth i length a = parseCount g a (slice word i length) := by
  induction depth generalizing i length a with
  | zero => omega
  | succ depth ih =>
    by_cases ready : length = depth + 1
    · subst length
      simp only [cykCountFill,if_pos rfl]
      exact cykCountCell_spec normal word _ a positive within
        (fun _ _ b nonempty shorter inside => ih b nonempty (Nat.le_of_lt_succ shorter) inside)
    · simp only [cykCountFill,if_neg ready]
      exact ih a positive (by omega) within

def cykCount (g : ContextFreeGrammar T) [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T] (word : List T) : ℕ :=
  match word with
  | [] => if emptyProduction g g.initial ∈ g.rules then 1 else 0
  | _ :: _ => cykCountFill word word.length 0 word.length g.initial

/-- Math Workspace anchor: h-ee4dce619dd27252 (cykCount_spec). -/
theorem cykCount_spec (normal : InChomskyNormalForm g) (word : List T) :
    cykCount g word = parseCount g g.initial word := by
  cases word with
  | nil => exact (cnf_parse_count_empty normal _).symm
  | cons x tail =>
    unfold cykCount
    rw [cykCountFill_spec normal _ _ _ (by simp) le_rfl (by simp)]
    simp [slice]

end MathLibrary.MathematicalComputerScience.ContextFree
