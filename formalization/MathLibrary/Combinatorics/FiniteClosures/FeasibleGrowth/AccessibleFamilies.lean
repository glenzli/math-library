import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.List.Nodup

/-! # Accessible union-closed families and their feasible prefixes -/

namespace MathLibrary.Combinatorics.FiniteClosures.FeasibleGrowth

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The feasible sets of an antimatroid on the whole finite attribute set. -/
structure IsAntimatroid (F : Finset (Finset α)) : Prop where
  empty_mem : ∅ ∈ F
  univ_mem : Finset.univ ∈ F
  union_mem : ∀ {A B}, A ∈ F → B ∈ F → A ∪ B ∈ F
  erasable : ∀ {A}, A ∈ F → A.Nonempty → ∃ x ∈ A, A.erase x ∈ F

/-- A word formed by adding fresh attributes to feasible prefixes. -/
inductive FeasibleWord (F : Finset (Finset α)) : Finset α → List α → Prop
  | nil (empty_mem : ∅ ∈ F) : FeasibleWord F ∅ []
  | snoc {A : Finset α} {word : List α} (prior : FeasibleWord F A word)
      (x : α) (fresh : x ∉ A) (feasible : insert x A ∈ F) :
      FeasibleWord F (insert x A) (word ++ [x])

/-- Accessibility gives a feasible word by deleting an attribute and appending it last. -/
theorem exists_feasibleWord {F : Finset (Finset α)} (antimatroid : IsAntimatroid F)
    {A : Finset α} (present : A ∈ F) : ∃ word, FeasibleWord F A word := by
  induction A using Finset.strongInductionOn with
  | _ A smaller =>
    rcases A.eq_empty_or_nonempty with rfl | nonempty
    · exact ⟨[], FeasibleWord.nil antimatroid.empty_mem⟩
    obtain ⟨x, member, erased⟩ := antimatroid.erasable present nonempty
    obtain ⟨word, witness⟩ := smaller (A.erase x) (Finset.erase_ssubset member) erased
    have rebuilt := Finset.insert_erase member
    have grown := FeasibleWord.snoc witness x (Finset.notMem_erase _ _)
      (show insert x (A.erase x) ∈ F by rw [rebuilt]; exact present)
    rw [rebuilt] at grown
    exact ⟨word ++ [x], grown⟩

omit [Fintype α] in
theorem FeasibleWord.properties {F : Finset (Finset α)} {A : Finset α} {word : List α}
    (formed : FeasibleWord F A word) : word.toFinset = A ∧ word.Nodup ∧
      ∀ n, (word.take n).toFinset ∈ F := by
  induction formed with
  | nil empty => exact ⟨rfl, List.nodup_nil, fun n => by simpa using empty⟩
  | @snoc B priorWord _ x fresh feasible ih =>
    obtain ⟨entries, nodup, parts⟩ := ih
    have rebuilt : (priorWord ++ [x]).toFinset = insert x B := by
      rw [List.toFinset_append, entries, Finset.union_comm]
      simp
    refine ⟨rebuilt, ?_, ?_⟩
    · have absent : x ∉ priorWord := fun member => fresh (entries ▸ List.mem_toFinset.mpr member)
      exact List.nodup_append'.mpr ⟨nodup, List.nodup_singleton _, by simpa using absent⟩
    · intro n
      by_cases within : n ≤ priorWord.length
      · rw [List.take_append_of_le_length within]
        exact parts n
      · have whole : (priorWord ++ [x]).length ≤ n := by
          simpa using Nat.succ_le_of_lt (Nat.lt_of_not_ge within)
        rw [List.take_of_length_le whole, rebuilt]
        exact feasible

/-- Every feasible set has an ordering without repetition whose every prefix is feasible. -/
theorem exists_feasible_ordering {F : Finset (Finset α)} (antimatroid : IsAntimatroid F)
    {A : Finset α} (present : A ∈ F) :
    ∃ word : List α, word.toFinset = A ∧ word.Nodup ∧ ∀ n, (word.take n).toFinset ∈ F := by
  obtain ⟨word, witness⟩ := exists_feasibleWord antimatroid present
  exact ⟨word, witness.properties⟩

private theorem first_outside {F : Finset (Finset α)} (antimatroid : IsAntimatroid F)
    {A B : Finset α} (present : A ∈ F) {word : List α} (formed : FeasibleWord F B word)
    (outside : ¬ B ⊆ A) : ∃ x ∈ B, x ∉ A ∧ insert x A ∈ F := by
  induction formed with
  | nil _ => exact (outside (Finset.empty_subset _)).elim
  | @snoc P _ _ x fresh feasible ih =>
    by_cases inside : P ⊆ A
    · have absent : x ∉ A := fun member => outside (Finset.insert_subset_iff.mpr ⟨member, inside⟩)
      have joined := antimatroid.union_mem present feasible
      rw [Finset.union_insert, Finset.union_eq_left.mpr inside] at joined
      exact ⟨x, Finset.mem_insert_self _ _, absent, joined⟩
    · obtain ⟨y, member, absent, canAdd⟩ := ih inside
      exact ⟨y, Finset.mem_insert_of_mem member, absent, canAdd⟩

/-- The first attribute outside the smaller feasible set extends it within the larger set. -/
theorem feasible_augmentation {F : Finset (Finset α)} (antimatroid : IsAntimatroid F)
    {A B : Finset α} (feasibleA : A ∈ F) (feasibleB : B ∈ F) (proper : A ⊂ B) :
    ∃ x ∈ B, x ∉ A ∧ insert x A ∈ F := by
  obtain ⟨word, formed⟩ := exists_feasibleWord antimatroid feasibleB
  exact first_outside antimatroid feasibleA formed proper.2

end MathLibrary.Combinatorics.FiniteClosures.FeasibleGrowth
