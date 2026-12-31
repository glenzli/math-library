import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open Set
open scoped BigOperators

noncomputable section

/-- The given uniform masses on the ordered supports of size three. -/
def admissibleThreeCoupling (π : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ (∀ i, (∑ j, π i j) = 1 / 3) ∧ (∀ j, (∑ i, π i j) = 1 / 3)

/-- The column values, ordered as in the exercise. Row values are the row indices. -/
def threeDeadlineColumn : Fin 3 → ℕ := ![0, 1, 4]

def threeDeadlineGood (i j : Fin 3) : Prop := i.val + threeDeadlineColumn j ≤ 2

def threeDeadlineMass (π : Fin 3 → Fin 3 → ℝ)
    (event : Fin 3 → Fin 3 → Prop) [∀ i j, Decidable (event i j)] : ℝ :=
  ∑ i, ∑ j, if event i j then π i j else 0

instance threeDeadlineGoodDecidable (i j : Fin 3) : Decidable (threeDeadlineGood i j) :=
  inferInstanceAs (Decidable (i.val + threeDeadlineColumn j ≤ 2))

theorem three_good_neighbors :
    {j : Fin 3 | ∃ i : Fin 3, threeDeadlineGood i j} = ({0, 1} : Set (Fin 3)) := by
  ext j
  fin_cases j <;> simp [threeDeadlineGood, threeDeadlineColumn, Fin.exists_fin_succ,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem three_bad_neighbors :
    {j : Fin 3 | ∃ i : Fin 3, (i = 0 ∨ i = 1) ∧ ¬ threeDeadlineGood i j} = {2} := by
  ext j
  fin_cases j <;> simp [threeDeadlineGood, threeDeadlineColumn, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail]

/-- The all-row good certificate and the first-two-row bad certificate. -/
theorem three_deadline_certificate_bounds {π : Fin 3 → Fin 3 → ℝ}
    (hπ : admissibleThreeCoupling π) :
    threeDeadlineMass π threeDeadlineGood ≤ 2 / 3 ∧
    threeDeadlineMass π (fun i j => ¬ threeDeadlineGood i j) ≤ 2 / 3 ∧
    1 / 3 ≤ threeDeadlineMass π threeDeadlineGood := by
  rcases hπ with ⟨hNonneg, hRow, hCol⟩
  have hr0 := hRow 0
  have hr1 := hRow 1
  have hr2 := hRow 2
  have hc0 := hCol 0
  have hc1 := hCol 1
  have hc2 := hCol 2
  simp only [Fin.sum_univ_three] at hr0 hr1 hr2 hc0 hc1 hc2
  norm_num [threeDeadlineMass, threeDeadlineGood, threeDeadlineColumn, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  exact ⟨by linarith [hNonneg 2 1], by linarith [hNonneg 2 0, hNonneg 2 2],
    by linarith [hNonneg 2 0, hNonneg 2 2]⟩

def threePermutationCoupling (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) : ℝ :=
  if σ i = j then 1 / 3 else 0

theorem threePermutationCoupling_admissible (σ : Equiv.Perm (Fin 3)) :
    admissibleThreeCoupling (threePermutationCoupling σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    unfold threePermutationCoupling
    split_ifs <;> norm_num
  · intro i
    simp [threePermutationCoupling]
  · intro j
    have h (i : Fin 3) : σ i = j ↔ i = σ.symm j := by
      exact ⟨fun heq => by simpa using congrArg σ.symm heq,
        fun heq => by simpa using congrArg σ heq⟩
    simp [threePermutationCoupling, h]

def threeGoodPermutation : Equiv.Perm (Fin 3) := Equiv.swap 0 1

def threeBadPermutation : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)

/-- Math Workspace anchor: h-a7f380eea82d766c

Exercise 30.3. The two exact certificates and the stated permutations attaining both extrema. -/
theorem three_deadline_permutation_extrema :
    {j : Fin 3 | ∃ i : Fin 3, threeDeadlineGood i j} = ({0, 1} : Set (Fin 3)) ∧
    {j : Fin 3 | ∃ i : Fin 3, (i = 0 ∨ i = 1) ∧ ¬ threeDeadlineGood i j} = {2} ∧
    (∀ π, admissibleThreeCoupling π →
      threeDeadlineMass π threeDeadlineGood ≤ 2 / 3 ∧
      threeDeadlineMass π (fun i j => ¬ threeDeadlineGood i j) ≤ 2 / 3 ∧
      1 / 3 ≤ threeDeadlineMass π threeDeadlineGood) ∧
    (∀ i, threeGoodPermutation i = (![1, 0, 2] : Fin 3 → Fin 3) i) ∧
    (∀ i, threeBadPermutation i = (![2, 0, 1] : Fin 3 → Fin 3) i) ∧
    admissibleThreeCoupling (threePermutationCoupling threeGoodPermutation) ∧
    admissibleThreeCoupling (threePermutationCoupling threeBadPermutation) ∧
    threeDeadlineMass (threePermutationCoupling threeGoodPermutation) threeDeadlineGood = 2 / 3 ∧
    threeDeadlineMass (threePermutationCoupling threeBadPermutation)
      (fun i j => ¬ threeDeadlineGood i j) = 2 / 3 ∧
    threeDeadlineMass (threePermutationCoupling threeBadPermutation) threeDeadlineGood = 1 / 3 := by
  have hGood : ∀ i, threeGoodPermutation i = (![1, 0, 2] : Fin 3 → Fin 3) i := by
    intro i
    fin_cases i <;> decide
  have hBad : ∀ i, threeBadPermutation i = (![2, 0, 1] : Fin 3 → Fin 3) i := by
    intro i
    fin_cases i <;> decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := h20.symm
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := h21.symm
  refine ⟨three_good_neighbors, three_bad_neighbors, fun _ => three_deadline_certificate_bounds,
    hGood, hBad, threePermutationCoupling_admissible _, threePermutationCoupling_admissible _,
    ?_, ?_, ?_⟩
  all_goals
    norm_num [threeDeadlineMass, threeDeadlineGood, threeDeadlineColumn, Fin.sum_univ_three,
      threePermutationCoupling, hGood, hBad, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      h20, h02, h21, h12]

end

end MathLibrary.UncertaintyQuantification
