import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Prod.Lex
import Lean.Elab.Tactic.Omega

/-!
# Acyclic integral matched blocks and their finite inverses
-/

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.Topology.DiscreteMorse

open scoped Classical Matrix

noncomputable section

variable {n : ℕ}

/-- The matched lower cells are the left summand and matched upper cells are the right.
Matched incidences are reversed and the remaining nonzero incidences point down.

Math Workspace anchor: h-38ee5e24aaa5e133 -/
def matchingIncidenceArrow (B : Matrix (Fin n) (Fin n) ℤ) :
    Sum (Fin n) (Fin n) → Sum (Fin n) (Fin n) → Prop
  | .inl lower, .inr upper => lower = upper ∧ B lower upper ≠ 0
  | .inr upper, .inl lower => lower ≠ upper ∧ B lower upper ≠ 0
  | _, _ => False

/-- A compressed arrow descends to a different pair and then follows its reversed match.

Math Workspace anchor: h-38ee5e24aaa5e133 -/
def matchingPairArrow (B : Matrix (Fin n) (Fin n) ℤ) (source target : Fin n) : Prop :=
  target ≠ source ∧ B target source ≠ 0

private theorem matchingPairArrow_lift (B : Matrix (Fin n) (Fin n) ℤ)
    (diagonal : ∀ i, B i i ≠ 0) {source target : Fin n} (arrow : matchingPairArrow B source target) :
    Relation.TransGen (matchingIncidenceArrow B) (.inr source) (.inr target) :=
  (Relation.TransGen.single (show matchingIncidenceArrow B (.inr source) (.inl target) from arrow)).tail
    (show matchingIncidenceArrow B (.inl target) (.inr target) from ⟨rfl, diagonal target⟩)

private theorem matchingPairPath_lift (B : Matrix (Fin n) (Fin n) ℤ)
    (diagonal : ∀ i, B i i ≠ 0) {source target : Fin n}
    (path : Relation.TransGen (matchingPairArrow B) source target) :
    Relation.TransGen (matchingIncidenceArrow B) (.inr source) (.inr target) := by
  induction path with
  | single arrow => exact matchingPairArrow_lift B diagonal arrow
  | tail _ arrow lifted => exact lifted.trans (matchingPairArrow_lift B diagonal arrow)

/-- No compressed cycle can occur when the reversed incidence graph is acyclic.

Math Workspace anchor: h-38ee5e24aaa5e133 -/
theorem matchingPairArrow_acyclic (B : Matrix (Fin n) (Fin n) ℤ)
    (diagonal : ∀ i, B i i ≠ 0)
    (acyclic : ∀ c, ¬ Relation.TransGen (matchingIncidenceArrow B) c c) (i : Fin n) :
    ¬ Relation.TransGen (matchingPairArrow B) i i :=
  fun cycle => acyclic (.inr i) (matchingPairPath_lift B diagonal cycle)

private def matchingPredecessors (B : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => Relation.TransGen (matchingPairArrow B) j i

/-- The number of strict predecessors in the compressed graph is a topological rank. -/
def matchingPairRank (B : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : ℕ :=
  (matchingPredecessors B i).card

private theorem mem_matchingPredecessors (B : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    j ∈ matchingPredecessors B i ↔ Relation.TransGen (matchingPairArrow B) j i := by
  simp [matchingPredecessors]

/-- Math Workspace anchor: h-38ee5e24aaa5e133 -/
theorem matchingPairRank_lt (B : Matrix (Fin n) (Fin n) ℤ)
    (pair_acyclic : ∀ i, ¬ Relation.TransGen (matchingPairArrow B) i i)
    {source target : Fin n} (edge : matchingPairArrow B source target) :
    matchingPairRank B source < matchingPairRank B target := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro x hx
    exact (mem_matchingPredecessors B target x).mpr ((mem_matchingPredecessors B source x).mp hx |>.tail edge)
  · intro same
    have included := (mem_matchingPredecessors B target source).mpr (Relation.TransGen.single edge)
    rw [← same] at included
    exact pair_acyclic source ((mem_matchingPredecessors B source source).mp included)

/-- Math Workspace anchor: h-38ee5e24aaa5e133 -/
theorem matchingPairRank_lt_card (B : Matrix (Fin n) (Fin n) ℤ)
    (pair_acyclic : ∀ i, ¬ Relation.TransGen (matchingPairArrow B) i i) (i : Fin n) :
    matchingPairRank B i < n := by
  have proper : matchingPredecessors B i ⊂ Finset.univ := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.subset_univ _, ?_⟩
    intro equal
    have included : i ∈ matchingPredecessors B i := by rw [equal]; exact Finset.mem_univ i
    exact pair_acyclic i ((mem_matchingPredecessors B i i).mp included)
  simpa only [matchingPairRank, Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card proper

/-- Ordering the lexicographic keys gives a common order of paired upper and lower cells. -/
def matchingPairKey (B : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : ℕ ×ₗ Fin n :=
  toLex (matchingPairRank B i, i)

theorem matchingPairKey_injective (B : Matrix (Fin n) (Fin n) ℤ) :
    Function.Injective (matchingPairKey B) := by
  intro i j same
  exact congrArg (fun x => (ofLex x).2) same

/-- The nonzero off-diagonal entries are strictly triangular in this common order. -/
theorem matchingPairKey_lt (B : Matrix (Fin n) (Fin n) ℤ)
    (pair_acyclic : ∀ i, ¬ Relation.TransGen (matchingPairArrow B) i i)
    {source target : Fin n} (edge : matchingPairArrow B source target) :
    matchingPairKey B source < matchingPairKey B target :=
  Prod.Lex.left _ _ (matchingPairRank_lt B pair_acyclic edge)

/-- Acyclicity of the original reversed incidence graph supplies one common linear
order of the paired rows and columns, with all nonzero off-diagonal entries below the diagonal.

Math Workspace anchor: h-38ee5e24aaa5e133 -/
theorem acyclicMatchingBlock_common_triangular_order (B : Matrix (Fin n) (Fin n) ℤ)
    (diagonal : ∀ i, B i i ≠ 0)
    (acyclic : ∀ c, ¬ Relation.TransGen (matchingIncidenceArrow B) c c) :
    Function.Injective (matchingPairKey B) ∧
      ∀ i j, i ≠ j → B i j ≠ 0 → matchingPairKey B j < matchingPairKey B i := by
  refine ⟨matchingPairKey_injective B, ?_⟩
  intro i j different nonzero
  exact matchingPairKey_lt B (matchingPairArrow_acyclic B diagonal acyclic) ⟨different, nonzero⟩

private theorem matrix_pow_rank_bound (A : Matrix (Fin n) (Fin n) ℤ) (rank : Fin n → ℕ)
    (increases : ∀ i j, A i j ≠ 0 → rank j < rank i) (m : ℕ) :
    ∀ i j, (A ^ m) i j ≠ 0 → rank j + m ≤ rank i := by
  induction m with
  | zero =>
      intro i j nonzero
      by_cases equal : i = j
      · simp [equal]
      · exact (nonzero (by simp [equal])).elim
  | succ m previous =>
      intro i j nonzero
      have exists_factor : ∃ h, A i h * (A ^ m) h j ≠ 0 := by
        by_contra absent
        apply nonzero
        rw [pow_succ', Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro h _
        exact not_ne_iff.mp (fun factor => absent ⟨h, factor⟩)
      obtain ⟨h, product⟩ := exists_factor
      have first := increases i h (mul_ne_zero_iff.mp product).1
      have rest := previous h j (mul_ne_zero_iff.mp product).2
      omega

/-- A strictly rank-increasing matrix on n ranks has zero nth power.

Math Workspace anchor: h-38ee5e24aaa5e133 -/
theorem matrix_pow_zero_of_matching_rank (A : Matrix (Fin n) (Fin n) ℤ) (rank : Fin n → ℕ)
    (increases : ∀ i j, A i j ≠ 0 → rank j < rank i)
    (rank_bound : ∀ i, rank i < n) : A ^ n = 0 := by
  ext i j
  change (A ^ n) i j = 0
  by_contra nonzero
  have path_length := matrix_pow_rank_bound A rank increases n i j nonzero
  have bound := rank_bound i
  omega

/-- The diagonal made of the actual matched incidence units. -/
def matchingDiagonal (units : Fin n → ℤˣ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal fun i => (units i : ℤ)

/-- The diagonal inverse takes the inverse of each individual matched incidence.

Math Workspace anchor: h-38ee5e24aaa5e133 -/
def matchingDiagonalInverse (units : Fin n → ℤˣ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.diagonal fun i => ((units i)⁻¹ : ℤˣ)

private theorem matchingDiagonal_products (units : Fin n → ℤˣ) :
    matchingDiagonal units * matchingDiagonalInverse units = 1 ∧
    matchingDiagonalInverse units * matchingDiagonal units = 1 := by
  constructor <;> unfold matchingDiagonal matchingDiagonalInverse <;>
    rw [Matrix.diagonal_mul_diagonal]
  all_goals
    ext i j
    by_cases same : i = j
    · subst j
      simp [← Units.val_mul]
    · simp [same]

/-- The normalized off-diagonal term whose powers give the signed matching corrections.

Math Workspace anchor: h-38ee5e24aaa5e133 -/
def signedMatchingCorrection (B : Matrix (Fin n) (Fin n) ℤ) (units : Fin n → ℤˣ) :
    Matrix (Fin n) (Fin n) ℤ :=
  -(matchingDiagonalInverse units * (B - matchingDiagonal units))

private theorem correction_nonzero_pairArrow (B : Matrix (Fin n) (Fin n) ℤ) (units : Fin n → ℤˣ)
    (diagonal : ∀ i, B i i = (units i : ℤ)) {i j : Fin n}
    (nonzero : signedMatchingCorrection B units i j ≠ 0) : matchingPairArrow B j i := by
  have off_diagonal : (B - matchingDiagonal units) i j ≠ 0 := by
    intro zero
    apply nonzero
    change -((matchingDiagonalInverse units * (B - matchingDiagonal units)) i j) = 0
    unfold matchingDiagonalInverse
    rw [Matrix.diagonal_mul, zero, mul_zero, neg_zero]
  have unequal : i ≠ j := by
    intro same
    subst j
    exact off_diagonal (by simp [matchingDiagonal, diagonal])
  refine ⟨unequal, ?_⟩
  simpa [matchingDiagonal, Matrix.diagonal_apply, unequal] using off_diagonal

/-- The normalized signed term is nilpotent with exponent the number of matching pairs.

Math Workspace anchor: h-38ee5e24aaa5e133 -/
theorem acyclicMatchingCorrection_pow_zero (B : Matrix (Fin n) (Fin n) ℤ) (units : Fin n → ℤˣ)
    (diagonal : ∀ i, B i i = (units i : ℤ))
    (acyclic : ∀ c, ¬ Relation.TransGen (matchingIncidenceArrow B) c c) :
    signedMatchingCorrection B units ^ n = 0 := by
  have diagonal_nonzero (i : Fin n) : B i i ≠ 0 := by
    rw [diagonal]
    exact Units.ne_zero (units i)
  have pair_acyclic := matchingPairArrow_acyclic B diagonal_nonzero acyclic
  exact matrix_pow_zero_of_matching_rank (signedMatchingCorrection B units) (matchingPairRank B)
    (fun _ _ nonzero => matchingPairRank_lt B pair_acyclic (correction_nonzero_pairArrow B units diagonal nonzero))
    (matchingPairRank_lt_card B pair_acyclic)

/-- The finite geometric series in the normalized signed off-diagonal term, followed by
the diagonal inverse.

Math Workspace anchor: h-38ee5e24aaa5e133 -/
def matchingBlockFiniteInverse (B : Matrix (Fin n) (Fin n) ℤ) (units : Fin n → ℤˣ) :
    Matrix (Fin n) (Fin n) ℤ :=
  (∑ j ∈ Finset.range n, signedMatchingCorrection B units ^ j) * matchingDiagonalInverse units

/-- Acyclicity of the real reversed incidence graph makes the displayed finite series
an actual two-sided inverse of the integral matching block. This includes the empty block.

Math Workspace anchor: h-38ee5e24aaa5e133 -/
theorem acyclicMatchingBlock_inverse_products (B : Matrix (Fin n) (Fin n) ℤ) (units : Fin n → ℤˣ)
    (diagonal : ∀ i, B i i = (units i : ℤ))
    (acyclic : ∀ c, ¬ Relation.TransGen (matchingIncidenceArrow B) c c) :
    B * matchingBlockFiniteInverse B units = 1 ∧ matchingBlockFiniteInverse B units * B = 1 := by
  let D := matchingDiagonal units
  let Dinv := matchingDiagonalInverse units
  let X := signedMatchingCorrection B units
  let P := ∑ j ∈ Finset.range n, X ^ j
  have sides := matchingDiagonal_products units
  have vanishes : X ^ n = 0 := acyclicMatchingCorrection_pow_zero B units diagonal acyclic
  have left_series : (1 - X) * P = 1 := by
    change (1 - X) * (∑ j ∈ Finset.range n, X ^ j) = 1
    rw [mul_neg_geom_sum, vanishes, sub_zero]
  have right_series : P * (1 - X) = 1 := by
    change (∑ j ∈ Finset.range n, X ^ j) * (1 - X) = 1
    rw [geom_sum_mul_neg, vanishes, sub_zero]
  have factorization : B = D * (1 - X) := by
    change B = D * (1 - -(Dinv * (B - D)))
    rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, sides.1, one_mul, add_comm, sub_add_cancel]
  change B * (P * Dinv) = 1 ∧ (P * Dinv) * B = 1
  constructor
  · calc
      B * (P * Dinv) = D * (((1 - X) * P) * Dinv) := by rw [factorization]; simp only [mul_assoc]
      _ = 1 := by rw [left_series, one_mul, sides.1]
  · calc
      (P * Dinv) * B = P * ((Dinv * D) * (1 - X)) := by rw [factorization]; simp only [mul_assoc]
      _ = 1 := by rw [sides.2, one_mul, right_series]

end

end MathLibrary.Topology.DiscreteMorse
