import MathLibrary.Topology.PersistenceReduction.BoundaryPivots
import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Existence of a degree-preserving column reduction
-/

open Matrix

namespace MathLibrary.Topology.Persistence

variable {K : Type*} [Field K] {n : ℕ}

/-- Subtract a multiple of one column from another. -/
def subtract_column (R : Matrix (Fin n) (Fin n) K) (j k : Fin n) (a : K) :
    Matrix (Fin n) (Fin n) K :=
  R.updateCol j ((fun i => R i j) - a • fun i => R i k)

/-- A finite reduction recorded as legal cancellations of matching pivots
by earlier columns, starting at the original matrix. The first index
is the last target column, so target columns are processed in order.

Math Workspace anchor: h-180eff2aa5281ae8 -/
inductive ColumnReductionTrace (D : Matrix (Fin n) (Fin n) K) :
    ℕ → Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) K → Prop
  | start : ColumnReductionTrace D 0 1 D
  | cancel {P R : Matrix (Fin n) (Fin n) K} {j k p : Fin n} {last : ℕ}
      (ordered : last ≤ j.val) (earlier : k < j)
      (leading_j : LeadingAt (fun i => R i j) p)
      (leading_k : LeadingAt (fun i => R i k) p)
      (history : ColumnReductionTrace D last P R) :
      ColumnReductionTrace D j.val
        (subtract_column P j k (R p j / R p k))
        (subtract_column R j k (R p j / R p k))

/-- The invariant maintained while reducing columns in their given order. -/
structure ColumnReductionState (D : Matrix (Fin n) (Fin n) K) (degree : Fin n → ℕ) where
  basis : Matrix (Fin n) (Fin n) K
  reduced : Matrix (Fin n) (Fin n) K
  formula : reduced = D * basis
  diag : ∀ i, basis i i = 1
  upper : ∀ i j, j < i → basis i j = 0
  basis_degree : ∀ i j, basis i j ≠ 0 → degree i = degree j
  reduced_degree : ∀ i j, reduced i j ≠ 0 → degree j = degree i + 1
  lastColumn : ℕ
  history : ColumnReductionTrace D lastColumn basis reduced

/-- The first `m` columns have pairwise distinct leading rows whenever
they are nonzero.

Math Workspace anchor: h-180eff2aa5281ae8 -/
def ReducedPrefix (R : Matrix (Fin n) (Fin n) K) (m : ℕ) : Prop :=
  ∀ ⦃j k p : Fin n⦄, j.val < m → k.val < m →
    LeadingAt (fun r => R r j) p → LeadingAt (fun r => R r k) p → j = k

private theorem mul_subtract_column (D P : Matrix (Fin n) (Fin n) K) (j k : Fin n) (a : K) :
    D * subtract_column P j k a = subtract_column (D * P) j k a := by
  simp only [subtract_column, Matrix.mul_updateCol, Matrix.mulVec_sub, Matrix.mulVec_smul]
  rfl

private theorem subtract_column_entry (R : Matrix (Fin n) (Fin n) K) (j k i : Fin n) (a : K) :
    subtract_column R j k a i j = R i j - a * R i k := by
  simp [subtract_column]

private theorem subtract_column_other (R : Matrix (Fin n) (Fin n) K) (j k l i : Fin n)
    (a : K) (h : l ≠ j) : subtract_column R j k a i l = R i l := by
  simp [subtract_column, h]

private def subtract_earlier_column {D : Matrix (Fin n) (Fin n) K} {degree : Fin n → ℕ}
    (s : ColumnReductionState D degree) (j k p : Fin n) (hk : k < j)
    (ordered : s.lastColumn ≤ j.val)
    (hjlead : LeadingAt (fun i => s.reduced i j) p)
    (hklead : LeadingAt (fun i => s.reduced i k) p) : ColumnReductionState D degree := by
  let a := s.reduced p j / s.reduced p k
  have same_degree := (s.reduced_degree p k hklead.1).trans (s.reduced_degree p j hjlead.1).symm
  exact
    { basis := subtract_column s.basis j k a
      reduced := subtract_column s.reduced j k a
      formula := by rw [s.formula, mul_subtract_column]
      diag i := by
        by_cases h : i = j
        · subst i
          rw [subtract_column_entry, s.diag, s.upper _ _ hk, mul_zero, sub_zero]
        · rw [subtract_column_other _ _ _ _ _ _ h, s.diag]
      upper i l hil := by
        by_cases h : l = j
        · subst l
          rw [subtract_column_entry, s.upper _ _ hil, s.upper _ _ (hk.trans hil),
            mul_zero, sub_zero]
        · rw [subtract_column_other _ _ _ _ _ _ h, s.upper _ _ hil]
      basis_degree i l h := by
        by_cases hj : l = j
        · subst l
          rw [subtract_column_entry] at h
          by_contra hdeg
          have hj0 : s.basis i j = 0 := by
            by_contra hjnz
            exact hdeg (s.basis_degree _ _ hjnz)
          have hk0 : s.basis i k = 0 := by
            by_contra hknz
            exact hdeg ((s.basis_degree _ _ hknz).trans same_degree)
          exact h (by simp [hj0, hk0])
        · exact s.basis_degree _ _ (by simpa [subtract_column_other _ _ _ _ _ _ hj] using h)
      reduced_degree i l h := by
        by_cases hj : l = j
        · subst l
          rw [subtract_column_entry] at h
          by_contra hdeg
          have hj0 : s.reduced i j = 0 := by
            by_contra hjnz
            exact hdeg (s.reduced_degree _ _ hjnz)
          have hk0 : s.reduced i k = 0 := by
            by_contra hknz
            exact hdeg (same_degree.symm.trans (s.reduced_degree _ _ hknz))
          exact h (by simp [hj0, hk0])
        · exact s.reduced_degree _ _ (by simpa [subtract_column_other _ _ _ _ _ _ hj] using h)
      lastColumn := j.val
      history := ColumnReductionTrace.cancel ordered hk hjlead hklead s.history }

private theorem subtract_column_keeps_prefix (R : Matrix (Fin n) (Fin n) K)
    (j k : Fin n) (a : K) (h : ReducedPrefix R j.val) :
    ReducedPrefix (subtract_column R j k a) j.val := by
  intro l m p hl hm hlead₁ hlead₂
  have hl_ne : l ≠ j := fun e => (ne_of_lt hl) (congrArg Fin.val e)
  have hm_ne : m ≠ j := fun e => (ne_of_lt hm) (congrArg Fin.val e)
  apply h hl hm
  · simpa only [subtract_column_other _ _ _ _ _ _ hl_ne] using hlead₁
  · simpa only [subtract_column_other _ _ _ _ _ _ hm_ne] using hlead₂

private theorem subtract_column_cancels_pivot (R : Matrix (Fin n) (Fin n) K)
    (j k p r : Fin n)
    (hj : LeadingAt (fun i => R i j) p) (hk : LeadingAt (fun i => R i k) p) (hr : p ≤ r) :
    subtract_column R j k (R p j / R p k) r j = 0 := by
  rw [subtract_column_entry]
  rcases eq_or_lt_of_le hr with h | h
  · subst r
    rw [div_mul_cancel₀ _ hk.1, sub_self]
  · have h₁ : R r j = 0 := hj.2 r h
    have h₂ : R r k = 0 := hk.2 r h
    rw [h₁, h₂, mul_zero, sub_zero]

private theorem extend_prefix (R : Matrix (Fin n) (Fin n) K) (j : Fin n)
    (initial : ReducedPrefix R j.val)
    (no_collision : ∀ k < j, ∀ p,
      LeadingAt (fun i => R i j) p → LeadingAt (fun i => R i k) p → False) :
    ReducedPrefix R (j.val + 1) := by
  intro a b p ha hb hlead_a hlead_b
  have haj : a ≤ j := Nat.le_of_lt_succ ha
  have hbj : b ≤ j := Nat.le_of_lt_succ hb
  rcases eq_or_lt_of_le haj with rfl | haj
  · rcases eq_or_lt_of_le hbj with rfl | hbj
    · rfl
    · exact (no_collision b hbj p hlead_a hlead_b).elim
  · rcases eq_or_lt_of_le hbj with rfl | hbj
    · exact (no_collision a haj p hlead_b hlead_a).elim
    · exact initial haj hbj hlead_a hlead_b

private theorem reduce_next_column {D : Matrix (Fin n) (Fin n) K} {degree : Fin n → ℕ}
    (j : Fin n) (bound : ℕ) :
    ∀ s : ColumnReductionState D degree,
      ReducedPrefix s.reduced j.val → s.lastColumn ≤ j.val →
      (∀ i : Fin n, bound ≤ i.val → s.reduced i j = 0) →
      ∃ t : ColumnReductionState D degree,
        ReducedPrefix t.reduced (j.val + 1) ∧ t.lastColumn ≤ j.val := by
  classical
  induction bound using Nat.strong_induction_on with
  | h bound ih =>
    intro s hs ordered hbound
    by_cases hzero : (fun i => s.reduced i j) = 0
    · refine ⟨s, extend_prefix s.reduced j hs ?_, ordered⟩
      intro k _ p hj _
      exact hj.1 (congrFun hzero p)
    · obtain ⟨p, hp⟩ := exists_leadingAt hzero
      by_cases hc : ∃ k : Fin n, k < j ∧ LeadingAt (fun i => s.reduced i k) p
      · obtain ⟨k, hk, hlead⟩ := hc
        have hpbound : p.val < bound := by
          by_contra h
          exact hp.1 (hbound p (le_of_not_gt h))
        let a := s.reduced p j / s.reduced p k
        let t := subtract_earlier_column s j k p hk ordered hp hlead
        apply ih p.val hpbound t
        · exact subtract_column_keeps_prefix s.reduced j k a hs
        · exact le_rfl
        · intro i hi
          exact subtract_column_cancels_pivot s.reduced j k p i hp hlead hi
      · refine ⟨s, extend_prefix s.reduced j hs ?_, ordered⟩
        intro k hk q hj hkq
        have hpq : p = q := leadingAt_unique hp hj
        exact hc ⟨k, hk, hpq.symm ▸ hkq⟩

/-- Successive column cancellations yield an upper-unitriangular,
degree-preserving reduction with pairwise distinct nonzero leading rows.

Math Workspace anchor: h-180eff2aa5281ae8 -/
theorem exists_graded_column_reduction (D : Matrix (Fin n) (Fin n) K) (degree : Fin n → ℕ)
    (boundary_degree : ∀ i j, D i j ≠ 0 → degree j = degree i + 1) :
    ∃ s : ColumnReductionState D degree, ReducedPrefix s.reduced n := by
  classical
  have all_prefixes : ∀ m ≤ n, ∃ s : ColumnReductionState D degree,
      ReducedPrefix s.reduced m ∧ s.lastColumn ≤ m := by
    intro m
    induction m with
    | zero =>
      intro _
      let s : ColumnReductionState D degree :=
        { basis := 1
          reduced := D
          formula := (mul_one D).symm
          diag := fun i => Matrix.one_apply_eq i
          upper := fun i j h => Matrix.one_apply_ne (ne_of_gt h)
          basis_degree := fun i j h => by
            by_contra hdeg
            have hij : i ≠ j := fun e => hdeg (congrArg degree e)
            exact h (Matrix.one_apply_ne hij)
          reduced_degree := boundary_degree
          lastColumn := 0
          history := ColumnReductionTrace.start }
      exact ⟨s, (fun _ _ _ _ => False.elim (by omega)), le_rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨s, hs, hs_order⟩ := ih (Nat.le_of_succ_le hm)
      let j : Fin n := ⟨m, Nat.lt_of_succ_le hm⟩
      obtain ⟨t, ht, ht_order⟩ :=
        reduce_next_column j n s hs hs_order (fun i hi => (not_le_of_gt i.isLt hi).elim)
      exact ⟨t, ht, ht_order.trans (Nat.le_succ m)⟩
  obtain ⟨s, hs, _⟩ := all_prefixes n le_rfl
  exact ⟨s, hs⟩

end MathLibrary.Topology.Persistence
