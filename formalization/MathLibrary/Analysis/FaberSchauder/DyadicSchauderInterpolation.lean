import MathLibrary.Analysis.FaberSchauder.DyadicSchauderGeometry

namespace MathLibrary.Analysis

open Set
open scoped BigOperators

private theorem dyadic_on_cell_of_formula {F : ℝ → ℝ} {j k : ℕ} {v w : ℝ}
    (h : ∀ y, dyadicCoord j k y ∈ Icc 0 1 → F y = dyadicBlend v w (dyadicCoord j k y))
    {x : ℝ} (hx : dyadicCoord j k x ∈ Icc 0 1) :
    F x = dyadicBlend (F (dyadicNode j k)) (F (dyadicNode j (k + 1))) (dyadicCoord j k x) := by
  have hLeft : dyadicCoord j k (dyadicNode j k) = 0 := by rw [dyadicCoord_node, sub_self]
  have hRight : dyadicCoord j k (dyadicNode j (k + 1)) = 1 := by
    rw [dyadicCoord_node]
    simp
  have hv := h _ (by rw [hLeft]; exact ⟨le_rfl, zero_le_one⟩)
  have hw := h _ (by rw [hRight]; exact ⟨zero_le_one, le_rfl⟩)
  rw [hLeft, dyadicBlend_zero] at hv
  rw [hRight, dyadicBlend_one] at hw
  rw [hv, hw]
  exact h _ hx

/-- Arbitrary finite hat sums are affine between adjacent grid nodes at that level. -/
theorem dyadicPartial_on_cell (v w : ℝ) (c : ℕ → ℕ → ℝ) {j k : ℕ}
    (hk : k < 2 ^ j) {x : ℝ} (hx : dyadicCoord j k x ∈ Icc 0 1) :
    dyadicPartial v w c j x =
      dyadicBlend (dyadicPartial v w c j (dyadicNode j k))
        (dyadicPartial v w c j (dyadicNode j (k + 1))) (dyadicCoord j k x) := by
  induction j generalizing k x with
  | zero =>
    have hk' : k < 1 := by simpa using hk
    have hzero : k = 0 := by omega
    subst k
    have hn : dyadicNode 0 1 = 1 := by norm_num [dyadicNode]
    simp [dyadicPartial, dyadicCoord, hn]
  | succ j ih =>
    obtain ⟨i, hIndex⟩ : ∃ i : ℕ, k = 2 * i ∨ k = 2 * i + 1 := ⟨k / 2, by omega⟩
    have hi : i < 2 ^ j := by
      rw [pow_succ] at hk
      omega
    let L := dyadicPartial v w c j (dyadicNode j i)
    let R := dyadicPartial v w c j (dyadicNode j (i + 1))
    let M := dyadicBlend L R (1 / 2) + c j i
    have hParent {y : ℝ} (hy : dyadicCoord j i y ∈ Icc 0 1) :
        dyadicPartial v w c j y = dyadicBlend L R (dyadicCoord j i y) :=
      ih hi hy
    rcases hIndex with rfl | rfl
    · apply dyadic_on_cell_of_formula (v := L) (w := M) _ hx
      intro y hy
      rw [dyadicCoord_succ_even] at hy ⊢
      have hHalf : dyadicCoord j i y ∈ Icc 0 (1 / 2) :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hFull : dyadicCoord j i y ∈ Icc 0 1 :=
        ⟨hHalf.1, by linarith [hHalf.2]⟩
      rw [dyadicPartial_succ, hParent hFull, dyadicLayer_on_cell c hi hFull,
        dyadicHat_left hHalf]
      dsimp [M, dyadicBlend]
      ring
    · apply dyadic_on_cell_of_formula (v := M) (w := R) _ hx
      intro y hy
      rw [dyadicCoord_succ_odd] at hy ⊢
      have hHalf : dyadicCoord j i y ∈ Icc (1 / 2) 1 :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hFull : dyadicCoord j i y ∈ Icc 0 1 :=
        ⟨by linarith [hHalf.1], hHalf.2⟩
      rw [dyadicPartial_succ, hParent hFull, dyadicLayer_on_cell c hi hFull,
        dyadicHat_right hHalf]
      dsimp [M, dyadicBlend]
      ring

theorem dyadicCoord_midpoint (j k : ℕ) :
    dyadicCoord j k (dyadicNode (j + 1) (2 * k + 1)) = 1 / 2 := by
  have h := dyadicCoord_succ_odd j k (dyadicNode (j + 1) (2 * k + 1))
  rw [dyadicCoord_node, sub_self] at h
  linarith

theorem dyadicLayer_at_midpoint (c : ℕ → ℕ → ℝ) {j k : ℕ} (hk : k < 2 ^ j) :
    dyadicLayer c j (dyadicNode (j + 1) (2 * k + 1)) = c j k := by
  have h := dyadicCoord_midpoint j k
  have hUnit : dyadicCoord j k (dyadicNode (j + 1) (2 * k + 1)) ∈ Icc 0 1 := by
    rw [h]
    norm_num
  have hHalf : dyadicCoord j k (dyadicNode (j + 1) (2 * k + 1)) ∈ Icc 0 (1 / 2) := by
    rw [h]
    norm_num
  rw [dyadicLayer_on_cell c hk hUnit, dyadicHat_left hHalf, h]
  ring

/-- The measured midpoint gap against the line through the cell endpoints. -/
noncomputable def dyadicMidpointCoeff (f : ℝ → ℝ) (j k : ℕ) : ℝ :=
  f (dyadicNode (j + 1) (2 * k + 1)) -
    (f (dyadicNode j k) + f (dyadicNode j (k + 1))) / 2

/-- The piecewise affine interpolant on the dyadic grid of order `j`. -/
noncomputable def dyadicLinearInterp (f : ℝ → ℝ) (j : ℕ) : ℝ → ℝ :=
  dyadicPartial (f 0) (f 1) (dyadicMidpointCoeff f) j

theorem dyadicLinearInterp_node (f : ℝ → ℝ) (j k : ℕ) (hk : k ≤ 2 ^ j) :
    dyadicLinearInterp f j (dyadicNode j k) = f (dyadicNode j k) := by
  induction j generalizing k with
  | zero =>
    have hk' : k ≤ 1 := by simpa using hk
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp [dyadicLinearInterp, dyadicPartial]
    · have h : dyadicNode 0 1 = 1 := by norm_num [dyadicNode]
      simp [dyadicLinearInterp, dyadicPartial, h]
  | succ j ih =>
    obtain ⟨i, hIndex⟩ : ∃ i : ℕ, k = 2 * i ∨ k = 2 * i + 1 := ⟨k / 2, by omega⟩
    rw [pow_succ] at hk
    rcases hIndex with rfl | rfl
    · have hi : i ≤ 2 ^ j := by omega
      rw [dyadicNode_succ_even, dyadicLinearInterp, dyadicPartial_succ,
        dyadicLayer_node_eq_zero _ le_rfl, add_zero]
      exact ih i hi
    · have hi : i < 2 ^ j := by omega
      have hA : dyadicPartial (f 0) (f 1) (dyadicMidpointCoeff f) j (dyadicNode j i) =
          f (dyadicNode j i) := ih i hi.le
      have hB : dyadicPartial (f 0) (f 1) (dyadicMidpointCoeff f) j (dyadicNode j (i + 1)) =
          f (dyadicNode j (i + 1)) := ih (i + 1) hi
      have h := dyadicCoord_midpoint j i
      have hUnit : dyadicCoord j i (dyadicNode (j + 1) (2 * i + 1)) ∈ Icc 0 1 := by
        rw [h]
        norm_num
      rw [dyadicLinearInterp, dyadicPartial_succ, dyadicPartial_on_cell _ _ _ hi hUnit,
        hA, hB, dyadicLayer_at_midpoint _ hi, h]
      unfold dyadicBlend dyadicMidpointCoeff
      ring

theorem dyadicLinearInterp_on_cell (f : ℝ → ℝ) {j k : ℕ} (hk : k < 2 ^ j)
    {x : ℝ} (hx : x ∈ Icc (dyadicNode j k) (dyadicNode j (k + 1))) :
    dyadicLinearInterp f j x =
      dyadicBlend (f (dyadicNode j k)) (f (dyadicNode j (k + 1))) (dyadicCoord j k x) := by
  have hA := dyadicLinearInterp_node f j k hk.le
  have hB := dyadicLinearInterp_node f j (k + 1) hk
  rw [dyadicLinearInterp,
    dyadicPartial_on_cell _ _ _ hk ((dyadicCoord_mem_iff j k x).2 hx)]
  change dyadicBlend (dyadicLinearInterp f j (dyadicNode j k))
    (dyadicLinearInterp f j (dyadicNode j (k + 1))) (dyadicCoord j k x) = _
  rw [hA, hB]

/-- Math Workspace anchor: h-97375f513f9f9ed5
-/
theorem dyadicLinearInterp_succ_sub (f : ℝ → ℝ) (j : ℕ) (x : ℝ) :
    dyadicLinearInterp f (j + 1) x - dyadicLinearInterp f j x =
      dyadicLayer (dyadicMidpointCoeff f) j x := by
  rw [dyadicLinearInterp, dyadicPartial_succ]
  change dyadicLinearInterp f j x + _ - dyadicLinearInterp f j x = _
  ring

theorem exists_dyadic_cell_coord (j : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ k < 2 ^ j, dyadicCoord j k x ∈ Icc 0 1 := by
  by_cases hEnd : x = 1
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 ^ j = k + 1 := by
      have hp : 0 < (2 : ℕ)^j := by positivity
      exact ⟨2 ^ j - 1, by omega⟩
    have hNode : dyadicNode j (k + 1) = 1 := by rw [← hk, dyadicNode_full]
    refine ⟨k, by omega, ?_⟩
    have hCoord : dyadicCoord j k x = 1 := by
      rw [hEnd.trans hNode.symm, dyadicCoord_node]
      simp
    rw [hCoord]
    exact ⟨zero_le_one, le_rfl⟩
  · let z : ℝ := 2 ^ j * x
    have hz : 0 ≤ z := mul_nonneg (by positivity) hx.1
    have hzlt : z < (2 : ℝ) ^ j := by
      dsimp [z]
      simpa using mul_lt_mul_of_pos_left (lt_of_le_of_ne hx.2 hEnd) (by positivity : 0 < (2 : ℝ)^j)
    let k := ⌊z⌋₊
    refine ⟨k, (Nat.floor_lt hz).2 (by exact_mod_cast hzlt), ?_⟩
    change 0 ≤ z - (k : ℝ) ∧ z - (k : ℝ) ≤ 1
    refine ⟨sub_nonneg.mpr (Nat.floor_le hz), ?_⟩
    have h := Nat.lt_floor_add_one z
    change z < (k : ℝ) + 1 at h
    linarith

end MathLibrary.Analysis
