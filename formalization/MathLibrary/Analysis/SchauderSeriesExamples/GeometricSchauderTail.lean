import MathLibrary.Analysis.FaberSchauder.FaberSchauderExpansion

namespace MathLibrary.Analysis

open Filter Set
open scoped BigOperators Topology

/-- Constant coefficients within each level and geometric decay across levels. -/
noncomputable def geometricSchauderCoeff (A r : ℝ) (j _ : ℕ) : ℝ := A * r^j

/-- The actual Faber–Schauder series with zero affine term and geometric coefficients. -/
noncomputable def geometricSchauderSeries (A r : ℝ) : ℝ → ℝ :=
  dyadicSeries 0 0 (geometricSchauderCoeff A r)

private theorem two_pow_mod_three (j : ℕ) :
    (2 : ℕ)^j % 3 = 1 ∨ (2 : ℕ)^j % 3 = 2 := by
  induction j with
  | zero => left; norm_num
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h
    · right
      norm_num [h]
    · left
      norm_num [h]

/-- In its containing cell, one third has local coordinate one third or two thirds. -/
theorem dyadic_cell_one_third (j : ℕ) :
    ∃ k < 2^j, dyadicCoord j k (1 / 3) = 1 / 3 ∨ dyadicCoord j k (1 / 3) = 2 / 3 := by
  let k := (2 : ℕ)^j / 3
  have hk : k < (2 : ℕ)^j := Nat.div_lt_self (by positivity) (by norm_num)
  have hCast : (2 : ℝ)^j = ((2 : ℕ)^j % 3 : ℕ) + 3 * (k : ℝ) := by
    have h := (Nat.mod_add_div ((2 : ℕ)^j) 3).symm
    exact_mod_cast h
  have hCoord : dyadicCoord j k (1 / 3) = (((2 : ℕ)^j % 3 : ℕ) : ℝ) / 3 := by
    rw [dyadicCoord, hCast]
    ring
  refine ⟨k, hk, ?_⟩
  rcases two_pow_mod_three j with h | h
  · left
    rw [hCoord, h, Nat.cast_one]
  · right
    rw [hCoord, h, Nat.cast_ofNat]

/-- Every geometric level has the same relative height at one third. -/
theorem dyadicLayer_geometric_one_third (A r : ℝ) (j : ℕ) :
    dyadicLayer (geometricSchauderCoeff A r) j (1 / 3) = (2 * A / 3) * r^j := by
  obtain ⟨k, hk, hThird | hThird⟩ := dyadic_cell_one_third j
  · have hUnit : dyadicCoord j k (1 / 3) ∈ Icc 0 1 := by rw [hThird]; norm_num
    have hHalf : dyadicCoord j k (1 / 3) ∈ Icc 0 (1 / 2) := by rw [hThird]; norm_num
    rw [dyadicLayer_on_cell _ hk hUnit, dyadicHat_left hHalf, hThird, geometricSchauderCoeff]
    ring
  · have hUnit : dyadicCoord j k (1 / 3) ∈ Icc 0 1 := by rw [hThird]; norm_num
    have hHalf : dyadicCoord j k (1 / 3) ∈ Icc (1 / 2) 1 := by rw [hThird]; norm_num
    rw [dyadicLayer_on_cell _ hk hUnit, dyadicHat_right hHalf, hThird, geometricSchauderCoeff]
    ring

theorem dyadicMaxCoeff_geometric (A r : ℝ) (hA : 0 ≤ A) (hr : 0 ≤ r) (j : ℕ) :
    dyadicMaxCoeff (geometricSchauderCoeff A r) j = A * r^j := by
  obtain ⟨k, _, hEq⟩ := exists_dyadicMaxCoeff (geometricSchauderCoeff A r) j
  rw [hEq, geometricSchauderCoeff, abs_of_nonneg (mul_nonneg hA (pow_nonneg hr _))]

theorem geometricSchauderSeries_converges {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hr1 : r < 1) :
    ContinuousOn (geometricSchauderSeries A r) (Icc 0 1) ∧
      TendstoUniformlyOn (dyadicPartial 0 0 (geometricSchauderCoeff A r))
        (geometricSchauderSeries A r) atTop (Icc 0 1) ∧
      geometricSchauderSeries A r 0 = 0 ∧ geometricSchauderSeries A r 1 = 0 ∧
      ∀ j k, k < 2^j →
        dyadicMidpointCoeff (geometricSchauderSeries A r) j k = geometricSchauderCoeff A r j k := by
  apply dyadicSeries_of_summable
  exact ((summable_geometric_of_lt_one hr hr1).mul_left A).congr
    (fun j => (dyadicMaxCoeff_geometric A r hA hr j).symm)

private theorem geometricSchauder_error_eq_tsum {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hr1 : r < 1)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    geometricSchauderSeries A r x - dyadicLinearInterp (geometricSchauderSeries A r) n x =
      ∑' j : ℕ, dyadicLayer (geometricSchauderCoeff A r) (j + n) x := by
  let F := geometricSchauderSeries A r
  let c := geometricSchauderCoeff A r
  obtain ⟨_, _, hZero, hOne, hCoeff⟩ := geometricSchauderSeries_converges hA hr hr1
  have hInterp : dyadicLinearInterp F n x = dyadicPartial 0 0 c n x := by
    have hLayers (j : ℕ) : dyadicLayer (dyadicMidpointCoeff F) j x = dyadicLayer c j x := by
      unfold dyadicLayer
      apply Finset.sum_congr rfl
      intro k hk
      rw [hCoeff j k (Finset.mem_range.mp hk)]
    unfold dyadicLinearInterp dyadicPartial
    change dyadicBlend (geometricSchauderSeries A r 0) (geometricSchauderSeries A r 1) x + _ = _
    rw [hZero, hOne]
    simp_rw [hLayers]
  have hSum : Summable (fun j => dyadicLayer c j x) := by
    apply ((summable_geometric_of_lt_one hr hr1).mul_left A).of_norm_bounded
    intro j
    rw [Real.norm_eq_abs]
    exact (abs_dyadicLayer_le_maxCoeff c j hx).trans_eq (dyadicMaxCoeff_geometric A r hA hr j)
  rw [show geometricSchauderSeries A r = F from rfl, hInterp]
  change (dyadicBlend 0 0 x + ∑' j, dyadicLayer c j x) -
      (dyadicBlend 0 0 x + ∑ j ∈ Finset.range n, dyadicLayer c j x) = _
  rw [← hSum.sum_add_tsum_nat_add n]
  ring

/-- The upper bound on the uniform geometric-series interpolation tail.

Math Workspace anchor: h-f39559d90a293edd
-/
theorem geometricSchauder_tail_bound {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hr1 : r < 1) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    |geometricSchauderSeries A r x - dyadicLinearInterp (geometricSchauderSeries A r) n x| ≤
      A * r^n / (1 - r) := by
  rw [geometricSchauder_error_eq_tsum hA hr hr1 n hx, ← Real.norm_eq_abs]
  let U := fun j : ℕ => dyadicLayer (geometricSchauderCoeff A r) (j + n) x
  have hBound (j : ℕ) : ‖U j‖ ≤ (A * r^n) * r^j := by
    rw [Real.norm_eq_abs]
    change |dyadicLayer (geometricSchauderCoeff A r) (j + n) x| ≤ _
    rw [show A * r^n * r^j = A * r^(j + n) by rw [pow_add]; ring]
    exact (abs_dyadicLayer_le_maxCoeff _ _ hx).trans_eq (dyadicMaxCoeff_geometric A r hA hr _)
  have hS := (summable_geometric_of_lt_one hr hr1).mul_left (A * r^n)
  have hNorm : Summable (fun j => ‖U j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hBound hS
  refine ((norm_tsum_le_tsum_norm hNorm).trans (hNorm.tsum_le_tsum hBound hS)).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr1, div_eq_mul_inv]

/-- The exact signed interpolation tail at one third.

Math Workspace anchor: h-f39559d90a293edd
-/
theorem geometricSchauder_tail_exact_one_third {A r : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hr1 : r < 1)
    (n : ℕ) :
    geometricSchauderSeries A r (1 / 3) -
      dyadicLinearInterp (geometricSchauderSeries A r) n (1 / 3) = 2 * A * r^n / (3 * (1 - r)) := by
  have hx : (1 / 3 : ℝ) ∈ Icc 0 1 := by norm_num
  rw [geometricSchauder_error_eq_tsum hA hr hr1 n hx]
  have hTerm (j : ℕ) :
      dyadicLayer (geometricSchauderCoeff A r) (j + n) (1 / 3) = (2 * A / 3 * r^n) * r^j := by
    rw [dyadicLayer_geometric_one_third, pow_add]
    ring
  simp_rw [hTerm]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr1, ← div_div]
  ring

theorem geometricSchauder_tail_ratio_one_third {A r : ℝ} (hA : 0 < A) (hr : 0 < r) (hr1 : r < 1)
    (n : ℕ) :
    |geometricSchauderSeries A r (1 / 3) -
      dyadicLinearInterp (geometricSchauderSeries A r) n (1 / 3)| / r^n =
        2 * A / (3 * (1 - r)) := by
  have hDenom : 0 < 3 * (1 - r) := mul_pos (by norm_num) (sub_pos.mpr hr1)
  rw [geometricSchauder_tail_exact_one_third hA.le hr.le hr1,
    abs_of_nonneg (div_nonneg (by positivity : 0 ≤ 2 * A * r^n) hDenom.le)]
  field_simp [hr.ne', (sub_pos.mpr hr1).ne']

/-- No smaller common geometric rate can bound this interpolation error.

Math Workspace anchor: h-f39559d90a293edd
-/
theorem geometricSchauder_no_faster_uniform_rate {A r s : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hr1 : r < 1) (hs : 0 ≤ s) (hsr : s < r) :
    ¬ ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) 1,
      |geometricSchauderSeries A r x - dyadicLinearInterp (geometricSchauderSeries A r) n x| ≤
        C * s^n := by
  rintro ⟨C, hUpper⟩
  have hx : (1 / 3 : ℝ) ∈ Icc 0 1 := by norm_num
  have hComp (n : ℕ) : 2 * A / (3 * (1 - r)) ≤ C * (s / r)^n := by
    rw [← geometricSchauder_tail_ratio_one_third hA hr hr1 n, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hUpper n _ hx) (pow_nonneg hr.le n)
  have hLimit : Tendsto (fun n : ℕ => C * (s / r)^n) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs hr.le) ((div_lt_one hr).2 hsr)
    simpa only [mul_zero] using h.const_mul C
  have hPos : 0 < 2 * A / (3 * (1 - r)) :=
    div_pos (mul_pos (by norm_num) hA) (mul_pos (by norm_num) (sub_pos.mpr hr1))
  exact hPos.not_ge (ge_of_tendsto hLimit (Eventually.of_forall hComp))

end MathLibrary.Analysis
