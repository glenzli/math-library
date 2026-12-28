import MathLibrary.Analysis.FaberSchauder.DyadicSchauderInterpolation
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace MathLibrary.Analysis

open Filter Set
open scoped BigOperators NNReal Topology

theorem dyadicNode_mem_unit (j k : ℕ) (hk : k ≤ 2 ^ j) : dyadicNode j k ∈ Icc 0 1 := by
  have hp : 0 < (2 : ℝ)^j := by positivity
  have hk' : (k : ℝ) ≤ (2 : ℝ)^j := by exact_mod_cast hk
  exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_iff₀ hp).2 (by simpa using hk')⟩

theorem dyadicNode_width (j k : ℕ) :
    dyadicNode j (k + 1) - dyadicNode j k = (1 / 2 : ℝ)^j := by
  simp only [dyadicNode, Nat.cast_add, Nat.cast_one, add_div, div_pow, one_pow]
  ring

private theorem abs_dyadicBlend_sub_le {v w t z d : ℝ} (ht : t ∈ Icc 0 1)
    (hv : |v - z| ≤ d) (hw : |w - z| ≤ d) : |dyadicBlend v w t - z| ≤ d := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  rw [show dyadicBlend v w t - z = (1 - t) * (v - z) + t * (w - z) by
    unfold dyadicBlend
    ring]
  calc
    |(1 - t) * (v - z) + t * (w - z)| ≤ |(1 - t) * (v - z)| + |t * (w - z)| :=
      abs_add_le _ _
    _ = (1 - t) * |v - z| + t * |w - z| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht', abs_of_nonneg ht.1]
    _ ≤ (1 - t) * d + t * d :=
      add_le_add (mul_le_mul_of_nonneg_left hv ht') (mul_le_mul_of_nonneg_left hw ht.1)
    _ = d := by ring

/-- Every continuous function on the unit interval is the uniform limit of its
actual dyadic interpolants, with no summability requirement on the layer norms.

Math Workspace anchor: h-97375f513f9f9ed5
-/
theorem tendstoUniformlyOn_dyadicLinearInterp {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    TendstoUniformlyOn (dyadicLinearInterp f) f atTop (Icc 0 1) := by
  have hUC := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hf)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hClose⟩ := hUC (ε / 2) (by positivity)
  have hPow : Tendsto (fun j : ℕ => (1 / 2 : ℝ)^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [(tendsto_order.1 hPow).2 δ hδ] with j hj x hx
  obtain ⟨k, hk, ht⟩ := exists_dyadic_cell_coord j hx
  have hCell := (dyadicCoord_mem_iff j k x).1 ht
  have hLeft : dist (dyadicNode j k) x ≤ (1 / 2 : ℝ)^j := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hCell.1), ← dyadicNode_width j k]
    linarith [hCell.2]
  have hRight : dist (dyadicNode j (k + 1)) x ≤ (1 / 2 : ℝ)^j := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hCell.2), ← dyadicNode_width j k]
    linarith [hCell.1]
  have hL := hClose _ (dyadicNode_mem_unit j k hk.le) x hx (hLeft.trans_lt hj)
  have hR := hClose _ (dyadicNode_mem_unit j (k + 1) hk) x hx (hRight.trans_lt hj)
  rw [Real.dist_eq] at hL hR
  rw [dist_comm, Real.dist_eq, dyadicLinearInterp_on_cell f hk hCell]
  exact (abs_dyadicBlend_sub_le ht hL.le hR.le).trans_lt (by linarith)

/-- The maximum absolute coefficient at a single dyadic level. -/
noncomputable def dyadicMaxCoeff (c : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  ((Finset.range (2^j)).sup (fun k => ‖c j k‖₊) : ℝ≥0)

theorem abs_le_dyadicMaxCoeff (c : ℕ → ℕ → ℝ) {j k : ℕ} (hk : k < 2 ^ j) :
    |c j k| ≤ dyadicMaxCoeff c j := by
  have h : ‖c j k‖₊ ≤ (Finset.range (2^j)).sup (fun i => ‖c j i‖₊) :=
    Finset.le_sup (f := fun i => ‖c j i‖₊) (Finset.mem_range.mpr hk)
  simpa only [dyadicMaxCoeff, Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr h)

theorem exists_dyadicMaxCoeff (c : ℕ → ℕ → ℝ) (j : ℕ) :
    ∃ k < 2 ^ j, dyadicMaxCoeff c j = |c j k| := by
  have h : (Finset.range ((2 : ℕ)^j)).Nonempty := ⟨0, Finset.mem_range.mpr (by positivity)⟩
  obtain ⟨k, hk, hEq⟩ := Finset.exists_mem_eq_sup _ h (fun i => ‖c j i‖₊)
  exact ⟨k, Finset.mem_range.mp hk, by
    simpa only [dyadicMaxCoeff, Real.norm_eq_abs] using congrArg ((↑) : ℝ≥0 → ℝ) hEq⟩

theorem abs_dyadicLayer_le_maxCoeff (c : ℕ → ℕ → ℝ) (j : ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) :
    |dyadicLayer c j x| ≤ dyadicMaxCoeff c j := by
  obtain ⟨k, hk, ht⟩ := exists_dyadic_cell_coord j hx
  have hHat := dyadicHat_mem_unit j k x
  rw [dyadicLayer_on_cell c hk ht, abs_mul, abs_of_nonneg hHat.1]
  calc
    |c j k| * dyadicHat j k x ≤ |c j k| * 1 :=
      mul_le_mul_of_nonneg_left hHat.2 (abs_nonneg _)
    _ ≤ dyadicMaxCoeff c j := by rw [mul_one]; exact abs_le_dyadicMaxCoeff c hk

/-- The layer norm is its largest absolute coefficient, attained at a midpoint.

Math Workspace anchor: h-97375f513f9f9ed5
-/
theorem isGreatest_abs_dyadicLayer (c : ℕ → ℕ → ℝ) (j : ℕ) :
    IsGreatest ((fun x => |dyadicLayer c j x|) '' Icc 0 1) (dyadicMaxCoeff c j) := by
  obtain ⟨k, hk, hMax⟩ := exists_dyadicMaxCoeff c j
  have hi : 2 * k + 1 ≤ (2 : ℕ)^(j + 1) := by rw [pow_succ]; omega
  refine ⟨⟨dyadicNode (j + 1) (2 * k + 1), dyadicNode_mem_unit _ _ hi, ?_⟩, ?_⟩
  · change |dyadicLayer c j (dyadicNode (j + 1) (2 * k + 1))| = dyadicMaxCoeff c j
    rw [dyadicLayer_at_midpoint c hk, hMax]
  · rintro _ ⟨x, hx, rfl⟩
    exact abs_dyadicLayer_le_maxCoeff c j hx

private theorem dyadicPartial_add (v w : ℝ) (c : ℕ → ℕ → ℝ) (n N : ℕ) (x : ℝ) :
    dyadicPartial v w c (n + N) x =
      dyadicPartial v w c n x + ∑ i ∈ Finset.range N, dyadicLayer c (i + n) x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show n + N.succ = n + N + 1 by omega, dyadicPartial_succ, ih, Finset.sum_range_succ,
      add_assoc, Nat.add_comm n N]

/-- Exact tail estimate under summability of the norms from the chosen level.

Math Workspace anchor: h-97375f513f9f9ed5
-/
theorem abs_sub_dyadicLinearInterp_le_tail {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (n : ℕ) (hn : Summable fun i : ℕ => dyadicMaxCoeff (dyadicMidpointCoeff f) (i + n))
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    |f x - dyadicLinearInterp f n x| ≤ ∑' i : ℕ, dyadicMaxCoeff (dyadicMidpointCoeff f) (i + n) := by
  let U : ℕ → ℝ := fun i => dyadicLayer (dyadicMidpointCoeff f) (i + n) x
  have hNorm (i : ℕ) : ‖U i‖ ≤ dyadicMaxCoeff (dyadicMidpointCoeff f) (i + n) := by
    rw [Real.norm_eq_abs]
    exact abs_dyadicLayer_le_maxCoeff _ _ hx
  have hSum : Summable U := hn.of_norm_bounded hNorm
  have hLim := (tendstoUniformlyOn_dyadicLinearInterp hf).tendsto_at hx
  have hFns : Tendsto (fun N => dyadicLinearInterp f (N + n) x) atTop (𝓝 (f x)) :=
    hLim.comp (tendsto_add_atTop_nat n)
  have hTail :
      Tendsto (fun N => dyadicLinearInterp f n x + ∑ i ∈ Finset.range N, U i)
        atTop (𝓝 (dyadicLinearInterp f n x + ∑' i, U i)) :=
    tendsto_const_nhds.add hSum.hasSum.tendsto_sum_nat
  have hFun (N : ℕ) : dyadicLinearInterp f n x + ∑ i ∈ Finset.range N, U i =
      dyadicLinearInterp f (N + n) x := by
    rw [Nat.add_comm N n]
    exact (dyadicPartial_add _ _ _ n N x).symm
  have hAt := tendsto_nhds_unique hFns (hTail.congr hFun)
  rw [hAt, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hSumNorm : Summable (fun i => ‖U i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hNorm hn
  exact (norm_tsum_le_tsum_norm hSumNorm).trans (hSumNorm.tsum_le_tsum hNorm hn)

private theorem dyadicPartial_limit_node {v w : ℝ} {c : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
    (h : TendstoUniformlyOn (dyadicPartial v w c) f atTop (Icc 0 1))
    {j k : ℕ} (hk : k ≤ 2 ^ j) :
    f (dyadicNode j k) = dyadicPartial v w c j (dyadicNode j k) := by
  apply tendsto_nhds_unique (h.tendsto_at (dyadicNode_mem_unit j k hk))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  exact (dyadicPartial_node_stable v w c hn k).symm

/-- Endpoint and coefficient recovery from any uniformly convergent hat expansion.

Math Workspace anchor: h-97375f513f9f9ed5
-/
theorem dyadicExpansion_recover {v w : ℝ} {c : ℕ → ℕ → ℝ} {f : ℝ → ℝ}
    (h : TendstoUniformlyOn (dyadicPartial v w c) f atTop (Icc 0 1)) :
    f 0 = v ∧ f 1 = w ∧ ∀ j k, k < 2 ^ j → dyadicMidpointCoeff f j k = c j k := by
  refine ⟨?_, ?_, ?_⟩
  · have hz := dyadicPartial_limit_node h (j := 0) (k := 0) (by simp)
    simpa [dyadicPartial] using hz
  · have ho := dyadicPartial_limit_node h (j := 0) (k := 2^0) le_rfl
    rw [dyadicNode_full] at ho
    simpa [dyadicPartial] using ho
  · intro j k hk
    have hi : 2 * k + 1 ≤ (2 : ℕ)^(j + 1) := by rw [pow_succ]; omega
    have hMid := dyadicPartial_limit_node h hi
    have hL := dyadicPartial_limit_node h hk.le
    have hR := dyadicPartial_limit_node h (show k + 1 ≤ (2 : ℕ)^j from hk)
    have hCoord := dyadicCoord_midpoint j k
    have hUnit : dyadicCoord j k (dyadicNode (j + 1) (2 * k + 1)) ∈ Icc 0 1 := by
      rw [hCoord]
      norm_num
    rw [dyadicMidpointCoeff, hMid, hL, hR, dyadicPartial_succ,
      dyadicPartial_on_cell v w c hk hUnit, dyadicLayer_at_midpoint c hk, hCoord]
    unfold dyadicBlend
    ring

/-- The infinite hat series with an affine endpoint term. -/
noncomputable def dyadicSeries (v w : ℝ) (c : ℕ → ℕ → ℝ) (x : ℝ) : ℝ :=
  dyadicBlend v w x + ∑' j : ℕ, dyadicLayer c j x

/-- Summable coefficient maxima define a continuous function with the prescribed
affine term and exactly the prescribed coefficient at every valid cell.

Math Workspace anchor: h-97375f513f9f9ed5
-/
theorem dyadicSeries_of_summable (v w : ℝ) (c : ℕ → ℕ → ℝ)
    (h : Summable (dyadicMaxCoeff c)) :
    ContinuousOn (dyadicSeries v w c) (Icc 0 1) ∧
      TendstoUniformlyOn (dyadicPartial v w c) (dyadicSeries v w c) atTop (Icc 0 1) ∧
      dyadicSeries v w c 0 = v ∧ dyadicSeries v w c 1 = w ∧
      ∀ j k, k < 2 ^ j → dyadicMidpointCoeff (dyadicSeries v w c) j k = c j k := by
  have hBound (j : ℕ) (x : ℝ) (hx : x ∈ Icc 0 1) : ‖dyadicLayer c j x‖ ≤ dyadicMaxCoeff c j := by
    rw [Real.norm_eq_abs]
    exact abs_dyadicLayer_le_maxCoeff c j hx
  have hSeries := tendstoUniformlyOn_tsum_nat h hBound
  have hUniform :
      TendstoUniformlyOn (dyadicPartial v w c) (dyadicSeries v w c) atTop (Icc 0 1) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hSeries ε hε] with N hN x hx
    rw [dyadicSeries, dyadicPartial, Real.dist_eq, add_sub_add_left_eq_sub]
    simpa only [Real.dist_eq] using hN x hx
  exact ⟨hUniform.continuousOn (Frequently.of_forall fun n => (continuous_dyadicPartial v w c n).continuousOn),
    hUniform, dyadicExpansion_recover hUniform⟩

end MathLibrary.Analysis
