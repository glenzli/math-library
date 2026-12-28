import MathLibrary.Analysis.IntervalQuantileBounds.IntervalQuantile
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.NormNum

open Filter Set
open scoped Topology

namespace MathLibrary.Analysis

/-- The floor approximation on a grid with spacing `1/n`. -/
noncomputable def floorGridCDF (n : ℕ) (x : ℝ) : ℝ := (⌊(n : ℝ) * x⌋ : ℝ) / n

/-- A floor grid reaches a level precisely at or after the corresponding ceiling grid point. -/
theorem le_floorGridCDF_iff {n : ℕ} (hn : 0 < n) (p x : ℝ) :
    p ≤ floorGridCDF n x ↔ (⌈(n : ℝ) * p⌉ : ℝ) / n ≤ x := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [floorGridCDF, le_div_iff₀ hnR, div_le_iff₀ hnR, mul_comm p, mul_comm x]
  exact Int.ceil_le.symm.trans Int.le_floor

/-- The grid is a nondecreasing right-continuous probability map with both normalized endpoints. -/
theorem floorGridCDF_interval_data {n : ℕ} (hn : 0 < n) :
    Monotone (floorGridCDF n) ∧ MapsTo (floorGridCDF n) (Icc (0 : ℝ) 1) (Icc 0 1) ∧
      floorGridCDF n 0 = 0 ∧ floorGridCDF n 1 = 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ContinuousWithinAt (floorGridCDF n) (Icc x 1) x := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hMono : Monotone (floorGridCDF n) := by
    intro x y hxy
    apply div_le_div_of_nonneg_right _ hnR.le
    exact Int.cast_le.mpr (Int.floor_mono (mul_le_mul_of_nonneg_left hxy hnR.le))
  have hZero : floorGridCDF n 0 = 0 := by simp [floorGridCDF]
  have hOne : floorGridCDF n 1 = 1 := by simp [floorGridCDF, hnR.ne']
  refine ⟨hMono, ?_, hZero, hOne, ?_⟩
  · intro x hx
    exact ⟨hZero ▸ hMono hx.1, hOne ▸ hMono hx.2⟩
  · intro x _
    have hMul : Tendsto (fun y : ℝ => (n : ℝ) * y) (𝓝[Icc x 1] x) (𝓝[≥] ((n : ℝ) * x)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨((continuous_const.mul continuous_id).continuousAt (x := x)).tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Icc x 1) (a := x)] with y hy
      exact mul_le_mul_of_nonneg_left hy.1 hnR.le
    have hFloor := (tendsto_floor_right_pure_floor ((n : ℝ) * x)).comp hMul
    have hCast : Tendsto (fun k : ℤ => (k : ℝ) / n) (pure ⌊(n : ℝ) * x⌋)
        (𝓝 (floorGridCDF n x)) :=
      (tendsto_pure_pure _ _).mono_right (pure_le_nhds _)
    exact hCast.comp hFloor

/-- The generalized inverse of the floor grid is the actual ceiling grid point.

Math Workspace anchor: h-bd8a64d8627737e2
-/
theorem intervalQuantile_floorGridCDF {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    intervalQuantile (floorGridCDF n) 0 1 p = (⌈(n : ℝ) * p⌉ : ℝ) / n := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let q : ℝ := (⌈(n : ℝ) * p⌉ : ℝ) / n
  have hq₀ : 0 ≤ q := div_nonneg ((mul_nonneg hnR.le hp.1).trans (Int.le_ceil _)) hnR.le
  have hCeil : ⌈(n : ℝ) * p⌉ ≤ (n : ℤ) := Int.ceil_le.mpr (by
    simpa only [Int.cast_natCast, mul_one] using mul_le_mul_of_nonneg_left hp.2 hnR.le)
  have hq₁ : q ≤ 1 := by
    change (⌈(n : ℝ) * p⌉ : ℝ) / n ≤ 1
    rw [div_le_iff₀ hnR, one_mul]
    exact_mod_cast hCeil
  have hLeast : IsLeast {x ∈ Icc (0 : ℝ) 1 | p ≤ floorGridCDF n x} q :=
    ⟨⟨⟨hq₀, hq₁⟩, (le_floorGridCDF_iff hn p q).mpr le_rfl⟩,
      fun x hx => (le_floorGridCDF_iff hn p x).mp hx.2⟩
  exact hLeast.csInf_eq

private theorem floorGridCDF_error_lt {n : ℕ} (hn : 0 < n) (x : ℝ) :
    |floorGridCDF n x - x| < 1 / (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hLe : floorGridCDF n x ≤ x := by
    rw [floorGridCDF, div_le_iff₀ hnR, mul_comm x]
    exact Int.floor_le _
  rw [abs_of_nonpos (sub_nonpos.mpr hLe), neg_sub, lt_div_iff₀ hnR,
    floorGridCDF, sub_mul, div_mul_cancel₀ _ hnR.ne', mul_comm x]
  linarith [Int.lt_floor_add_one ((n : ℝ) * x)]

private theorem floorGridCDF_eq_zero_below_first_step {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ∈ Ico (0 : ℝ) (1 / (n : ℝ))) : floorGridCDF n x = 0 := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hFloor : ⌊(n : ℝ) * x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by
    simpa only [Int.cast_zero] using mul_nonneg hnR.le hx.1, by
    simpa only [Int.cast_zero, zero_add, mul_comm x] using (lt_div_iff₀ hnR).mp hx.2⟩
  simp [floorGridCDF, hFloor]

private theorem one_div_cast_le_one {n : ℕ} (hn : 0 < n) : 1 / (n : ℝ) ≤ 1 := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn), one_mul]
  exact_mod_cast hn

/-- The least uniform error of the forward floor grid is the grid spacing.

Math Workspace anchor: h-bd8a64d8627737e2
-/
theorem floorGridCDF_sup_error {n : ℕ} (hn : 0 < n) :
    sSup ((fun x => |floorGridCDF n x - x|) '' Icc (0 : ℝ) 1) = 1 / (n : ℝ) := by
  let E := (fun x => |floorGridCDF n x - x|) '' Icc (0 : ℝ) 1
  have hUpper : 1 / (n : ℝ) ∈ upperBounds E := by
    rintro y ⟨x, _, rfl⟩
    exact (floorGridCDF_error_lt hn x).le
  have hBdd : BddAbove E := ⟨_, hUpper⟩
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hNonempty : E.Nonempty := ⟨_, ⟨0, h0, rfl⟩⟩
  apply le_antisymm (csSup_le hNonempty hUpper)
  have ht : Tendsto (fun x : ℝ => x) (𝓝[<] (1 / (n : ℝ))) (𝓝 (1 / (n : ℝ))) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto ht
  filter_upwards [Ico_mem_nhdsLT (one_div_pos.mpr (Nat.cast_pos.mpr hn : 0 < (n : ℝ)))] with x hx
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le.trans (one_div_cast_le_one hn)⟩
  have h := le_csSup hBdd (show |floorGridCDF n x - x| ∈ E from ⟨x, hx', rfl⟩)
  simpa [floorGridCDF_eq_zero_below_first_step hn hx, abs_of_nonneg hx.1] using h

private theorem quantile_floorGridCDF_error_lt {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : |intervalQuantile (floorGridCDF n) 0 1 p - p| < 1 / (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [intervalQuantile_floorGridCDF hn hp]
  have hLe : p ≤ (⌈(n : ℝ) * p⌉ : ℝ) / n := by
    rw [le_div_iff₀ hnR, mul_comm p]
    exact Int.le_ceil _
  rw [abs_of_nonneg (sub_nonneg.mpr hLe), lt_div_iff₀ hnR, sub_mul,
    div_mul_cancel₀ _ hnR.ne', mul_comm p]
  linarith [Int.ceil_lt_add_one ((n : ℝ) * p)]

/-- The supremum quantile error on the open probability interval is the same grid spacing.

Math Workspace anchor: h-bd8a64d8627737e2
-/
theorem intervalQuantile_floorGridCDF_sup_error {n : ℕ} (hn : 0 < n) :
    sSup ((fun p => |intervalQuantile (floorGridCDF n) 0 1 p - p|) '' Ioo (0 : ℝ) 1) =
      1 / (n : ℝ) := by
  let E := (fun p => |intervalQuantile (floorGridCDF n) 0 1 p - p|) '' Ioo (0 : ℝ) 1
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hUpper : 1 / (n : ℝ) ∈ upperBounds E := by
    rintro y ⟨p, hp, rfl⟩
    exact (quantile_floorGridCDF_error_lt hn (Ioo_subset_Icc_self hp)).le
  have hBdd : BddAbove E := ⟨_, hUpper⟩
  apply le_antisymm (csSup_le (image_nonempty.mpr (nonempty_Ioo.mpr zero_lt_one)) hUpper)
  have ht : Tendsto (fun p : ℝ => 1 / (n : ℝ) - p) (𝓝[>] (0 : ℝ)) (𝓝 (1 / (n : ℝ))) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0)))
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT (one_div_pos.mpr hnR)] with p hp
  have hp' : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans_le (one_div_cast_le_one hn)⟩
  have hCeil : ⌈(n : ℝ) * p⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by
    simpa only [Int.cast_one, sub_self] using mul_pos hnR hp.1, by
    simpa only [Int.cast_one, mul_comm p] using (lt_div_iff₀ hnR).mp hp.2 |>.le⟩
  have h := le_csSup hBdd (show |intervalQuantile (floorGridCDF n) 0 1 p - p| ∈ E from ⟨p, hp', rfl⟩)
  rw [intervalQuantile_floorGridCDF hn (Ioo_subset_Icc_self hp'), hCeil, Int.cast_one,
    abs_of_nonneg (sub_nonneg.mpr hp.2.le)] at h
  exact h

/-- The floor grid has an actual jump within the closed source interval,
including the first grid point when it coincides with the right endpoint.

Math Workspace anchor: h-bd8a64d8627737e2
-/
theorem floorGridCDF_not_continuousOn {n : ℕ} (hn : 0 < n) :
    ¬ ContinuousOn (floorGridCDF n) (Icc (0 : ℝ) 1) := by
  let r : ℝ := 1 / (n : ℝ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr : 0 < r := one_div_pos.mpr hnR
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.le, one_div_cast_le_one hn⟩
  have hAt : floorGridCDF n r = r := by
    change (⌊(n : ℝ) * (1 / (n : ℝ))⌋ : ℝ) / n = r
    rw [mul_one_div, div_self hnR.ne', Int.floor_one, Int.cast_one]
  intro hCont
  have hFilter : 𝓝[<] r ≤ 𝓝[Icc (0 : ℝ) 1] r :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Icc_mem_nhdsLT_of_mem ⟨hr, hr'.2⟩))
  have hT : Tendsto (floorGridCDF n) (𝓝[<] r) (𝓝 r) := by
    simpa only [hAt] using (hCont r hr').mono_left hFilter
  have hLocal : floorGridCDF n =ᶠ[𝓝[<] r] fun _ => 0 := by
    filter_upwards [Ico_mem_nhdsLT hr] with x hx
    exact floorGridCDF_eq_zero_below_first_step hn hx
  exact hr.ne' (tendsto_nhds_unique hT ((tendsto_congr' hLocal).2 tendsto_const_nhds))

end MathLibrary.Analysis
