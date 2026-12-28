import MathLibrary.Analysis.TakagiExamples.TakagiHalfDifferenceQuotients
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace MathLibrary.Analysis

open Set

/-- Each scaled triangular wave is still 1-Lipschitz. -/
theorem abs_takagiTerm_sub_le (j : ℕ) (x y : ℝ) : |takagiTerm j x - takagiTerm j y| ≤ |x - y| := by
  have hWave := (Metric.lipschitz_infDist_pt (Set.range ((↑) : ℤ → ℝ))).dist_le_mul
    ((2 : ℝ)^j * x) ((2 : ℝ)^j * y)
  have hDiff : |takagiWave ((2 : ℝ)^j * x) - takagiWave ((2 : ℝ)^j * y)| ≤ (2 : ℝ)^j * |x - y| := by
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, ← takagiWave_eq_infDist, ← mul_sub,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^j)] at hWave
    exact hWave
  have hScale : (1 / 2 : ℝ)^j * (2 : ℝ)^j = 1 := by
    rw [← mul_pow]
    norm_num
  rw [takagiTerm, takagiTerm, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ)^j)]
  refine (mul_le_mul_of_nonneg_left hDiff (by positivity)).trans ?_
  rw [← mul_assoc, hScale, one_mul]

private noncomputable def takagiTail (N : ℕ) (x : ℝ) : ℝ := ∑' j : ℕ, takagiTerm (j + N) x

private theorem takagiTail_mem_Icc (N : ℕ) (x : ℝ) : takagiTail N x ∈ Icc 0 (takagiDyadicStep N) := by
  let M : ℕ → ℝ := fun j => takagiDyadicStep (j + N) * (1 / 2)
  have hGeom : Summable (fun j : ℕ => (1 / 2 : ℝ)^j) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hM : M = fun j => (takagiDyadicStep N * (1 / 2)) * ((1 / 2 : ℝ)^j) := by
    funext j
    simp only [M, takagiDyadicStep, pow_add]
    ring
  have hSummableM : Summable M := by rw [hM]; exact hGeom.mul_left _
  have hTotal : (∑' j, M j) = takagiDyadicStep N := by
    rw [hM, hGeom.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  constructor
  · exact tsum_nonneg fun j => mul_nonneg (by positivity) (takagiWave_nonneg _)
  · rw [← hTotal]
    have hTail : Summable (fun j : ℕ => takagiTerm (j + N) x) :=
      (summable_nat_add_iff N).2 (summable_takagiTerm x)
    exact hTail.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_left (takagiWave_le_half _) (by positivity)) hSummableM

private theorem takagi_eq_head_add_tail (N : ℕ) (x : ℝ) :
    takagi x = (∑ j ∈ Finset.range N, takagiTerm j x) + takagiTail N x :=
  ((summable_takagiTerm x).sum_add_tsum_nat_add N).symm

theorem takagi_mem_unitInterval (x : ℝ) : takagi x ∈ Icc (0 : ℝ) 1 := by
  simpa only [takagiTail, add_zero, takagi, takagiDyadicStep, pow_zero] using takagiTail_mem_Icc 0 x

theorem abs_takagi_sub_le_add_dyadicStep (x y : ℝ) (N : ℕ) :
    |takagi x - takagi y| ≤ (N : ℝ) * |x - y| + takagiDyadicStep N := by
  have hx := takagiTail_mem_Icc N x
  have hy := takagiTail_mem_Icc N y
  have hTail : |takagiTail N x - takagiTail N y| ≤ takagiDyadicStep N := by
    exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hHead : |(∑ j ∈ Finset.range N, takagiTerm j x) - ∑ j ∈ Finset.range N, takagiTerm j y| ≤
      (N : ℝ) * |x - y| := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range N, |takagiTerm j x - takagiTerm j y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range N, |x - y| := Finset.sum_le_sum fun j _ => abs_takagiTerm_sub_le j x y
      _ = _ := by simp
  rw [takagi_eq_head_add_tail N x, takagi_eq_head_add_tail N y, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add hHead hTail)

private def takagiModulusValues (h : ℝ) : Set ℝ :=
  {r | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, |x - y| ≤ h ∧ r = |takagi x - takagi y|}

/-- The modulus on `[0,1]` with all pairs whose distance is at most `h`. -/
noncomputable def takagiModulus (h : ℝ) : ℝ := sSup (takagiModulusValues h)

private theorem takagiModulusValues_nonempty {h : ℝ} (hh : 0 ≤ h) : (takagiModulusValues h).Nonempty := by
  refine ⟨0, 0, by norm_num, 0, by norm_num, ?_, ?_⟩
  · simpa only [sub_self, abs_zero] using hh
  · simp

private theorem takagiModulusValues_le_one {h r : ℝ} (hr : r ∈ takagiModulusValues h) : r ≤ 1 := by
  obtain ⟨x, _, y, _, _, rfl⟩ := hr
  have hx := takagi_mem_unitInterval x
  have hy := takagi_mem_unitInterval y
  exact abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

private theorem takagiModulus_le_of_dist_bound {h A : ℝ} (hh : 0 ≤ h)
    (hBound : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |x - y| ≤ h → |takagi x - takagi y| ≤ A) :
    takagiModulus h ≤ A := by
  apply csSup_le (takagiModulusValues_nonempty hh)
  rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
  exact hBound x hx y hy hxy

theorem takagi_modulus_le_one {h : ℝ} (hh : 0 ≤ h) : takagiModulus h ≤ 1 :=
  csSup_le (takagiModulusValues_nonempty hh) fun _ hr => takagiModulusValues_le_one hr

theorem abs_takagi_sub_le_modulus {x y h : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hxy : |x - y| ≤ h) : |takagi x - takagi y| ≤ takagiModulus h :=
  le_csSup ⟨1, fun _ hr => takagiModulusValues_le_one hr⟩ ⟨x, hx, y, hy, hxy, rfl⟩

theorem takagi_modulus_lower_of_dyadic {h : ℝ} {n : ℕ} (hn : takagiDyadicStep n ≤ h) :
    (n : ℝ) * takagiDyadicStep n ≤ takagiModulus h := by
  have hs := (takagiDyadicStep_pos n).le
  have hs₁ : takagiDyadicStep n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpair := abs_takagi_sub_le_modulus (x := takagiDyadicStep n) (y := 0) (h := h)
    ⟨hs, hs₁⟩ (by norm_num) (by simpa only [sub_zero, abs_of_nonneg hs] using hn)
  rwa [takagi_dyadicStep, takagi_zero, sub_zero, abs_of_nonneg (by positivity)] at hpair

private theorem takagiDyadicStep_log (n : ℕ) :
    Real.log (takagiDyadicStep n) = -(n : ℝ) * Real.log 2 := by
  rw [takagiDyadicStep, Real.log_pow, one_div, Real.log_inv]
  ring

/-- The sharp logarithmic scale of the modulus, with the stated two-sided constants.

Math Workspace anchor: h-d4c5bef4afb3242c
-/
theorem takagi_modulus_bounds {h : ℝ} (hh : 0 < h) (hh₂ : h ≤ 1 / 2) :
    (h / 2) * Real.logb 2 (1 / h) ≤ takagiModulus h ∧
    takagiModulus h ≤ h * (Real.logb 2 (1 / h) + 2) := by
  let L := Real.logb 2 (1 / h)
  let N := ⌊L⌋₊
  have hLogBase : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLprod : L * Real.log 2 = -Real.log h := by
    dsimp only [L, Real.logb]
    rw [one_div, Real.log_inv, div_mul_cancel₀ _ hLogBase.ne']
  have hLnon : 0 ≤ L := by
    dsimp only [L, Real.logb]
    rw [one_div, Real.log_inv]
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hh.le (by linarith))) hLogBase.le
  have hNL : (N : ℝ) ≤ L := Nat.floor_le hLnon
  have hLNext : L < (N : ℝ) + 1 := Nat.lt_floor_add_one L
  have hNProd := mul_le_mul_of_nonneg_right hNL hLogBase.le
  have hNextProd := mul_lt_mul_of_pos_right hLNext hLogBase
  rw [hLprod] at hNProd hNextProd
  have hDyadic : takagiDyadicStep (N + 1) ≤ h := by
    apply (Real.log_le_log_iff (takagiDyadicStep_pos _) hh).1
    rw [takagiDyadicStep_log, Nat.cast_succ]
    linarith only [hNextProd]
  have hHalf : h / 2 ≤ takagiDyadicStep (N + 1) := by
    apply (Real.log_le_log_iff (by positivity) (takagiDyadicStep_pos _)).1
    rw [Real.log_div hh.ne' (by norm_num), takagiDyadicStep_log, Nat.cast_succ]
    linarith only [hNProd]
  have hTail : takagiDyadicStep N ≤ 2 * h := by
    calc
      takagiDyadicStep N = 2 * takagiDyadicStep (N + 1) := by
        simp only [takagiDyadicStep, pow_succ]
        ring
      _ ≤ 2 * h := by gcongr
  change (h / 2) * L ≤ takagiModulus h ∧ takagiModulus h ≤ h * (L + 2)
  constructor
  · calc
      _ ≤ takagiDyadicStep (N + 1) * ((N : ℝ) + 1) :=
        mul_le_mul hHalf hLNext.le hLnon (takagiDyadicStep_pos _).le
      _ = ((N + 1 : ℕ) : ℝ) * takagiDyadicStep (N + 1) := by rw [Nat.cast_succ, mul_comm]
      _ ≤ takagiModulus h := takagi_modulus_lower_of_dyadic hDyadic
  · refine takagiModulus_le_of_dist_bound hh.le fun x _ y _ hxy => ?_
    calc
      _ ≤ (N : ℝ) * |x - y| + takagiDyadicStep N := abs_takagi_sub_le_add_dyadicStep x y N
      _ ≤ (N : ℝ) * h + 2 * h := add_le_add (mul_le_mul_of_nonneg_left hxy (by positivity)) hTail
      _ ≤ h * (L + 2) := by linarith only [mul_le_mul_of_nonneg_right hNL hh.le]

/-- No linear bound on the modulus holds even when the steps are restricted to `(0,1]`. -/
theorem not_exists_takagi_modulus_linear_bound :
    ¬ ∃ C : ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 → takagiModulus h ≤ C * h := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hs := takagiDyadicStep_pos n
  have hs₁ : takagiDyadicStep n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hLower := takagi_modulus_lower_of_dyadic (n := n) le_rfl
  exact ((mul_le_mul_iff_of_pos_right hs).1 (hLower.trans (hC _ hs hs₁))).not_gt hn

/-- Math Workspace anchor: h-d4c5bef4afb3242c
-/
theorem not_lipschitzOnWith_takagi (K : NNReal) : ¬ LipschitzOnWith K takagi (Icc (0 : ℝ) 1) := by
  intro hLip
  apply not_exists_takagi_modulus_linear_bound
  refine ⟨K, fun h hh _ => takagiModulus_le_of_dist_bound hh.le ?_⟩
  intro x hx y hy hxy
  have hBound := hLip.dist_le_mul x hx y hy
  rw [Real.dist_eq, Real.dist_eq] at hBound
  exact hBound.trans (mul_le_mul_of_nonneg_left hxy K.coe_nonneg)

end MathLibrary.Analysis
