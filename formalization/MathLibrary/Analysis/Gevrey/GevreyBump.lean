import MathLibrary.Analysis.Gevrey.FlatGevreyCutoff
import MathLibrary.Analysis.Gevrey.GevreyBumpSharpness

namespace MathLibrary.Analysis

open Set
open scoped ContDiff

private theorem gevreyFlatCutoff_nonneg (p x : ℝ) : 0 ≤ gevreyFlatCutoff p x := by
  unfold gevreyFlatCutoff
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

private theorem gevreyFlatCutoff_pos_iff (p x : ℝ) : 0 < gevreyFlatCutoff p x ↔ 0 < x := by
  unfold gevreyFlatCutoff
  by_cases hx : 0 < x
  · rw [if_pos hx]
    exact ⟨fun _ => hx, fun _ => Real.exp_pos _⟩
  · simp [hx]

/-- The nonnegative product of the two cutoffs is positive exactly on its open interval. -/
theorem gevreyBump_nonneg_and_pos_iff (p x : ℝ) :
    0 ≤ gevreyBump p x ∧ (0 < gevreyBump p x ↔ x ∈ Ioo (0 : ℝ) 1) := by
  refine ⟨mul_nonneg (gevreyFlatCutoff_nonneg p x) (gevreyFlatCutoff_nonneg p (1 - x)), ?_⟩
  constructor
  · intro hPositive
    have hLeft : 0 < x := by
      by_contra hn
      simp [gevreyBump, gevreyFlatCutoff, hn] at hPositive
    have hRight : 0 < 1 - x := by
      by_contra hn
      simp [gevreyBump, gevreyFlatCutoff, hn] at hPositive
    exact ⟨hLeft, sub_pos.mp hRight⟩
  · intro hx
    exact mul_pos ((gevreyFlatCutoff_pos_iff p x).mpr hx.1)
      ((gevreyFlatCutoff_pos_iff p (1 - x)).mpr (sub_pos.mpr hx.2))

/-- Closing the actual nonzero set gives the exact support of the bump.

Math Workspace anchor: h-318533616a8b7624
-/
theorem tsupport_gevreyBump (p : ℝ) : tsupport (gevreyBump p) = Icc (0 : ℝ) 1 := by
  have hSupport : Function.support (gevreyBump p) = Ioo (0 : ℝ) 1 := by
    ext x
    have h := gevreyBump_nonneg_and_pos_iff p x
    change gevreyBump p x ≠ 0 ↔ x ∈ Ioo (0 : ℝ) 1
    exact ⟨fun hn => h.2.mp (lt_of_le_of_ne h.1 hn.symm), fun hx => ne_of_gt (h.2.mpr hx)⟩
  rw [tsupport, hSupport, closure_Ioo zero_ne_one]

private theorem iteratedDeriv_gevreyFlatCutoff_reflection {p : ℝ} (hp : 0 < p) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ => gevreyFlatCutoff p (1 - y)) x =
      (-1 : ℝ) ^ n * iteratedDeriv n (gevreyFlatCutoff p) (1 - x) := by
  simpa only [neg_mul, one_mul, neg_add_eq_sub] using
    iteratedDeriv_comp_affine_on_open isOpen_univ
      (gevreyFlatCutoff_contDiff hp).contDiffOn (-1) 1 n (x := x) (mem_univ _)

/-- Every derivative of the two-sided bump vanishes at both endpoints.

Math Workspace anchor: h-318533616a8b7624
-/
theorem gevreyBump_iteratedDeriv_endpoints {p : ℝ} (hp : 0 < p) (n : ℕ) :
    iteratedDeriv n (gevreyBump p) 0 = 0 ∧ iteratedDeriv n (gevreyBump p) 1 = 0 := by
  have hP := gevreyFlatCutoff_contDiff hp
  have hReflect : ContDiff ℝ ∞ (fun y : ℝ => gevreyFlatCutoff p (1 - y)) :=
    hP.fun_comp (contDiff_const.sub contDiff_id)
  have hFinite (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (x : ℝ) :
      ContDiffAt ℝ n g x := (contDiff_infty.mp hg n).contDiffAt
  constructor
  · unfold gevreyBump
    rw [iteratedDeriv_fun_mul (hFinite _ hP 0) (hFinite _ hReflect 0)]
    simp only [gevreyFlatCutoff_iteratedDeriv_zero hp, mul_zero, zero_mul, Finset.sum_const_zero]
  · unfold gevreyBump
    rw [iteratedDeriv_fun_mul (hFinite _ hP 1) (hFinite _ hReflect 1)]
    simp only [iteratedDeriv_gevreyFlatCutoff_reflection hp, sub_self, gevreyFlatCutoff_iteratedDeriv_zero hp,
      mul_zero, Finset.sum_const_zero]

/-- The bump has one positive global pair of Gevrey constants at the critical order. -/
theorem gevreyBump_global_bound {p : ℝ} (hp : 0 < p) :
    ContDiff ℝ ∞ (gevreyBump p) ∧ ∃ C > 0, ∃ A > 0, ∀ (n : ℕ) (x : ℝ),
      |iteratedDeriv n (gevreyBump p) x| ≤ C * A ^ n * (n.factorial : ℝ) ^ (1 + p⁻¹) := by
  have hf := gevreyFlatCutoff_contDiff hp
  have hg : ContDiff ℝ ∞ (fun x : ℝ => gevreyFlatCutoff p (1 - x)) :=
    hf.fun_comp (contDiff_const.sub contDiff_id)
  obtain ⟨C, A, hC, hA, hBoundOriginal⟩ := gevreyFlatCutoff_global_bound hp
  have hBound := by simpa only [one_div] using hBoundOriginal
  have hBound' (n : ℕ) (x : ℝ) :
      |iteratedDeriv n (fun y : ℝ => gevreyFlatCutoff p (1 - y)) x| ≤
        C * A ^ n * (n.factorial : ℝ) ^ (1 + p⁻¹) := by
    rw [iteratedDeriv_gevreyFlatCutoff_reflection hp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hBound n (1 - x)
  have hOrder : 1 ≤ 1 + p⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hp.le)
  refine ⟨hf.mul hg, C * C, mul_pos hC hC, 2 * A, by positivity, fun n x => ?_⟩
  exact GevreyProduct.iteratedDeriv_product_bound (K := univ) isOpen_univ
    Subset.rfl hf.contDiffOn hg.contDiffOn hOrder hC.le hC.le hA.le (fun j t _ => hBound j t)
    (fun j t _ => hBound' j t) n x (mem_univ x)

/-- The critical order is attained globally and cannot be lowered at either endpoint.

Math Workspace anchor: h-318533616a8b7624
-/
theorem gevreyBump_exact_order {p : ℝ} (hp : 0 < p) :
    GevreyOn (1 + p⁻¹) (gevreyBump p) univ ∧
    ∀ (σ : ℝ), 1 ≤ σ → σ < 1 + p⁻¹ → ∀ (U : Set ℝ), IsOpen U →
      (0 ∈ U ∨ 1 ∈ U) → ¬ GevreyOn σ (gevreyBump p) U := by
  obtain ⟨hSmooth, C, hC, A, hA, hBound⟩ := gevreyBump_global_bound hp
  refine ⟨⟨hSmooth.contDiffOn, ?_⟩, ?_⟩
  · intro a b _
    exact ⟨C, A, hC, hA, fun n x _ => hBound n x⟩
  · intro σ hσ hLow U hU hEnd
    rcases hEnd with hZero | hOne
    · exact gevreyBump_not_gevreyOn_zero hp hσ hLow hU hZero
    · exact gevreyBump_not_gevreyOn_one hp hσ hLow hU hOne

end MathLibrary.Analysis
