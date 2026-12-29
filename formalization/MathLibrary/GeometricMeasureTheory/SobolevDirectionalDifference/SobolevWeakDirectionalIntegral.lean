import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The line integral of an integrable distributional directional derivative -/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The distributional equation `D_v u = g` tested against every smooth,
compactly supported real test function. -/
def HasWeakDirectionalDerivative {n : ℕ} (u g : 𝔼[n] → ℝ) (v : 𝔼[n]) : Prop :=
  ∀ φ : 𝔼[n] → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, fderiv ℝ φ x v * u x) = -(∫ x, φ x * g x)

private theorem bounded_norm_of_continuous_compact {n : ℕ}
    {F : Type*} [NormedAddCommGroup F] {f : 𝔼[n] → F}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

private theorem integral_shifted_test_hasDerivAt {n : ℕ} {u g φ : 𝔼[n] → ℝ}
    {v : 𝔼[n]} (hu : Integrable u volume) (hWeak : HasWeakDirectionalDerivative u g v)
    (hφ : ContDiff ℝ ∞ φ) (hCompact : HasCompactSupport φ) (t : ℝ) :
    HasDerivAt (fun q : ℝ => ∫ y, φ (y - q • v) * u y) (∫ y, φ (y - t • v) * g y) t := by
  let F (q : ℝ) (y : 𝔼[n]) := φ (y - q • v) * u y
  let F' (q : ℝ) (y : 𝔼[n]) := -fderiv ℝ φ (y - q • v) v * u y
  have hDerivative : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := bounded_norm_of_continuous_compact hφ.continuous hCompact
  have hDerivativeCompact : HasCompactSupport (fderiv ℝ φ) := hCompact.fderiv (𝕜 := ℝ)
  obtain ⟨D, hD⟩ := bounded_norm_of_continuous_compact hDerivative hDerivativeCompact
  have hValue (q : ℝ) : Integrable (F q) volume :=
    hu.bdd_mul ((hφ.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable)
      (Eventually.of_forall fun y => hC (y - q • v))
  have hFDerivative (q : ℝ) : Continuous fun y : 𝔼[n] => -fderiv ℝ φ (y - q • v) v :=
    ((hDerivative.comp (continuous_id.sub continuous_const)).clm_apply continuous_const).neg
  have hBound (q : ℝ) (y : 𝔼[n]) : ‖F' q y‖ ≤ (D * ‖v‖) * ‖u y‖ := by
    change ‖-fderiv ℝ φ (y - q • v) v * u y‖ ≤ _
    rw [norm_mul, norm_neg]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact ((fderiv ℝ φ (y - q • v)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hD (y - q • v)) (norm_nonneg _))
  have hDeriv (y : 𝔼[n]) (q : ℝ) : HasDerivAt (fun s => F s y) (F' q y) q := by
    have hVector : HasDerivAt (fun s : ℝ => y - s • v) (-v) q := by
      simpa only [one_smul, zero_sub] using (hasDerivAt_const q y).sub ((hasDerivAt_id q).smul_const v)
    have h := ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt q hVector).mul_const (u y)
    simpa only [F, F', map_neg] using h
  have hIntDerivative := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun y => (D * ‖v‖) * ‖u y‖) (s := univ) (by simp)
    (Eventually.of_forall fun q => (hValue q).aestronglyMeasurable) (hValue t)
    ((hFDerivative t).aestronglyMeasurable.mul hu.aestronglyMeasurable)
    (Eventually.of_forall fun y q _ => hBound q y) (hu.norm.const_mul _)
    (Eventually.of_forall fun y q _ => hDeriv y q)).2
  let shifted (y : 𝔼[n]) := φ (y - t • v)
  let translation := Homeomorph.addRight (-(t • v))
  have hShiftedSmooth : ContDiff ℝ ∞ shifted := hφ.comp (contDiff_id.sub contDiff_const)
  have hShiftedCompact : HasCompactSupport shifted := by
    simpa only [shifted, translation, Function.comp_def, sub_eq_add_neg] using
      hCompact.comp_isClosedEmbedding translation.isClosedEmbedding
  have hShiftedDerivative (y : 𝔼[n]) : fderiv ℝ shifted y v = fderiv ℝ φ (y - t • v) v := by
    change fderiv ℝ (φ ∘ fun z => z - t • v) y v = _
    rw [(((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).comp y
      (hasFDerivAt_sub_const (t • v))).fderiv]
    rfl
  have hTest := hWeak shifted hShiftedSmooth hShiftedCompact
  simp_rw [hShiftedDerivative] at hTest
  have hIntegral : (∫ y, F' t y) = ∫ y, shifted y * g y := by
    simp only [F', neg_mul, integral_neg]
    rw [hTest, neg_neg]
  rw [hIntegral] at hIntDerivative
  exact hIntDerivative

private theorem integral_test_shift {n : ℕ} (φ f : 𝔼[n] → ℝ) (w : 𝔼[n]) :
    (∫ y, φ (y - w) * f y) = ∫ x, φ x * f (x + w) := by
  let e : 𝔼[n] ≃ᵐ 𝔼[n] := MeasurableEquiv.addRight w
  have hPreserving : MeasurePreserving e volume volume :=
    measurePreserving_add_right (volume : Measure 𝔼[n]) w
  rw [← hPreserving.integral_comp' (fun y => φ (y - w) * f y)]
  change (∫ x, φ (x + w - w) * f (x + w)) = _
  simp only [add_sub_cancel_right]

private theorem integral_shifted_test_continuous {n : ℕ} {g φ : 𝔼[n] → ℝ}
    (hg : Integrable g volume) (hφ : Continuous φ) (hCompact : HasCompactSupport φ) (v : 𝔼[n]) :
    Continuous (fun q : ℝ => ∫ y, φ (y - q • v) * g y) := by
  obtain ⟨C, hC⟩ := bounded_norm_of_continuous_compact hφ hCompact
  apply continuous_of_dominated (bound := fun y => C * ‖g y‖)
  · intro q
    exact (hφ.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · intro q
    refine Eventually.of_forall fun y => ?_
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
  · exact hg.norm.const_mul C
  · exact Eventually.of_forall fun y =>
      (hφ.comp (continuous_const.sub (continuous_id.smul continuous_const))).mul continuous_const

theorem integrable_sobolev_translated_product {n : ℕ} {g : 𝔼[n] → ℝ}
    (hg : Integrable g volume) (hMeas : Measurable g) (v : 𝔼[n]) (r : ℝ) :
    Integrable (fun p : 𝔼[n] × ℝ => g (p.1 + p.2 • v))
      ((volume : Measure 𝔼[n]).prod (volume.restrict (Ioc 0 r))) := by
  have hMeasProduct : Measurable (fun p : 𝔼[n] × ℝ => g (p.1 + p.2 • v)) :=
    hMeas.comp (measurable_fst.add (measurable_snd.smul measurable_const))
  refine (integrable_prod_iff' hMeasProduct.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact Eventually.of_forall fun t =>
      (measurePreserving_add_right (volume : Measure 𝔼[n]) (t • v)).integrable_comp_of_integrable hg
  · have hConst (t : ℝ) : (∫ x : 𝔼[n], ‖g (x + t • v)‖) = ∫ x : 𝔼[n], ‖g x‖ :=
      (measurePreserving_add_right (volume : Measure 𝔼[n]) (t • v)).integral_comp
        (MeasurableEquiv.addRight (t • v)).measurableEmbedding (fun x : 𝔼[n] => ‖g x‖)
    simp_rw [hConst]
    exact integrable_const _

/-- The genuine integral of the weak derivative along a finite translated
segment equals the difference in the original function almost everywhere. -/
theorem ae_sobolev_difference_eq_line_integral {n : ℕ} {u g : 𝔼[n] → ℝ} {v : 𝔼[n]} {r : ℝ}
    (hr : 0 ≤ r) (hu : Integrable u volume) (hg : Integrable g volume) (hgMeas : Measurable g)
    (hWeak : HasWeakDirectionalDerivative u g v) :
    (fun x => u (x + r • v) - u x) =ᵐ[volume] fun x => ∫ t in Ioc 0 r, g (x + t • v) := by
  have hShiftU : Integrable (fun x => u (x + r • v)) volume :=
    (measurePreserving_add_right (volume : Measure 𝔼[n]) (r • v)).integrable_comp_of_integrable hu
  have hProduct := integrable_sobolev_translated_product hg hgMeas v r
  refine ae_eq_of_integral_contDiff_smul_eq (hShiftU.sub hu).locallyIntegrable
    hProduct.integral_prod_left.locallyIntegrable (fun φ hφ hCompact => ?_)
  obtain ⟨C, hBound⟩ := bounded_norm_of_continuous_compact hφ.continuous hCompact
  have hSmoothShift := integral_shifted_test_continuous hg hφ.continuous hCompact v
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := r) (fun t _ => integral_shifted_test_hasDerivAt hu hWeak hφ hCompact t)
    (hSmoothShift.intervalIntegrable 0 r)
  rw [intervalIntegral.integral_of_le hr] at hFTC
  have hWeighted : Integrable (fun p : 𝔼[n] × ℝ => φ p.1 * g (p.1 + p.2 • v))
      ((volume : Measure 𝔼[n]).prod (volume.restrict (Ioc 0 r))) :=
    hProduct.bdd_mul (hφ.continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hBound p.1)
  have hPair (t : ℝ) :
      (∫ y : 𝔼[n], φ (y - t • v) * g y) = ∫ x : 𝔼[n], φ x * g (x + t • v) :=
    integral_test_shift φ g (t • v)
  simp_rw [hPair] at hFTC
  have hSwap := integral_integral_swap (f := fun (x : 𝔼[n]) (t : ℝ) => φ x * g (x + t • v)) hWeighted
  rw [← hSwap] at hFTC
  simp only [zero_smul, sub_zero] at hFTC
  rw [integral_test_shift φ u (r • v)] at hFTC
  simp only [smul_eq_mul, mul_sub, ← integral_const_mul]
  rw [integral_sub (hShiftU.bdd_mul hφ.continuous.aestronglyMeasurable
      (Eventually.of_forall hBound)) (hu.bdd_mul hφ.continuous.aestronglyMeasurable
      (Eventually.of_forall hBound))]
  exact hFTC.symm

end MathLibrary.GeometricMeasureTheory
