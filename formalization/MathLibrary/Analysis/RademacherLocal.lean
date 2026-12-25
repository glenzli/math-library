import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Topology.Bases
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Rademacher for locally Lipschitz maps on open sets

Use a countable family of open basis neighborhoods on which the function is
Lipschitz, and apply the existing finite-dimensional Rademacher theorem on
each neighborhood.
-/

namespace MathLibrary.Analysis

open Filter Function MeasureTheory Measure Metric Set TopologicalSpace
open scoped NNReal Topology

/-- A finite-dimensional locally Lipschitz map on an open set is Fréchet
differentiable at almost every point of that set. -/
theorem ae_differentiableAt_of_locallyLipschitzOn
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {μ : Measure E} [IsAddHaarMeasure μ] {s : Set E} {f : E → F}
    (hs : IsOpen s) (hf : LocallyLipschitzOn s f) :
    ∀ᵐ x ∂μ.restrict s, DifferentiableAt ℝ f x := by
  let good := {t ∈ countableBasis E | t ⊆ s ∧ ∃ C, LipschitzOnWith C f t}
  have hCount : good.Countable := (countable_countableBasis E).mono (fun _ h => h.1)
  haveI : Countable good := hCount.to_subtype
  have hCover {x : E} (hx : x ∈ s) : ∃ t : good, x ∈ t.val := by
    obtain ⟨C, T, hT, hCT⟩ := hf hx
    rw [nhdsWithin_eq_nhds.mpr (hs.mem_nhds hx)] at hT
    obtain ⟨t, ht, hxt, hSub⟩ := (isBasis_countableBasis E).mem_nhds_iff.mp
      (inter_mem hT (hs.mem_nhds hx))
    exact ⟨⟨t, ht, hSub.trans inter_subset_right, C, hCT.mono (hSub.trans inter_subset_left)⟩, hxt⟩
  have hAe (t : good) : ∀ᵐ x ∂μ, x ∈ t.val → DifferentiableWithinAt ℝ f t.val x := by
    obtain ⟨C, hC⟩ := t.property.2.2
    exact hC.ae_differentiableWithinAt_of_mem
  rw [ae_restrict_iff' hs.measurableSet]
  filter_upwards [ae_all_iff.mpr hAe] with x hAll hx
  obtain ⟨t, hxt⟩ := hCover hx
  exact (hAll t hxt).differentiableAt (((isBasis_countableBasis E).isOpen t.property.1).mem_nhds hxt)

private theorem lipschitz_extension_near_compact
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s K : Set E} {f : E → ℝ} (hs : IsOpen s) (hf : LocallyLipschitzOn s f)
    (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ (F : E → ℝ) (L : ℝ≥0), LipschitzWith L F ∧ ∀ x ∈ K, f =ᶠ[𝓝 x] F := by
  obtain ⟨r, hr, hRs⟩ := hK.exists_cthickening_subset_open hs hKs
  obtain ⟨R, hR, hCompact⟩ := hK.exists_isCompact_cthickening
  let δ := min r R
  have hδ : 0 < δ := lt_min hr hR
  have hC := hCompact.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_right r R) K)
  have hδs : cthickening δ K ⊆ s := (cthickening_mono (min_le_left r R) K).trans hRs
  obtain ⟨L, hLip⟩ := (hf.mono hδs).exists_lipschitzOnWith_of_compact hC
  obtain ⟨F, hFL, hEq⟩ := hLip.extend_real
  refine ⟨F, L, hFL, fun x hx => ?_⟩
  have hNear := isOpen_thickening.mem_nhds (self_subset_thickening hδ K hx)
  have hNearClosed : ∀ᶠ y in 𝓝 x, y ∈ cthickening δ K :=
    mem_of_superset hNear (thickening_subset_cthickening δ K)
  exact hNearClosed.mono fun _ hy => hEq hy

/-- Actual derivatives along any fixed vector are locally integrable on the
open domain of a real locally Lipschitz function. -/
theorem locallyIntegrableOn_fderiv_apply_of_locallyLipschitzOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {s : Set E} {f : E → ℝ} (hs : IsOpen s) (hf : LocallyLipschitzOn s f) (v : E) :
    LocallyIntegrableOn (fun x => fderiv ℝ f x v) s μ := by
  refine (locallyIntegrableOn_iff hs.isLocallyClosed).mpr fun K hKs hK => ?_
  obtain ⟨F, L, hFL, hNear⟩ := lipschitz_extension_near_compact hs hf hK hKs
  have hInt := (hFL.locallyIntegrable_lineDeriv (μ := μ) v).integrableOn_isCompact hK
  refine hInt.congr ?_
  filter_upwards [ae_restrict_mem hK.measurableSet, ae_restrict_of_ae (hFL.ae_differentiableAt (μ := μ))]
    with x hx hxF
  rw [hxF.lineDeriv_eq_fderiv, (hNear x hx).fderiv_eq]

/-- On an open set, the actual derivative of a real locally Lipschitz
function gives the weak directional derivative against any smooth test
whose compact support is inside the open set. -/
theorem integral_fderiv_mul_of_locallyLipschitzOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {s : Set E} {f φ : E → ℝ} (hs : IsOpen s) (hf : LocallyLipschitzOn s f)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hSupp : HasCompactSupport φ) (hSub : tsupport φ ⊆ s) (v : E) :
    Integrable (fun x => fderiv ℝ f x v * φ x) μ ∧
      Integrable (fun x => f x * fderiv ℝ φ x v) μ ∧
      (∫ x, fderiv ℝ f x v * φ x ∂μ) = -(∫ x, f x * fderiv ℝ φ x v ∂μ) := by
  obtain ⟨F, L, hFL, hNear⟩ := lipschitz_extension_near_compact hs hf hSupp hSub
  obtain ⟨D, hDL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hSupp hφ (by simp)
  have hLeft : (fun x => fderiv ℝ f x v * φ x) =ᵐ[μ] (fun x => lineDeriv ℝ F x v * φ x) := by
    filter_upwards [hFL.ae_differentiableAt (μ := μ)] with x hx
    by_cases hxK : x ∈ tsupport φ
    · rw [(hNear x hxK).fderiv_eq, hx.lineDeriv_eq_fderiv]
    · have hZero := notMem_support.mp (fun h => hxK (subset_tsupport _ h))
      simp [hZero]
  have hRight : (fun x => f x * fderiv ℝ φ x v) =ᵐ[μ] (fun x => F x * fderiv ℝ φ x v) := by
    filter_upwards with x
    by_cases hxK : x ∈ tsupport φ
    · rw [((hNear x hxK).eq_of_nhds)]
    · simp [fderiv_of_notMem_tsupport ℝ hxK]
  have hφInt : Integrable φ μ := hφ.continuous.integrable_of_hasCompactSupport hSupp
  have hLeftInt : Integrable (fun x => lineDeriv ℝ F x v * φ x) μ := by
    simpa only [smul_eq_mul, mul_comm] using hφInt.smul_of_top_left (hFL.memLp_lineDeriv v)
  have hDerCont : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDerComp : HasCompactSupport (fun x => fderiv ℝ φ x v) := hSupp.fderiv_apply ℝ v
  have hRightInt : Integrable (fun x => F x * fderiv ℝ φ x v) μ :=
    (hFL.continuous.mul hDerCont).integrable_of_hasCompactSupport hDerComp.mul_left
  refine ⟨hLeftInt.congr hLeft.symm, hRightInt.congr hRight.symm, ?_⟩
  calc
    _ = ∫ x, lineDeriv ℝ F x v * φ x ∂μ := integral_congr_ae hLeft
    _ = ∫ x, lineDeriv ℝ φ x (-v) * F x ∂μ := hFL.integral_lineDeriv_mul_eq hDL hSupp v
    _ = -(∫ x, F x * fderiv ℝ φ x v ∂μ) := by
      simp_rw [(hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
        map_neg, neg_mul, integral_neg, mul_comm (fderiv ℝ φ _ v)]
    _ = _ := congrArg Neg.neg (integral_congr_ae hRight).symm

end MathLibrary.Analysis
