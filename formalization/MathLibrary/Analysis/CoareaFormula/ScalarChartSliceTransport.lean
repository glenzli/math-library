import MathLibrary.Analysis.CoareaFormula.ZeroDimensionalArea
import Mathlib.MeasureTheory.Measure.WithDensity
import MathLibrary.Analysis.Coarea.LinearScalarCoarea
import MathLibrary.Analysis.CoareaFormula.ScalarCoareaChart

namespace MathLibrary.Analysis

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem weighted_fiber_sum_eq_indicator_of_injOn {m n : ℕ} {f : 𝔼[m] → 𝔼[n]}
    {s : Set 𝔼[m]} (hf : InjOn f s) (w : 𝔼[n] → ℝ≥0∞) (y : 𝔼[n]) :
    (∑' x : {x ∈ s | f x = y}, w (f x)) = (f '' s).indicator w y := by
  by_cases hy : y ∈ f '' s
  · rw [indicator_of_mem hy]
    obtain ⟨x, hx, hxy⟩ := hy
    let x₀ : {x ∈ s | f x = y} := ⟨x, hx, hxy⟩
    calc
      _ = w (f x₀) := by
        apply tsum_eq_single x₀
        intro z hz
        exact (hz (Subtype.ext (hf z.2.1 hx (z.2.2.trans hxy.symm)))).elim
      _ = _ := congrArg w hxy
  · letI : IsEmpty {x ∈ s | f x = y} := ⟨fun x => hy ⟨x.1, x.2.1, x.2.2⟩⟩
    rw [tsum_empty, indicator_of_notMem hy]

private theorem lintegral_image_eq_lintegral_gram_injOn {m n : ℕ}
    {f : 𝔼[m] → 𝔼[n]} {s : Set 𝔼[m]} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hs : MeasurableSet s) (hInj : InjOn f s) {w : 𝔼[n] → ℝ≥0∞} (hw : Measurable w) :
    (∫⁻ y in f '' s, w y ∂μHE[m]) =
      ∫⁻ x in s, w (f x) * ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x)) := by
  have hArea := (lipschitz_area_formula_weighted_all_dimensions (U := univ) isOpen_univ hf.lipschitzOnWith
    (subset_univ s) hs (hw.comp hf.continuous.measurable)).2
  have hMeasImage : MeasurableSet (f '' s) :=
    hs.image_of_continuousOn_injOn hf.continuous.continuousOn hInj
  have hFiber := lintegral_congr (μ := (μHE[m] : Measure 𝔼[n]))
    (weighted_fiber_sum_eq_indicator_of_injOn hInj w)
  rw [lintegral_indicator hMeasImage] at hFiber
  exact hFiber.symm.trans hArea.symm

private theorem map_gram_density_eq_image_hausdorff {m n : ℕ}
    {f : 𝔼[m] → 𝔼[n]} {s : Set 𝔼[m]} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hs : MeasurableSet s) (hInj : InjOn f s) {r : 𝔼[m] → ℝ≥0∞}
    (hGram : r =ᵐ[volume.restrict s]
      (fun x => ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ f x)))) :
    Measure.map f ((volume.restrict s).withDensity r) = μHE[m].restrict (f '' s) := by
  refine Measure.ext fun B hB => ?_
  have hPre : MeasurableSet (f ⁻¹' B) := hB.preimage hf.continuous.measurable
  rw [Measure.map_apply hf.continuous.measurable hB, withDensity_apply r hPre,
    Measure.restrict_apply hB, lintegral_congr_ae (ae_restrict_of_ae hGram),
    Measure.restrict_restrict hPre]
  have hImage : f '' (f ⁻¹' B ∩ s) = B ∩ (f '' s) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxB, hxs⟩, rfl⟩
      exact ⟨hxB, ⟨x, hxs, rfl⟩⟩
    · rintro ⟨hy, x, hx, rfl⟩
      exact ⟨x, ⟨hy, hx⟩, rfl⟩
  have hArea := lintegral_image_eq_lintegral_gram_injOn hf (hPre.inter hs)
    (hInj.mono inter_subset_right) (w := fun _ => 1) measurable_const
  rw [setLIntegral_one, hImage] at hArea
  simpa only [one_mul] using hArea.symm

private theorem map_density_of_affine_slice {m n : ℕ} {ι : 𝔼[m] → 𝔼[n]}
    (hι : Isometry ι) {D : Set 𝔼[n]} (hD : MeasurableSet D)
    {ρ : 𝔼[n] → ℝ≥0∞} (hρ : Measurable ρ) :
    Measure.map ι ((volume.restrict (ι ⁻¹' D)).withDensity (ρ ∘ ι)) =
      ((μHE[m] : Measure 𝔼[n]).restrict (D ∩ range ι)).withDensity ρ := by
  have hMeas := hι.continuous.measurable
  have hMap := hι.map_euclideanHausdorffMeasure (d := m)
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hMap
  have hMapRestrict : Measure.map ι (volume.restrict (ι ⁻¹' D)) =
      (μHE[m] : Measure 𝔼[n]).restrict (D ∩ range ι) := by
    rw [← Measure.restrict_map hMeas hD, hMap, Measure.restrict_restrict hD]
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply hMeas hB, withDensity_apply _ (hB.preimage hMeas),
    withDensity_apply ρ hB, ← hMapRestrict, setLIntegral_map hB hρ hMeas]
  rfl

/-- An injective Lipschitz chart inverse transports the Hausdorff measure of an
affine slice weighted by its slice Gram Jacobian to the image Hausdorff measure. -/
theorem map_chart_slice_density {m : ℕ}
    {ι : 𝔼[m] → 𝔼[m + 1]} (hι : Isometry ι) {D : Set 𝔼[m + 1]} (hD : MeasurableSet D)
    {G : 𝔼[m + 1] → 𝔼[m + 1]} {K : ℝ≥0} (hG : LipschitzWith K G) (hInj : InjOn G D)
    {ρ : 𝔼[m + 1] → ℝ≥0∞} (hρ : Measurable ρ)
    (hGram : (ρ ∘ ι) =ᵐ[volume.restrict (ι ⁻¹' D)]
      (fun x => ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ (G ∘ ι) x)))) :
    Measure.map G (((μHE[m] : Measure 𝔼[m + 1]).restrict (D ∩ range ι)).withDensity ρ) =
      μHE[m].restrict (G '' (D ∩ range ι)) := by
  have hImage : (G ∘ ι) '' (ι ⁻¹' D) = G '' (D ∩ range ι) := by
    change (fun x => G (ι x)) '' (ι ⁻¹' D) = _
    rw [← image_image G ι (ι ⁻¹' D), image_preimage_eq_inter_range]
  have hInjComp : InjOn (G ∘ ι) (ι ⁻¹' D) := hInj.comp hι.injective.injOn fun _ hx => hx
  have hMap := map_gram_density_eq_image_hausdorff (hG.comp hι.lipschitz)
    (hD.preimage hι.continuous.measurable) hInjComp hGram
  rw [hImage] at hMap
  rw [← map_density_of_affine_slice hι hD hρ,
    Measure.map_map hG.continuous.measurable hι.continuous.measurable]
  exact hMap

/-- Inserting a fixed coordinate is an isometry for the Euclidean norms. -/
theorem isometry_scalar_chart_parameter {m : ℕ} (j : Fin (m + 1)) (t : ℝ) :
    Isometry (scalar_chart_parameter j t) := by
  apply Isometry.of_dist_eq
  intro y z
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_succAbove _ j]
  simp

theorem range_scalar_chart_parameter {m : ℕ} (j : Fin (m + 1)) (t : ℝ) :
    range (scalar_chart_parameter j t) = {z : 𝔼[m + 1] | z j = t} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact scalar_chart_parameter_height j t y
  · intro hz
    change z j = t at hz
    refine ⟨WithLp.toLp 2 (j.removeNth z.ofLp), ?_⟩
    rw [← hz]
    exact scalar_chart_parameter_remove j z


namespace ScalarCoareaChart

variable {m : ℕ} {u : 𝔼[m + 1] → ℝ} (C : ScalarCoareaChart u)

/-- The original points of a chart at a fixed height. -/
def sourceLevel (t : ℝ) : Set 𝔼[m + 1] := C.source ∩ {x | u x = t}

/-- The affine coordinate slice of the chart image. -/
def targetLevel (t : ℝ) : Set 𝔼[m + 1] := C.target ∩ {z | z C.coordinate = t}

/-- A Borel ambient density represents the actual Gram Jacobian of the inverse
slice on the parameter set at this height. -/
def HasSliceGramDensity (t : ℝ) (ρ : 𝔼[m + 1] → ℝ≥0∞) : Prop :=
  let ι := scalar_chart_parameter C.coordinate t
  (ρ ∘ ι) =ᵐ[volume.restrict (ι ⁻¹' C.target)]
    (fun x => ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ (C.inverse ∘ ι) x)))

theorem inverse_image_targetLevel (t : ℝ) : C.inverse '' C.targetLevel t = C.sourceLevel t := by
  rw [targetLevel, ← range_scalar_chart_parameter, ← image_preimage_eq_inter_range, image_image]
  exact C.inverse_image_slice t

/-- The chart inverse pushes the weighted affine slice onto the Hausdorff
measure of the actual original level on this chart. -/
theorem map_inverse_slice_density (t : ℝ) {ρ : 𝔼[m + 1] → ℝ≥0∞}
    (hρ : Measurable ρ) (hGram : C.HasSliceGramDensity t ρ) :
    Measure.map C.inverse (((μHE[m] : Measure 𝔼[m + 1]).restrict (C.targetLevel t)).withDensity ρ) =
      μHE[m].restrict (C.sourceLevel t) := by
  obtain ⟨_, hLip⟩ := C.inverse_lipschitz
  have hInj : InjOn C.inverse C.target := (C.inv_on.2).injOn
  have hMap := map_chart_slice_density (isometry_scalar_chart_parameter C.coordinate t)
    C.target_borel hLip hInj hρ hGram
  rw [range_scalar_chart_parameter] at hMap
  change Measure.map C.inverse (((μHE[m] : Measure 𝔼[m + 1]).restrict
    (C.targetLevel t)).withDensity ρ) = μHE[m].restrict (C.inverse '' C.targetLevel t) at hMap
  rwa [C.inverse_image_targetLevel] at hMap

/-- The weighted integral on the original level is the density integral on the
affine level in chart coordinates. -/
theorem lintegral_sourceLevel_eq_targetLevel (t : ℝ)
    {ρ w : 𝔼[m + 1] → ℝ≥0∞} (hρ : Measurable ρ) (hw : Measurable w)
    (hGram : C.HasSliceGramDensity t ρ) :
    (∫⁻ x in C.sourceLevel t, w x ∂μHE[m]) =
      ∫⁻ z in C.targetLevel t, w (C.inverse z) * ρ z ∂μHE[m] := by
  obtain ⟨_, hLip⟩ := C.inverse_lipschitz
  rw [← C.map_inverse_slice_density t hρ hGram, lintegral_map hw hLip.continuous.measurable]
  calc
    _ = ∫⁻ z in C.targetLevel t, ρ z * w (C.inverse z) ∂μHE[m] :=
      lintegral_withDensity_eq_lintegral_mul _ hρ (hw.comp hLip.continuous.measurable)
    _ = _ := lintegral_congr fun _ => mul_comm _ _

/-- The linear coordinate coarea formula integrates the identity over heights
on a single chart and gives completed measurability of its actual slice integrals. -/
theorem lintegral_sourceLevels_eq_target
    {ρ w : 𝔼[m + 1] → ℝ≥0∞} (hρ : Measurable ρ) (hw : Measurable w)
    (hGood : ∀ᵐ t : ℝ ∂volume, C.HasSliceGramDensity t ρ) :
    AEMeasurable (fun t : ℝ => ∫⁻ x in C.sourceLevel t, w x ∂μHE[m]) volume ∧
      (∫⁻ z in C.target, w (C.inverse z) * ρ z) =
        ∫⁻ t : ℝ, ∫⁻ x in C.sourceLevel t, w x ∂μHE[m] := by
  let a : 𝔼[m + 1] := EuclideanSpace.single C.coordinate 1
  have hNorm : ‖a‖ = 1 := by simp [a, PiLp.norm_single]
  have hNe : a ≠ 0 := norm_ne_zero_iff.mp (hNorm ▸ one_ne_zero)
  have hInner (z : 𝔼[m + 1]) : inner ℝ a z = z C.coordinate := by
    change inner ℝ (EuclideanSpace.single C.coordinate 1) z = _
    exact (EuclideanSpace.inner_single_left (𝕜 := ℝ) C.coordinate (1 : ℝ) z).trans (by simp)
  obtain ⟨_, hLip⟩ := C.inverse_lipschitz
  let W (z : 𝔼[m + 1]) := w (C.inverse z) * ρ z
  have hW : Measurable W := (hw.comp hLip.continuous.measurable).mul hρ
  have hLinear := linear_inner_coarea_on hNe C.target C.target_borel W hW
  have hJ (z : 𝔼[m + 1]) : ‖gradient (fun x => inner ℝ a x) z‖ = 1 := by
    rw [(has_gradient_at_linear_inner a z).gradient, hNorm]
  have hBase :
      Measurable (fun t : ℝ => ∫⁻ z in C.targetLevel t, W z ∂μHE[m]) ∧
        (∫⁻ z in C.target, W z) = ∫⁻ t : ℝ, ∫⁻ z in C.targetLevel t, W z ∂μHE[m] := by
    simp_rw [hJ, ENNReal.ofReal_one, mul_one] at hLinear
    simpa only [targetLevel, hInner, Nat.add_sub_cancel] using hLinear
  have hEq : (fun t : ℝ => ∫⁻ z in C.targetLevel t, W z ∂μHE[m]) =ᵐ[volume]
      (fun t : ℝ => ∫⁻ x in C.sourceLevel t, w x ∂μHE[m]) :=
    hGood.mono fun t ht => (C.lintegral_sourceLevel_eq_targetLevel t hρ hw ht).symm
  exact ⟨hBase.1.aemeasurable.congr hEq, hBase.2.trans (lintegral_congr_ae hEq)⟩

end ScalarCoareaChart

end MathLibrary.Analysis
