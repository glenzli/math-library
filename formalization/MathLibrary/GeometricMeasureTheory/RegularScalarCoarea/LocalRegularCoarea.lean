import MathLibrary.GeometricMeasureTheory.ScalarLevelSets.ScalarLevelSetChartJacobians
import MathLibrary.GeometricMeasureTheory.SmoothArea.SmoothInjectiveAreaFormula
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Prod

open Filter Function MeasureTheory Set
open scoped ENNReal Gradient Topology

namespace MathLibrary.GeometricMeasureTheory.ScalarLevelSetChart

open MathLibrary.Analysis

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

variable {m : ℕ} {u : 𝔼[m + 1] → ℝ} {U S : Set 𝔼[m + 1]} (C : ScalarLevelSetChart u U)

private theorem slice_rank_injective (t : ℝ) :
    InjOn (fun y => C.productChart.symm (y, t)) (C.sliceDomain t) ∧
      ∀ y ∈ C.sliceDomain t,
        Injective (fderiv ℝ (fun v => C.productChart.symm (v, t)) y) := by
  let L := (ContinuousLinearMap.fst ℝ 𝔼[m] ℝ).comp
    (scalarLevelCoordinates C.pivot).toContinuousLinearMap
  let F : 𝔼[m] → 𝔼[m + 1] := fun y => C.productChart.symm (y, t)
  have hLeft (y : 𝔼[m]) (hy : y ∈ C.sliceDomain t) : L (F y) = y := by
    have h := C.productChart.right_inv hy
    rw [C.productChart_apply] at h
    exact congrArg Prod.fst h
  have hSmooth : ContDiffOn ℝ 1 F (C.sliceDomain t) :=
    C.productChart_smooth.2.comp (contDiff_id.contDiffOn.prodMk contDiffOn_const) (fun _ h => h)
  constructor
  · intro a ha b hb hab
    exact (hLeft a ha).symm.trans ((congrArg L hab).trans (hLeft b hb))
  · intro y hy a b hab
    have hN := (C.isOpen_sliceDomain t).mem_nhds hy
    have hDeriv := ((hSmooth.contDiffAt hN).differentiableAt (by norm_num)).hasFDerivAt
    have hCongr : (L ∘ F) =ᶠ[𝓝 y] id := by
      filter_upwards [hN] with v hv using hLeft v hv
    have hComp := (L.hasFDerivAt.comp y hDeriv).unique
      ((hasFDerivAt_id y).congr_of_eventuallyEq hCongr)
    have hMap (v : 𝔼[m]) : L (fderiv ℝ F y v) = v :=
      congrArg (fun M : 𝔼[m] →L[ℝ] 𝔼[m] => M v) hComp
    exact (hMap a).symm.trans ((congrArg L hab).trans (hMap b))

private theorem slice_image_of_borel_piece (hSC : S ⊆ C.chart.source) (t : ℝ) :
    (fun y => C.productChart.symm (y, t)) '' {y | (y, t) ∈ C.productChart '' S} =
      S ∩ u ⁻¹' {t} := by
  have hSource (x : 𝔼[m + 1]) (hx : x ∈ S) : x ∈ C.productChart.source :=
    C.productChart_source_eq ▸ hSC hx
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, heq⟩, rfl⟩
    change C.productChart.symm (y, t) ∈ S ∩ u ⁻¹' {t}
    rw [← heq, C.productChart.left_inv (hSource z hz)]
    refine ⟨hz, ?_⟩
    simpa only [C.productChart_apply] using congrArg Prod.snd heq
  · rintro ⟨hx, ht⟩
    let y := (C.productChart x).1
    have hPair : (y, t) = C.productChart x := by
      refine Prod.ext (show y = (C.productChart x).1 from rfl) ?_
      rw [C.productChart_apply]
      exact ht.symm
    refine ⟨y, ⟨x, hx, hPair.symm⟩, ?_⟩
    change C.productChart.symm (y, t) = x
    rw [hPair, C.productChart.left_inv (hSource x hx)]

private theorem lintegral_gradient_product_coordinates {g : 𝔼[m + 1] → ℝ≥0∞}
    (hSC : S ⊆ C.chart.source) (hA : MeasurableSet (C.productChart '' S)) :
    (∫⁻ x in S, g x * ENNReal.ofReal ‖∇ u x‖) =
      ∫⁻ z in C.productChart '' S, g (C.productChart.symm z) * ENNReal.ofReal
        (‖∇ u (C.productChart.symm z)‖ / |(∇ u (C.productChart.symm z)) C.pivot|) := by
  let e := scalarLevelCoordinates C.pivot
  let A := C.productChart '' S
  let Ψ : 𝔼[m] × ℝ → 𝔼[m] × ℝ := e ∘ C.productChart.symm
  let w : 𝔼[m] × ℝ → ℝ≥0∞ := fun z => g (e.symm z) * ENNReal.ofReal ‖∇ u (e.symm z)‖
  have hCS : S ⊆ C.productChart.source := C.productChart_source_eq ▸ hSC
  have hAT : A ⊆ C.productChart.target := by
    rintro z ⟨x, hx, rfl⟩
    exact C.productChart.map_source (hCS hx)
  have hImage : Ψ '' A = e '' S := by
    rw [show Ψ '' A = e '' (C.productChart.symm '' A) from image_comp e _ A]
    rw [(C.productChart.leftInvOn.mono hCS).image_image]
  have hSmooth : ContDiffOn ℝ 1 Ψ C.productChart.target :=
    e.toContinuousLinearMap.contDiff.comp_contDiffOn C.productChart_smooth.2
  have hD : ∀ z ∈ A, HasFDerivWithinAt Ψ (fderiv ℝ Ψ z) A z := by
    intro z hz
    exact ((hSmooth.contDiffAt (C.productChart.open_target.mem_nhds (hAT hz))).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have hInj : InjOn Ψ A := e.injective.comp_injOn (C.productChart.symm.injOn.mono hAT)
  have hDet (z : 𝔼[m] × ℝ) (hz : z ∈ A) :
      |(fderiv ℝ Ψ z).det| = 1 / |(∇ u (C.productChart.symm z)) C.pivot| := by
    have hEq : Ψ =ᶠ[𝓝 z] fun p => (p.1, C.height p.1 p.2) := by
      filter_upwards [C.productChart.open_target.mem_nhds (hAT hz)] with p hp
      obtain ⟨y, t⟩ := p
      change e (C.productChart.symm (y, t)) = (y, C.height y t)
      rw [(C.productChart_inverse_graph hp).1]
      exact e.apply_symm_apply (y, C.height y t)
    rw [hEq.fderiv_eq]
    rcases z with ⟨y, t⟩
    exact C.productInverse_abs_det (hAT hz)
  calc
    (∫⁻ x in S, g x * ENNReal.ofReal ‖∇ u x‖) = ∫⁻ z in e '' S, w z := by
      calc
        _ = ∫⁻ x in S, w (e x) := by simp [w]
        _ = _ := (scalarLevelCoordinates_measurePreserving C.pivot).setLIntegral_comp_emb
          e.toHomeomorph.toMeasurableEquiv.measurableEmbedding w S
    _ = ∫⁻ z in A, ENNReal.ofReal |(fderiv ℝ Ψ z).det| * w (Ψ z) := by
      rw [← hImage]
      exact lintegral_image_eq_lintegral_abs_det_fderiv_mul
        ((volume : Measure 𝔼[m]).prod (volume : Measure ℝ)) hA hD hInj w
    _ = _ := by
      refine setLIntegral_congr_fun hA fun z hz => ?_
      rw [hDet z hz]
      have heq : e.symm (Ψ z) = C.productChart.symm z := e.symm_apply_apply _
      dsimp only [w]
      rw [heq, mul_comm (ENNReal.ofReal _), mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _)]
      simp only [div_eq_mul_inv, one_mul]

/-- The single-chart coarea identity on any Borel subset of the chart source.
The genuine Hausdorff fiber integrals are Borel measurable, with values in
`ℝ≥0∞`, and are represented pointwise by the Tonelli integrals in the chart.

Math Workspace anchor: h-f11a1f69f2344198
-/
theorem local_regular_coarea (hS : MeasurableSet S) (hSC : S ⊆ C.chart.source)
    {g : 𝔼[m + 1] → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun t : ℝ => ∫⁻ x in S ∩ u ⁻¹' {t}, g x
      ∂(normalizedHausdorffMeasure m : Measure 𝔼[m + 1])) ∧
    (∫⁻ x in S, g x * ENNReal.ofReal ‖∇ u x‖ ∂volume) =
      ∫⁻ t, (∫⁻ x in S ∩ u ⁻¹' {t}, g x
        ∂(normalizedHausdorffMeasure m : Measure 𝔼[m + 1])) ∂volume := by
  classical
  let A := C.productChart '' S
  let T := C.productChart.target
  let v : 𝔼[m] × ℝ → 𝔼[m + 1] := C.productChart.symm
  have hT : MeasurableSet T := C.productChart.open_target.measurableSet
  let v₀ := T.piecewise v (fun _ => (0 : 𝔼[m + 1]))
  have hv₀ : Measurable v₀ :=
    C.productChart.continuousOn_symm.measurable_piecewise continuousOn_const hT
  have hCS : S ⊆ C.productChart.source := C.productChart_source_eq ▸ hSC
  have hAT : A ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    exact C.productChart.map_source (hCS hx)
  have hA : MeasurableSet A := by
    have hEq : A = T ∩ v₀ ⁻¹' S := by
      dsimp only [A]
      rw [C.productChart.image_eq_target_inter_inv_preimage hCS]
      ext z
      by_cases hz : z ∈ T <;> simp [v₀, v, T, hz]
    rw [hEq]
    exact hT.inter (hv₀ hS)
  have hGrad : ContinuousOn (fun z => ∇ u (v z)) T := by
    have huGrad : ContinuousOn (∇ u) C.chart.source :=
      (InnerProductSpace.toDual ℝ 𝔼[m + 1]).symm.continuous.comp_continuousOn
        (C.scalar_smooth.continuousOn_fderiv_of_isOpen C.chart.open_source le_rfl)
    refine huGrad.comp C.productChart.continuousOn_symm ?_
    intro z hz
    rw [← C.productChart_source_eq]
    exact C.productChart.map_target hz
  let a : 𝔼[m] × ℝ → ℝ := fun z => ‖∇ u (v z)‖ / |(∇ u (v z)) C.pivot|
  have ha : ContinuousOn a T := by
    have hPartial := (EuclideanSpace.proj (𝕜 := ℝ) C.pivot).continuous.comp_continuousOn hGrad
    refine hGrad.norm.div hPartial.abs ?_
    intro z hz
    refine abs_ne_zero.mpr (C.pivot_nonzero _ ?_)
    rw [← C.productChart_source_eq]
    exact C.productChart.map_target hz
  let a₀ := T.piecewise a (fun _ => (0 : ℝ))
  have ha₀ : Measurable a₀ := ha.measurable_piecewise continuousOn_const hT
  let F : 𝔼[m] × ℝ → ℝ≥0∞ := fun z => g (v₀ z) * ENNReal.ofReal (a₀ z)
  have hF : Measurable F := (hg.comp hv₀).mul ha₀.ennreal_ofReal
  have hFAt (z : 𝔼[m] × ℝ) (hz : z ∈ A) : F z = g (v z) * ENNReal.ofReal (a z) := by
    simp [F, v₀, a₀, hAT hz]
  let H := A.indicator F
  have hH : Measurable H := hF.indicator hA
  have hSlice (t : ℝ) :
      (∫⁻ x in S ∩ u ⁻¹' {t}, g x ∂(normalizedHausdorffMeasure m : Measure 𝔼[m + 1])) =
      ∫⁻ y : 𝔼[m], H (y, t) := by
    let B : Set 𝔼[m] := {y | (y, t) ∈ A}
    let G : 𝔼[m] → 𝔼[m + 1] := fun y => v (y, t)
    have hB : MeasurableSet B := hA.preimage (measurable_id.prodMk measurable_const)
    have hBT : B ⊆ C.sliceDomain t := fun _ hy => hAT hy
    have hG : ContDiffOn ℝ 1 G (C.sliceDomain t) :=
      C.productChart_smooth.2.comp (contDiff_id.contDiffOn.prodMk contDiffOn_const) (fun _ h => h)
    obtain ⟨hInj, hRank⟩ := C.slice_rank_injective t
    calc
      _ = ∫⁻ x in G '' B, g x ∂(normalizedHausdorffMeasure m : Measure 𝔼[m + 1]) := by
        rw [C.slice_image_of_borel_piece hSC t]
      _ = ∫⁻ y in B, g (G y) * rectifiableAreaDensity G y :=
        smoothInjective_areaFormula_weighted_ambient (C.isOpen_sliceDomain t) hB hBT hG hInj hRank hg
      _ = ∫⁻ y in B, F (y, t) := by
        refine setLIntegral_congr_fun hB fun y hy => ?_
        rw [hFAt (y, t) hy]
        change g (G y) * ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ G y)) = _
        rw [(C.slice_area_factors (hBT hy)).1]
      _ = _ := by
        rw [← lintegral_indicator hB]
        refine lintegral_congr fun y => ?_
        change B.indicator (fun y => F (y, t)) y = A.indicator F (y, t)
        by_cases hy : y ∈ B
        · rw [indicator_of_mem hy, indicator_of_mem (s := A) hy]
        · rw [indicator_of_notMem hy, indicator_of_notMem (s := A) hy]
  refine ⟨(funext hSlice).symm ▸ hH.lintegral_prod_left', ?_⟩
  calc
    _ = ∫⁻ z in A, F z := by
      refine (C.lintegral_gradient_product_coordinates hSC hA).trans ?_
      exact setLIntegral_congr_fun hA fun z hz => (hFAt z hz).symm
    _ = ∫⁻ z, H z := (lintegral_indicator hA _).symm
    _ = ∫⁻ t : ℝ, ∫⁻ y : 𝔼[m], H (y, t) := lintegral_prod_symm' H hH
    _ = _ := lintegral_congr fun t => (hSlice t).symm

end MathLibrary.GeometricMeasureTheory.ScalarLevelSetChart
