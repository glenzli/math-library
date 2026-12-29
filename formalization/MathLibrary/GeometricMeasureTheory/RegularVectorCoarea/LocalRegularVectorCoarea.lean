import MathLibrary.GeometricMeasureTheory.VectorCoareaTargetChange.CoareaTargetJacobian
import MathLibrary.GeometricMeasureTheory.SmoothArea.SmoothInjectiveAreaFormula
import MathLibrary.Analysis.AreaFormula.RelativeJacobianComparison
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Prod

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MathLibrary.Analysis MeasureTheory Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem continuous_coarea_gram {d k : ℕ} :
    Continuous (coarea_gram_jacobian : (𝔼[d] →L[ℝ] 𝔼[k]) → ℝ) := by
  rw [show (coarea_gram_jacobian : (𝔼[d] →L[ℝ] 𝔼[k]) → ℝ) =
      (fun A => rectangular_gram_jacobian A.adjoint) from
    funext coarea_gram_jacobian_eq_rectangular_gram_jacobian_adjoint]
  exact continuous_rectangular_gram_jacobian.comp ContinuousLinearMap.adjoint.continuous

section Chart

variable {d m k : ℕ} {f : 𝔼[d] → 𝔼[k]}
    {e : 𝔼[d] ≃L[ℝ] 𝔼[m] × 𝔼[k]} {C : OpenPartialHomeomorph 𝔼[d] (𝔼[m] × 𝔼[k])}
    {S : Set 𝔼[d]}

private theorem vector_slice_open (t : 𝔼[k]) :
    IsOpen {y : 𝔼[m] | (y, t) ∈ C.target} :=
  C.open_target.preimage (continuous_id.prodMk continuous_const)

private theorem vector_slice_rank
    (hCoord : ∀ x ∈ C.source, C x = ((e x).1, f x))
    (hInverse : ContDiffOn ℝ 1 C.symm C.target) (t : 𝔼[k]) :
    InjOn (fun y => C.symm (y, t)) {y : 𝔼[m] | (y, t) ∈ C.target} ∧
      ∀ y : 𝔼[m], (y, t) ∈ C.target →
        Injective (fderiv ℝ (fun v => C.symm (v, t)) y) := by
  let L := (ContinuousLinearMap.fst ℝ 𝔼[m] 𝔼[k]).comp e.toContinuousLinearMap
  let F : 𝔼[m] → 𝔼[d] := fun y => C.symm (y, t)
  let D : Set 𝔼[m] := {y | (y, t) ∈ C.target}
  have hLeft (y : 𝔼[m]) (hy : y ∈ D) : L (F y) = y := by
    have h := C.right_inv hy
    rw [hCoord _ (C.map_target hy)] at h
    exact congrArg Prod.fst h
  have hSmooth : ContDiffOn ℝ 1 F D :=
    hInverse.comp (contDiff_id.contDiffOn.prodMk contDiffOn_const) (fun _ hy => hy)
  constructor
  · intro a ha b hb hab
    exact (hLeft a ha).symm.trans ((congrArg L hab).trans (hLeft b hb))
  · intro y hy a b hab
    have hN := (vector_slice_open (C := C) t).mem_nhds hy
    have hD := ((hSmooth.contDiffAt hN).differentiableAt (by norm_num)).hasFDerivAt
    have hCongr : (L ∘ F) =ᶠ[𝓝 y] id := by
      filter_upwards [hN] with v hv using hLeft v hv
    have hComp := (L.hasFDerivAt.comp y hD).unique ((hasFDerivAt_id y).congr_of_eventuallyEq hCongr)
    have hMap (v : 𝔼[m]) : L (fderiv ℝ F y v) = v :=
      congrArg (fun M : 𝔼[m] →L[ℝ] 𝔼[m] => M v) hComp
    exact (hMap a).symm.trans ((congrArg L hab).trans (hMap b))

/-- The inverse image of a horizontal section of the chart image is the true
level fiber of its original piece, point for point.

Math Workspace anchor: h-b68fd9ede9ceb271
-/
theorem vector_coarea_slice_image
    (hCoord : ∀ x ∈ C.source, C x = ((e x).1, f x)) (hSC : S ⊆ C.source) (t : 𝔼[k]) :
    (fun y => C.symm (y, t)) '' {y | (y, t) ∈ C '' S} = S ∩ f ⁻¹' {t} := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, heq⟩, rfl⟩
    change C.symm (y, t) ∈ S ∩ f ⁻¹' {t}
    rw [← heq, C.left_inv (hSC hz)]
    refine ⟨hz, ?_⟩
    simpa only [hCoord _ (hSC hz)] using congrArg Prod.snd heq
  · rintro ⟨hx, ht⟩
    let y := (C x).1
    have hPair : (y, t) = C x := by
      refine Prod.ext rfl ?_
      rw [hCoord _ (hSC hx)]
      exact ht.symm
    refine ⟨y, ⟨x, hx, hPair.symm⟩, ?_⟩
    change C.symm (y, t) = x
    rw [hPair, C.left_inv (hSC hx)]

private theorem vector_coarea_chart_volume_change
    (he : MeasurePreserving e volume ((volume : Measure 𝔼[m]).prod (volume : Measure 𝔼[k])))
    (hInverse : ContDiffOn ℝ 1 C.symm C.target)
    (hSC : S ⊆ C.source) (hA : MeasurableSet (C '' S)) (g : 𝔼[d] → ℝ≥0∞) :
    (∫⁻ x in S, g x * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f x))) =
      ∫⁻ z in C '' S, g (C.symm z) * ENNReal.ofReal
        (coarea_gram_jacobian (fderiv ℝ f (C.symm z)) *
          |(fderiv ℝ (e ∘ C.symm) z).det|) ∂((volume : Measure 𝔼[m]).prod (volume : Measure 𝔼[k])) := by
  let A := C '' S
  let Ψ : 𝔼[m] × 𝔼[k] → 𝔼[m] × 𝔼[k] := e ∘ C.symm
  let w : 𝔼[m] × 𝔼[k] → ℝ≥0∞ := fun z =>
    g (e.symm z) * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f (e.symm z)))
  have hAT : A ⊆ C.target := by
    rintro z ⟨x, hx, rfl⟩
    exact C.map_source (hSC hx)
  have hImage : Ψ '' A = e '' S := by
    rw [show Ψ '' A = e '' (C.symm '' A) from image_comp e _ A]
    rw [(C.leftInvOn.mono hSC).image_image]
  have hSmooth : ContDiffOn ℝ 1 Ψ C.target :=
    e.toContinuousLinearMap.contDiff.comp_contDiffOn hInverse
  have hD : ∀ z ∈ A, HasFDerivWithinAt Ψ (fderiv ℝ Ψ z) A z := by
    intro z hz
    exact ((hSmooth.contDiffAt (C.open_target.mem_nhds (hAT hz))).differentiableAt
      (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have hInj : InjOn Ψ A := e.injective.comp_injOn (C.symm.injOn.mono hAT)
  calc
    _ = ∫⁻ x in S, w (e x) := by simp [w]
    _ = ∫⁻ z in e '' S, w z ∂((volume : Measure 𝔼[m]).prod (volume : Measure 𝔼[k])) :=
      he.setLIntegral_comp_emb e.toHomeomorph.toMeasurableEquiv.measurableEmbedding w S
    _ = ∫⁻ z in A, ENNReal.ofReal |(fderiv ℝ Ψ z).det| * w (Ψ z)
        ∂((volume : Measure 𝔼[m]).prod (volume : Measure 𝔼[k])) := by
      rw [← hImage]
      exact lintegral_image_eq_lintegral_abs_det_fderiv_mul
        ((volume : Measure 𝔼[m]).prod (volume : Measure 𝔼[k])) hA hD hInj w
    _ = _ := by
      apply setLIntegral_congr_fun hA
      intro z _
      have heq : e.symm (Ψ z) = C.symm z := e.symm_apply_apply _
      dsimp only [w]
      have hNonneg : 0 ≤ coarea_gram_jacobian (fderiv ℝ f (C.symm z)) := Real.sqrt_nonneg _
      rw [heq, mul_comm (ENNReal.ofReal _), mul_assoc, ← ENNReal.ofReal_mul hNonneg]

/-- The weighted vector coarea identity on a genuine single chart, with
the actual normalized Hausdorff measure of every Borel section. The input
identity is the pointwise derivative ratio of the local chart.

Math Workspace anchor: h-b68fd9ede9ceb271
-/
theorem local_regular_vector_coarea
    (he : MeasurePreserving e volume ((volume : Measure 𝔼[m]).prod (volume : Measure 𝔼[k])))
    (hCoord : ∀ x ∈ C.source, C x = ((e x).1, f x))
    (hF : ContDiffOn ℝ 1 f C.source) (hInverse : ContDiffOn ℝ 1 C.symm C.target)
    (hRatio : ∀ z ∈ C.target,
      rectangular_gram_jacobian (fderiv ℝ (fun y : 𝔼[m] => C.symm (y, z.2)) z.1) =
        coarea_gram_jacobian (fderiv ℝ f (C.symm z)) * |(fderiv ℝ (e ∘ C.symm) z).det|)
    (hS : MeasurableSet S) (hSC : S ⊆ C.source)
    {g : 𝔼[d] → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun t : 𝔼[k] => ∫⁻ x in S ∩ f ⁻¹' {t}, g x
      ∂(normalizedHausdorffMeasure m : Measure 𝔼[d])) ∧
    (∫⁻ x in S, g x * ENNReal.ofReal (coarea_gram_jacobian (fderiv ℝ f x))) =
      ∫⁻ t : 𝔼[k], ∫⁻ x in S ∩ f ⁻¹' {t}, g x
        ∂(normalizedHausdorffMeasure m : Measure 𝔼[d]) := by
  classical
  let A := C '' S
  let T := C.target
  let v : 𝔼[m] × 𝔼[k] → 𝔼[d] := C.symm
  let v₀ := T.piecewise v (fun _ => (0 : 𝔼[d]))
  have hT : MeasurableSet T := C.open_target.measurableSet
  have hv₀ : Measurable v₀ := C.continuousOn_symm.measurable_piecewise continuousOn_const hT
  have hAT : A ⊆ T := by
    rintro z ⟨x, hx, rfl⟩
    exact C.map_source (hSC hx)
  have hA : MeasurableSet A := by
    have hEq : A = T ∩ v₀ ⁻¹' S := by
      dsimp only [A]
      rw [C.image_eq_target_inter_inv_preimage hSC]
      ext z
      by_cases hz : z ∈ T <;> simp [v₀, v, T, hz]
    rw [hEq]
    exact hT.inter (hv₀ hS)
  let a : 𝔼[m] × 𝔼[k] → ℝ := fun z =>
    coarea_gram_jacobian (fderiv ℝ f (v z)) * |(fderiv ℝ (e ∘ v) z).det|
  have ha : ContinuousOn a T := by
    have hJ := continuous_coarea_gram.comp_continuousOn
      ((hF.continuousOn_fderiv_of_isOpen C.open_source le_rfl).comp C.continuousOn_symm C.symm_mapsTo)
    have hSmooth : ContDiffOn ℝ 1 (e ∘ v) T := e.toContinuousLinearMap.contDiff.comp_contDiffOn hInverse
    have hD := (continuous_abs.comp ContinuousLinearMap.continuous_det).comp_continuousOn
      (hSmooth.continuousOn_fderiv_of_isOpen C.open_target le_rfl)
    exact hJ.mul hD
  let a₀ := T.piecewise a (fun _ => (0 : ℝ))
  have ha₀ : Measurable a₀ := ha.measurable_piecewise continuousOn_const hT
  let F : 𝔼[m] × 𝔼[k] → ℝ≥0∞ := fun z => g (v₀ z) * ENNReal.ofReal (a₀ z)
  have hFMeas : Measurable F := (hg.comp hv₀).mul ha₀.ennreal_ofReal
  have hFAt (z : 𝔼[m] × 𝔼[k]) (hz : z ∈ A) : F z = g (v z) * ENNReal.ofReal (a z) := by
    simp [F, v₀, a₀, hAT hz]
  let H := A.indicator F
  have hH : Measurable H := hFMeas.indicator hA
  have hSlice (t : 𝔼[k]) :
      (∫⁻ x in S ∩ f ⁻¹' {t}, g x ∂(normalizedHausdorffMeasure m : Measure 𝔼[d])) =
      ∫⁻ y : 𝔼[m], H (y, t) := by
    let B : Set 𝔼[m] := {y | (y, t) ∈ A}
    let D : Set 𝔼[m] := {y | (y, t) ∈ T}
    let G : 𝔼[m] → 𝔼[d] := fun y => v (y, t)
    have hB : MeasurableSet B := hA.preimage (measurable_id.prodMk measurable_const)
    have hBD : B ⊆ D := fun _ hy => hAT hy
    have hG : ContDiffOn ℝ 1 G D :=
      hInverse.comp (contDiff_id.contDiffOn.prodMk contDiffOn_const) (fun _ hy => hy)
    obtain ⟨hInj, hRank⟩ := vector_slice_rank hCoord hInverse t
    calc
      _ = ∫⁻ x in G '' B, g x ∂(normalizedHausdorffMeasure m : Measure 𝔼[d]) := by
        rw [vector_coarea_slice_image hCoord hSC t]
      _ = ∫⁻ y in B, g (G y) * rectifiableAreaDensity G y :=
        smoothInjective_areaFormula_weighted_ambient (vector_slice_open (C := C) t) hB hBD hG hInj hRank hg
      _ = ∫⁻ y in B, F (y, t) := by
        refine setLIntegral_congr_fun hB fun y hy => ?_
        rw [hFAt (y, t) hy]
        change g (G y) * ENNReal.ofReal (rectangular_gram_jacobian (fderiv ℝ G y)) = _
        rw [hRatio (y, t) (hBD hy)]
      _ = _ := by
        rw [← lintegral_indicator hB]
        refine lintegral_congr fun y => ?_
        change B.indicator (fun y => F (y, t)) y = A.indicator F (y, t)
        by_cases hy : y ∈ B
        · rw [indicator_of_mem hy, indicator_of_mem (s := A) hy]
        · rw [indicator_of_notMem hy, indicator_of_notMem (s := A) hy]
  refine ⟨(funext hSlice).symm ▸ hH.lintegral_prod_left', ?_⟩
  calc
    _ = ∫⁻ z in A, F z ∂((volume : Measure 𝔼[m]).prod (volume : Measure 𝔼[k])) := by
      refine (vector_coarea_chart_volume_change he hInverse hSC hA g).trans ?_
      exact setLIntegral_congr_fun hA fun z hz => (hFAt z hz).symm
    _ = ∫⁻ z, H z ∂((volume : Measure 𝔼[m]).prod (volume : Measure 𝔼[k])) :=
      (lintegral_indicator hA _).symm
    _ = ∫⁻ t : 𝔼[k], ∫⁻ y : 𝔼[m], H (y, t) := lintegral_prod_symm' H hH
    _ = _ := lintegral_congr fun t => (hSlice t).symm

end Chart

end MathLibrary.GeometricMeasureTheory
