import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalIntrinsicShape
import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalChartArea

/-! # Continuous intrinsic shape field -/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "P[" m "]" => EuclideanSpace ℝ (Fin m)
local notation "E[" m "]" => EuclideanSpace ℝ (Fin (m + 1))

variable {m : ℕ} {M : Set (E[m])} {ν : M → E[m]} {x : M}

private def chartAugmentation (c : ShortNormalEmbeddedChart m M ν x) (u : P[m]) :
    P[m] × ℝ →L[ℝ] E[m] :=
  shortNormalChartDerivative (fderiv ℝ c.position u) (c.normal u)

private theorem chartAugmentation_equiv (c : ShortNormalEmbeddedChart m M ν x)
    (hunit : ∀ y, ‖ν y‖ = 1) {u : P[m]} (hu : u ∈ c.coordinates.source) :
    ∃ e : (P[m] × ℝ) ≃L[ℝ] E[m], (e : P[m] × ℝ →L[ℝ] E[m]) = chartAugmentation c u := by
  have hNonzero : c.normal u ≠ 0 :=
    norm_ne_zero_iff.mp ((hunit (c.coordinates u)).trans_ne one_ne_zero)
  exact exists_short_normal_chart_derivative_equiv (fderiv ℝ c.position u) (c.normal u)
    (c.regularOn u hu) hNonzero (c.orthogonalOn u hu)

private def chartShapeAlong (c : ShortNormalEmbeddedChart m M ν x) (u : P[m]) :
    E[m] →L[ℝ] E[m] :=
  (fderiv ℝ c.normal u).comp
    ((ContinuousLinearMap.fst ℝ P[m] ℝ).comp (ContinuousLinearMap.inverse (chartAugmentation c u)))

private theorem chartShapeAlong_eq_center (c : ShortNormalEmbeddedChart m M ν x)
    (e : (P[m] × ℝ) ≃L[ℝ] E[m]) (he : (e : (P[m] × ℝ) →L[ℝ] E[m]) =
      chartAugmentation c c.center) :
    chartShapeAlong c c.center = shortNormalChartAmbientShape c e := by
  rw [chartShapeAlong, ← he, ContinuousLinearMap.inverse_equiv]
  rfl

private theorem continuousOn_chartShapeAlong (c : ShortNormalEmbeddedChart m M ν x)
    (hν : Continuous ν) (hunit : ∀ y, ‖ν y‖ = 1) :
    ContinuousOn (chartShapeAlong c) c.coordinates.source := by
  have hNormalSmooth := c.normal_contDiffOn hν hunit
  have hPositionDerivative : ContinuousOn (fderiv ℝ c.position) c.coordinates.source :=
    c.smoothOn.continuousOn_fderiv_of_isOpen c.coordinates.open_source (by norm_num)
  have hNormalDerivative : ContinuousOn (fderiv ℝ c.normal) c.coordinates.source :=
    hNormalSmooth.continuousOn_fderiv_of_isOpen c.coordinates.open_source le_rfl
  have hAug : ContinuousOn (chartAugmentation c) c.coordinates.source := by
    let normalAxis := ContinuousLinearMap.smulRightL ℝ (P[m] × ℝ) E[m]
      (ContinuousLinearMap.snd ℝ P[m] ℝ)
    exact (hPositionDerivative.clm_comp continuousOn_const).add
      (normalAxis.continuous.comp_continuousOn hNormalSmooth.continuousOn)
  have hInverse :
      ContinuousOn (fun u => ContinuousLinearMap.inverse (chartAugmentation c u))
        c.coordinates.source := by
    intro u hu
    obtain ⟨e, he⟩ := chartAugmentation_equiv c hunit hu
    have hInvAt : ContinuousAt ContinuousLinearMap.inverse (chartAugmentation c u) := by
      rw [← he]
      exact (contDiffAt_map_inverse (n := 0) e).continuousAt
    exact hInvAt.comp_continuousWithinAt (hAug u hu)
  exact hNormalDerivative.clm_comp (continuousOn_const.clm_comp hInverse)

/-- The derivative of the chosen normal gives a continuous ambient linear
map field. Its value agrees with the genuine calculation in every
embedded chart through the point. -/
theorem exists_short_normal_shape_field
    (charts : ∀ x, Nonempty (ShortNormalEmbeddedChart m M ν x))
    (hν : Continuous ν) (hunit : ∀ x, ‖ν x‖ = 1) :
    ∃ A : M → (E[m] →L[ℝ] E[m]), Continuous A ∧
      ∀ (x : M) (c : ShortNormalEmbeddedChart m M ν x)
        (e : (P[m] × ℝ) ≃L[ℝ] E[m]),
        (e : (P[m] × ℝ) →L[ℝ] E[m]) =
          shortNormalChartDerivative (fderiv ℝ c.position c.center) (c.normal c.center) →
        A x = shortNormalChartAmbientShape c e := by
  let chosen (p : M) := Classical.choice (charts p)
  let A (p : M) := chartShapeAlong (chosen p) (chosen p).center
  have hAgree (p : M) (c : ShortNormalEmbeddedChart m M ν p) (e : (P[m] × ℝ) ≃L[ℝ] E[m])
      (he : (e : (P[m] × ℝ) →L[ℝ] E[m]) = chartAugmentation c c.center) :
      A p = shortNormalChartAmbientShape c e := by
    obtain ⟨e₀, he₀⟩ := chartAugmentation_equiv (chosen p) hunit (chosen p).center_mem
    exact (chartShapeAlong_eq_center (chosen p) e₀ he₀).trans
      (short_normal_chart_ambient_shape_eq (chosen p) c hν hunit he₀ he)
  refine ⟨A, ?_, hAgree⟩
  rw [continuous_iff_continuousAt]
  intro p
  let c := chosen p
  have hpTarget : p ∈ c.coordinates.target :=
    (congrArg (fun y : M => y ∈ c.coordinates.target) c.center_eq).mp
      (c.coordinates.map_source c.center_mem)
  have hCenter : c.coordinates.symm p = c.center :=
    (congrArg c.coordinates.symm c.center_eq.symm).trans (c.coordinates.left_inv c.center_mem)
  have hAt : ContinuousAt (chartShapeAlong c) (c.coordinates.symm p) := by
    rw [hCenter]
    exact (continuousOn_chartShapeAlong c hν hunit c.center c.center_mem).continuousAt
      (c.coordinates.open_source.mem_nhds c.center_mem)
  have hGerm : A =ᶠ[𝓝 p] (chartShapeAlong c ∘ c.coordinates.symm) := by
    filter_upwards [c.coordinates.open_target.mem_nhds hpTarget] with q hq
    let u := c.coordinates.symm q
    have hu : u ∈ c.coordinates.source := c.coordinates.map_target hq
    have hq' : c.coordinates u = q := c.coordinates.right_inv hq
    let d := c.recenter u hu
    obtain ⟨e, he⟩ := chartAugmentation_equiv d hunit d.center_mem
    calc
      A q = A (c.coordinates u) := congrArg A hq'.symm
      _ = shortNormalChartAmbientShape d e := hAgree (c.coordinates u) d e he
      _ = (chartShapeAlong c ∘ c.coordinates.symm) q := (chartShapeAlong_eq_center d e he).symm
  exact (hAt.comp (c.coordinates.continuousAt_symm hpTarget)).congr_of_eventuallyEq hGerm

end MathLibrary.GeometricMeasureTheory
