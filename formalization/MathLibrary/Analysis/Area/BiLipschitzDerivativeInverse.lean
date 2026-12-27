import MathLibrary.Analysis.Area.LinearHausdorffArea
import MathLibrary.Analysis.Area.RelativeLinearImageMeasure
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.LinearAlgebra.Determinant

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem euclidean_lipschitzOn_image_null {n : ℕ} {g : 𝔼[n] → 𝔼[n]} {K : ℝ≥0}
    {V N : Set (𝔼[n])} (hg : LipschitzOnWith K g V) (hNV : N ⊆ V) (hNull : volume N = 0) :
    volume (g '' N) = 0 := by
  have hVolume : (μHE[n] : Measure 𝔼[n]) = volume :=
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume n
  rw [← hVolume] at hNull ⊢
  apply le_antisymm _ (zero_le _)
  exact (euclideanHausdorffMeasure_image_le_of_lipschitzOnWith (hg.mono hNV) n).trans
    (by rw [hNull, mul_zero])

/-- The Fréchet derivatives of inverse Lipschitz maps between open Euclidean sets
are inverse almost everywhere in the domain. The inverse's nondifferentiability
set in the target is transported by the actual inverse before taking the a.e. intersection.

Math Workspace anchor: h-dd19d021ab2e9839
-/
theorem ae_biLipschitz_inverse_fderiv {n : ℕ} {f g : 𝔼[n] → 𝔼[n]}
    {U V : Set (𝔼[n])} {Kf Kg : ℝ≥0} (hU : IsOpen U) (hV : IsOpen V)
    (hf : LipschitzOnWith Kf f U) (hg : LipschitzOnWith Kg g V)
    (hBij : BijOn f U V) (hInv : InvOn g f U V) :
    ∀ᵐ x ∂volume.restrict U,
      DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g (f x) ∧
      (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ (𝔼[n]) ∧
      (fderiv ℝ f x).comp (fderiv ℝ g (f x)) = ContinuousLinearMap.id ℝ (𝔼[n]) := by
  let bad := {y ∈ V | ¬ DifferentiableAt ℝ g y}
  have hBad : volume bad = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hg.ae_differentiableWithinAt_of_mem (μ := volume)] with y hy
    intro hbad
    exact hbad.2 ((hy hbad.1).differentiableAt (hV.mem_nhds hbad.1))
  have hBadImage : volume (g '' bad) = 0 :=
    euclidean_lipschitzOn_image_null hg (fun _ hy => hy.1) hBad
  have hAvoid : ∀ᵐ x ∂volume.restrict U, x ∉ g '' bad :=
    ae_mono Measure.restrict_le_self (measure_eq_zero_iff_ae_notMem.mp hBadImage)
  filter_upwards [ae_restrict_mem hU.measurableSet,
    hf.ae_differentiableWithinAt (μ := volume) hU.measurableSet, hAvoid] with x hx hfx hAvoidX
  have hF : DifferentiableAt ℝ f x := hfx.differentiableAt (hU.mem_nhds hx)
  have hxV : f x ∈ V := hBij.mapsTo hx
  have hG : DifferentiableAt ℝ g (f x) := by
    by_contra hFail
    exact hAvoidX ⟨f x, ⟨hxV, hFail⟩, hInv.1 hx⟩
  refine ⟨hF, hG, ?_, ?_⟩
  · have hComp := hG.hasFDerivAt.comp x hF.hasFDerivAt
    have hId : HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ (𝔼[n])) x := by
      refine (hasFDerivAt_id x).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hx] with z hz
      exact hInv.1 hz
    exact hComp.unique hId
  · have hFAtInverse : HasFDerivAt f (fderiv ℝ f x) (g (f x)) := by
      simpa only [hInv.1 hx] using hF.hasFDerivAt
    have hComp := hFAtInverse.comp (f x) hG.hasFDerivAt
    have hId : HasFDerivAt (f ∘ g) (ContinuousLinearMap.id ℝ (𝔼[n])) (f x) := by
      refine (hasFDerivAt_id (f x)).congr_of_eventuallyEq ?_
      filter_upwards [hV.mem_nhds hxV] with z hz
      exact hInv.2 hz
    exact hComp.unique hId

/-- Almost everywhere in the domain of a Euclidean bi-Lipschitz bijection, the
Gram Jacobian is positive and the inverse Gram Jacobian at the image point is its reciprocal.

Math Workspace anchor: h-dd19d021ab2e9839
-/
theorem ae_biLipschitz_inverse_gram_jacobian {n : ℕ} {f g : 𝔼[n] → 𝔼[n]}
    {U V : Set (𝔼[n])} {Kf Kg : ℝ≥0} (hU : IsOpen U) (hV : IsOpen V)
    (hf : LipschitzOnWith Kf f U) (hg : LipschitzOnWith Kg g V)
    (hBij : BijOn f U V) (hInv : InvOn g f U V) :
    ∀ᵐ x ∂volume.restrict U,
      0 < rectangular_gram_jacobian (fderiv ℝ f x) ∧
      rectangular_gram_jacobian (fderiv ℝ g (f x)) =
        1 / rectangular_gram_jacobian (fderiv ℝ f x) := by
  filter_upwards [ae_biLipschitz_inverse_fderiv hU hV hf hg hBij hInv] with x hx
  let A := (fderiv ℝ f x).toLinearMap
  let B := (fderiv ℝ g (f x)).toLinearMap
  have hComp : B.comp A = LinearMap.id := congrArg ContinuousLinearMap.toLinearMap hx.2.2.1
  have hDet : LinearMap.det B * LinearMap.det A = 1 := by
    rw [← LinearMap.det_comp, hComp, LinearMap.det_id]
  have hAbs : |LinearMap.det B| * |LinearMap.det A| = 1 := by
    rw [← abs_mul, hDet, abs_one]
  have hPos : 0 < |LinearMap.det A| := by
    by_contra! hNot
    have hZero := le_antisymm hNot (abs_nonneg (LinearMap.det A))
    rw [hZero, mul_zero] at hAbs
    exact zero_ne_one hAbs
  simp only [rectangular_gram_jacobian_eq_abs_det]
  exact ⟨hPos, (eq_div_iff hPos.ne').mpr hAbs⟩

end MathLibrary.Analysis
