import MathLibrary.Analysis.CoareaFormula.ScalarCoareaChart
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.Jacobian

namespace MathLibrary.Analysis

open Function MeasureTheory Set
open scoped BigOperators ENNReal Matrix

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Replacing one Euclidean coordinate by a linear readout multiplies the
determinant by the coefficient of that coordinate. -/
theorem det_scalar_chart_linear {m : ℕ} (j : Fin (m + 1)) (L : 𝔼[m + 1] →L[ℝ] ℝ) :
    (scalar_chart_linear j L).det = L (EuclideanSpace.single j 1) := by
  let B := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
  let c (k : Fin (m + 1)) := L (EuclideanSpace.single k 1)
  let M := LinearMap.toMatrix B B (scalar_chart_linear j L).toLinearMap
  have hRows : M = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).updateRow j c := by
    ext i k
    change (LinearMap.toMatrix B B (scalar_chart_linear j L).toLinearMap) i k = _
    rw [LinearMap.toMatrix_apply]
    change (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).repr
        (scalar_chart_linear j L (EuclideanSpace.basisFun (Fin (m + 1)) ℝ k)) i = _
    rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, scalar_chart_linear_apply]
    by_cases hij : i = j
    · subst i
      simp [c]
    · rw [scalar_chart_replace_other hij]
      simp [Matrix.updateRow_apply, Matrix.one_apply, hij, PiLp.single_apply]
  have hRow : (∑ k, c k • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) k) = c := by
    funext k
    simp [Matrix.one_apply, mul_ite]
  have hDet := Matrix.det_updateRow_sum (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) j c
  rw [hRow, Matrix.det_one, smul_eq_mul, mul_one] at hDet
  change LinearMap.det (scalar_chart_linear j L).toLinearMap = c j
  rw [← LinearMap.det_toMatrix B, show LinearMap.toMatrix B B (scalar_chart_linear j L).toLinearMap =
    (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).updateRow j c from hRows]
  exact hDet

namespace ScalarCoareaChart

variable {m : ℕ} {u : 𝔼[m + 1] → ℝ} (C : ScalarCoareaChart u)

/-- The gradient-to-partial ratio at the inverse image of a chart point. -/
noncomputable def areaDensity (z : 𝔼[m + 1]) : ℝ≥0∞ :=
  ENNReal.ofReal (‖gradient u (C.inverse z)‖ / |gradient u (C.inverse z) C.coordinate|)

theorem measurable_areaDensity : Measurable C.areaDensity := by
  obtain ⟨_, hLip⟩ := C.inverse_lipschitz
  have hGradient : Measurable (gradient u) :=
    (InnerProductSpace.toDual ℝ 𝔼[m + 1]).symm.continuous.measurable.comp (measurable_fderiv ℝ u)
  have hA : Measurable (fun z => gradient u (C.inverse z)) :=
    hGradient.comp hLip.continuous.measurable
  have hCoord : Measurable (fun z => gradient u (C.inverse z) C.coordinate) :=
    (EuclideanSpace.proj C.coordinate : 𝔼[m + 1] →L[ℝ] ℝ).continuous.measurable.comp hA
  exact ENNReal.continuous_ofReal.measurable.comp (hA.norm.div (continuous_abs.measurable.comp hCoord))

theorem det_fderiv_forward {x : 𝔼[m + 1]} (hx : x ∈ C.source) :
    (fderiv ℝ C.forward x).det = gradient u x C.coordinate := by
  rw [forward, fderiv_scalar_chart_replace C.coordinate (C.differentiable x hx), det_scalar_chart_linear,
    (C.differentiable x hx).hasGradientAt.fderiv_apply]
  exact (EuclideanSpace.inner_single_right (𝕜 := ℝ) C.coordinate (1 : ℝ) (gradient u x)).trans
    (by simp)

theorem det_fderiv_forward_ne_zero {x : 𝔼[m + 1]} (hx : x ∈ C.source) :
    (fderiv ℝ C.forward x).det ≠ 0 := by
  rw [forward, fderiv_scalar_chart_replace C.coordinate (C.differentiable x hx), det_scalar_chart_linear]
  exact C.partial_ne_zero x hx

theorem forward_density_cancellation {x : 𝔼[m + 1]} (hx : x ∈ C.source) :
    ENNReal.ofReal |(fderiv ℝ C.forward x).det| * C.areaDensity (C.forward x) =
      ENNReal.ofReal ‖gradient u x‖ := by
  have hNe : |gradient u x C.coordinate| ≠ 0 := by
    rw [← C.det_fderiv_forward hx]
    exact abs_ne_zero.mpr (C.det_fderiv_forward_ne_zero hx)
  have hLeft : C.inverse (C.forward x) = x := C.left_inverse hx
  rw [areaDensity, hLeft, C.det_fderiv_forward hx, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  field_simp

/-- Ordinary equal-dimensional change of variables through the forward chart
takes the original gradient-weighted volume to the chart image with its density. -/
theorem lintegral_gradient_eq_lintegral_areaDensity (w : 𝔼[m + 1] → ℝ≥0∞) :
    (∫⁻ x in C.source, w x * ENNReal.ofReal ‖gradient u x‖) =
      ∫⁻ z in C.target, w (C.inverse z) * C.areaDensity z := by
  have hF (x : 𝔼[m + 1]) (hx : x ∈ C.source) :
      HasFDerivWithinAt C.forward (fderiv ℝ C.forward x) C.source x :=
    (has_fderiv_at_scalar_chart_replace C.coordinate
      (C.differentiable x hx).hasFDerivAt).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  change _ = ∫⁻ z in C.forward '' C.source, w (C.inverse z) * C.areaDensity z
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume C.source_borel hF C.left_inverse.injOn]
  apply setLIntegral_congr_fun C.source_borel
  intro x hx
  have hLeft : C.inverse (C.forward x) = x := C.left_inverse hx
  change w x * ENNReal.ofReal ‖gradient u x‖ =
    ENNReal.ofReal |(fderiv ℝ C.forward x).det| *
      (w (C.inverse (C.forward x)) * C.areaDensity (C.forward x))
  rw [hLeft, ← C.forward_density_cancellation hx]
  ac_rfl

end ScalarCoareaChart

end MathLibrary.Analysis
