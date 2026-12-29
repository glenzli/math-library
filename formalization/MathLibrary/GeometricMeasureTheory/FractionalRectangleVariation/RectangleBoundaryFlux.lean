import MathLibrary.GeometricMeasureTheory.RoundedRectangle.RoundedRectangleGeometry
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The usual Cartesian coordinates, as a continuous linear equivalence. -/
def rectangle_cartesian_coordinates : Plane ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

@[simp] theorem rectangle_cartesian_coordinates_symm (p : ℝ × ℝ) :
    rectangle_cartesian_coordinates.symm p = rectangle_point p.1 p.2 := rfl

/-- Coordinate projection in the physical orthonormal frame. -/
def rectangle_coordinate (i : Fin 2) : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap

@[simp] theorem rectangle_coordinate_apply (i : Fin 2) (p : Plane) : rectangle_coordinate i p = p i := rfl

theorem measurePreserving_rectangle_cartesian_symm :
    MeasurePreserving rectangle_cartesian_coordinates.symm (volume : Measure (ℝ × ℝ)) (volume : Measure Plane) :=
  (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm

/-- The divergence in the standard Euclidean orthonormal frame. -/
def planarTestDivergence (F : Plane → Plane) (p : Plane) : ℝ :=
  (fderiv ℝ F p (rectangle_point 1 0)) 0 + (fderiv ℝ F p (rectangle_point 0 1)) 1

private theorem cartesian_rectangle_preimage (a b : ℝ) :
    rectangle_cartesian_coordinates.symm ⁻¹' rounded_open_rectangle a b = Ioo 0 a ×ˢ Ioo 0 b := by
  ext p
  rfl

private theorem integral_cartesian_rectangle_divergence {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    (∫ p in Ioo 0 a ×ˢ Ioo 0 b, fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1)) =
      (∫ y in Ioo 0 b, f (a, y)) - (∫ y in Ioo 0 b, f (0, y)) +
        ((∫ x in Ioo 0 a, g (x, b)) - (∫ x in Ioo 0 a, g (x, 0))) := by
  have hAe : (Ioo (0 : ℝ) a ×ˢ Ioo (0 : ℝ) b) =ᵐ[(volume : Measure (ℝ × ℝ))] Icc (0, 0) (a, b) := by
    rw [← Icc_prod_Icc]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hCont : Continuous (fun p => fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1)) :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).add
      ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const))
  rw [setIntegral_congr_set hAe]
  have h := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g (fderiv ℝ f) (fderiv ℝ g)
    (0, 0) (a, b) ⟨ha, hb⟩ hf.continuous.continuousOn hg.continuous.continuousOn
    (fun p _ => (hf.differentiable_one p).hasFDerivAt)
    (fun p _ => (hg.differentiable_one p).hasFDerivAt) (hCont.continuousOn.integrableOn_compact isCompact_Icc)
  simp only [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hb,
    integral_Ioc_eq_integral_Ioo] at h
  linarith only [h]

/-- The divergence integral over the true open Euclidean rectangle is the
signed sum of its four physical boundary-coordinate flux integrals. -/
theorem open_rectangle_integral_divergence {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {F : Plane → Plane} (hF : ContDiff ℝ 1 F) :
    (∫ p in rounded_open_rectangle a b, planarTestDivergence F p) =
      (∫ y in Ioo 0 b, F (rectangle_point a y) 0) - (∫ y in Ioo 0 b, F (rectangle_point 0 y) 0) +
        ((∫ x in Ioo 0 a, F (rectangle_point x b) 1) - (∫ x in Ioo 0 a, F (rectangle_point x 0) 1)) := by
  let e := rectangle_cartesian_coordinates.symm
  let f (q : ℝ × ℝ) := rectangle_coordinate 0 (F (e q))
  let g (q : ℝ × ℝ) := rectangle_coordinate 1 (F (e q))
  have hf : ContDiff ℝ 1 f := (rectangle_coordinate 0).contDiff.comp (hF.comp e.contDiff)
  have hg : ContDiff ℝ 1 g := (rectangle_coordinate 1).contDiff.comp (hF.comp e.contDiff)
  have hDeriv (q : ℝ × ℝ) (i : Fin 2) :
      fderiv ℝ (fun w => rectangle_coordinate i (F (e w))) q =
        (rectangle_coordinate i).comp ((fderiv ℝ F (e q)).comp e.toContinuousLinearMap) := by
    exact ((rectangle_coordinate i).hasFDerivAt.comp q
      ((hF.differentiable_one (e q)).hasFDerivAt.comp q e.hasFDerivAt)).fderiv
  have hPull (q : ℝ × ℝ) : planarTestDivergence F (e q) = fderiv ℝ f q (1, 0) + fderiv ℝ g q (0, 1) := by
    dsimp only [f, g]
    rw [hDeriv q 0, hDeriv q 1]
    rfl
  calc
    _ = ∫ q in Ioo 0 a ×ˢ Ioo 0 b, planarTestDivergence F (e q) := by
      rw [← cartesian_rectangle_preimage]
      exact (measurePreserving_rectangle_cartesian_symm.setIntegral_preimage_emb
        e.toHomeomorph.measurableEmbedding _ _).symm
    _ = _ := by
      simp_rw [hPull]
      exact integral_cartesian_rectangle_divergence ha hb hf hg

private theorem vector_decompose_coordinates (v : Plane) :
    (v 0) • rectangle_point 1 0 + (v 1) • rectangle_point 0 1 = v := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [rectangle_point]

/-- The divergence of an admissible scalar profile times a fixed direction
is its true directional derivative. -/
theorem planarTestDivergence_smul_const {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (θ p : Plane) :
    planarTestDivergence (fun x => φ x • θ) p = fderiv ℝ φ p θ := by
  have hD := (hφ.differentiable_one p).hasFDerivAt.smul_const θ
  unfold planarTestDivergence
  rw [hD.fderiv]
  calc
    _ = (θ 0) * fderiv ℝ φ p (rectangle_point 1 0) +
        (θ 1) * fderiv ℝ φ p (rectangle_point 0 1) := by
          simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
          ring
    _ = fderiv ℝ φ p ((θ 0) • rectangle_point 1 0 + (θ 1) • rectangle_point 0 1) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = _ := by rw [vector_decompose_coordinates]

end MathLibrary.GeometricMeasureTheory
