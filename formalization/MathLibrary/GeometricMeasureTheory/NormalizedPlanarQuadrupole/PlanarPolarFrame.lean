import MathLibrary.GeometricMeasureTheory.FractionalEuclideanPerimeter.BVVectorTestPerimeter
import MathLibrary.GeometricMeasureTheory.FractionalRectangleVariation.RectangleBoundaryFlux
import MathLibrary.GeometricMeasureTheory.ThreeHalfCircle.ThreeHalfCircleFibers
import MathLibrary.GeometricMeasureTheory.RieszProjection.PlanarScalarProjection
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section

open MathLibrary.Analysis
open scoped ContDiff InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "γ" => unit_circle_parametrization

/-- Counterclockwise quarter-turn in the physical plane. -/
def planarQuarterTurn (x : Plane) : Plane := rectangle_point (-x 1) (x 0)

@[simp] theorem planarQuarterTurn_zero_coordinate (x : Plane) : planarQuarterTurn x 0 = -x 1 := rfl
@[simp] theorem planarQuarterTurn_one_coordinate (x : Plane) : planarQuarterTurn x 1 = x 0 := rfl

theorem planar_quarter_turn_contDiff : ContDiff ℝ ∞ planarQuarterTurn := by
  have h₀ : ContDiff ℝ ∞ (fun x : Plane => -rectangle_coordinate 1 x) := (rectangle_coordinate 1).contDiff.neg
  have h₁ : ContDiff ℝ ∞ (fun x : Plane => rectangle_coordinate 0 x) := (rectangle_coordinate 0).contDiff
  exact rectangle_cartesian_coordinates.symm.contDiff.comp (h₀.prodMk h₁)

/-- The outward flux vector whose norm is the speed of the radial graph. -/
def planarRadialFluxVector (n : Plane) (a b : ℝ) : Plane := a • n - b • planarQuarterTurn n

private theorem inner_coordinates (x y : Plane) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  change dotProduct y.ofLp (star x.ofLp) = _
  rw [dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- Quarter-turn preserves norm, and a radius is orthogonal to its turn. -/
theorem planar_quarter_turn_frame (n : Plane) :
    ‖planarQuarterTurn n‖ = ‖n‖ ∧ ⟪n, planarQuarterTurn n⟫_ℝ = 0 := by
  have hNorm (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
    by simpa only [Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq x
  refine ⟨?_, ?_⟩
  · have h : ‖planarQuarterTurn n‖ ^ 2 = ‖n‖ ^ 2 := by
      rw [hNorm, hNorm n, planarQuarterTurn_zero_coordinate, planarQuarterTurn_one_coordinate]
      ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  · rw [inner_coordinates, planarQuarterTurn_zero_coordinate, planarQuarterTurn_one_coordinate]
    ring

/-- The flux vector has precisely the Euclidean speed associated with the
orthogonal radial and angular components. -/
theorem planar_radial_flux_vector_norm {n : Plane} (hn : ‖n‖ = 1) (a b : ℝ) :
    ‖planarRadialFluxVector n a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  have hJ := planar_quarter_turn_frame n
  have h₁ : ⟪n,n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have h₂ : ⟪planarQuarterTurn n, planarQuarterTurn n⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hJ.1, hn, one_pow]
  have hOther : ⟪planarQuarterTurn n, n⟫_ℝ = 0 := (real_inner_comm _ _).trans hJ.2
  have hs : ‖planarRadialFluxVector n a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [planarRadialFluxVector, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h₁, h₂, hJ.2, hOther]
    ring
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hs

/-- The trace of the same derivative in the radial and angular frame. -/
theorem planar_quarter_turn_trace {n : Plane} (hn : ‖n‖ = 1) (A : Plane →L[ℝ] Plane) :
    ⟪A n, n⟫_ℝ + ⟪A (planarQuarterTurn n), planarQuarterTurn n⟫_ℝ =
      LinearMap.trace ℝ Plane A.toLinearMap := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hN : n = (n 0) • e 0 + (n 1) • e 1 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [e, EuclideanSpace.basisFun_apply]
  have hJ : planarQuarterTurn n = (-n 1) • e 0 + (n 0) • e 1 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [e, EuclideanSpace.basisFun_apply]
  have hs : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    simpa only [Fin.sum_univ_two, hn, one_pow] using (EuclideanSpace.real_norm_sq_eq n).symm
  have hTrace : LinearMap.trace ℝ Plane A.toLinearMap = ⟪e 0, A (e 0)⟫_ℝ + ⟪e 1, A (e 1)⟫_ℝ := by
    rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis, Matrix.trace, Fin.sum_univ_two]
    simp [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply]
    rfl
  rw [hTrace, inner_coordinates, inner_coordinates, inner_coordinates, inner_coordinates,
    planarQuarterTurn_zero_coordinate, planarQuarterTurn_one_coordinate]
  have hA : A n = (n 0) • A (e 0) + (n 1) • A (e 1) := by nth_rw 1 [hN]; simp
  have hB : A (planarQuarterTurn n) = (-n 1) • A (e 0) + (n 0) • A (e 1) := by rw [hJ]; simp
  rw [hA, hB]
  have h00 : e 0 0 = 1 := by simp [e, EuclideanSpace.basisFun_apply]
  have h01 : e 0 1 = 0 := by simp [e, EuclideanSpace.basisFun_apply]
  have h10 : e 1 0 = 0 := by simp [e, EuclideanSpace.basisFun_apply]
  have h11 : e 1 1 = 1 := by simp [e, EuclideanSpace.basisFun_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h00, h01, h10, h11,
    zero_mul, one_mul, zero_add, add_zero]
  linear_combination ((A (e 0)) 0 + (A (e 1)) 1) * hs

theorem planar_polar_gamma_deriv (t : ℝ) : HasDerivAt γ (planarQuarterTurn (γ t)) t :=
  threeHalfCircle_hasDerivAt t

theorem planar_polar_tangent_deriv (t : ℝ) :
    HasDerivAt (fun θ => planarQuarterTurn (γ θ)) (-γ t) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  have h : HasDerivAt (fun s => (![-Real.sin s, Real.cos s] : Fin 2 → ℝ))
      ![-Real.cos t, -Real.sin t] t := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_sin t).neg
    · exact Real.hasDerivAt_cos t
  convert e.hasFDerivAt.comp_hasDerivAt t h using 1
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

end MathLibrary.GeometricMeasureTheory
