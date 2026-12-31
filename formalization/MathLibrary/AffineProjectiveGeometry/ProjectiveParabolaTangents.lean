import MathLibrary.AffineProjectiveGeometry.ProjectiveConicTangents
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace MathLibrary.AffineProjectiveGeometry.ProjectiveParabolaTangents

open ProjectiveConicDefinition ProjectiveConicTangents ProjectivePlaneDuality
open scoped Matrix

noncomputable section

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
attribute [local simp] Matrix.cons_val_two

private theorem coordinate_ne_zero (i : Fin 3) {v : Coordinates} (h : v i ≠ 0) :
    v ≠ 0 := fun hv => h (congrFun hv i)

/-- The symmetric coefficient matrix of `x²-yz`. -/
def parabolaMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, -(1 / 2); 0, -(1 / 2), 0]

private theorem parabolaMatrix_symmetric : parabolaMatrix.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [parabolaMatrix, Matrix.transpose_apply]

private theorem parabolaForm_apply (p : Coordinates) :
    parabolaMatrix.toQuadraticMap' p = p 0 ^ 2 - p 1 * p 2 := by
  rw [formOfMatrix_apply]
  simp [parabolaMatrix, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- The nonzero quadratic form defining the projective parabola. -/
def parabola : Equation := by
  refine ⟨parabolaMatrix.toQuadraticMap', ?_⟩
  intro h
  have hv := DFunLike.congr_fun h (![1, 0, 0] : Coordinates)
  norm_num [parabolaForm_apply] at hv

/-- The quadratic form evaluates to the stated parabola equation. -/
theorem parabola_apply (p : Coordinates) : parabola.val p = p 0 ^ 2 - p 1 * p 2 :=
  parabolaForm_apply p

/-- The parabola is nondegenerate, so its projective tangent exists at all its points. -/
theorem parabola_nondegenerate : Nondegenerate parabola := by
  apply (nondegenerate_iff_det_ne_zero _).mpr
  change parabolaMatrix.toQuadraticMap'.toMatrix'.det ≠ 0
  rw [toMatrix_of_symmetric parabolaMatrix parabolaMatrix_symmetric]
  norm_num [parabolaMatrix, Matrix.det_fin_three]

/-- The doubled bilinear pairing for `x²-yz` has coefficients `2a`, `-c` and `-b`. -/
theorem parabola_pairing (p r : Coordinates) :
    2 * QuadraticMap.associated parabola.val p r =
      2 * p 0 * r 0 - p 1 * r 2 - p 2 * r 1 := by
  rw [associated_polarization, parabola_apply, parabola_apply, parabola_apply]
  simp only [Pi.add_apply]
  ring

/-- The affine chart `z=1` inside the projective coordinate plane. -/
def chartPoint (x y : ℝ) : Projectivization ℝ Coordinates :=
  Projectivization.mk ℝ ![x, y, 1] (coordinate_ne_zero 2 (by simp))

/-- The finite parabola point has representative `[u:u²:1]`. -/
def finitePoint (u : ℝ) : Projectivization ℝ Coordinates := chartPoint u (u ^ 2)

/-- Every finite parameter yields a point on the parabola. -/
theorem finitePoint_mem_conic (u : ℝ) : finitePoint u ∈ conic parabola := by
  rw [finitePoint, chartPoint, mk_mem_conic_iff, parabola_apply]
  simp

/-- Math Workspace anchor: h-fd652f9135dfe4ce. The finite tangent has homogeneous equation
`2ux-y-u²z=0`. -/
theorem finite_tangent_equation (u : ℝ) {r : Coordinates} (hr : r ≠ 0) :
    Incident (Projectivization.mk ℝ r hr) (tangentLine parabola parabola_nondegenerate (finitePoint u)) ↔
      2 * u * r 0 - r 1 - u ^ 2 * r 2 = 0 := by
  rw [finitePoint, chartPoint, mk_incident_tangentLine_iff]
  have h := parabola_pairing (![u, u ^ 2, 1] : Coordinates) r
  change 2 * QuadraticMap.associated parabola.val ![u, u ^ 2, 1] r =
    2 * u * r 0 - u ^ 2 * r 2 - 1 * r 1 at h
  rw [one_mul] at h
  constructor <;> intro hz <;> linarith only [hz, h]

/-- In the affine chart, the tangent is the graph of `y=2ux-u²`. -/
theorem finite_tangent_affine (u x y : ℝ) :
    Incident (chartPoint x y) (tangentLine parabola parabola_nondegenerate (finitePoint u)) ↔
      y = 2 * u * x - u ^ 2 := by
  rw [chartPoint, finite_tangent_equation]
  change (2 * u * x - y - u ^ 2 * 1 = 0) ↔ y = 2 * u * x - u ^ 2
  rw [mul_one]
  constructor <;> intro h <;> linarith only [h]

/-- The affine slope agrees with the derivative of `x ↦ x²` at `u`. -/
theorem finite_tangent_derivative (u : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
  simpa using hasDerivAt_pow 2 u

/-- The parabola's point at infinity is `[0:1:0]`. -/
def infinityPoint : Projectivization ℝ Coordinates :=
  Projectivization.mk ℝ ![0, 1, 0] (coordinate_ne_zero 1 (by simp))

/-- The stated point at infinity satisfies the parabola equation. -/
theorem infinityPoint_mem_conic : infinityPoint ∈ conic parabola := by
  rw [infinityPoint, mk_mem_conic_iff, parabola_apply]
  norm_num

/-- The tangent at the point at infinity is the projective line `z=0`. -/
theorem infinity_tangent_equation {r : Coordinates} (hr : r ≠ 0) :
    Incident (Projectivization.mk ℝ r hr) (tangentLine parabola parabola_nondegenerate infinityPoint) ↔
      r 2 = 0 := by
  rw [infinityPoint, mk_incident_tangentLine_iff]
  have h := parabola_pairing (![0, 1, 0] : Coordinates) r
  change 2 * QuadraticMap.associated parabola.val ![0, 1, 0] r =
    2 * 0 * r 0 - 1 * r 2 - 0 * r 1 at h
  simp only [mul_zero, zero_mul, one_mul, zero_sub, sub_zero] at h
  constructor <;> intro hz <;> linarith only [hz, h]

/-- On the tangent at infinity the restricted equation is the square of its first coordinate. -/
theorem infinity_tangent_restriction (x y : ℝ) : parabola.val ![x, y, 0] = x ^ 2 := by
  rw [parabola_apply]
  simp

/-- The vanishing restriction at infinity has its two intersections at the single projective point. -/
theorem infinity_tangent_intersection {r : Coordinates} (hr : r ≠ 0) :
    (Incident (Projectivization.mk ℝ r hr) (tangentLine parabola parabola_nondegenerate infinityPoint) ∧
      Projectivization.mk ℝ r hr ∈ conic parabola) ↔ Projectivization.mk ℝ r hr = infinityPoint := by
  constructor
  · rintro ⟨hL, hC⟩
    rw [infinity_tangent_equation hr] at hL
    rw [mk_mem_conic_iff, parabola_apply, hL, mul_zero, sub_zero, pow_eq_zero_iff (by decide)] at hC
    rw [infinityPoint, Projectivization.mk_eq_mk_iff']
    refine ⟨r 1, ?_⟩
    funext i
    fin_cases i <;> simp [hL, hC, Pi.smul_apply, smul_eq_mul]
  · intro h
    rw [h]
    refine ⟨?_, infinityPoint_mem_conic⟩
    exact (infinity_tangent_equation _).mpr (by simp)

end

end MathLibrary.AffineProjectiveGeometry.ProjectiveParabolaTangents
