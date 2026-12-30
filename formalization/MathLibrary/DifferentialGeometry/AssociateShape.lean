import MathLibrary.DifferentialGeometry.ProductImmersion

namespace MathLibrary.DifferentialGeometry.AssociateShape
open Set Matrix Module TopologicalSpace
open scoped BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.RicciCurvature (MetricON metric_basis_repr)

noncomputable section
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- Literal shape matrix and positively oriented quarter-turn. -/
def S (a b : ℝ) : Mat := !![a,b;b,-a]
def J : Mat := !![0,-1;1,0]

def aPrime (a b theta : ℝ) : ℝ := a*Real.cos theta-b*Real.sin theta
def bPrime (a b theta : ℝ) : ℝ := b*Real.cos theta+a*Real.sin theta

def family (a b theta : ℝ) : Mat := Real.cos theta • S a b+Real.sin theta • (J*S a b)

theorem J_mul_S (a b : ℝ) : J*S a b=!![-b,a;a,b] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J,S,Matrix.mul_apply,Fin.sum_univ_two]

/-- Exact matrix of the associate-family operator in the given
oriented orthonormal basis. -/
theorem family_matrix (a b theta : ℝ) :
    family a b theta=S (aPrime a b theta) (bPrime a b theta) := by
  rw [family,J_mul_S]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [S,aPrime,bPrime,Matrix.add_apply,smul_eq_mul] <;> ring

theorem S_symmetric (a b : ℝ) : (S a b)ᵀ=S a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem S_trace (a b : ℝ) : Matrix.trace (S a b)=0 := by
  simp [Matrix.trace_fin_two,S]

theorem S_det (a b : ℝ) : (S a b).det= -(a^2+b^2) := by
  rw [Matrix.det_fin_two]
  simp [S]
  ring

/-- The two coefficients are genuinely rotated in their Euclidean
coefficient plane, so their squared norm is unchanged. -/
theorem rotation_square (a b theta : ℝ) :
    (aPrime a b theta)^2+(bPrime a b theta)^2=a^2+b^2 := by
  calc
    _ = (a^2+b^2)*(Real.sin theta^2+Real.cos theta^2) := by
      unfold aPrime bPrime
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]

theorem family_symmetric (a b theta : ℝ) : (family a b theta)ᵀ=family a b theta := by
  rw [family_matrix,S_symmetric]

theorem family_trace (a b theta : ℝ) : Matrix.trace (family a b theta)=0 := by
  rw [family_matrix,S_trace]

theorem family_det (a b theta : ℝ) : (family a b theta).det=(S a b).det := by
  rw [family_matrix,S_det,S_det,rotation_square]

def rotationFactor (theta : ℝ) : Mat := Real.cos theta • (1:Mat)+Real.sin theta • J

theorem rotation_factor_matrix (theta : ℝ) :
    rotationFactor theta=!![Real.cos theta,-Real.sin theta;Real.sin theta,Real.cos theta] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationFactor,J,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]

theorem rotation_factor_det (theta : ℝ) : (rotationFactor theta).det=1 := by
  rw [rotation_factor_matrix,Matrix.det_fin_two]
  simp
  nlinarith [Real.sin_sq_add_cos_sq theta]

theorem family_factor (a b theta : ℝ) : family a b theta=rotationFactor theta*S a b := by
  rw [rotationFactor,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,one_mul]
  rfl

/-- Math Workspace anchor: h-737365e75ef03e56
Original Exercise 41.4, exactly the two coefficients, the symmetric
trace-free matrix and the unchanged determinant. -/
theorem original_exercise (a b theta : ℝ) :
    J*S a b=!![-b,a;a,b] ∧
    family a b theta=!![aPrime a b theta,bPrime a b theta;bPrime a b theta,-aPrime a b theta] ∧
    (family a b theta)ᵀ=family a b theta ∧
    Matrix.trace (family a b theta)=0 ∧
    (family a b theta).det= -(a^2+b^2) ∧
    (family a b theta).det=(S a b).det :=
  ⟨J_mul_S a b,family_matrix a b theta,family_symmetric a b theta,
    family_trace a b theta,(family_det a b theta).trans (S_det a b),family_det a b theta⟩

/- The same result on the actual curve-quotient tangent fiber, with
the actual positive definite Riemannian metric. These constructions
make the source's shape interpretation literal. -/
variable {U : Opens (Euclidean 2)}
variable (p : U)
local notation "T" => Tangent (Euclidean 2) p

def actualS (b : Basis (Fin 2) ℝ T) (a d : ℝ) : T→ₗ[ℝ] T :=
  Matrix.toLin b b (S a d)

def actualJ (b : Basis (Fin 2) ℝ T) : T→ₗ[ℝ] T := Matrix.toLin b b J

def actualFamily (b : Basis (Fin 2) ℝ T) (a d theta : ℝ) : T→ₗ[ℝ] T :=
  Real.cos theta • actualS p b a d+Real.sin theta • (actualJ p b).comp (actualS p b a d)

theorem actual_matrix (b : Basis (Fin 2) ℝ T) (a d theta : ℝ) :
    LinearMap.toMatrix b b (actualFamily p b a d theta)=family a d theta := by
  rw [actualFamily,map_add,map_smul,map_smul,LinearMap.toMatrix_comp b b b,actualJ,actualS]
  simp only [LinearMap.toMatrix_toLin,family]

/-- Pullback of one input of the actual metric along a linear map. -/
def rightComposition (g : Metric U) (A : T→ₗ[ℝ] T) : LinearMap.BilinForm ℝ T where
  toFun x := (g.bilinear p x).comp A
  map_add' x y := by ext z; simp
  map_smul' a x := by ext z; simp

/-- The true metric makes a symmetric matrix in an actual orthonormal
basis precisely a self-adjoint linear endomorphism; this argument
uses the true basis and the actual positive metric rather than
merely labeling the matrix symmetric. -/
theorem symmetric_matrix_selfAdjoint (g : Metric U) (b : Basis (Fin 2) ℝ T)
    (hb : MetricON g p b) (A : T→ₗ[ℝ] T)
    (h : (LinearMap.toMatrix b b A)ᵀ=LinearMap.toMatrix b b A) (x y : T) :
    g.bilinear p (A x) y=g.bilinear p x (A y) := by
  have H : LinearMap.comp (g.bilinear p) A=rightComposition p g A := by
    apply b.ext
    intro i
    apply b.ext
    intro j
    change g.bilinear p (A (b i)) (b j)=g.bilinear p (b i) (A (b j))
    rw [g.symmetric p (b i) (A (b j)),←metric_basis_repr g p b hb,
      ←metric_basis_repr g p b hb,←LinearMap.toMatrix_apply,←LinearMap.toMatrix_apply]
    exact congrArg (fun M : Mat=>M i j) h
  exact congrArg (fun L : LinearMap.BilinForm ℝ T=>L x y) H

theorem actual_family_selfAdjoint (g : Metric U) (b : Basis (Fin 2) ℝ T)
    (hb : MetricON g p b) (a d theta : ℝ) (x y : T) :
    g.bilinear p (actualFamily p b a d theta x) y=g.bilinear p x (actualFamily p b a d theta y) := by
  apply symmetric_matrix_selfAdjoint p g b hb
  rw [actual_matrix,family_symmetric]

theorem actual_family_trace (b : Basis (Fin 2) ℝ T) (a d theta : ℝ) :
    LinearMap.trace ℝ T (actualFamily p b a d theta)=0 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ b,actual_matrix,family_trace]

theorem actual_family_det (b : Basis (Fin 2) ℝ T) (a d theta : ℝ) :
    LinearMap.det (actualFamily p b a d theta)=LinearMap.det (actualS p b a d) := by
  rw [←LinearMap.det_toMatrix b (actualFamily p b a d theta),actual_matrix,family_det,
    ←LinearMap.det_toMatrix b (actualS p b a d),actualS,LinearMap.toMatrix_toLin]

end
end MathLibrary.DifferentialGeometry.AssociateShape
