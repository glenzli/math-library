-- Exercises 16.1–16.2: real polynomial interpolation on the actual Euclidean three-point diagonal.
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

set_option autoImplicit false
noncomputable section
open Set Polynomial Matrix
open scoped Matrix ENNReal
namespace MathLibrary.FunctionalAnalysis
local notation "E" => EuclideanSpace ℂ (Fin 3)
local notation "Op" => E →L[ℂ] E
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "toOp" => Matrix.toEuclideanCLM (𝕜:=ℂ) (n:=Fin 3)

def threePointSpectralCoeffs : Fin 3→ℂ := ![-2,0,3]
def threePointSpectralOperator : Op := toOp (Matrix.diagonal threePointSpectralCoeffs)
def threePointThirdAxis : Op := toOp (Matrix.diagonal (![0,0,1]:Fin 3→ℂ))
def threePointProjectPolynomial : Polynomial ℝ := C (1/15:ℝ)*X*(X+C 2)
def threePointVanishingPolynomial : Polynomial ℝ := X*(X+C 2)*(X-C 3)
def threePointIdentityPolynomial : Polynomial ℝ := 1+threePointVanishingPolynomial

/-- Actual diagonal polynomial functional calculus, using exact algebra
homomorphism and pointwise evaluation of standard Mathlib. -/
theorem threePoint_polynomial_apply (p:Polynomial ℝ) :
    Polynomial.aeval threePointSpectralOperator (p.map (algebraMap ℝ ℂ)) =
      toOp (Matrix.diagonal (fun i:Fin 3=> (p.map (algebraMap ℝ ℂ)).eval (threePointSpectralCoeffs i))) := by
  rw [threePointSpectralOperator,Polynomial.aeval_algHom_apply]
  let D : (Fin 3→ℂ)→ₐ[ℂ] Mat := Matrix.diagonalAlgHom ℂ
  change toOp (Polynomial.aeval (D threePointSpectralCoeffs) (p.map (algebraMap ℝ ℂ))) = _
  rw [Polynomial.aeval_algHom_apply]
  congr 1
  change Matrix.diagonal (Polynomial.aeval threePointSpectralCoeffs (p.map (algebraMap ℝ ℂ)))=_
  congr 1
  funext i
  simp only [Polynomial.aeval_fn_apply,Polynomial.coe_aeval_eq_eval]

theorem threePoint_spectrum : spectrum ℂ threePointSpectralOperator=range threePointSpectralCoeffs := by
  rw [threePointSpectralOperator,AlgEquiv.spectrum_eq toOp,spectrum_diagonal]

theorem threePoint_project_degree : threePointProjectPolynomial.natDegree≤2 := by
  unfold threePointProjectPolynomial
  apply Polynomial.natDegree_mul_le_of_le (m:=1) (n:=1)
  · apply Polynomial.natDegree_mul_le_of_le (m:=0) (n:=1) <;> simp
  · simp

theorem threePoint_projection_eval :
    Polynomial.aeval threePointSpectralOperator (threePointProjectPolynomial.map (algebraMap ℝ ℂ)) = threePointThirdAxis := by
  rw [threePoint_polynomial_apply,threePointThirdAxis]
  congr 2
  funext i
  fin_cases i <;> norm_num [threePointProjectPolynomial,threePointSpectralCoeffs,
    Polynomial.map_mul,Polynomial.map_add,Polynomial.map_C,Polynomial.map_X]

theorem threePoint_axis_apply (x:E) (i:Fin 3) :
    threePointThirdAxis x i=if i=2 then x i else 0 := by
  rw [threePointThirdAxis]
  change (Matrix.diagonal (![0,0,1]:Fin 3→ℂ) *ᵥ WithLp.ofLp x) i=_
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> simp

theorem threePoint_axis_projection : IsStarProjection threePointThirdAxis := by
  rw [threePointThirdAxis]
  apply IsStarProjection.map (f:=toOp)
  rw [isStarProjection_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_succ,Matrix.diagonal_apply]
  · rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.conjTranspose_apply,Matrix.diagonal_apply]

theorem threePoint_axis_range :
    range threePointThirdAxis={x:E|x 0=0 ∧ x 1=0} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    simp [threePoint_axis_apply]
  · intro hx
    change x 0=0 ∧ x 1=0 at hx
    refine ⟨x,?_⟩
    ext i
    rw [threePoint_axis_apply]
    fin_cases i
    · simpa using hx.1.symm
    · simpa using hx.2.symm
    · simp

theorem threePoint_axis_norm : ‖threePointThirdAxis‖=1 := by
  apply le_antisymm (IsStarProjection.norm_le threePointThirdAxis threePoint_axis_projection)
  let e:E:=WithLp.toLp 2 (![0,0,1]:Fin 3→ℂ)
  have he : ‖e‖=1 := by
    rw [EuclideanSpace.norm_eq,Fin.sum_univ_succ,Fin.sum_univ_two]
    norm_num [e]
    change ‖(1:ℂ)‖=1
    exact norm_one
  have hfix : threePointThirdAxis e=e := by
    ext i
    rw [threePoint_axis_apply]
    fin_cases i <;> simp [e]
  have h:=threePointThirdAxis.le_opNorm e
  rw [hfix,he,mul_one] at h
  exact h

theorem threePoint_exercise_16_1 :
    threePointProjectPolynomial.natDegree≤2 ∧
    Polynomial.aeval threePointSpectralOperator (threePointProjectPolynomial.map (algebraMap ℝ ℂ))=threePointThirdAxis ∧
    IsStarProjection threePointThirdAxis ∧
    range threePointThirdAxis={x:E|x 0=0 ∧ x 1=0} ∧ ‖threePointThirdAxis‖=1 :=
  ⟨threePoint_project_degree,threePoint_projection_eval,threePoint_axis_projection,threePoint_axis_range,threePoint_axis_norm⟩

theorem threePoint_vanishing_eval :
    Polynomial.aeval threePointSpectralOperator (threePointVanishingPolynomial.map (algebraMap ℝ ℂ))=0 := by
  rw [threePoint_polynomial_apply,←map_zero toOp]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [threePointVanishingPolynomial,threePointSpectralCoeffs,
    Matrix.diagonal_apply,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X]

theorem threePoint_identity_eval :
    Polynomial.aeval threePointSpectralOperator (threePointIdentityPolynomial.map (algebraMap ℝ ℂ))=1 := by
  rw [threePointIdentityPolynomial,Polynomial.map_add,Polynomial.map_one,map_add,map_one,threePoint_vanishing_eval,add_zero]

theorem threePoint_vanishing_on_spectrum (z:ℂ) (hz:z∈spectrum ℂ threePointSpectralOperator) :
    (threePointVanishingPolynomial.map (algebraMap ℝ ℂ)).eval z=0 := by
  rw [threePoint_spectrum] at hz
  obtain ⟨i,rfl⟩:=hz
  fin_cases i <;> norm_num [threePointVanishingPolynomial,threePointSpectralCoeffs,
     Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X]

theorem threePoint_vanishing_nonzero_off_spectrum :
    threePointVanishingPolynomial.eval 1 ≠ 0 ∧
    (1:ℂ)∉spectrum ℂ threePointSpectralOperator ∧ (1:ℝ)∈Icc (-2) 3 := by
  refine ⟨by norm_num [threePointVanishingPolynomial],?_,by norm_num⟩
  rw [threePoint_spectrum]
  rintro ⟨i,hi⟩
  fin_cases i <;> norm_num [threePointSpectralCoeffs] at hi

theorem threePoint_exercise_16_2 :
    Polynomial.aeval threePointSpectralOperator (threePointVanishingPolynomial.map (algebraMap ℝ ℂ))=0 ∧
    Polynomial.aeval threePointSpectralOperator (threePointIdentityPolynomial.map (algebraMap ℝ ℂ))=1 ∧
    (∀ z∈spectrum ℂ threePointSpectralOperator,
      (threePointVanishingPolynomial.map (algebraMap ℝ ℂ)).eval z=0) ∧
    (threePointVanishingPolynomial.eval 1≠0 ∧
      (1:ℂ)∉spectrum ℂ threePointSpectralOperator ∧ (1:ℝ)∈Icc (-2) 3) :=
  ⟨threePoint_vanishing_eval,threePoint_identity_eval,threePoint_vanishing_on_spectrum,
    threePoint_vanishing_nonzero_off_spectrum⟩
end MathLibrary.FunctionalAnalysis
