import MathLibrary.ClassicalNumberTheory.ReducedQuadraticThree
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace MathLibrary.ClassicalNumberTheory

/-- The integer parameter matrix from the source. The parity condition
needed to interpret the halves is explicit in the determinant theorem.
Math Workspace anchor: h-a38a8c4f516dfcb7 -/
def pellStabilizerMatrix (A B C t u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(t-u*B)/2,-u*C;u*A,(t+u*B)/2]

/-- For genuine even numerator, both halves have their actual values,
and the matrix determinant is one quarter of the discriminant Pell
expression. The scaled identity uses exact integers only.
Math Workspace anchor: h-a38a8c4f516dfcb7 -/
theorem pell_stabilizer_det_formula (A B C t u : ℤ)
    (hpar : (t-u*B)%2=0) :
    4*(pellStabilizerMatrix A B C t u).det =
      t^2-(B^2-4*A*C)*u^2 := by
  have hm : 2*((t-u*B)/2)=t-u*B := by omega
  have hp : 2*((t+u*B)/2)=t+u*B := by omega
  rw [pellStabilizerMatrix,Matrix.det_fin_two_of]
  calc
    _ = (2*((t-u*B)/2))*(2*((t+u*B)/2))+4*u^2*A*C := by ring
    _ = _ := by rw [hm,hp]; ring

/-- The actual quadratic form over R with the stated integer coefficients.
Math Workspace anchor: h-a38a8c4f516dfcb7 -/
noncomputable def pellQuadraticForm (A B C : ℤ) (x y : ℝ) : ℝ :=
  (A:ℝ)*x^2+(B:ℝ)*x*y+(C:ℝ)*y^2

/-- The actual real coordinate action of the source's parameter matrix.
Math Workspace anchor: h-a38a8c4f516dfcb7 -/
noncomputable def pellStabilizerReal (A B C t u : ℤ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (pellStabilizerMatrix A B C t u).map (fun a : ℤ => (a:ℝ))

/-- The exact original parameter case A=1,B=-3,C=-1,D=13,t=3,u=1.
The real matrix is unimodular of determinant -1, and the Pell expression
is -4; all computed data match the source.
Math Workspace anchor: h-a38a8c4f516dfcb7 -/
theorem pell_stabilizer13_matrix :
    (1:ℤ)>0 ∧ Int.gcd (Int.gcd 1 (-3):ℤ) (-1)=1 ∧
    (-3:ℤ)^2-4*1*(-1)=13 ∧
    (3-1*(-3):ℤ)%2=0 ∧ (3:ℤ)^2-13*1^2= -4 ∧
    pellStabilizerMatrix 1 (-3) (-1) 3 1=!![3,1;1,0] ∧
    (pellStabilizerMatrix 1 (-3) (-1) 3 1).det= -1 := by
  have hM : pellStabilizerMatrix 1 (-3) (-1) 3 1 =
      (!![3,1;1,0] : Matrix (Fin 2) (Fin 2) ℤ) := by
    norm_num [pellStabilizerMatrix]
  refine ⟨by decide,by decide,by decide,by decide,by decide,hM,?_⟩
  rw [hM]
  norm_num [Matrix.det_fin_two_of]

/-- Real matrix obtained by the genuine entrywise integer-to-real map,
and its true action on arbitrary coordinate vectors.
Math Workspace anchor: h-a38a8c4f516dfcb7 -/
theorem pell_stabilizer13_action (x y : ℝ) :
    pellStabilizerReal 1 (-3) (-1) 3 1 =
      (!![3,1;1,0] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (pellStabilizerReal 1 (-3) (-1) 3 1).mulVec ![x,y] = ![3*x+y,x] := by
  have hm : pellStabilizerReal 1 (-3) (-1) 3 1 =
      (!![3,1;1,0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    unfold pellStabilizerReal
    rw [pell_stabilizer13_matrix.2.2.2.2.2.1]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.map_apply]
  refine ⟨hm,?_⟩
  rw [hm]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem pell_stabilizer13_eigen_at_root {r : ℝ} (hr : r^2-3*r-1=0) :
    (pellStabilizerReal 1 (-3) (-1) 3 1).mulVec ![r,1] =
      r • (![r,1] : Fin 2→ℝ) := by
  rw [(pell_stabilizer13_action r 1).2]
  funext i
  fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul]
  nlinarith only [hr]

/-- Both actual algebraic root lines are eigenlines, with actual
eigenvalues equal to the roots. The larger eigenvalue is exactly
(3+sqrt 13)/2 and their product is the determinant -1.
Math Workspace anchor: h-a38a8c4f516dfcb7 -/
theorem pell_stabilizer13_eigenlines :
    let a := reducedThreeRoot
    let b := reducedThreeOtherRoot
    let M := pellStabilizerReal 1 (-3) (-1) 3 1
    M.mulVec ![a,1]=a • (![a,1] : Fin 2→ℝ) ∧
    M.mulVec ![b,1]=b • (![b,1] : Fin 2→ℝ) ∧
    a=(3+Real.sqrt 13)/2 ∧ b=(3-Real.sqrt 13)/2 ∧ a*b= -1 := by
  refine ⟨pell_stabilizer13_eigen_at_root
    ((reduced_three_real_roots reducedThreeRoot).2 (Or.inl rfl)),
    pell_stabilizer13_eigen_at_root
      ((reduced_three_real_roots reducedThreeOtherRoot).2 (Or.inr rfl)),
    rfl,rfl,reduced_three_sum_product.2⟩

/-- The genuine denominator is nonzero for each algebraic root, and
the actual fractional-linear action fixes both roots.
Math Workspace anchor: h-a38a8c4f516dfcb7 -/
theorem pell_stabilizer13_fixed_roots :
    reducedThreeRoot≠0 ∧ reducedThreeOtherRoot≠0 ∧
    (3*reducedThreeRoot+1)/reducedThreeRoot=reducedThreeRoot ∧
    (3*reducedThreeOtherRoot+1)/reducedThreeOtherRoot=reducedThreeOtherRoot := by
  have ha := reduced_three_irrational_roots.1.ne_zero
  have hb := reduced_three_irrational_roots.2.ne_zero
  refine ⟨ha,hb,(div_eq_iff ha).2 ?_,(div_eq_iff hb).2 ?_⟩
  · nlinarith only [(reduced_three_real_roots reducedThreeRoot).2 (Or.inl rfl)]
  · nlinarith only [(reduced_three_real_roots reducedThreeOtherRoot).2 (Or.inr rfl)]

/-- Direct verification on every real coordinate pair, not merely
on a sample or on the two zero lines: the form is negated.
Math Workspace anchor: h-a38a8c4f516dfcb7 -/
theorem pell_stabilizer13_negates_form (x y : ℝ) :
    let v := (pellStabilizerReal 1 (-3) (-1) 3 1).mulVec ![x,y]
    pellQuadraticForm 1 (-3) (-1) (v 0) (v 1) =
      -pellQuadraticForm 1 (-3) (-1) x y := by
  dsimp only
  rw [(pell_stabilizer13_action x y).2]
  norm_num [pellQuadraticForm]
  ring

#check pellStabilizerMatrix
#print axioms pellStabilizerMatrix
#check pell_stabilizer_det_formula
#print axioms pell_stabilizer_det_formula
#check pellQuadraticForm
#print axioms pellQuadraticForm
#check pellStabilizerReal
#print axioms pellStabilizerReal
#check pell_stabilizer13_matrix
#print axioms pell_stabilizer13_matrix
#check pell_stabilizer13_action
#print axioms pell_stabilizer13_action
#check pell_stabilizer13_eigenlines
#print axioms pell_stabilizer13_eigenlines
#check pell_stabilizer13_fixed_roots
#print axioms pell_stabilizer13_fixed_roots
#check pell_stabilizer13_negates_form
#print axioms pell_stabilizer13_negates_form

end MathLibrary.ClassicalNumberTheory
