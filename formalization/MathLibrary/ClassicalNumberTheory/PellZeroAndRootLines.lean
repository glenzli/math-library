import MathLibrary.ClassicalNumberTheory.PellAutomaticParity

namespace MathLibrary.ClassicalNumberTheory

/-- When u=0 in a genuine signed Pell equation, the trace is exactly
2 or -2 and only the positive Pell sign can occur.
Math Workspace anchor: h-a0e38ef7ad95b214 -/
theorem pell_zero_parameter_trace (A B C t : ℤ)
    (h : t^2-(B^2-4*A*C)*0^2=4 ∨ t^2-(B^2-4*A*C)*0^2= -4) :
    t^2=4 ∧ (t=2 ∨ t= -2) := by
  have ht : t^2=4 := by
    norm_num at h
    rcases h with h | h
    · exact h
    · have hn := sq_nonneg t
      omega
  have hprod : (t-2)*(t+2)=0 := by nlinarith only [ht]
  refine ⟨ht,?_⟩
  rcases mul_eq_zero.mp hprod with h0 | h0
  · left; omega
  · right; omega

/-- The actual parameter matrices for u=0 are precisely I or -I,
and their true determinant is one.
Math Workspace anchor: h-a0e38ef7ad95b214 -/
theorem pell_zero_parameter_matrix (A B C t : ℤ)
    (h : t^2-(B^2-4*A*C)*0^2=4 ∨ t^2-(B^2-4*A*C)*0^2= -4) :
    ((pellStabilizerMatrix A B C t 0)=(1:Matrix (Fin 2) (Fin 2) ℤ) ∨
      pellStabilizerMatrix A B C t 0= -(1:Matrix (Fin 2) (Fin 2) ℤ)) ∧
    (pellStabilizerMatrix A B C t 0).det=1 := by
  have ⟨ht,hcases⟩ := pell_zero_parameter_trace A B C t h
  have hpar := (pell_automatic_integral_matrix A B C t 0 h).1
  have hdet := pell_stabilizer_det_formula A B C t 0 hpar
  norm_num [ht] at hdet
  refine ⟨?_,by omega⟩
  rcases hcases with rfl | rfl
  · left
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pellStabilizerMatrix,Matrix.one_apply]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pellStabilizerMatrix,Matrix.one_apply]

/-- The actual larger root of a real integer quadratic form with positive
leading coefficient and positive discriminant.
Math Workspace anchor: h-a0e38ef7ad95b214 -/
noncomputable def pellFormRootPlus (A B C : ℤ) : ℝ :=
  (-(B:ℝ)+Real.sqrt ((B:ℝ)^2-4*(A:ℝ)*C))/(2*(A:ℝ))

/-- Actual smaller root of the same coefficient equation.
Math Workspace anchor: h-a0e38ef7ad95b214 -/
noncomputable def pellFormRootMinus (A B C : ℤ) : ℝ :=
  (-(B:ℝ)-Real.sqrt ((B:ℝ)^2-4*(A:ℝ)*C))/(2*(A:ℝ))

/-- The two actual root-coordinate linear forms are independent, and
the original real quadratic form really factorizes as their product.
Math Workspace anchor: h-a0e38ef7ad95b214 -/
theorem pell_form_actual_factorization (A B C : ℤ) (hA : 0<A)
    (hD : 0<B^2-4*A*C) :
    let a := pellFormRootPlus A B C
    let b := pellFormRootMinus A B C
    b<a ∧ ∀ x y : ℝ,
      pellQuadraticForm A B C x y=(A:ℝ)*(x-a*y)*(x-b*y) := by
  dsimp only
  have ha : (0:ℝ)<A := by exact_mod_cast hA
  have hd : (0:ℝ)<(B:ℝ)^2-4*(A:ℝ)*C := by exact_mod_cast hD
  have hs := Real.sq_sqrt hd.le
  have hsp := Real.sqrt_pos.2 hd
  have hsum : (A:ℝ)*(pellFormRootPlus A B C+pellFormRootMinus A B C)= -(B:ℝ) := by
    unfold pellFormRootPlus pellFormRootMinus
    field_simp [ha.ne']
    ring
  have hprod : (A:ℝ)*(pellFormRootPlus A B C*pellFormRootMinus A B C)=(C:ℝ) := by
    unfold pellFormRootPlus pellFormRootMinus
    rw [div_mul_div_comm]
    have he : (-(B:ℝ)+Real.sqrt ((B:ℝ)^2-4*(A:ℝ)*C))*
        (-(B:ℝ)-Real.sqrt ((B:ℝ)^2-4*(A:ℝ)*C))=4*(A:ℝ)*C := by
      nlinarith only [hs]
    rw [he]
    field_simp [ha.ne']
    ring
  refine ⟨?_,?_⟩
  · unfold pellFormRootPlus pellFormRootMinus
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  · intro x y
    symm
    calc
      _ = (A:ℝ)*x^2-(A:ℝ)*(pellFormRootPlus A B C+pellFormRootMinus A B C)*x*y+
          (A:ℝ)*(pellFormRootPlus A B C*pellFormRootMinus A B C)*y^2 := by ring
      _ = _ := by rw [hsum,hprod]; unfold pellQuadraticForm; ring

/-- Actual change to the coordinates (X-aY,X-bY).
Math Workspace anchor: h-a0e38ef7ad95b214 -/
noncomputable def pellRootCoordinates (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1,-a;1,-b]

/-- True root-line exchange expressed on the actual two vectors.
Math Workspace anchor: h-a0e38ef7ad95b214 -/
def pellRootLineSwap (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) : Prop :=
  let v := M.mulVec ![a,1]
  let w := M.mulVec ![b,1]
  v 0=b*v 1 ∧ w 0=a*w 1

/-- The actual anti-diagonal matrix induced by a root-line exchange in
the prescribed root coordinates.
Math Workspace anchor: h-a0e38ef7ad95b214 -/
noncomputable def pellSwappedCoordinates (M : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![0,M 0 0-a*M 1 0;M 0 0-b*M 1 0,0]

/-- Actual matrix intertwining in the source's root-coordinate system;
the coordinate matrix has determinant a-b, so is invertible when the
two roots are distinct.
Math Workspace anchor: h-a0e38ef7ad95b214 -/
theorem pell_root_swap_intertwine (M : Matrix (Fin 2) (Fin 2) ℝ) {a b : ℝ}
    (h : pellRootLineSwap M a b) :
    (pellRootCoordinates a b).det=a-b ∧
    pellRootCoordinates a b*M=pellSwappedCoordinates M a b*pellRootCoordinates a b := by
  obtain ⟨ha,hb⟩ := h
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at ha hb
  constructor
  · norm_num [pellRootCoordinates,Matrix.det_fin_two_of]
    ring
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [pellRootCoordinates,pellSwappedCoordinates,Matrix.mul_apply,Fin.sum_univ_two]
      ring
    · simp [pellRootCoordinates,pellSwappedCoordinates,Matrix.mul_apply,Fin.sum_univ_two]
      linear_combination hb
    · simp [pellRootCoordinates,pellSwappedCoordinates,Matrix.mul_apply,Fin.sum_univ_two]
      ring
    · simp [pellRootCoordinates,pellSwappedCoordinates,Matrix.mul_apply,Fin.sum_univ_two]
      linear_combination ha

/-- Determinant of the actual root-line exchange is the negative product
of its two anti-diagonal entries. This uses actual determinant
multiplicativity and nonzero coordinate determinant, not a label.
Math Workspace anchor: h-a0e38ef7ad95b214 -/
theorem pell_root_swap_det (M : Matrix (Fin 2) (Fin 2) ℝ) {a b : ℝ}
    (hab : a≠b) (hs : pellRootLineSwap M a b) :
    M.det= -((M 0 0-a*M 1 0)*(M 0 0-b*M 1 0)) := by
  obtain ⟨hP,h⟩ := pell_root_swap_intertwine M hs
  have hT : (pellSwappedCoordinates M a b).det =
      -((M 0 0-a*M 1 0)*(M 0 0-b*M 1 0)) := by
    norm_num [pellSwappedCoordinates,Matrix.det_fin_two_of]
  have he := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_mul,hP,hT] at he
  have hz : (a-b)*(M.det+(M 0 0-a*M 1 0)*(M 0 0-b*M 1 0))=0 := by
    linear_combination he
  have hs0 := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab)
  linarith only [hs0]

/-- If the original product form is preserved at every point, the
product of the actual two anti-diagonal coefficients has to be one.
An actual root-line exchanger therefore has determinant -1.
Math Workspace anchor: h-a0e38ef7ad95b214 -/
theorem pell_preserving_swap_det (M : Matrix (Fin 2) (Fin 2) ℝ)
    {A a b : ℝ} (hA : A≠0) (hab : a≠b) (hs : pellRootLineSwap M a b)
    (hpres : ∀ x y : ℝ,
      let v := M.mulVec ![x,y]
      A*(v 0-a*v 1)*(v 0-b*v 1)=A*(x-a*y)*(x-b*y)) :
    (M 0 0-a*M 1 0)*(M 0 0-b*M 1 0)=1 ∧ M.det= -1 := by
  have he := hpres 1 0
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two] at he
  have hz : A*((M 0 0-a*M 1 0)*(M 0 0-b*M 1 0)-1)=0 := by
    linear_combination he
  have hp : (M 0 0-a*M 1 0)*(M 0 0-b*M 1 0)=1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hA)
  refine ⟨hp,?_⟩
  rw [pell_root_swap_det M hab hs,hp]

/-- In the actual original indefinite quadratic form, determinant one
and preservation of the entire form cannot coexist with exchange of
its two actual distinct real zero lines. No general stabilizer
classification is assumed.
Math Workspace anchor: h-a0e38ef7ad95b214 -/
theorem pell_det_one_cannot_swap (A B C : ℤ) (hA : 0<A)
    (hD : 0<B^2-4*A*C) (M : Matrix (Fin 2) (Fin 2) ℝ) (hdet : M.det=1)
    (hpres : ∀ x y : ℝ,
      let v := M.mulVec ![x,y]
      pellQuadraticForm A B C (v 0) (v 1)=pellQuadraticForm A B C x y) :
    ¬pellRootLineSwap M (pellFormRootPlus A B C) (pellFormRootMinus A B C) := by
  obtain ⟨hlt,hfact⟩ := pell_form_actual_factorization A B C hA hD
  have hA' : (A:ℝ)≠0 := by exact_mod_cast hA.ne'
  intro hs
  have hprod : ∀ x y : ℝ,
      let v := M.mulVec ![x,y]
      (A:ℝ)*(v 0-pellFormRootPlus A B C*v 1)*(v 0-pellFormRootMinus A B C*v 1) =
        (A:ℝ)*(x-pellFormRootPlus A B C*y)*(x-pellFormRootMinus A B C*y) := by
    intro x y
    have he := hpres x y
    dsimp only at he ⊢
    rw [hfact,hfact] at he
    exact he
  have hd := (pell_preserving_swap_det M hA' (ne_of_gt hlt) hs hprod).2
  linarith only [hd,hdet]

#check pell_zero_parameter_trace
#print axioms pell_zero_parameter_trace
#check pell_zero_parameter_matrix
#print axioms pell_zero_parameter_matrix
#check pellFormRootPlus
#print axioms pellFormRootPlus
#check pellFormRootMinus
#print axioms pellFormRootMinus
#check pell_form_actual_factorization
#print axioms pell_form_actual_factorization
#check pellRootCoordinates
#print axioms pellRootCoordinates
#check pellRootLineSwap
#print axioms pellRootLineSwap
#check pellSwappedCoordinates
#print axioms pellSwappedCoordinates
#check pell_root_swap_intertwine
#print axioms pell_root_swap_intertwine
#check pell_root_swap_det
#print axioms pell_root_swap_det
#check pell_preserving_swap_det
#print axioms pell_preserving_swap_det
#check pell_det_one_cannot_swap
#print axioms pell_det_one_cannot_swap

end MathLibrary.ClassicalNumberTheory
