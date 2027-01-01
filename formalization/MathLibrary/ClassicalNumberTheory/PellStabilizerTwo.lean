import MathLibrary.ClassicalNumberTheory.PellStabilizerThirteen

namespace MathLibrary.ClassicalNumberTheory

/-- The actual signed-Pell matrix attached to r,u at discriminant 8.
Math Workspace anchor: h-bb25032d7ae15a04 -/
def pellTwoStabilizer (r u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![r,2*u;u,r]

/-- The parameter specialization t=2r of the true source matrix,
with the exact signed-Pell determinant.
Math Workspace anchor: h-bb25032d7ae15a04 -/
theorem pell_two_parameters (r u : ℤ) :
    pellStabilizerMatrix 1 0 (-2) (2*r) u=pellTwoStabilizer r u ∧
    (pellTwoStabilizer r u).det=r^2-2*u^2 := by
  have hd : (2*r)/2=r := by omega
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pellStabilizerMatrix,pellTwoStabilizer,hd]
    exact mul_comm u 2
  · rw [pellTwoStabilizer,Matrix.det_fin_two_of]
    ring

/-- Exact real coordinate action of the true integer matrix.
Math Workspace anchor: h-bb25032d7ae15a04 -/
theorem pell_two_action (r u : ℤ) (x y : ℝ) :
    let M := (pellTwoStabilizer r u).map (fun a : ℤ => (a:ℝ))
    M.mulVec ![x,y]=![(r:ℝ)*x+2*(u:ℝ)*y,(u:ℝ)*x+(r:ℝ)*y] := by
  dsimp only
  have hm : (pellTwoStabilizer r u).map (fun a : ℤ => (a:ℝ)) =
      (!![(r:ℝ),2*(u:ℝ);(u:ℝ),(r:ℝ)] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pellTwoStabilizer,Matrix.map_apply,Int.cast_mul]
  rw [hm]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- The algebraic root denominators have product exactly the actual
Pell signed norm, in the real embedding and its conjugate.
Math Workspace anchor: h-bb25032d7ae15a04 -/
theorem pell_two_norm (r u : ℤ) :
    ((r:ℝ)+(u:ℝ)*Real.sqrt 2)*((r:ℝ)-(u:ℝ)*Real.sqrt 2) =
      (r:ℝ)^2-2*(u:ℝ)^2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  calc
    _ = (r:ℝ)^2-(u:ℝ)^2*(Real.sqrt 2)^2 := by ring
    _ = _ := by rw [hs]; ring

/-- The actual fractional-linear stabilizer condition at sqrt 2, with
unimodular determinant, genuine nonzero denominator and exact root action.
Math Workspace anchor: h-bb25032d7ae15a04 -/
def pellTwoRootStabilizer (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (M.det=1 ∨ M.det= -1) ∧
    (M 1 0:ℝ)*Real.sqrt 2+(M 1 1:ℝ)≠0 ∧
    ((M 0 0:ℝ)*Real.sqrt 2+(M 0 1:ℝ)) /
      ((M 1 0:ℝ)*Real.sqrt 2+(M 1 1:ℝ))=Real.sqrt 2

/-- Both exact Pell signs give actual stabilizer matrices, including
nonzero denominator and the true fixed positive root.
Math Workspace anchor: h-bb25032d7ae15a04 -/
theorem pell_two_signed_stabilizer (r u : ℤ)
    (h : r^2-2*u^2=1 ∨ r^2-2*u^2= -1) :
    pellTwoRootStabilizer (pellTwoStabilizer r u) := by
  have hn : r^2-2*u^2≠0 := by rcases h with h | h <;> rw [h] <;> decide
  have hnr : (r:ℝ)^2-2*(u:ℝ)^2≠0 := by exact_mod_cast hn
  have hd : (u:ℝ)*Real.sqrt 2+(r:ℝ)≠0 := by
    intro hz
    have hz' : (r:ℝ)+(u:ℝ)*Real.sqrt 2=0 := by linarith
    have he := pell_two_norm r u
    rw [hz',zero_mul] at he
    exact hnr he.symm
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  refine ⟨?_,?_,?_⟩
  · rw [(pell_two_parameters r u).2]
    exact h
  · simpa [pellTwoStabilizer] using hd
  · change ((r:ℝ)*Real.sqrt 2+((2*u:ℤ):ℝ))/((u:ℝ)*Real.sqrt 2+(r:ℝ))=Real.sqrt 2
    norm_num only [Int.cast_mul,Int.cast_ofNat]
    apply (div_eq_iff hd).2
    calc
      (r:ℝ)*Real.sqrt 2+2*(u:ℝ) =
          Real.sqrt 2*(u:ℝ)*Real.sqrt 2+Real.sqrt 2*(r:ℝ) := by
        calc
          _ = (u:ℝ)*2+(r:ℝ)*Real.sqrt 2 := by ring
          _ = (u:ℝ)*(Real.sqrt 2)^2+(r:ℝ)*Real.sqrt 2 := by rw [hs]
          _ = _ := by ring
      _ = _ := by ring

/-- Conversely every actual integer unimodular stabilizer of sqrt 2 has
this signed Pell form. Comparing the fixed-root equation and using
irrationality forces equal diagonal entries and b=2c.
Math Workspace anchor: h-bb25032d7ae15a04 -/
theorem pell_two_all_stabilizers (M : Matrix (Fin 2) (Fin 2) ℤ) :
    pellTwoRootStabilizer M ↔
      ∃ r u : ℤ, M=pellTwoStabilizer r u ∧
        (r^2-2*u^2=1 ∨ r^2-2*u^2= -1) := by
  constructor
  · rintro ⟨hdet,hd,hfix⟩
    let a := M 0 0
    let b := M 0 1
    let c := M 1 0
    let d := M 1 1
    have hcross : (a:ℝ)*Real.sqrt 2+(b:ℝ)=
        Real.sqrt 2*((c:ℝ)*Real.sqrt 2+(d:ℝ)) := (div_eq_iff hd).1 hfix
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hh : Real.sqrt 2*((c:ℝ)*Real.sqrt 2+(d:ℝ))=
        2*(c:ℝ)+(d:ℝ)*Real.sqrt 2 := by
      calc
        _ = (c:ℝ)*(Real.sqrt 2)^2+(d:ℝ)*Real.sqrt 2 := by ring
        _ = _ := by rw [hs]; ring
    rw [hh] at hcross
    have hlin : ((a:ℝ)-(d:ℝ))*Real.sqrt 2=2*(c:ℝ)-(b:ℝ) := by
      linear_combination hcross
    have had : a=d := by
      by_contra h
      apply (irrational_sqrt_two.intCast_mul (sub_ne_zero.mpr h)).ne_int (2*c-b)
      push_cast
      exact hlin
    have hb : b=2*c := by
      rw [had,sub_self,zero_mul] at hlin
      have hr : (b:ℝ)=2*(c:ℝ) := by linarith
      exact_mod_cast hr
    have hM : M=pellTwoStabilizer a c := by
      ext i j
      fin_cases i <;> fin_cases j
      · rfl
      · exact hb
      · rfl
      · exact had.symm
    refine ⟨a,c,hM,?_⟩
    rw [hM,(pell_two_parameters a c).2] at hdet
    exact hdet
  · rintro ⟨r,u,rfl,h⟩
    exact pell_two_signed_stabilizer r u h

/-- Direct transformation of the actual form X^2-2Y^2 by an arbitrary
matrix of this form, for all real coordinate vectors.
Math Workspace anchor: h-bb25032d7ae15a04 -/
theorem pell_two_form_transform (r u : ℤ) (x y : ℝ) :
    let v := ((pellTwoStabilizer r u).map (fun a : ℤ => (a:ℝ))).mulVec ![x,y]
    pellQuadraticForm 1 0 (-2) (v 0) (v 1) =
      ((r:ℝ)^2-2*(u:ℝ)^2)*pellQuadraticForm 1 0 (-2) x y := by
  dsimp only
  rw [pell_two_action]
  norm_num [pellQuadraticForm]
  ring

/-- Thus the two signed cases preserve or negate the entire true
quadratic form, not just a sample point or a root line.
Math Workspace anchor: h-bb25032d7ae15a04 -/
theorem pell_two_signed_forms (r u : ℤ) :
    (r^2-2*u^2=1 → ∀ x y : ℝ,
      let v := ((pellTwoStabilizer r u).map (fun a : ℤ => (a:ℝ))).mulVec ![x,y]
      pellQuadraticForm 1 0 (-2) (v 0) (v 1)=pellQuadraticForm 1 0 (-2) x y) ∧
    (r^2-2*u^2= -1 → ∀ x y : ℝ,
      let v := ((pellTwoStabilizer r u).map (fun a : ℤ => (a:ℝ))).mulVec ![x,y]
      pellQuadraticForm 1 0 (-2) (v 0) (v 1)= -pellQuadraticForm 1 0 (-2) x y) := by
  constructor
  · intro h x y
    have h' : (r:ℝ)^2-2*(u:ℝ)^2=1 := by exact_mod_cast h
    simpa [h'] using pell_two_form_transform r u x y
  · intro h x y
    have h' : (r:ℝ)^2-2*(u:ℝ)^2= -1 := by exact_mod_cast h
    simpa [h'] using pell_two_form_transform r u x y

/-- Original r=u=1 actual matrix, its actual square, the two determinant
signs and the exact new parameters (3,2).
Math Workspace anchor: h-bb25032d7ae15a04 -/
theorem pell_two_example_matrices :
    let M := pellTwoStabilizer 1 1
    M=!![1,2;1,1] ∧ M*M=!![3,4;2,3] ∧
    M.det= -1 ∧ (M*M).det=1 ∧ M*M=pellTwoStabilizer 3 2 := by
  have hm : pellTwoStabilizer 1 1=!![1,2;1,1] := by norm_num [pellTwoStabilizer]
  have hs : pellTwoStabilizer 1 1 * pellTwoStabilizer 1 1=!![3,4;2,3] := by
    rw [hm]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨hm,hs,?_,?_,?_⟩
  · rw [hm]
    norm_num [Matrix.det_fin_two_of]
  · rw [hs]
    norm_num [Matrix.det_fin_two_of]
  · rw [hs]
    norm_num [pellTwoStabilizer]

/-- Both concrete matrices are actual stabilizers; the first negates and
its true square preserves the entire form, exactly the paired answer.
Math Workspace anchor: h-bb25032d7ae15a04 -/
theorem pell_two_example_forms :
    let M := pellTwoStabilizer 1 1
    pellTwoRootStabilizer M ∧ pellTwoRootStabilizer (M*M) ∧
    (∀ x y : ℝ,
      let v := (M.map (fun a : ℤ => (a:ℝ))).mulVec ![x,y]
      pellQuadraticForm 1 0 (-2) (v 0) (v 1)= -pellQuadraticForm 1 0 (-2) x y) ∧
    (∀ x y : ℝ,
      let v := ((M*M).map (fun a : ℤ => (a:ℝ))).mulVec ![x,y]
      pellQuadraticForm 1 0 (-2) (v 0) (v 1)=pellQuadraticForm 1 0 (-2) x y) ∧
    ∀ x y : ℝ, (3*x+4*y)^2-2*(2*x+3*y)^2=x^2-2*y^2 := by
  have hs := pell_two_example_matrices.2.2.2.2
  refine ⟨pell_two_signed_stabilizer 1 1 (Or.inr (by decide)),?_,
    (pell_two_signed_forms 1 1).2 (by decide),?_,?_⟩
  · rw [hs]
    exact pell_two_signed_stabilizer 3 2 (Or.inl (by decide))
  · rw [hs]
    exact (pell_two_signed_forms 3 2).1 (by decide)
  · intro x y
    ring

#check pellTwoStabilizer
#print axioms pellTwoStabilizer
#check pell_two_parameters
#print axioms pell_two_parameters
#check pell_two_action
#print axioms pell_two_action
#check pell_two_norm
#print axioms pell_two_norm
#check pellTwoRootStabilizer
#print axioms pellTwoRootStabilizer
#check pell_two_signed_stabilizer
#print axioms pell_two_signed_stabilizer
#check pell_two_all_stabilizers
#print axioms pell_two_all_stabilizers
#check pell_two_form_transform
#print axioms pell_two_form_transform
#check pell_two_signed_forms
#print axioms pell_two_signed_forms
#check pell_two_example_matrices
#print axioms pell_two_example_matrices
#check pell_two_example_forms
#print axioms pell_two_example_forms

end MathLibrary.ClassicalNumberTheory
