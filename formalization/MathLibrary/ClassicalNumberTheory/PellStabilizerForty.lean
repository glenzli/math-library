import MathLibrary.ClassicalNumberTheory.PellStabilizerThirteen
import MathLibrary.ClassicalNumberTheory.SerretDiscriminantForty

namespace MathLibrary.ClassicalNumberTheory

/-- The actual real matrix action under the source's parity condition:
the entrywise integer casts of the two halves are exactly the real
halves and the real coordinate action follows from matrix multiplication.
Math Workspace anchor: h-c8f9d21d307e61a4 -/
theorem pell_stabilizer_real_half_action (A B C t u : ℤ)
    (hpar : (t-u*B)%2=0) (x y : ℝ) :
    (pellStabilizerReal A B C t u).mulVec ![x,y] =
      ![(((t:ℝ)-(u:ℝ)*B)/2)*x-(u:ℝ)*C*y,
        (u:ℝ)*A*x+(((t:ℝ)+(u:ℝ)*B)/2)*y] := by
  have hm : 2*((t-u*B)/2)=t-u*B := by omega
  have hp : 2*((t+u*B)/2)=t+u*B := by omega
  have hmr : (2:ℝ)*(((t-u*B)/2:ℤ):ℝ)=(t:ℝ)-(u:ℝ)*B := by exact_mod_cast hm
  have hpr : (2:ℝ)*(((t+u*B)/2:ℤ):ℝ)=(t:ℝ)+(u:ℝ)*B := by exact_mod_cast hp
  have hmd : (((t-u*B)/2:ℤ):ℝ)=((t:ℝ)-(u:ℝ)*B)/2 := by linarith
  have hpd : (((t+u*B)/2:ℤ):ℝ)=((t:ℝ)+(u:ℝ)*B)/2 := by linarith
  have he : pellStabilizerReal A B C t u =
      (!![((t:ℝ)-(u:ℝ)*B)/2,-(u:ℝ)*C;
        (u:ℝ)*A,((t:ℝ)+(u:ℝ)*B)/2] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hmd
    · change ((-u*C:ℤ):ℝ)= -(u:ℝ)*C
      push_cast
      rfl
    · change ((u*A:ℤ):ℝ)=(u:ℝ)*A
      push_cast
      rfl
    · exact hpd
  rw [he]
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,sub_eq_add_neg,neg_mul]

/-- A proved general forward identity for the actual parameter matrix:
on all real coordinates its form change is the actual determinant.
This is not an assertion that every stabilizer admits these parameters.
Math Workspace anchor: h-c8f9d21d307e61a4 -/
theorem pell_stabilizer_form_transform (A B C t u : ℤ) (hpar : (t-u*B)%2=0)
    (x y : ℝ) :
    let v := (pellStabilizerReal A B C t u).mulVec ![x,y]
    pellQuadraticForm A B C (v 0) (v 1) =
      ((pellStabilizerMatrix A B C t u).det:ℝ)*pellQuadraticForm A B C x y := by
  have hd : (4:ℝ)*((pellStabilizerMatrix A B C t u).det:ℝ) =
      (t:ℝ)^2-((B:ℝ)^2-4*(A:ℝ)*C)*(u:ℝ)^2 := by
    exact_mod_cast pell_stabilizer_det_formula A B C t u hpar
  have hdet : ((pellStabilizerMatrix A B C t u).det:ℝ) =
      ((t:ℝ)^2-((B:ℝ)^2-4*(A:ℝ)*C)*(u:ℝ)^2)/4 := by linarith
  dsimp only
  rw [pell_stabilizer_real_half_action A B C t u hpar,hdet]
  simp [pellQuadraticForm]
  ring

/-- The actual integer matrix of the D40 example, its actual square,
their two signed Pell expressions, determinants and square parameters.
Math Workspace anchor: h-c8f9d21d307e61a4 -/
theorem pell_stabilizer40_matrices :
    let M := pellStabilizerMatrix 2 (-4) (-3) 6 1
    serretD40State 2 (-4) (-3) ∧
    (6:ℤ)^2-40*1^2= -4 ∧
    M=!![5,3;2,1] ∧ M*M=!![31,18;12,7] ∧
    M.det= -1 ∧ (M*M).det=1 ∧
    M*M=pellStabilizerMatrix 2 (-4) (-3) 38 6 ∧
    (38:ℤ)^2-40*6^2=4 := by
  have hm : pellStabilizerMatrix 2 (-4) (-3) 6 1=!![5,3;2,1] := by
    norm_num [pellStabilizerMatrix]
  have hs : pellStabilizerMatrix 2 (-4) (-3) 6 1 *
      pellStabilizerMatrix 2 (-4) (-3) 6 1=!![31,18;12,7] := by
    rw [hm]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨serret_d40_four_states.2.1,by decide,hm,hs,?_,?_,?_,by decide⟩
  · rw [hm]
    norm_num [Matrix.det_fin_two_of]
  · rw [hs]
    norm_num [Matrix.det_fin_two_of]
  · rw [hs]
    norm_num [pellStabilizerMatrix]

private theorem pell40_fixed_root {r : ℝ} (hirr : Irrational r)
    (hroot : 2*r^2-4*r-3=0) :
    2*r+1≠0 ∧ 12*r+7≠0 ∧
    (5*r+3)/(2*r+1)=r ∧ (31*r+18)/(12*r+7)=r := by
  have ha : 2*r+1≠0 := by
    simpa using ((hirr.intCast_mul (m:=2) (by decide)).add_intCast 1).ne_zero
  have hb : 12*r+7≠0 := by
    simpa using ((hirr.intCast_mul (m:=12) (by decide)).add_intCast 7).ne_zero
  refine ⟨ha,hb,(div_eq_iff ha).2 ?_,(div_eq_iff hb).2 ?_⟩
  · nlinarith only [hroot]
  · nlinarith only [hroot]

/-- Both actual roots of the primitive D40 form are algebraic conjugates.
The original and its actual square fix both via their exact fractional
linear actions, including genuine nonzero denominators.
Math Workspace anchor: h-c8f9d21d307e61a4 -/
theorem pell_stabilizer40_fixed_roots :
    let a := serretD40Plus 2 (-4)
    let b := serretD40Minus 2 (-4)
    IsConjRoot ℚ a b ∧
    2*a+1≠0 ∧ 12*a+7≠0 ∧ (5*a+3)/(2*a+1)=a ∧ (31*a+18)/(12*a+7)=a ∧
    2*b+1≠0 ∧ 12*b+7≠0 ∧ (5*b+3)/(2*b+1)=b ∧ (31*b+18)/(12*b+7)=b := by
  have hd : (-4:ℤ)^2-4*2*(-3)=40 := by norm_num
  have ha := (serret_d40_actual_roots (by decide : (0:ℤ)<2) hd
    (serretD40Plus 2 (-4))).2 (Or.inl rfl)
  have hb := (serret_d40_actual_roots (by decide : (0:ℤ)<2) hd
    (serretD40Minus 2 (-4))).2 (Or.inr rfl)
  have hia := serret_d40_irrational_roots (B:= -4) (by decide : (0:ℤ)<2)
  have hca := (serret_d40_conjugates (by decide : (0:ℤ)<2) hd).2.2
  have ha' : 2*(serretD40Plus 2 (-4))^2-4*(serretD40Plus 2 (-4))-3=0 := by
    norm_num at ha
    linarith only [ha]
  have hb' : 2*(serretD40Minus 2 (-4))^2-4*(serretD40Minus 2 (-4))-3=0 := by
    norm_num at hb
    linarith only [hb]
  obtain ⟨ha0,ha1,ha2,ha3⟩ := pell40_fixed_root hia.1 ha'
  obtain ⟨hb0,hb1,hb2,hb3⟩ := pell40_fixed_root hia.2 hb'
  exact ⟨hca,ha0,ha1,ha2,ha3,hb0,hb1,hb2,hb3⟩

/-- The actual real coordinate matrices and their actions, on arbitrary
vectors, match the source's two displayed matrices.
Math Workspace anchor: h-c8f9d21d307e61a4 -/
theorem pell_stabilizer40_actions (x y : ℝ) :
    let M := pellStabilizerMatrix 2 (-4) (-3) 6 1
    let R := M.map (fun z : ℤ => (z:ℝ))
    let S := (M*M).map (fun z : ℤ => (z:ℝ))
    R.mulVec ![x,y]=![5*x+3*y,2*x+y] ∧
    S.mulVec ![x,y]=![31*x+18*y,12*x+7*y] := by
  dsimp only
  have hp : (6-1*(-4):ℤ)%2=0 := by decide
  have hs : pellStabilizerMatrix 2 (-4) (-3) 6 1 *
      pellStabilizerMatrix 2 (-4) (-3) 6 1 =
      pellStabilizerMatrix 2 (-4) (-3) 38 6 :=
    pell_stabilizer40_matrices.2.2.2.2.2.2.1
  constructor
  · change (pellStabilizerReal 2 (-4) (-3) 6 1).mulVec ![x,y]=_
    rw [pell_stabilizer_real_half_action 2 (-4) (-3) 6 1 hp]
    funext i
    fin_cases i <;> norm_num
  · rw [hs]
    change (pellStabilizerReal 2 (-4) (-3) 38 6).mulVec ![x,y]=_
    rw [pell_stabilizer_real_half_action 2 (-4) (-3) 38 6 (by decide)]
    funext i
    fin_cases i <;> norm_num

/-- As asserted in the source, the actual square preserves the form at
every real point. The original matrix negates it. The unexpanded direct
polynomial identity from the paired solution is verified as well.
Math Workspace anchor: h-c8f9d21d307e61a4 -/
theorem pell_stabilizer40_forms (x y : ℝ) :
    let M := pellStabilizerMatrix 2 (-4) (-3) 6 1
    let v := (M.map (fun z : ℤ => (z:ℝ))).mulVec ![x,y]
    let w := ((M*M).map (fun z : ℤ => (z:ℝ))).mulVec ![x,y]
    pellQuadraticForm 2 (-4) (-3) (v 0) (v 1)= -pellQuadraticForm 2 (-4) (-3) x y ∧
    pellQuadraticForm 2 (-4) (-3) (w 0) (w 1)=pellQuadraticForm 2 (-4) (-3) x y ∧
    2*(31*x+18*y)^2-4*(31*x+18*y)*(12*x+7*y)-3*(12*x+7*y)^2=
      2*x^2-4*x*y-3*y^2 := by
  dsimp only
  obtain ⟨hv,hw⟩ := pell_stabilizer40_actions x y
  refine ⟨?_,?_,?_⟩
  · rw [hv]
    norm_num [pellQuadraticForm]
    ring
  · rw [hw]
    norm_num [pellQuadraticForm]
    ring
  · ring

#check pell_stabilizer_real_half_action
#print axioms pell_stabilizer_real_half_action
#check pell_stabilizer_form_transform
#print axioms pell_stabilizer_form_transform
#check pell_stabilizer40_matrices
#print axioms pell_stabilizer40_matrices
#check pell_stabilizer40_fixed_roots
#print axioms pell_stabilizer40_fixed_roots
#check pell_stabilizer40_actions
#print axioms pell_stabilizer40_actions
#check pell_stabilizer40_forms
#print axioms pell_stabilizer40_forms

end MathLibrary.ClassicalNumberTheory
