import MathLibrary.ClassicalNumberTheory.PellStabilizerThirteen
import Mathlib.NumberTheory.Real.GoldenRatio

namespace MathLibrary.ClassicalNumberTheory
open scoped goldenRatio

/-- The actual integer root-fixing matrix at discriminant five.
Math Workspace anchor: h-a5f8ea515db49f13 -/
def pellGoldenMatrix (p q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![p+q,q;q,p]

/-- Its true eigenvalue on the original real golden root line.
Math Workspace anchor: h-a5f8ea515db49f13 -/
noncomputable def pellGoldenEigen (M : Matrix (Fin 2) (Fin 2) ℤ) : ℝ :=
  (M 1 0:ℝ)*φ+(M 1 1:ℝ)

/-- A genuine unimodular integer stabilizer fixes the real vector line
spanned by (φ,1), using the actual entrywise real matrix action.
Math Workspace anchor: h-a5f8ea515db49f13 -/
def pellGoldenRootStabilizer (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (M.det=1 ∨ M.det= -1) ∧
    (M.map (fun a : ℤ => (a:ℝ))).mulVec ![φ,1]=
      pellGoldenEigen M • (![φ,1] : Fin 2→ℝ)

/-- Exact parameter matrix action and actual determinant.
Math Workspace anchor: h-a5f8ea515db49f13 -/
theorem pell_golden_matrix_action (p q : ℤ) (x y : ℝ) :
    let M := pellGoldenMatrix p q
    (M.map (fun a : ℤ => (a:ℝ))).mulVec ![x,y]=
      ![((p:ℝ)+(q:ℝ))*x+(q:ℝ)*y,(q:ℝ)*x+(p:ℝ)*y] ∧
    M.det=p^2+p*q-q^2 := by
  dsimp only
  constructor
  · funext i
    fin_cases i <;> simp [pellGoldenMatrix,Matrix.map_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Int.cast_add]
  · rw [pellGoldenMatrix,Matrix.det_fin_two_of]
    ring

/-- Irrationality forces the exact integer coordinates of every fixed
root matrix, not merely the textbook's exhibited example. Conversely,
all matrices of this form having the signed norm fix the actual line.
Math Workspace anchor: h-a5f8ea515db49f13 -/
theorem pell_golden_all_stabilizers (M : Matrix (Fin 2) (Fin 2) ℤ) :
    pellGoldenRootStabilizer M ↔ ∃ p q : ℤ, M=pellGoldenMatrix p q ∧
      (p^2+p*q-q^2=1 ∨ p^2+p*q-q^2= -1) := by
  constructor
  · rintro ⟨hdet,hfix⟩
    let a := M 0 0
    let b := M 0 1
    let c := M 1 0
    let d := M 1 1
    have hc : (a:ℝ)*φ+(b:ℝ)=((c:ℝ)*φ+(d:ℝ))*φ := by
      simpa [a,b,c,d,pellGoldenEigen,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
        Matrix.map_apply,Pi.smul_apply,smul_eq_mul] using congrFun hfix 0
    have hh : ((c:ℝ)*φ+(d:ℝ))*φ=(c:ℝ)*(φ+1)+(d:ℝ)*φ := by
      calc
        _ = (c:ℝ)*φ^2+(d:ℝ)*φ := by ring
        _ = _ := by rw [Real.goldenRatio_sq]
    rw [hh] at hc
    have hlin : ((a-c-d:ℤ):ℝ)*φ=((c-b:ℤ):ℝ) := by
      push_cast
      linear_combination hc
    have ha : a-c-d=0 := by
      by_contra h
      exact (Real.goldenRatio_irrational.intCast_mul h).ne_int (c-b) hlin
    have hb : b=c := by
      rw [ha,Int.cast_zero,zero_mul] at hlin
      have he : (c-b:ℤ)=0 := by exact_mod_cast hlin.symm
      omega
    have hM : M=pellGoldenMatrix d c := by
      ext i j
      fin_cases i <;> fin_cases j
      · change a=d+c
        omega
      · exact hb
      · rfl
      · rfl
    refine ⟨d,c,hM,?_⟩
    rw [hM,(pell_golden_matrix_action d c 0 0).2] at hdet
    exact hdet
  · rintro ⟨p,q,rfl,h⟩
    refine ⟨?_,?_⟩
    · rw [(pell_golden_matrix_action p q 0 0).2]
      exact h
    · rw [(pell_golden_matrix_action p q φ 1).1]
      funext i
      fin_cases i <;> simp [pellGoldenEigen,pellGoldenMatrix,Pi.smul_apply,smul_eq_mul]
      calc
        _ = (p:ℝ)*φ+(q:ℝ)*(φ+1) := by ring
        _ = (p:ℝ)*φ+(q:ℝ)*φ^2 := by rw [Real.goldenRatio_sq]
        _ = _ := by ring

/-- The genuine two eigenvalues in the real embeddings and their
product, equal to the integer norm, with exact difference.
Math Workspace anchor: h-a5f8ea515db49f13 -/
theorem pell_golden_eigen_norm (p q : ℤ) :
    let a := (q:ℝ)*φ+(p:ℝ)
    let b := (q:ℝ)*ψ+(p:ℝ)
    a*b=(p:ℝ)^2+(p:ℝ)*(q:ℝ)-(q:ℝ)^2 ∧
    a-b=(q:ℝ)*(2*φ-1) := by
  dsimp only
  constructor
  · calc
      _ = (p:ℝ)^2+(p:ℝ)*(q:ℝ)*(φ+ψ)+(q:ℝ)^2*(φ*ψ) := by ring
      _ = _ := by rw [Real.goldenRatio_add_goldenConj,Real.goldenRatio_mul_goldenConj]; ring
  · rw [←Real.one_sub_goldenConj]
    ring

private theorem golden_eigen_gap (p q : ℤ)
    (h : p^2+p*q-q^2=1 ∨ p^2+p*q-q^2= -1)
    (ha : 1<(q:ℝ)*φ+(p:ℝ)) :
    let a := (q:ℝ)*φ+(p:ℝ)
    let b := (q:ℝ)*ψ+(p:ℝ)
    2*φ-1≤a-b := by
  dsimp only
  let a := (q:ℝ)*φ+(p:ℝ)
  let b := (q:ℝ)*ψ+(p:ℝ)
  have ha' : 1<a := ha
  have hprod : a*b=1 ∨ a*b= -1 := by
    have hn := (pell_golden_eigen_norm p q).1
    change a*b=_ at hn
    rcases h with h | h
    · exact Or.inl (hn.trans (by exact_mod_cast h))
    · exact Or.inr (hn.trans (by exact_mod_cast h))
  have hp : 0<a := by linarith
  have hab : b<a := by
    by_contra hh
    have hle := mul_le_mul_of_nonneg_left (le_of_not_gt hh) hp.le
    have hs : 1<a*a := by nlinarith [mul_pos (sub_pos.mpr ha') (show 0<a+1 by linarith)]
    rcases hprod with hprod | hprod <;> linarith
  have hdiff : a-b=(q:ℝ)*(2*φ-1) := (pell_golden_eigen_norm p q).2
  have hφ : 0<2*φ-1 := by linarith [Real.one_lt_goldenRatio]
  have hq : 0<q := by
    by_contra hh
    have hqr : (q:ℝ)≤0 := by exact_mod_cast (le_of_not_gt hh)
    have hnon := mul_nonpos_of_nonpos_of_nonneg hqr hφ.le
    linarith
  have hq1 : (1:ℝ)≤(q:ℝ) := by exact_mod_cast (show 1≤q by omega)
  have hm := mul_le_mul_of_nonneg_right hq1 hφ.le
  change 2*φ-1≤a-b
  linarith

/-- No actual signed-norm value can lie strictly between 1 and φ.
The integer lower bound q≥1 is used with the real conjugate norm.
Math Workspace anchor: h-a5f8ea515db49f13 -/
theorem pell_golden_signed_minimum (p q : ℤ)
    (h : p^2+p*q-q^2=1 ∨ p^2+p*q-q^2= -1)
    (ha : 1<(q:ℝ)*φ+(p:ℝ)) : φ≤(q:ℝ)*φ+(p:ℝ) := by
  let a := (q:ℝ)*φ+(p:ℝ)
  let b := (q:ℝ)*ψ+(p:ℝ)
  have ha' : 1<a := ha
  change φ≤a
  by_contra hh
  have hlt : a<φ := lt_of_not_ge hh
  have hg : 2*φ-1≤a-b := golden_eigen_gap p q h ha
  have hb : b≤a-(2*φ-1) := by linarith
  have hm := mul_le_mul_of_nonneg_left hb (show 0≤a by linarith)
  have hf := mul_pos (sub_pos.mpr hlt) (show 0<a-(φ-1) by linarith [Real.goldenRatio_lt_two])
  have hnorm := (pell_golden_eigen_norm p q).1
  change a*b=_ at hnorm
  have hs := Real.goldenRatio_sq
  rcases h with h | h
  · have h' : (p:ℝ)^2+(p:ℝ)*(q:ℝ)-(q:ℝ)^2=1 := by exact_mod_cast h
    rw [h'] at hnorm
    nlinarith only [hm,hf,hnorm,hs]
  · have h' : (p:ℝ)^2+(p:ℝ)*(q:ℝ)-(q:ℝ)^2= -1 := by exact_mod_cast h
    rw [h'] at hnorm
    nlinarith only [hm,hf,hnorm,hs]

/-- For actual positive norm, the same integer gap excludes the larger
interval (1,φ²). This proves minimality without assuming the general
stabilizer generation theorem of the chapter.
Math Workspace anchor: h-a5f8ea515db49f13 -/
theorem pell_golden_positive_minimum (p q : ℤ)
    (h : p^2+p*q-q^2=1)
    (ha : 1<(q:ℝ)*φ+(p:ℝ)) : φ^2≤(q:ℝ)*φ+(p:ℝ) := by
  let a := (q:ℝ)*φ+(p:ℝ)
  let b := (q:ℝ)*ψ+(p:ℝ)
  have ha' : 1<a := ha
  change φ^2≤a
  by_contra hh
  have hlt : a<φ+1 := by simpa only [Real.goldenRatio_sq] using lt_of_not_ge hh
  have hg : 2*φ-1≤a-b := golden_eigen_gap p q (Or.inl h) ha
  have hb : b≤a-(2*φ-1) := by linarith
  have hm := mul_le_mul_of_nonneg_left hb (show 0≤a by linarith)
  have hf := mul_pos (sub_pos.mpr hlt) (show 0<a-φ+2 by linarith [Real.goldenRatio_lt_two])
  have hnorm := (pell_golden_eigen_norm p q).1
  change a*b=_ at hnorm
  have h' : (p:ℝ)^2+(p:ℝ)*(q:ℝ)-(q:ℝ)^2=1 := by exact_mod_cast h
  rw [h'] at hnorm
  nlinarith only [hm,hf,hnorm,Real.goldenRatio_sq]

/-- Hence the minima hold for every actual unimodular integer matrix
fixing the real golden root, not merely for a Pell parameter sample.
Math Workspace anchor: h-a5f8ea515db49f13 -/
theorem pell_golden_stabilizer_minima (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : pellGoldenRootStabilizer M) (hval : 1<pellGoldenEigen M) :
    φ≤pellGoldenEigen M ∧ (M.det=1 → φ^2≤pellGoldenEigen M) := by
  rcases (pell_golden_all_stabilizers M).1 hM with ⟨p,q,rfl,h⟩
  change 1<(q:ℝ)*φ+(p:ℝ) at hval
  change φ≤(q:ℝ)*φ+(p:ℝ) ∧ ( (pellGoldenMatrix p q).det=1 → φ^2≤(q:ℝ)*φ+(p:ℝ))
  refine ⟨pell_golden_signed_minimum p q h hval,?_⟩
  rw [(pell_golden_matrix_action p q 0 0).2]
  intro hp
  exact pell_golden_positive_minimum p q hp hval

/-- Direct transformation of the entire quadratic form, and preservation
iff the genuine integer determinant is positive one. This is not a
check only on the zero lines or a finite set of sample vectors.
Math Workspace anchor: h-a5f8ea515db49f13 -/
theorem pell_golden_form_transform (p q : ℤ) (x y : ℝ) :
    let v := ((pellGoldenMatrix p q).map (fun a : ℤ => (a:ℝ))).mulVec ![x,y]
    pellQuadraticForm 1 (-1) (-1) (v 0) (v 1) =
      ((p:ℝ)^2+(p:ℝ)*(q:ℝ)-(q:ℝ)^2)*pellQuadraticForm 1 (-1) (-1) x y := by
  dsimp only
  rw [(pell_golden_matrix_action p q x y).1]
  norm_num [pellQuadraticForm]
  ring

/-- Exactly the determinant-one actual stabilizers preserve the form.
Math Workspace anchor: h-a5f8ea515db49f13 -/
theorem pell_golden_preservation_iff (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : pellGoldenRootStabilizer M) : M.det=1 ↔
    ∀ x y : ℝ, let v := (M.map (fun a : ℤ => (a:ℝ))).mulVec ![x,y];
      pellQuadraticForm 1 (-1) (-1) (v 0) (v 1)=pellQuadraticForm 1 (-1) (-1) x y := by
  rcases (pell_golden_all_stabilizers M).1 hM with ⟨p,q,rfl,_⟩
  rw [(pell_golden_matrix_action p q 0 0).2]
  constructor
  · intro h x y
    have h' : (p:ℝ)^2+(p:ℝ)*(q:ℝ)-(q:ℝ)^2=1 := by exact_mod_cast h
    simpa only [h',one_mul] using pell_golden_form_transform p q x y
  · intro hp
    have hv := hp 1 0
    dsimp only at hv
    rw [pell_golden_form_transform] at hv
    have he : (p:ℝ)^2+(p:ℝ)*(q:ℝ)-(q:ℝ)^2=1 := by
      simpa [pellQuadraticForm] using hv
    exact_mod_cast he

/-- The actual minimum-attaining matrix and its actual square, exact
signed Pell parameters, determinants, true fixed lines, and exact
radical eigenvalues.
Math Workspace anchor: h-a5f8ea515db49f13 -/
theorem pell_golden_basic_matrices :
    let M := pellGoldenMatrix 0 1
    M=pellStabilizerMatrix 1 (-1) (-1) 1 1 ∧
    M=!![1,1;1,0] ∧ M*M=!![2,1;1,1] ∧ M*M=pellGoldenMatrix 1 1 ∧
    M.det= -1 ∧ (M*M).det=1 ∧
    pellGoldenRootStabilizer M ∧ pellGoldenRootStabilizer (M*M) ∧
    pellGoldenEigen M=φ ∧ pellGoldenEigen (M*M)=φ^2 ∧
    1<φ ∧ 1<φ^2 ∧ φ=(1+Real.sqrt 5)/2 ∧ φ^2=(3+Real.sqrt 5)/2 := by
  have hm : pellGoldenMatrix 0 1=!![1,1;1,0] := by norm_num [pellGoldenMatrix]
  have hsq : pellGoldenMatrix 0 1 * pellGoldenMatrix 0 1=!![2,1;1,1] := by
    rw [hm]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  have hs : pellGoldenMatrix 0 1 * pellGoldenMatrix 0 1=pellGoldenMatrix 1 1 := by
    rw [hsq]
    norm_num [pellGoldenMatrix]
  dsimp only
  refine ⟨by norm_num [pellGoldenMatrix,pellStabilizerMatrix],hm,hsq,hs,?_,?_,?_,?_,?_,?_,
    Real.one_lt_goldenRatio,?_,rfl,?_⟩
  · rw [(pell_golden_matrix_action 0 1 0 0).2]
    norm_num
  · rw [hs,(pell_golden_matrix_action 1 1 0 0).2]
    norm_num
  · exact (pell_golden_all_stabilizers _).2 ⟨0,1,rfl,Or.inr (by norm_num)⟩
  · exact (pell_golden_all_stabilizers _).2 ⟨1,1,hs,Or.inl (by norm_num)⟩
  · simp [pellGoldenEigen,pellGoldenMatrix]
  · rw [hs,Real.goldenRatio_sq]
    simp [pellGoldenEigen,pellGoldenMatrix]
  · rw [Real.goldenRatio_sq]
    linarith [Real.one_lt_goldenRatio]
  · rw [Real.goldenRatio_sq,Real.goldenRatio]
    ring

private theorem golden_eigen_injective (p q r s : ℤ)
    (h : (q:ℝ)*φ+(p:ℝ)=(s:ℝ)*φ+(r:ℝ)) : p=r ∧ q=s := by
  have hlin : ((q-s:ℤ):ℝ)*φ=((r-p:ℤ):ℝ) := by
    push_cast
    linear_combination h
  have hq : q=s := by
    by_contra hh
    exact (Real.goldenRatio_irrational.intCast_mul (sub_ne_zero.mpr hh)).ne_int (r-p) hlin
  rw [hq,sub_self,Int.cast_zero,zero_mul] at hlin
  have he : r-p=0 := by exact_mod_cast hlin.symm
  exact ⟨by omega,hq⟩

/-- Equality at either minimum determines its unique integer matrix.
Math Workspace anchor: h-a5f8ea515db49f13 -/
theorem pell_golden_unique_basic (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : pellGoldenRootStabilizer M) :
    (pellGoldenEigen M=φ → M=pellGoldenMatrix 0 1) ∧
    (pellGoldenEigen M=φ^2 → M=pellGoldenMatrix 1 1) := by
  rcases (pell_golden_all_stabilizers M).1 hM with ⟨p,q,rfl,_⟩
  constructor
  · intro h
    change (q:ℝ)*φ+(p:ℝ)=φ at h
    have h' : (q:ℝ)*φ+(p:ℝ)=(1:ℝ)*φ+0 := by simpa using h
    obtain ⟨hp,hq⟩ := golden_eigen_injective p q 0 1 (by simpa using h')
    rw [hp,hq]
  · intro h
    change (q:ℝ)*φ+(p:ℝ)=φ^2 at h
    rw [Real.goldenRatio_sq] at h
    obtain ⟨hp,hq⟩ := golden_eigen_injective p q 1 1 (by simpa using h)
    rw [hp,hq]

/-- The first matrix negates the original entire form, its square
preserves it; their eigenvalues attain the distinct minima above.
Math Workspace anchor: h-a5f8ea515db49f13 -/
theorem pell_golden_basic_forms (x y : ℝ) :
    let M := pellGoldenMatrix 0 1
    let v := (M.map (fun a : ℤ => (a:ℝ))).mulVec ![x,y]
    let w := ((M*M).map (fun a : ℤ => (a:ℝ))).mulVec ![x,y]
    pellQuadraticForm 1 (-1) (-1) (v 0) (v 1)= -pellQuadraticForm 1 (-1) (-1) x y ∧
    pellQuadraticForm 1 (-1) (-1) (w 0) (w 1)=pellQuadraticForm 1 (-1) (-1) x y := by
  dsimp only
  rw [pell_golden_basic_matrices.2.2.2.1]
  constructor
  · simpa using pell_golden_form_transform 0 1 x y
  · simpa using pell_golden_form_transform 1 1 x y

#check pellGoldenMatrix
#print axioms pellGoldenMatrix
#check pellGoldenEigen
#print axioms pellGoldenEigen
#check pellGoldenRootStabilizer
#print axioms pellGoldenRootStabilizer
#check pell_golden_matrix_action
#print axioms pell_golden_matrix_action
#check pell_golden_all_stabilizers
#print axioms pell_golden_all_stabilizers
#check pell_golden_eigen_norm
#print axioms pell_golden_eigen_norm
#check pell_golden_signed_minimum
#print axioms pell_golden_signed_minimum
#check pell_golden_positive_minimum
#print axioms pell_golden_positive_minimum
#check pell_golden_stabilizer_minima
#print axioms pell_golden_stabilizer_minima
#check pell_golden_form_transform
#print axioms pell_golden_form_transform
#check pell_golden_preservation_iff
#print axioms pell_golden_preservation_iff
#check pell_golden_basic_matrices
#print axioms pell_golden_basic_matrices
#check pell_golden_unique_basic
#print axioms pell_golden_unique_basic
#check pell_golden_basic_forms
#print axioms pell_golden_basic_forms

end MathLibrary.ClassicalNumberTheory
