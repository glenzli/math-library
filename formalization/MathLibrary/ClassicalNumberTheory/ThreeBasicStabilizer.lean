import MathLibrary.ClassicalNumberTheory.PellStabilizerThirteen
import MathLibrary.ClassicalNumberTheory.PellThree

namespace MathLibrary.ClassicalNumberTheory

/-- The true integer parameter matrix for the form X²−3Y².
Math Workspace anchor: h-83b66b7f0c76e143 -/
def pellThreeStabilizer (r u : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![r,3*u;u,r]

/-- The original discriminant-twelve parameter t=2r and true determinant.
Math Workspace anchor: h-83b66b7f0c76e143 -/
theorem pell_three_stabilizer_parameters (r u : ℤ) :
    pellStabilizerMatrix 1 0 (-3) (2*r) u=pellThreeStabilizer r u ∧
    (pellThreeStabilizer r u).det=r^2-3*u^2 := by
  have hd : (2*r)/2=r := by omega
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pellStabilizerMatrix,pellThreeStabilizer,hd]
    exact mul_comm u 3
  · rw [pellThreeStabilizer,Matrix.det_fin_two_of]
    ring

/-- The actual real eigenvalue, given by the denominator of the
fractional-linear action at sqrt 3.
Math Workspace anchor: h-83b66b7f0c76e143 -/
noncomputable def pellThreeEigen (M : Matrix (Fin 2) (Fin 2) ℤ) : ℝ :=
  (M 1 1:ℝ)+(M 1 0:ℝ)*Real.sqrt 3

/-- Genuine unimodularity, nonzero denominator, and exact fractional
fixed-root condition for an arbitrary integer matrix.
Math Workspace anchor: h-83b66b7f0c76e143 -/
def pellThreeRootStabilizer (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (M.det=1 ∨ M.det= -1) ∧ pellThreeEigen M≠0 ∧
    ((M 0 0:ℝ)*Real.sqrt 3+(M 0 1:ℝ))/pellThreeEigen M=Real.sqrt 3

/-- True conjugate norm for the actual pair r,u.
Math Workspace anchor: h-83b66b7f0c76e143 -/
theorem pell_three_stabilizer_norm (r u : ℤ) :
    ((r:ℝ)+(u:ℝ)*Real.sqrt 3)*((r:ℝ)-(u:ℝ)*Real.sqrt 3)=
      (r:ℝ)^2-3*(u:ℝ)^2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  calc
    _ = (r:ℝ)^2-(u:ℝ)^2*(Real.sqrt 3)^2 := by ring
    _ = _ := by rw [hs]; ring

private theorem pell_three_sqrt_irrational : Irrational (Real.sqrt 3) :=
  Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3)

/-- Every genuine integer fixed-root matrix has the exact signed Pell
shape. The prior independently established negative norm obstruction
at 3 makes its determinant +1; conversely each true norm-one pair
fixes sqrt 3 and has nonzero denominator.
Math Workspace anchor: h-83b66b7f0c76e143 -/
theorem pell_three_stabilizer_classification (M : Matrix (Fin 2) (Fin 2) ℤ) :
    pellThreeRootStabilizer M ↔ ∃ r u : ℤ, M=pellThreeStabilizer r u ∧ r^2-3*u^2=1 := by
  constructor
  · rintro ⟨hdet,hd,hfix⟩
    let a := M 0 0
    let b := M 0 1
    let c := M 1 0
    let d := M 1 1
    have hcross : (a:ℝ)*Real.sqrt 3+(b:ℝ)=
        Real.sqrt 3*((d:ℝ)+(c:ℝ)*Real.sqrt 3) := (div_eq_iff hd).1 hfix
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have hh : Real.sqrt 3*((d:ℝ)+(c:ℝ)*Real.sqrt 3)=
        3*(c:ℝ)+(d:ℝ)*Real.sqrt 3 := by
      calc
        _ = (c:ℝ)*(Real.sqrt 3)^2+(d:ℝ)*Real.sqrt 3 := by ring
        _ = _ := by rw [hs]; ring
    rw [hh] at hcross
    have hlin : ((a:ℝ)-(d:ℝ))*Real.sqrt 3=3*(c:ℝ)-(b:ℝ) := by
      linear_combination hcross
    have had : a=d := by
      by_contra h
      apply (pell_three_sqrt_irrational.intCast_mul (sub_ne_zero.mpr h)).ne_int (3*c-b)
      push_cast
      exact hlin
    have hb : b=3*c := by
      rw [had,sub_self,zero_mul] at hlin
      have hr : (b:ℝ)=3*(c:ℝ) := by linarith
      exact_mod_cast hr
    have hm : M=pellThreeStabilizer a c := by
      ext i j
      fin_cases i <;> fin_cases j
      · rfl
      · exact hb
      · rfl
      · exact had.symm
    refine ⟨a,c,hm,?_⟩
    rw [hm,(pell_three_stabilizer_parameters a c).2] at hdet
    exact hdet.resolve_right (pell_three_negative_impossible a c)
  · rintro ⟨r,u,rfl,h⟩
    have hn : (r:ℝ)^2-3*(u:ℝ)^2=1 := by exact_mod_cast h
    have hp : (r:ℝ)+(u:ℝ)*Real.sqrt 3≠0 := by
      intro hz
      have he := pell_three_stabilizer_norm r u
      rw [hz,zero_mul,hn] at he
      norm_num at he
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    refine ⟨?_,?_,?_⟩
    · exact Or.inl ((pell_three_stabilizer_parameters r u).2.trans h)
    · exact hp
    · change ((r:ℝ)*Real.sqrt 3+((3*u:ℤ):ℝ))/((r:ℝ)+(u:ℝ)*Real.sqrt 3)=Real.sqrt 3
      norm_num only [Int.cast_mul,Int.cast_ofNat]
      apply (div_eq_iff hp).2
      calc
        _ = (r:ℝ)*Real.sqrt 3+(u:ℝ)*3 := by ring
        _ = (r:ℝ)*Real.sqrt 3+(u:ℝ)*(Real.sqrt 3)^2 := by rw [hs]
        _ = _ := by ring

/-- A real eigenvalue >1 has true norm +1 and both integer coordinates
positive. In particular the ordinary Pell identity forces r≥2 and u≥1.
Math Workspace anchor: h-83b66b7f0c76e143 -/
theorem pell_three_positive_coordinates (r u : ℤ)
    (h : r^2-3*u^2=1) (ha : 1<(r:ℝ)+(u:ℝ)*Real.sqrt 3) : 2≤r ∧ 1≤u := by
  let s := Real.sqrt 3
  let a := (r:ℝ)+(u:ℝ)*s
  let b := (r:ℝ)-(u:ℝ)*s
  have ha' : 1<a := ha
  have hap : 0<a := by linarith
  have hn := pell_three_stabilizer_norm r u
  change a*b=_ at hn
  have h' : (r:ℝ)^2-3*(u:ℝ)^2=1 := by exact_mod_cast h
  rw [h'] at hn
  have hbp : 0<b := by
    by_contra hh
    have he := mul_nonpos_of_nonneg_of_nonpos hap.le (le_of_not_gt hh)
    linarith
  have hab : b<a := by
    by_contra hh
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hh) hap.le
    have hs : 1<a*a := by nlinarith [mul_pos (sub_pos.mpr ha') (show 0<a+1 by linarith)]
    linarith
  have hsum : a+b=2*(r:ℝ) := by dsimp [a,b]; ring
  have hdiff : a-b=2*(u:ℝ)*s := by dsimp [a,b]; ring
  have hr : 0<r := by
    have hh : (0:ℝ)<(r:ℝ) := by linarith
    exact_mod_cast hh
  have hs : 0<s := Real.sqrt_pos.2 (by norm_num)
  have hu : 1≤u := by
    by_contra hh
    have hp : u≤0 := by omega
    have hp' : (u:ℝ)≤0 := by exact_mod_cast hp
    have he := mul_nonpos_of_nonpos_of_nonneg (show 2*(u:ℝ)≤0 by linarith) hs.le
    linarith
  refine ⟨?_,hu⟩
  by_contra hh
  have he : r=1 := by omega
  rw [he] at h
  nlinarith [sq_nonneg (u-1)]

/-- Therefore 2+sqrt 3 is a lower bound for every actual legal
eigenvalue >1. The exact negative norm obstruction is already proved,
so no smaller sign-changing case can arise.
Math Workspace anchor: h-83b66b7f0c76e143 -/
theorem pell_three_stabilizer_minimum (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : pellThreeRootStabilizer M) (hval : 1<pellThreeEigen M) :
    M.det=1 ∧ 2+Real.sqrt 3≤pellThreeEigen M := by
  rcases (pell_three_stabilizer_classification M).1 hM with ⟨r,u,rfl,h⟩
  change 1<(r:ℝ)+(u:ℝ)*Real.sqrt 3 at hval
  have hpos := pell_three_positive_coordinates r u h hval
  have hr : (2:ℝ)≤(r:ℝ) := by exact_mod_cast hpos.1
  have hu : (1:ℝ)≤(u:ℝ) := by exact_mod_cast hpos.2
  have hm := mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg 3)
  refine ⟨(pell_three_stabilizer_parameters r u).2.trans h,?_⟩
  change 2+Real.sqrt 3≤(r:ℝ)+(u:ℝ)*Real.sqrt 3
  linarith

/-- The actual real norm-one matrix transforms the entire original
quadratic form by identity, using its true coordinate action.
Math Workspace anchor: h-83b66b7f0c76e143 -/
theorem pell_three_stabilizer_preserves_form (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : pellThreeRootStabilizer M) (x y : ℝ) :
    let v := (M.map (fun a : ℤ => (a:ℝ))).mulVec ![x,y]
    pellQuadraticForm 1 0 (-3) (v 0) (v 1)=pellQuadraticForm 1 0 (-3) x y := by
  rcases (pell_three_stabilizer_classification M).1 hM with ⟨r,u,rfl,h⟩
  have hp : (r:ℝ)^2-3*(u:ℝ)^2=1 := by exact_mod_cast h
  have hv : ((pellThreeStabilizer r u).map (fun a : ℤ => (a:ℝ))).mulVec ![x,y]=
      ![(r:ℝ)*x+3*(u:ℝ)*y,(u:ℝ)*x+(r:ℝ)*y] := by
    funext i
    fin_cases i <;> simp [pellThreeStabilizer,Matrix.map_apply,Int.cast_mul,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  dsimp only
  rw [hv]
  calc
    _ = ((r:ℝ)^2-3*(u:ℝ)^2)*pellQuadraticForm 1 0 (-3) x y := by
      norm_num [pellQuadraticForm]
      ring
    _ = _ := by rw [hp,one_mul]

/-- The exact original t=4,u=1 matrix reaches the minimum. It already
has determinant and norm +1 and preserves the form, so squaring is
unnecessary. This is the entire matrix, not a symbolic proxy value.
Math Workspace anchor: h-83b66b7f0c76e143 -/
theorem pell_three_basic_attainment :
    let M := pellThreeStabilizer 2 1
    M=pellStabilizerMatrix 1 0 (-3) 4 1 ∧ M=!![2,3;1,2] ∧
    M.det=1 ∧ (4:ℤ)^2-12*1^2=4 ∧
    pellThreeRootStabilizer M ∧ pellThreeEigen M=2+Real.sqrt 3 ∧
    1<pellThreeEigen M ∧ ∀ x y : ℝ,
      let v := (M.map (fun a : ℤ => (a:ℝ))).mulVec ![x,y]
      pellQuadraticForm 1 0 (-3) (v 0) (v 1)=pellQuadraticForm 1 0 (-3) x y := by
  have hm : pellThreeRootStabilizer (pellThreeStabilizer 2 1) :=
    (pell_three_stabilizer_classification _).2 ⟨2,1,rfl,by decide⟩
  dsimp only
  refine ⟨(pell_three_stabilizer_parameters 2 1).1.symm,by norm_num [pellThreeStabilizer],
    (pell_three_stabilizer_parameters 2 1).2.trans (by decide),by decide,hm,?_,?_,
    pell_three_stabilizer_preserves_form _ hm⟩
  · simp [pellThreeEigen,pellThreeStabilizer]
  · norm_num [pellThreeEigen,pellThreeStabilizer]
    linarith [Real.sqrt_nonneg 3]

/-- Equality at the minimum implies equality of both integer
coordinates and hence the unique actual integer matrix.
Math Workspace anchor: h-83b66b7f0c76e143 -/
theorem pell_three_unique_basic (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : pellThreeRootStabilizer M) (he : pellThreeEigen M=2+Real.sqrt 3) :
    M=pellThreeStabilizer 2 1 := by
  rcases (pell_three_stabilizer_classification M).1 hM with ⟨r,u,rfl,h⟩
  change (r:ℝ)+(u:ℝ)*Real.sqrt 3=2+Real.sqrt 3 at he
  have hp := pell_three_positive_coordinates r u h (by rw [he]; linarith [Real.sqrt_nonneg 3])
  have hr : (2:ℝ)≤(r:ℝ) := by exact_mod_cast hp.1
  have hu : (1:ℝ)≤(u:ℝ) := by exact_mod_cast hp.2
  have hs := Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)
  have hm := mul_le_mul_of_nonneg_right hu hs.le
  have hrr : (r:ℝ)=2 := by linarith
  have huu : (u:ℝ)=1 := by
    have hh : (u:ℝ)*Real.sqrt 3=Real.sqrt 3 := by linarith
    apply mul_right_cancel₀ hs.ne'
    simpa using hh
  have hr' : r=2 := by exact_mod_cast hrr
  have hu' : u=1 := by exact_mod_cast huu
  rw [hr',hu']

#check pellThreeStabilizer
#print axioms pellThreeStabilizer
#check pell_three_stabilizer_parameters
#print axioms pell_three_stabilizer_parameters
#check pellThreeEigen
#print axioms pellThreeEigen
#check pellThreeRootStabilizer
#print axioms pellThreeRootStabilizer
#check pell_three_stabilizer_norm
#print axioms pell_three_stabilizer_norm
#check pell_three_stabilizer_classification
#print axioms pell_three_stabilizer_classification
#check pell_three_positive_coordinates
#print axioms pell_three_positive_coordinates
#check pell_three_stabilizer_minimum
#print axioms pell_three_stabilizer_minimum
#check pell_three_stabilizer_preserves_form
#print axioms pell_three_stabilizer_preserves_form
#check pell_three_basic_attainment
#print axioms pell_three_basic_attainment
#check pell_three_unique_basic
#print axioms pell_three_unique_basic

end MathLibrary.ClassicalNumberTheory
