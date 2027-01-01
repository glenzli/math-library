import MathLibrary.ClassicalNumberTheory.PellOneOrbit

namespace MathLibrary.ClassicalNumberTheory

/-- The genuine half-open condition for norm minus one, with the
same actual positive root scale and interval as norm one.
Math Workspace anchor: h-497ff3d2e9b50976 -/
def pellTwoMinusOneHalfOpen (x y : ℤ) : Prop :=
  x^2-2*y^2= -1 ∧ 1≤pellTwoRootV x y ∧ pellTwoRootV x y<3+2*Real.sqrt 2

/-- For actual negative-norm integer representations the true root
product is −1. The half-open relation gives both original real bounds
on Y and their exact integral consequence 1≤Y<3.
Math Workspace anchor: h-497ff3d2e9b50976 -/
theorem pell_two_minus_one_half_open_bound (x y : ℤ) (h : pellTwoMinusOneHalfOpen x y) :
    1/Real.sqrt 2≤(y:ℝ) ∧ (y:ℝ)<3/Real.sqrt 2 ∧ 1≤y ∧ y<3 := by
  let s := Real.sqrt 2
  let u := pellTwoRootU x y
  let v := pellTwoRootV x y
  let U := 3+2*s
  let W := 3-2*s
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have hspos : 0<s := Real.sqrt_pos.2 (by norm_num)
  have hsone : 1<s := (Real.lt_sqrt (by norm_num : (0:ℝ)≤1)).2 (by norm_num)
  obtain ⟨hn,hv1,hvU⟩ := h
  have hv1' : 1≤v := hv1
  have hvU' : v<U := hvU
  have hvpos : 0<v := by linarith
  have hnr : (x:ℝ)^2-2*(y:ℝ)^2= -1 := by exact_mod_cast hn
  have hprod : u*v= -1 := (pell_two_actual_root_coordinates x y).1.trans hnr
  have hdiff : v-u=2*s*(y:ℝ) := (pell_two_actual_root_coordinates x y).2
  have hlow : 2≤v-u := by
    by_contra hh
    have hm := mul_lt_mul_of_pos_right (lt_of_not_ge hh) hvpos
    nlinarith only [hm,hprod,sq_nonneg (v-1)]
  have hW : W<1 := by dsimp [W]; linarith
  have hf := mul_pos (sub_pos.mpr hvU') (show 0<v-W by linarith)
  dsimp [U,W] at hf
  have hpoly : v^2-6*v+1<0 := by nlinarith only [hf,hs]
  have hhigh : v-u<6 := by
    by_contra hh
    have hm := mul_le_mul_of_nonneg_right (le_of_not_gt hh) hvpos.le
    nlinarith only [hm,hprod,hpoly]
  have hylo : 1/s≤(y:ℝ) := (div_le_iff₀ hspos).2 (by nlinarith only [hlow,hdiff])
  have hyhi : (y:ℝ)<3/s := (lt_div_iff₀ hspos).2 (by nlinarith only [hhigh,hdiff])
  have hyp : 0<(y:ℝ) := (one_div_pos.mpr hspos).trans_le hylo
  have hyb : (3:ℝ)/s<3 := (div_lt_iff₀ hspos).2 (by linarith)
  have hy3 : (y:ℝ)<3 := hyhi.trans hyb
  have hyi : 0<y := by exact_mod_cast hyp
  have hyj : y<3 := by exact_mod_cast hy3
  exact ⟨hylo,hyhi,by omega,hyj⟩

private theorem pell_minus_one_seven_not_square (x : ℤ) : x^2≠7 := by
  intro h
  have hp : x<3 := by
    by_contra hh
    have hle : 3≤x := by omega
    nlinarith [sq_nonneg (x-3)]
  have hm : -3<x := by
    by_contra hh
    have hle : x≤ -3 := by omega
    nlinarith [sq_nonneg (x+3)]
  interval_cases x <;> norm_num at h

/-- The exact negative-norm interval has one and only one actual integer
representative (1,1). The other sign for X at Y=1 and the impossible
integer square seven at Y=2 are excluded explicitly.
Math Workspace anchor: h-497ff3d2e9b50976 -/
theorem pell_two_minus_one_half_open_iff (x y : ℤ) :
    pellTwoMinusOneHalfOpen x y ↔ x=1 ∧ y=1 := by
  constructor
  · intro h
    obtain ⟨_,_,hylo,hyhi⟩ := pell_two_minus_one_half_open_bound x y h
    obtain ⟨hn,hv1,_⟩ := h
    have hy : y=1 ∨ y=2 := by omega
    rcases hy with hy | hy
    · rw [hy] at hn hv1
      have hx : x^2=1 := by nlinarith
      rcases sq_eq_one_iff.mp hx with hx | hx
      · exact ⟨hx,hy⟩
      · rw [hx] at hv1
        norm_num [pellTwoRootV] at hv1
        have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
        nlinarith [sq_nonneg (Real.sqrt 2-2)]
    · rw [hy] at hn
      have hx : x^2=7 := by nlinarith
      exact (pell_minus_one_seven_not_square x hx).elim
  · rintro ⟨rfl,rfl⟩
    refine ⟨by decide,?_,?_⟩
    · simp [pellTwoRootV]
    · have hh : (1:ℝ)+Real.sqrt 2<3+2*Real.sqrt 2 := by linarith [Real.sqrt_nonneg 2]
      simpa [pellTwoRootV] using hh

/-- Actual integer powers of the common basic matrix are the matrices
of the corresponding genuine positive-norm Pell group elements.
Math Workspace anchor: h-497ff3d2e9b50976 -/
theorem pell_two_orbit_power_matrix (k : ℤ) :
    (((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ)=
      pellTwoStabilizer (pellTwoBase^k).x (pellTwoBase^k).y := by
  have h : ((pellTwoSLHom (pellTwoBase^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ)=
      pellTwoStabilizer (pellTwoBase^k).x (pellTwoBase^k).y := rfl
  rw [map_zpow] at h
  exact h

/-- Every actual signed-index power of the same determinant-one basic
matrix preserves the original whole real quadratic form for all
coordinate vectors, independent of the represented value's sign.
Math Workspace anchor: h-497ff3d2e9b50976 -/
theorem pell_two_orbit_powers_preserve (k : ℤ) (x y : ℝ) :
    let M := (((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ)
    let v := (M.map (fun a : ℤ => (a:ℝ))).mulVec ![x,y]
    pellQuadraticForm 1 0 (-2) (v 0) (v 1)=pellQuadraticForm 1 0 (-2) x y := by
  dsimp only
  rw [pell_two_orbit_power_matrix]
  exact (pell_two_signed_forms (pellTwoBase^k).x (pellTwoBase^k).y).1 (pellTwoBase^k).prop x y

/-- The actual common matrix's integer powers act on the negative-norm
representative (1,1) by the genuine multiplication coordinates.
Math Workspace anchor: h-497ff3d2e9b50976 -/
theorem pell_two_minus_orbit_power_column (k : ℤ) :
    (((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![1,1]=
      ![(pellTwoBase^k).x+2*(pellTwoBase^k).y,(pellTwoBase^k).x+(pellTwoBase^k).y] := by
  rw [pell_two_orbit_power_matrix]
  funext i
  fin_cases i <;> simp [pellTwoStabilizer,Matrix.mulVec,dotProduct,Fin.sum_univ_two,add_comm]

/-- The exact integer linear change dividing by the genuine negative
unit (1,1) carries norm minus one to norm one, and its actual inverse
recovers the original integer coordinates.
Math Workspace anchor: h-497ff3d2e9b50976 -/
theorem pell_two_minus_one_to_one (x y : ℤ) :
    (2*y-x)^2-2*(x-y)^2= -(x^2-2*y^2) ∧
    (2*y-x)+2*(x-y)=x ∧ (2*y-x)+(x-y)=y := by
  refine ⟨?_,?_,?_⟩ <;> ring

/-- All actual norm-minus-one solutions, with both signs and all
integer exponents, form exactly the orbit of (1,1) under the same
positive-norm actual integer matrix as norm one.
Math Workspace anchor: h-497ff3d2e9b50976 -/
theorem pell_two_minus_one_full_orbit (x y : ℤ) :
    x^2-2*y^2= -1 ↔ ∃ k : ℤ,
      (![x,y] : Fin 2→ℤ)=(((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![1,1] ∨
      (![x,y] : Fin 2→ℤ)= -((((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![1,1]) := by
  constructor
  · intro h
    have hn : (2*y-x)^2-2*(x-y)^2=1 := by simpa [h] using (pell_two_minus_one_to_one x y).1
    obtain ⟨k,hk⟩ := (pell_two_one_full_orbit (2*y-x) (x-y)).1 hn
    rw [pell_two_orbit_power_column] at hk
    refine ⟨k,?_⟩
    rw [pell_two_minus_orbit_power_column]
    rcases hk with hk | hk
    · have ha := congrFun hk 0
      have hb := congrFun hk 1
      change 2*y-x=(pellTwoBase^k).x at ha
      change x-y=(pellTwoBase^k).y at hb
      apply Or.inl
      funext i
      fin_cases i <;> simp
      all_goals omega
    · have ha := congrFun hk 0
      have hb := congrFun hk 1
      change 2*y-x= -(pellTwoBase^k).x at ha
      change x-y= -(pellTwoBase^k).y at hb
      apply Or.inr
      funext i
      fin_cases i <;> simp
      all_goals omega
  · rintro ⟨k,hk⟩
    rw [pell_two_minus_orbit_power_column] at hk
    let r := (pellTwoBase^k).x
    let u := (pellTwoBase^k).y
    have hn : r^2-2*u^2=1 := (pellTwoBase^k).prop
    rcases hk with hk | hk
    · have hx := congrFun hk 0
      have hy := congrFun hk 1
      change x=r+2*u at hx
      change y=r+u at hy
      rw [hx,hy]
      calc
        _ = -(r^2-2*u^2) := by ring
        _ = _ := by rw [hn]
    · have hx := congrFun hk 0
      have hy := congrFun hk 1
      change x= -(r+2*u) at hx
      change y= -(r+u) at hy
      rw [hx,hy]
      calc
        _ = -(r^2-2*u^2) := by ring
        _ = _ := by rw [hn]

/-- The exact inverse integer power and optional overall sign normalize
any true negative-norm integer solution to the unique representative.
Math Workspace anchor: h-497ff3d2e9b50976 -/
theorem pell_two_minus_one_normalizes (x y : ℤ) (h : x^2-2*y^2= -1) :
    ∃ k : ℤ,
      (((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![x,y]=![1,1] ∨
      (((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![x,y]= -(![1,1] : Fin 2→ℤ) := by
  obtain ⟨k,hk⟩ := (pell_two_minus_one_full_orbit x y).1 h
  have hm : (((pellTwoOrbitGenerator^(-k)):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ)*
      (((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ)=1 := by
    rw [←Matrix.SpecialLinearGroup.coe_mul,←zpow_add,neg_add_cancel,zpow_zero,
      Matrix.SpecialLinearGroup.coe_one]
  have hv : (((pellTwoOrbitGenerator^(-k)):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec
      ((((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![1,1])=![1,1] := by
    rw [Matrix.mulVec_mulVec,hm,Matrix.one_mulVec]
  refine ⟨-k,?_⟩
  rcases hk with hk | hk
  · rw [hk]
    exact Or.inl hv
  · rw [hk,Matrix.mulVec_neg,hv]
    exact Or.inr rfl

#check pellTwoMinusOneHalfOpen
#print axioms pellTwoMinusOneHalfOpen
#check pell_two_minus_one_half_open_bound
#print axioms pell_two_minus_one_half_open_bound
#check pell_two_minus_one_half_open_iff
#print axioms pell_two_minus_one_half_open_iff
#check pell_two_orbit_power_matrix
#print axioms pell_two_orbit_power_matrix
#check pell_two_orbit_powers_preserve
#print axioms pell_two_orbit_powers_preserve
#check pell_two_minus_orbit_power_column
#print axioms pell_two_minus_orbit_power_column
#check pell_two_minus_one_to_one
#print axioms pell_two_minus_one_to_one
#check pell_two_minus_one_full_orbit
#print axioms pell_two_minus_one_full_orbit
#check pell_two_minus_one_normalizes
#print axioms pell_two_minus_one_normalizes

end MathLibrary.ClassicalNumberTheory
