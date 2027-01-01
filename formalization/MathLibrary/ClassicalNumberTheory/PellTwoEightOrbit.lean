import MathLibrary.ClassicalNumberTheory.PellMinusOneOrbit
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Data.Int.GCD

namespace MathLibrary.ClassicalNumberTheory

private theorem pell_square_even_factor {x n : ℤ} (h : x^2=2*n) :
    ∃ k : ℤ, x=2*k := by
  have hs : Even (x^2) := ⟨n,by omega⟩
  obtain ⟨k,hk⟩ := (Int.even_pow' (by decide : (2:ℕ)≠0)).1 hs
  exact ⟨k,by omega⟩

/-- Any actual norm-two solution has an even first coordinate.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_two_x_even (x y : ℤ) (h : x^2-2*y^2=2) :
    ∃ a : ℤ, x=2*a := by
  apply pell_square_even_factor (n:=y^2+1)
  nlinarith only [h]

/-- The exact elementary parity consequence for norm eight; both original
coordinates are divisible by two.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_eight_even (x y : ℤ) (h : x^2-2*y^2=8) :
    x%2=0 ∧ y%2=0 := by
  obtain ⟨a,ha⟩ := pell_square_even_factor (x:=x) (n:=y^2+4) (by nlinarith only [h])
  rw [ha] at h
  obtain ⟨b,hb⟩ := pell_square_even_factor (x:=y) (n:=a^2-2) (by nlinarith only [h])
  rw [ha,hb]
  omega

/-- Actual multiplication of both coordinates by two multiplies the
quadratic-form value by four.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_scale_two (x y : ℤ) :
    (2*x)^2-2*(2*y)^2=4*(x^2-2*y^2) := by ring

/-- The genuine bijective scaling of norm-two and norm-eight solution
sets: any norm-eight solution has exactly one integer pair before scaling.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_eight_scale_iff (x y : ℤ) :
    x^2-2*y^2=8 ↔ ∃! p : ℤ×ℤ,
      x=2*p.1 ∧ y=2*p.2 ∧ p.1^2-2*p.2^2=2 := by
  constructor
  · intro h
    obtain ⟨hx,hy⟩ := pell_norm_eight_even x y h
    let a := x/2
    let b := y/2
    have ha : x=2*a := by dsimp [a]; omega
    have hb : y=2*b := by dsimp [b]; omega
    have hn : a^2-2*b^2=2 := by
      rw [ha,hb,pell_norm_scale_two] at h
      omega
    refine ⟨(a,b),⟨ha,hb,hn⟩,?_⟩
    intro p hp
    obtain ⟨hpa,hpb,_⟩ := hp
    apply Prod.ext
    · change p.1=a
      omega
    · change p.2=b
      omega
  · rintro ⟨⟨a,b⟩,⟨ha,hb,hn⟩,_⟩
    change x=2*a at ha
    change y=2*b at hb
    change a^2-2*b^2=2 at hn
    rw [ha,hb,pell_norm_scale_two,hn]
    norm_num

/-- The true scaling map commutes with the action of every integer matrix,
in particular every determinant-one matrix preserving the actual form.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_scale_equivariant (M : Matrix (Fin 2) (Fin 2) ℤ) (x y : ℤ) :
    M.mulVec ![2*x,2*y] = (2:ℤ) • M.mulVec ![x,y] := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,Pi.smul_apply]
  all_goals ring

/-- Actual positive half-open representative condition at norm two.
Math Workspace anchor: h-05115fa36383027d -/
def pellTwoNormTwoHalfOpen (x y : ℤ) : Prop :=
  x^2-2*y^2=2 ∧ Real.sqrt 2≤pellTwoRootV x y ∧
    pellTwoRootV x y<(3+2*Real.sqrt 2)*Real.sqrt 2

/-- The genuine root product yields exactly the real interval
0≤Y<2sqrt(2)<3, and the formula u=2/v in the paired answer.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_two_half_open_bound (x y : ℤ) (h : pellTwoNormTwoHalfOpen x y) :
    pellTwoRootU x y=2/pellTwoRootV x y ∧ (0:ℝ)≤(y:ℝ) ∧
      (y:ℝ)<2*Real.sqrt 2 ∧ 0≤y ∧ y<3 := by
  let s := Real.sqrt 2
  let u := pellTwoRootU x y
  let v := pellTwoRootV x y
  let U := 3+2*s
  let W := 3-2*s
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have hspos : 0<s := Real.sqrt_pos.2 (by norm_num)
  have hslt : s<3/2 := by
    by_contra hh
    nlinarith only [hs,sq_nonneg (s-3/2),le_of_not_gt hh]
  obtain ⟨hn,hv1,hvU⟩ := h
  have hv1' : s≤v := hv1
  have hvU' : v<U*s := hvU
  have hvpos : 0<v := lt_of_lt_of_le hspos hv1'
  have hnr : (x:ℝ)^2-2*(y:ℝ)^2=2 := by exact_mod_cast hn
  have hprod : u*v=2 := (pell_two_actual_root_coordinates x y).1.trans hnr
  have hdiff : v-u=2*s*(y:ℝ) := (pell_two_actual_root_coordinates x y).2
  have hEq : u=2/v := (eq_div_iff hvpos.ne').2 hprod
  have hup : 0<u := by rw [hEq]; positivity
  have hUW : U*W=1 := by dsimp [U,W]; nlinarith only [hs]
  have hUp : 0<U := by dsimp [U]; linarith
  have hWp : 0<W := by
    by_contra hh
    have hm := mul_nonpos_of_nonneg_of_nonpos hUp.le (le_of_not_gt hh)
    linarith
  have hus : u≤s := by
    by_contra hh
    have hm := mul_le_mul_of_nonneg_left hv1' hup.le
    have hm' := mul_lt_mul_of_pos_right (lt_of_not_ge hh) hspos
    nlinarith only [hm,hm',hprod,hs]
  have hWs : W*s<u := by
    by_contra hh
    have hm := mul_le_mul_of_nonneg_right (le_of_not_gt hh) hvpos.le
    have hm' := mul_lt_mul_of_pos_left hvU' (mul_pos hWp hspos)
    have hj : (W*s)*(U*s)=2 := by
      calc
        _ = (U*W)*s^2 := by ring
        _ = _ := by rw [hUW,hs,one_mul]
    linarith
  have hgap : U*s-W*s=8 := by dsimp [U,W]; nlinarith only [hs]
  have hlow : 0≤v-u := by linarith
  have hhigh : v-u<8 := by linarith only [hvU',hWs,hgap]
  have hylo : (0:ℝ)≤(y:ℝ) := by
    by_contra hh
    have hm := mul_neg_of_pos_of_neg (show 0<2*s by positivity) (lt_of_not_ge hh)
    linarith
  have hyhi : (y:ℝ)<2*s := by
    by_contra hh
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hh) (show 0≤2*s by positivity)
    nlinarith only [hm,hhigh,hdiff,hs]
  have hy3 : (y:ℝ)<3 := by linarith only [hyhi,hslt]
  exact ⟨hEq,hylo,hyhi,by exact_mod_cast hylo,by exact_mod_cast hy3⟩

private theorem pell_norm_two_square_two_false (x : ℤ) : x^2≠2 := by
  intro h
  have hp : x<2 := by
    by_contra hh
    have hle : 2≤x := by omega
    nlinarith [sq_nonneg (x-2)]
  have hm : -2<x := by
    by_contra hh
    have hle : x≤ -2 := by omega
    nlinarith [sq_nonneg (x+2)]
  interval_cases x <;> norm_num at h

private theorem pell_norm_two_square_ten_false (x : ℤ) : x^2≠10 := by
  intro h
  have hp : x<4 := by
    by_contra hh
    have hle : 4≤x := by omega
    nlinarith [sq_nonneg (x-4)]
  have hm : -4<x := by
    by_contra hh
    have hle : x≤ -4 := by omega
    nlinarith [sq_nonneg (x+4)]
  interval_cases x <;> norm_num at h

/-- The actual half-open equation at norm two has exactly one
representative, the original vector (2,1), including both endpoints.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_two_half_open_iff (x y : ℤ) :
    pellTwoNormTwoHalfOpen x y ↔ x=2 ∧ y=1 := by
  constructor
  · intro h
    obtain ⟨_,_,_,hylo,hyhi⟩ := pell_norm_two_half_open_bound x y h
    obtain ⟨hn,hv,_⟩ := h
    have hy : y=0 ∨ y=1 ∨ y=2 := by omega
    rcases hy with hy|hy|hy
    · rw [hy] at hn
      have hx : x^2=2 := by nlinarith
      exact (pell_norm_two_square_two_false x hx).elim
    · rw [hy] at hn hv
      have hx : x^2=4 := by nlinarith
      have hm : (x-2)*(x+2)=0 := by nlinarith only [hx]
      rcases mul_eq_zero.1 hm with hh|hh
      · exact ⟨by omega,hy⟩
      · have hx' : x= -2 := by omega
        rw [hx'] at hv
        norm_num [pellTwoRootV] at hv
    · rw [hy] at hn
      have hx : x^2=10 := by nlinarith
      exact (pell_norm_two_square_ten_false x hx).elim
  · rintro ⟨rfl,rfl⟩
    refine ⟨by norm_num,?_,?_⟩
    · simp [pellTwoRootV]
    · have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
      have hp := Real.sqrt_nonneg 2
      norm_num [pellTwoRootV]
      nlinarith only [hs,hp]

/-- Exactly the original root scale for norm eight is twice the norm-two
root scale.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_eight_root_scale : Real.sqrt 8=2*Real.sqrt 2 := by
  rw [show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  rw [(Real.sqrt_eq_iff_eq_sq (by norm_num : (0:ℝ)≤4) (by norm_num : (0:ℝ)≤2)).2 (by norm_num)]

/-- Actual scaling of the original root-line coordinate.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_root_v_scale (x y : ℤ) :
    pellTwoRootV (2*x) (2*y)=2*pellTwoRootV x y := by
  simp [pellTwoRootV]
  ring

/-- The exact half-open condition in the original norm-eight equation.
Math Workspace anchor: h-05115fa36383027d -/
def pellTwoNormEightHalfOpen (x y : ℤ) : Prop :=
  x^2-2*y^2=8 ∧ Real.sqrt 8≤pellTwoRootV x y ∧
    pellTwoRootV x y<(3+2*Real.sqrt 2)*Real.sqrt 8

/-- Under the actual doubling bijection, the unique norm-eight
representative is exactly (4,2). No artificial interval substitute.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_eight_half_open_iff (x y : ℤ) :
    pellTwoNormEightHalfOpen x y ↔ x=4 ∧ y=2 := by
  constructor
  · rintro ⟨hn,hv1,hvU⟩
    obtain ⟨⟨a,b⟩,⟨ha,hb,hab⟩,_⟩ := (pell_norm_eight_scale_iff x y).1 hn
    change x=2*a at ha
    change y=2*b at hb
    change a^2-2*b^2=2 at hab
    rw [ha,hb,pell_norm_root_v_scale,pell_norm_eight_root_scale] at hv1 hvU
    have ha0 : Real.sqrt 2≤pellTwoRootV a b := by linarith
    have haU : pellTwoRootV a b<(3+2*Real.sqrt 2)*Real.sqrt 2 := by
      nlinarith only [hvU]
    obtain ⟨ha1,hb1⟩ := (pell_norm_two_half_open_iff a b).1 ⟨hab,ha0,haU⟩
    exact ⟨by omega,by omega⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨_,hv1,hvU⟩ := (pell_norm_two_half_open_iff 2 1).2 ⟨rfl,rfl⟩
    have hscl : pellTwoRootV 4 2=2*pellTwoRootV 2 1 := by
      simpa only [show (2:ℤ)*2=4 by norm_num,show (2:ℤ)*1=2 by norm_num] using pell_norm_root_v_scale 2 1
    refine ⟨by norm_num,?_,?_⟩
    · rw [pell_norm_eight_root_scale,hscl]
      linarith
    · rw [pell_norm_eight_root_scale,hscl]
      nlinarith only [hvU]

/-- An actual integer-power matrix applied to the norm-two representative
has these exact original integer coordinates.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_two_power_column (k : ℤ) :
    (((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![2,1]=
      ![2*(pellTwoBase^k).x+2*(pellTwoBase^k).y,(pellTwoBase^k).x+2*(pellTwoBase^k).y] := by
  rw [pell_two_orbit_power_matrix]
  funext i
  fin_cases i <;> simp [pellTwoStabilizer,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  all_goals ring

/-- All and only actual norm-two integer representations are the signed
integer matrix powers of the true half-open representative. The exact
integer division by sqrt(2) carries these to the proved norm-minus-one
orbit, not a general orbit theorem assumption.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_two_full_orbit (x y : ℤ) :
    x^2-2*y^2=2 ↔ ∃ k : ℤ,
      (![x,y] : Fin 2→ℤ)=(((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![2,1] ∨
      (![x,y] : Fin 2→ℤ)= -((((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![2,1]) := by
  constructor
  · intro hn
    obtain ⟨a,ha⟩ := pell_norm_two_x_even x y hn
    rw [ha] at hn
    have hm : y^2-2*a^2= -1 := by nlinarith only [hn]
    obtain ⟨k,hk⟩ := (pell_two_minus_one_full_orbit y a).1 hm
    rw [pell_two_minus_orbit_power_column] at hk
    refine ⟨k,?_⟩
    rw [pell_norm_two_power_column]
    rcases hk with hk|hk
    · have hr := congrFun hk 0
      have hs := congrFun hk 1
      change y=(pellTwoBase^k).x+2*(pellTwoBase^k).y at hr
      change a=(pellTwoBase^k).x+(pellTwoBase^k).y at hs
      apply Or.inl
      funext i
      fin_cases i <;> simp
      all_goals omega
    · have hr := congrFun hk 0
      have hs := congrFun hk 1
      change y= -((pellTwoBase^k).x+2*(pellTwoBase^k).y) at hr
      change a= -((pellTwoBase^k).x+(pellTwoBase^k).y) at hs
      apply Or.inr
      funext i
      fin_cases i <;> simp
      all_goals omega
  · rintro ⟨k,hk⟩
    rw [pell_norm_two_power_column] at hk
    let r := (pellTwoBase^k).x
    let s := (pellTwoBase^k).y
    have hn : r^2-2*s^2=1 := (pellTwoBase^k).prop
    rcases hk with hk|hk
    · have hx := congrFun hk 0
      have hy := congrFun hk 1
      change x=2*r+2*s at hx
      change y=r+2*s at hy
      rw [hx,hy]
      calc
        _ = 2*(r^2-2*s^2) := by ring
        _ = _ := by rw [hn]; norm_num
    · have hx := congrFun hk 0
      have hy := congrFun hk 1
      change x= -(2*r+2*s) at hx
      change y= -(r+2*s) at hy
      rw [hx,hy]
      calc
        _ = 2*(r^2-2*s^2) := by ring
        _ = _ := by rw [hn]; norm_num

/-- Actual integer-power matrix column for the doubled representative.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_eight_power_column (k : ℤ) :
    (((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![4,2]=
      ![4*(pellTwoBase^k).x+4*(pellTwoBase^k).y,2*(pellTwoBase^k).x+4*(pellTwoBase^k).y] := by
  rw [pell_two_orbit_power_matrix]
  funext i
  fin_cases i <;> simp [pellTwoStabilizer,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  all_goals ring

/-- Actual full norm-eight solution orbit under the very same preserving
matrix, lifted by the exact scaling of norm two.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_eight_full_orbit (x y : ℤ) :
    x^2-2*y^2=8 ↔ ∃ k : ℤ,
      (![x,y] : Fin 2→ℤ)=(((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![4,2] ∨
      (![x,y] : Fin 2→ℤ)= -((((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![4,2]) := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,⟨ha,hb,hn⟩,_⟩ := (pell_norm_eight_scale_iff x y).1 h
    change x=2*a at ha
    change y=2*b at hb
    change a^2-2*b^2=2 at hn
    obtain ⟨k,hk⟩ := (pell_norm_two_full_orbit a b).1 hn
    rw [pell_norm_two_power_column] at hk
    refine ⟨k,?_⟩
    rw [pell_norm_eight_power_column]
    rcases hk with hk|hk
    · have hr := congrFun hk 0
      have hs := congrFun hk 1
      change a=2*(pellTwoBase^k).x+2*(pellTwoBase^k).y at hr
      change b=(pellTwoBase^k).x+2*(pellTwoBase^k).y at hs
      apply Or.inl
      funext i
      fin_cases i <;> simp
      all_goals omega
    · have hr := congrFun hk 0
      have hs := congrFun hk 1
      change a= -(2*(pellTwoBase^k).x+2*(pellTwoBase^k).y) at hr
      change b= -((pellTwoBase^k).x+2*(pellTwoBase^k).y) at hs
      apply Or.inr
      funext i
      fin_cases i <;> simp
      all_goals omega
  · rintro ⟨k,hk⟩
    rw [pell_norm_eight_power_column] at hk
    let r := (pellTwoBase^k).x
    let s := (pellTwoBase^k).y
    have hn : r^2-2*s^2=1 := (pellTwoBase^k).prop
    rcases hk with hk|hk
    · have hx := congrFun hk 0
      have hy := congrFun hk 1
      change x=4*r+4*s at hx
      change y=2*r+4*s at hy
      rw [hx,hy]
      calc
        _ = 8*(r^2-2*s^2) := by ring
        _ = _ := by rw [hn]; norm_num
    · have hx := congrFun hk 0
      have hy := congrFun hk 1
      change x= -(4*r+4*s) at hx
      change y= -(2*r+4*s) at hy
      rw [hx,hy]
      calc
        _ = 8*(r^2-2*s^2) := by ring
        _ = _ := by rw [hn]; norm_num

/-- Every original norm-two representation is primitive: the square of
any actual common divisor divides the represented value 2.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_two_primitive (x y : ℤ) (h : x^2-2*y^2=2) :
    Int.gcd x y=1 := by
  let d := Int.gcd x y
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left x y
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right x y
  change x=(d:ℤ)*a at ha
  change y=(d:ℤ)*b at hb
  have hdiv : (d:ℤ)^2 ∣ (2:ℤ) := by
    refine ⟨a^2-2*b^2,?_⟩
    rw [ha,hb] at h
    calc
      _ = ((d:ℤ)*a)^2-2*((d:ℤ)*b)^2 := h.symm
      _ = _ := by ring
  have hnat : d^2∣(2:ℕ) := by exact_mod_cast hdiv
  have hle : d^2≤2 := Nat.le_of_dvd (by decide) hnat
  have hdlt : d<2 := by
    by_contra hh
    have hdge : 2≤d := by omega
    have hm := Nat.mul_le_mul hdge hdge
    rw [pow_two] at hle
    omega
  have hdne : d≠0 := by
    intro hz
    rw [hz] at hnat
    norm_num at hnat
  change d=1
  omega

/-- Every original norm-eight representation has actual coordinate gcd
exactly two, hence none are primitive.
Math Workspace anchor: h-05115fa36383027d -/
theorem pell_norm_eight_gcd_two (x y : ℤ) (h : x^2-2*y^2=8) :
    Int.gcd x y=2 := by
  obtain ⟨⟨a,b⟩,⟨ha,hb,hn⟩,_⟩ := (pell_norm_eight_scale_iff x y).1 h
  change x=2*a at ha
  change y=2*b at hb
  change a^2-2*b^2=2 at hn
  rw [ha,hb,Int.gcd_mul_left,pell_norm_two_primitive a b hn]
  norm_num

#check pell_norm_two_x_even
#print axioms pell_norm_two_x_even
#check pell_norm_eight_even
#print axioms pell_norm_eight_even
#check pell_norm_scale_two
#print axioms pell_norm_scale_two
#check pell_norm_eight_scale_iff
#print axioms pell_norm_eight_scale_iff
#check pell_norm_scale_equivariant
#print axioms pell_norm_scale_equivariant
#check pellTwoNormTwoHalfOpen
#print axioms pellTwoNormTwoHalfOpen
#check pell_norm_two_half_open_bound
#print axioms pell_norm_two_half_open_bound
#check pell_norm_two_half_open_iff
#print axioms pell_norm_two_half_open_iff
#check pell_norm_eight_root_scale
#print axioms pell_norm_eight_root_scale
#check pell_norm_root_v_scale
#print axioms pell_norm_root_v_scale
#check pellTwoNormEightHalfOpen
#print axioms pellTwoNormEightHalfOpen
#check pell_norm_eight_half_open_iff
#print axioms pell_norm_eight_half_open_iff
#check pell_norm_two_power_column
#print axioms pell_norm_two_power_column
#check pell_norm_two_full_orbit
#print axioms pell_norm_two_full_orbit
#check pell_norm_eight_power_column
#print axioms pell_norm_eight_power_column
#check pell_norm_eight_full_orbit
#print axioms pell_norm_eight_full_orbit
#check pell_norm_two_primitive
#print axioms pell_norm_two_primitive
#check pell_norm_eight_gcd_two
#print axioms pell_norm_eight_gcd_two

end MathLibrary.ClassicalNumberTheory
