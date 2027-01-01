import MathLibrary.ClassicalNumberTheory.PellStabilizerTwo
import MathLibrary.ClassicalNumberTheory.PellTwo
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace MathLibrary.ClassicalNumberTheory

/-- Actual two real root coordinates of the integer representation.
Math Workspace anchor: h-592a35cc0bbddc71 -/
noncomputable def pellTwoRootU (x y : ℤ) : ℝ := (x:ℝ)-(y:ℝ)*Real.sqrt 2

/-- The second real root coordinate, on which the positive basic
preserver acts by multiplication with 3+2sqrt2.
Math Workspace anchor: h-592a35cc0bbddc71 -/
noncomputable def pellTwoRootV (x y : ℤ) : ℝ := (x:ℝ)+(y:ℝ)*Real.sqrt 2

/-- The exact original half-open representative condition at norm one.
Math Workspace anchor: h-592a35cc0bbddc71 -/
def pellTwoOneHalfOpen (x y : ℤ) : Prop :=
  x^2-2*y^2=1 ∧ 1≤pellTwoRootV x y ∧ pellTwoRootV x y<3+2*Real.sqrt 2

/-- The true root-coordinate product and the inverse coordinate formula.
Math Workspace anchor: h-592a35cc0bbddc71 -/
theorem pell_two_actual_root_coordinates (x y : ℤ) :
    pellTwoRootU x y*pellTwoRootV x y=(x:ℝ)^2-2*(y:ℝ)^2 ∧
    pellTwoRootV x y-pellTwoRootU x y=2*Real.sqrt 2*(y:ℝ) := by
  refine ⟨?_,?_⟩
  · rw [pellTwoRootU,pellTwoRootV,mul_comm]
    exact pell_two_norm x y
  · unfold pellTwoRootU pellTwoRootV
    ring

/-- The textbook's half-open inequality: any actual integer norm-one
representation satisfying the original interval has 0≤Y<2.
Math Workspace anchor: h-592a35cc0bbddc71 -/
theorem pell_two_one_half_open_bound (x y : ℤ) (h : pellTwoOneHalfOpen x y) :
    0≤y ∧ y<2 := by
  let s := Real.sqrt 2
  let u := pellTwoRootU x y
  let v := pellTwoRootV x y
  let U := 3+2*s
  let W := 3-2*s
  have hs : s^2=2 := Real.sq_sqrt (by norm_num)
  have hspos : 0<s := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨hn,hv1,hvU⟩ := h
  have hv1' : 1≤v := hv1
  have hvU' : v<U := hvU
  have hvpos : 0<v := by linarith
  have hnr : (x:ℝ)^2-2*(y:ℝ)^2=1 := by exact_mod_cast hn
  have hprod : u*v=1 := (pell_two_actual_root_coordinates x y).1.trans hnr
  have hdiff : v-u=2*s*(y:ℝ) := (pell_two_actual_root_coordinates x y).2
  have hUW : U*W=1 := by dsimp [U,W]; nlinarith only [hs]
  have hUp : 0<U := by dsimp [U]; linarith
  have hWp : 0<W := by
    by_contra hh
    have hm := mul_nonpos_of_nonneg_of_nonpos hUp.le (le_of_not_gt hh)
    linarith
  have hup : 0<u := by
    by_contra hh
    have hm := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) hvpos.le
    linarith
  have hu1 : u≤1 := by
    have hm := mul_le_mul_of_nonneg_left hv1' hup.le
    linarith
  have hWu : W<u := by
    by_contra hh
    have hm := mul_le_mul_of_nonneg_right (le_of_not_gt hh) hvpos.le
    have hm' := mul_lt_mul_of_pos_left hvU' hWp
    have hWU : W*U=1 := by rw [mul_comm,hUW]
    linarith
  have hlow : (0:ℝ)≤(y:ℝ) := by
    by_contra hh
    have hm := mul_neg_of_pos_of_neg (show 0<2*s by linarith) (lt_of_not_ge hh)
    linarith
  have hgap : U-W=4*s := by dsimp [U,W]; ring
  have hhigh : (y:ℝ)<2 := by
    by_contra hh
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hh) (show 0≤2*s by linarith)
    linarith
  exact ⟨by exact_mod_cast hlow,by exact_mod_cast hhigh⟩

private theorem pell_one_three_not_square (x : ℤ) : x^2≠3 := by
  intro h
  have hlt : x<2 := by
    by_contra hh
    have hle : 2≤x := by omega
    nlinarith [sq_nonneg (x-2)]
  have hgt : -2<x := by
    by_contra hh
    have hle : x≤ -2 := by omega
    nlinarith [sq_nonneg (x+2)]
  interval_cases x <;> norm_num at h

/-- The exact half-open representative is uniquely the actual integer
vector (1,0), including both endpoint inequalities and exclusion of
negative X and the Y=1 impossible square.
Math Workspace anchor: h-592a35cc0bbddc71 -/
theorem pell_two_one_half_open_iff (x y : ℤ) :
    pellTwoOneHalfOpen x y ↔ x=1 ∧ y=0 := by
  constructor
  · intro h
    have hb := pell_two_one_half_open_bound x y h
    have hy : y=0 ∨ y=1 := by omega
    obtain ⟨hn,hv1,_⟩ := h
    rcases hy with hy | hy
    · rw [hy] at hn hv1
      have hx : x^2=1 := by simpa using hn
      rcases sq_eq_one_iff.mp hx with hx | hx
      · exact ⟨hx,hy⟩
      · rw [hx] at hv1
        norm_num [pellTwoRootV] at hv1
    · rw [hy] at hn
      have hx : x^2=3 := by nlinarith
      exact (pell_one_three_not_square x hx).elim
  · rintro ⟨rfl,rfl⟩
    refine ⟨by decide,by norm_num [pellTwoRootV],?_⟩
    norm_num [pellTwoRootV]
    linarith [Real.sqrt_nonneg 2]

/-- The actual determinant-one matrix associated to a native Mathlib
Pell solution. This is an honest group-valued integer matrix, so its
integer powers, including negative powers, are genuine matrices.
Math Workspace anchor: h-592a35cc0bbddc71 -/
noncomputable def pellTwoSLMatrix (a : Pell.Solution₁ 2) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨pellTwoStabilizer a.x a.y,(pell_two_parameters a.x a.y).2.trans a.prop⟩

/-- The actual matrix assignment respects multiplication and the unit.
Math Workspace anchor: h-592a35cc0bbddc71 -/
noncomputable def pellTwoSLHom : Pell.Solution₁ 2 →* Matrix.SpecialLinearGroup (Fin 2) ℤ where
  toFun := pellTwoSLMatrix
  map_one' := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change pellTwoStabilizer (1:Pell.Solution₁ 2).x (1:Pell.Solution₁ 2).y i j=(1:Matrix (Fin 2) (Fin 2) ℤ) i j
    fin_cases i <;> fin_cases j <;> norm_num [pellTwoStabilizer,Matrix.one_apply]
  map_mul' a b := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change pellTwoStabilizer (a*b).x (a*b).y i j=
      (pellTwoStabilizer a.x a.y*pellTwoStabilizer b.x b.y) i j
    fin_cases i <;> fin_cases j <;> simp [Pell.Solution₁.x_mul,Pell.Solution₁.y_mul,
      pellTwoStabilizer,Matrix.mul_apply,Fin.sum_univ_two]
    all_goals ring

/-- The source's actual basic preserving matrix as the element of the
integer special-linear group generated by the true Pell unit.
Math Workspace anchor: h-592a35cc0bbddc71 -/
noncomputable def pellTwoOrbitGenerator : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  pellTwoSLHom pellTwoBase

/-- The actual group element and its inverse are the original displayed
matrix and its explicit integer inverse. Both are genuine determinant-one.
Math Workspace anchor: h-592a35cc0bbddc71 -/
theorem pell_two_orbit_generator_literal :
    ((pellTwoOrbitGenerator:Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ)=!![3,4;2,3] ∧
    (((pellTwoOrbitGenerator⁻¹):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ)=!![3,-4;-2,3] := by
  have hM : (pellTwoOrbitGenerator:Matrix (Fin 2) (Fin 2) ℤ)=!![3,4;2,3] := by
    change pellTwoStabilizer pellTwoBase.x pellTwoBase.y=!![3,4;2,3]
    norm_num [pellTwoBase,pellTwoStabilizer]
  refine ⟨hM,?_⟩
  simp [Matrix.SpecialLinearGroup.coe_inv,hM,Matrix.adjugate_fin_two_of]

/-- The actual associated matrix acting on the literal vector (1,0)
returns the original two integer coordinates of the Pell solution.
Math Workspace anchor: h-592a35cc0bbddc71 -/
theorem pell_two_sl_column (a : Pell.Solution₁ 2) :
    ((pellTwoSLHom a:Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![1,0]=![a.x,a.y] := by
  change (pellTwoStabilizer a.x a.y).mulVec ![1,0]=![a.x,a.y]
  funext i
  fin_cases i <;> simp [pellTwoStabilizer,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

/-- The actual integer-power matrix column is the true native Pell
integer-power solution, by the proved multiplicative matrix map.
Math Workspace anchor: h-592a35cc0bbddc71 -/
theorem pell_two_orbit_power_column (k : ℤ) :
    (((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![1,0]=
      ![(pellTwoBase^k).x,(pellTwoBase^k).y] := by
  have h := pell_two_sl_column (pellTwoBase^k)
  rw [map_zpow] at h
  exact h

/-- All and only actual integer norm-one solutions are the signed
integer powers of the genuine matrix applied to the unique half-open
representative. Mathlib's independently proved Pell generator theorem
is applied to the actual fundamental solution, then transported along
an explicitly proved homomorphism to the native integer matrix group.
Math Workspace anchor: h-592a35cc0bbddc71 -/
theorem pell_two_one_full_orbit (x y : ℤ) :
    x^2-2*y^2=1 ↔ ∃ k : ℤ,
      (![x,y] : Fin 2→ℤ)=(((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![1,0] ∨
      (![x,y] : Fin 2→ℤ)= -(((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![1,0] := by
  constructor
  · intro h
    let a : Pell.Solution₁ 2 := Pell.Solution₁.mk x y h
    have ha : (![x,y] : Fin 2→ℤ)=![a.x,a.y] := rfl
    obtain ⟨k,hk⟩ := pell_two_fundamental.eq_zpow_or_neg_zpow a
    refine ⟨k,?_⟩
    rw [pell_two_orbit_power_column]
    rcases hk with hk | hk
    · rw [hk] at ha
      exact Or.inl ha
    · rw [hk] at ha
      apply Or.inr
      rw [ha]
      funext i
      fin_cases i <;> simp [Pell.Solution₁.x_neg,Pell.Solution₁.y_neg]
  · rintro ⟨k,hk⟩
    rw [pell_two_orbit_power_column] at hk
    rcases hk with h | h
    · have hx := congrFun h 0
      have hy := congrFun h 1
      change x=(pellTwoBase^k).x at hx
      change y=(pellTwoBase^k).y at hy
      rw [hx,hy]
      exact (pellTwoBase^k).prop
    · have hx := congrFun h 0
      have hy := congrFun h 1
      change x= -(pellTwoBase^k).x at hx
      change y= -(pellTwoBase^k).y at hy
      rw [hx,hy]
      simpa only [Pell.Solution₁.x_neg,Pell.Solution₁.y_neg] using (-(pellTwoBase^k)).prop

/-- Real root-coordinate scaling of the actual integer generator on
all integer vectors, using exactly the two reciprocal unit factors.
Math Workspace anchor: h-592a35cc0bbddc71 -/
theorem pell_two_basic_root_scaling (x y : ℤ) :
    let z := (pellTwoOrbitGenerator:Matrix (Fin 2) (Fin 2) ℤ).mulVec ![x,y]
    pellTwoRootU (z 0) (z 1)=(3-2*Real.sqrt 2)*pellTwoRootU x y ∧
    pellTwoRootV (z 0) (z 1)=(3+2*Real.sqrt 2)*pellTwoRootV x y := by
  dsimp only
  rw [pell_two_orbit_generator_literal.1]
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  constructor
  · simp [pellTwoRootU,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Int.cast_add,Int.cast_mul]
    linear_combination -2*(y:ℝ)*hs
  · simp [pellTwoRootV,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Int.cast_add,Int.cast_mul]
    linear_combination -2*(y:ℝ)*hs

/-- Every actual norm-one integer solution can be mapped to the literal
half-open representative by the inverse integer matrix power, allowing
an overall sign; in particular the single representative is an orbit
of the entire solution set, not merely a possible local point.
Math Workspace anchor: h-592a35cc0bbddc71 -/
theorem pell_two_one_normalizes (x y : ℤ) (h : x^2-2*y^2=1) :
    ∃ k : ℤ,
      (((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![x,y]=![1,0] ∨
      (((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![x,y]= -(![1,0] : Fin 2→ℤ) := by
  obtain ⟨k,hk⟩ := (pell_two_one_full_orbit x y).1 h
  have hm : (((pellTwoOrbitGenerator^(-k)):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ)*
      (((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ)=1 := by
    rw [←Matrix.SpecialLinearGroup.coe_mul,←zpow_add,neg_add_cancel,zpow_zero,
      Matrix.SpecialLinearGroup.coe_one]
  have hv : (((pellTwoOrbitGenerator^(-k)):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec
      ((((pellTwoOrbitGenerator^k):Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ).mulVec ![1,0])=![1,0] := by
    rw [Matrix.mulVec_mulVec,hm,Matrix.one_mulVec]
  refine ⟨-k,?_⟩
  rcases hk with hk | hk
  · rw [hk]
    exact Or.inl hv
  · rw [hk,Matrix.mulVec_neg,hv]
    exact Or.inr rfl

#check pellTwoRootU
#print axioms pellTwoRootU
#check pellTwoRootV
#print axioms pellTwoRootV
#check pellTwoOneHalfOpen
#print axioms pellTwoOneHalfOpen
#check pell_two_actual_root_coordinates
#print axioms pell_two_actual_root_coordinates
#check pell_two_one_half_open_bound
#print axioms pell_two_one_half_open_bound
#check pell_two_one_half_open_iff
#print axioms pell_two_one_half_open_iff
#check pellTwoSLMatrix
#print axioms pellTwoSLMatrix
#check pellTwoSLHom
#print axioms pellTwoSLHom
#check pellTwoOrbitGenerator
#print axioms pellTwoOrbitGenerator
#check pell_two_orbit_generator_literal
#print axioms pell_two_orbit_generator_literal
#check pell_two_sl_column
#print axioms pell_two_sl_column
#check pell_two_orbit_power_column
#print axioms pell_two_orbit_power_column
#check pell_two_one_full_orbit
#print axioms pell_two_one_full_orbit
#check pell_two_basic_root_scaling
#print axioms pell_two_basic_root_scaling
#check pell_two_one_normalizes
#print axioms pell_two_one_normalizes

end MathLibrary.ClassicalNumberTheory
