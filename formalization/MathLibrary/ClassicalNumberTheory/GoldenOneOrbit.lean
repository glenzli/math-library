import MathLibrary.ClassicalNumberTheory.GoldenBasicStabilizer
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Order.Archimedean.Basic

namespace MathLibrary.ClassicalNumberTheory
open scoped goldenRatio

/-- The original golden quadratic form at actual integer vectors.
Math Workspace anchor: h-9366cef6ead83550 -/
def goldenOrbitForm (z : Fin 2 → ℤ) : ℤ := z 0 ^ 2 - z 0 * z 1 - z 1 ^ 2

/-- Actual root-line coordinates of the representation.
Math Workspace anchor: h-9366cef6ead83550 -/
noncomputable def goldenOrbitU (z : Fin 2 → ℤ) : ℝ := (z 0 : ℝ) - φ * (z 1 : ℝ)

/-- Actual conjugate root-line coordinate.
Math Workspace anchor: h-9366cef6ead83550 -/
noncomputable def goldenOrbitV (z : Fin 2 → ℤ) : ℝ := (z 0 : ℝ) - ψ * (z 1 : ℝ)

/-- The exact original roots, positive fundamental scale and reciprocal scale.
Math Workspace anchor: h-9366cef6ead83550 -/
theorem golden_orbit_root_scale :
    ψ = -1/φ ∧ φ-ψ=Real.sqrt 5 ∧ φ^2=(3+Real.sqrt 5)/2 ∧
    φ^2*ψ^2=1 ∧ ψ^2=(φ^2)⁻¹ ∧ φ^2-ψ^2=Real.sqrt 5 ∧ 1<φ^2 := by
  have hprod : φ^2*ψ^2=1 := by
    rw [←mul_pow,Real.goldenRatio_mul_goldenConj]
    norm_num
  have hi : ψ^2=(φ^2)⁻¹ := by
    calc
      ψ^2 = (φ^2)⁻¹*(φ^2*ψ^2) := by
        rw [←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ Real.goldenRatio_ne_zero),one_mul]
      _ = _ := by rw [hprod,mul_one]
  refine ⟨?_,Real.goldenRatio_sub_goldenConj,?_,hprod,hi,?_,?_⟩
  · rw [neg_div,one_div,Real.inv_goldenRatio,neg_neg]
  · rw [Real.goldenRatio_sq,Real.goldenRatio]
    ring
  · linarith only [Real.goldenRatio_sq,Real.goldenConj_sq,Real.goldenRatio_sub_goldenConj]
  · rw [Real.goldenRatio_sq]
    linarith [Real.one_lt_goldenRatio]

/-- True coordinate product and difference; not a proxy Pell equation.
Math Workspace anchor: h-9366cef6ead83550 -/
theorem golden_orbit_root_coordinates (z : Fin 2 → ℤ) :
    goldenOrbitU z * goldenOrbitV z = (goldenOrbitForm z : ℝ) ∧
    goldenOrbitV z-goldenOrbitU z=Real.sqrt 5*(z 1:ℝ) := by
  constructor
  · unfold goldenOrbitU goldenOrbitV goldenOrbitForm
    push_cast
    calc
      _ = (z 0:ℝ)^2-(φ+ψ)*(z 0:ℝ)*(z 1:ℝ)+(φ*ψ)*(z 1:ℝ)^2 := by ring
      _ = _ := by rw [Real.goldenRatio_add_goldenConj,Real.goldenRatio_mul_goldenConj]; ring
  · unfold goldenOrbitV goldenOrbitU
    rw [←Real.goldenRatio_sub_goldenConj]
    ring

/-- The true determinant-one matrix [[2,1],[1,1]] as a native integral group element.
Math Workspace anchor: h-9366cef6ead83550 -/
def goldenOrbitMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨pellGoldenMatrix 1 1,by rw [(pell_golden_matrix_action 1 1 0 0).2]; norm_num⟩

/-- Both the literal actual matrix and its integer group inverse.
Math Workspace anchor: h-9366cef6ead83550 -/
theorem golden_orbit_matrix_literal :
    (goldenOrbitMatrix : Matrix (Fin 2) (Fin 2) ℤ)=!![2,1;1,1] ∧
    ((goldenOrbitMatrix⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ):Matrix (Fin 2) (Fin 2) ℤ)=!![1,-1;-1,2] := by
  have hM : (goldenOrbitMatrix : Matrix (Fin 2) (Fin 2) ℤ)=!![2,1;1,1] := by
    change pellGoldenMatrix 1 1=!![2,1;1,1]
    norm_num [pellGoldenMatrix]
  exact ⟨hM,by simp [Matrix.SpecialLinearGroup.coe_inv,hM,Matrix.adjugate_fin_two_of]⟩

/-- Genuine action of an arbitrary integral special linear matrix on a vector.
Math Workspace anchor: h-9366cef6ead83550 -/
def goldenOrbitAct (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin 2 → ℤ) : Fin 2 → ℤ :=
  (M : Matrix (Fin 2) (Fin 2) ℤ).mulVec z

private theorem golden_orbit_act_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin 2 → ℤ) :
    goldenOrbitAct (M*N) z=goldenOrbitAct M (goldenOrbitAct N z) := by
  simp [goldenOrbitAct,Matrix.SpecialLinearGroup.coe_mul,Matrix.mulVec_mulVec]

private theorem golden_orbit_act_one (z : Fin 2 → ℤ) :
    goldenOrbitAct 1 z=z := by simp [goldenOrbitAct,Matrix.SpecialLinearGroup.coe_one]

private theorem golden_orbit_act_neg (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin 2 → ℤ) :
    goldenOrbitAct M (-z)= -(goldenOrbitAct M z) := by
  simp [goldenOrbitAct,Matrix.mulVec_neg]

/-- Actual integer coordinate actions, forward and inverse.
Math Workspace anchor: h-9366cef6ead83550 -/
theorem golden_orbit_step_coordinates (z : Fin 2 → ℤ) :
    goldenOrbitAct goldenOrbitMatrix z=![2*z 0+z 1,z 0+z 1] ∧
    goldenOrbitAct goldenOrbitMatrix⁻¹ z=![z 0-z 1,-z 0+2*z 1] := by
  constructor
  · unfold goldenOrbitAct
    rw [golden_orbit_matrix_literal.1]
    funext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  · unfold goldenOrbitAct
    rw [golden_orbit_matrix_literal.2]
    funext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    all_goals ring

/-- The actual integer matrix and its inverse preserve the whole original form.
Math Workspace anchor: h-9366cef6ead83550 -/
theorem golden_orbit_step_preserves (z : Fin 2 → ℤ) :
    goldenOrbitForm (goldenOrbitAct goldenOrbitMatrix z)=goldenOrbitForm z ∧
    goldenOrbitForm (goldenOrbitAct goldenOrbitMatrix⁻¹ z)=goldenOrbitForm z := by
  rw [(golden_orbit_step_coordinates z).1,(golden_orbit_step_coordinates z).2]
  constructor <;> simp [goldenOrbitForm] <;> ring

/-- The actual conjugate root coordinate is scaled by precisely U=φ²
for the basic matrix, and by U⁻¹ for its actual inverse.
Math Workspace anchor: h-9366cef6ead83550 -/
theorem golden_orbit_step_scale (z : Fin 2 → ℤ) :
    goldenOrbitV (goldenOrbitAct goldenOrbitMatrix z)=φ^2*goldenOrbitV z ∧
    goldenOrbitV (goldenOrbitAct goldenOrbitMatrix⁻¹ z)=(φ^2)⁻¹*goldenOrbitV z := by
  have h1 : 2-ψ=φ^2 := by
    rw [Real.goldenRatio_sq]
    linarith only [Real.goldenRatio_add_goldenConj]
  have h2 : 1-ψ= -(φ^2*ψ) := by
    rw [Real.goldenRatio_sq,add_mul,Real.goldenRatio_mul_goldenConj,one_mul]
    ring
  have h3 : 1+ψ=ψ^2 := by rw [Real.goldenConj_sq,add_comm]
  have h4 : -1-2*ψ= -(ψ^2*ψ) := by
    rw [Real.goldenConj_sq,add_mul,one_mul,←pow_two,Real.goldenConj_sq]
    ring
  constructor
  · rw [(golden_orbit_step_coordinates z).1]
    simp only [goldenOrbitV,Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    calc
      _ = (2-ψ)*(z 0:ℝ)+(1-ψ)*(z 1:ℝ) := by ring
      _ = _ := by rw [h1,h2]; ring
  · rw [(golden_orbit_step_coordinates z).2]
    simp only [goldenOrbitV,Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_neg]
    calc
      _ = (1+ψ)*(z 0:ℝ)+(-1-2*ψ)*(z 1:ℝ) := by ring
      _ = ψ^2*((z 0:ℝ)-ψ*(z 1:ℝ)) := by rw [h3,h4]; ring
      _ = _ := by rw [golden_orbit_root_scale.2.2.2.2.1]

/-- All true integer powers preserve the original integer quadratic form.
Math Workspace anchor: h-9366cef6ead83550 -/
theorem golden_orbit_power_preserves (k : ℤ) (z : Fin 2 → ℤ) :
    goldenOrbitForm (goldenOrbitAct (goldenOrbitMatrix^k) z)=goldenOrbitForm z := by
  refine zpow_induction_left (g:=goldenOrbitMatrix)
    (P:=fun M => goldenOrbitForm (goldenOrbitAct M z)=goldenOrbitForm z) ?_ ?_ ?_ k
  · change goldenOrbitForm (goldenOrbitAct 1 z)=goldenOrbitForm z
    rw [golden_orbit_act_one]
  · intro M h
    rw [golden_orbit_act_mul,(golden_orbit_step_preserves (goldenOrbitAct M z)).1,h]
  · intro M h
    rw [golden_orbit_act_mul,(golden_orbit_step_preserves (goldenOrbitAct M z)).2,h]

/-- The exact coordinate scaling holds for arbitrary integer powers,
including negative powers, of the genuine determinant-one matrix.
Math Workspace anchor: h-9366cef6ead83550 -/
theorem golden_orbit_power_scale (k : ℤ) (z : Fin 2 → ℤ) :
    goldenOrbitV (goldenOrbitAct (goldenOrbitMatrix^k) z)=(φ^2)^k*goldenOrbitV z := by
  have hU : φ^2≠0 := pow_ne_zero _ Real.goldenRatio_ne_zero
  induction k using Int.induction_on with
  | zero => simp [golden_orbit_act_one]
  | succ k ih =>
    have hm : goldenOrbitMatrix^((k:ℤ)+1)=goldenOrbitMatrix*goldenOrbitMatrix^(k:ℤ) := by
      rw [show (k:ℤ)+1=1+(k:ℤ) by omega,zpow_add,zpow_one]
    have hr : (φ^2)^((k:ℤ)+1)=φ^2*(φ^2)^(k:ℤ) := by
      rw [show (k:ℤ)+1=1+(k:ℤ) by omega,zpow_add₀ hU,zpow_one]
    rw [hm,golden_orbit_act_mul,(golden_orbit_step_scale _).1,ih,hr,mul_assoc]
  | pred k ih =>
    have hm : goldenOrbitMatrix^(-(k:ℤ)-1)=goldenOrbitMatrix⁻¹*goldenOrbitMatrix^(-(k:ℤ)) := by
      rw [show -(k:ℤ)-1= -1+(-(k:ℤ)) by omega,zpow_add,zpow_neg_one]
    have hr : (φ^2)^(-(k:ℤ)-1)=(φ^2)⁻¹*(φ^2)^(-(k:ℤ)) := by
      rw [show -(k:ℤ)-1= -1+(-(k:ℤ)) by omega,zpow_add₀ hU,zpow_neg_one]
    rw [hm,golden_orbit_act_mul,(golden_orbit_step_scale _).2,ih,hr,mul_assoc]

/-- The real half-open representative condition from the original source.
Math Workspace anchor: h-9366cef6ead83550 -/
def goldenOneHalfOpen (z : Fin 2 → ℤ) : Prop :=
  goldenOrbitForm z=1 ∧ 1≤goldenOrbitV z ∧ goldenOrbitV z<φ^2

/-- The actual inverse coordinate formula and precise real bounds force Y=0.
Math Workspace anchor: h-9366cef6ead83550 -/
theorem golden_one_half_open_bound (z : Fin 2 → ℤ) (h : goldenOneHalfOpen z) :
    goldenOrbitU z=1/goldenOrbitV z ∧
    (0:ℝ)≤(z 1:ℝ) ∧ (z 1:ℝ)<1 := by
  let u := goldenOrbitU z
  let v := goldenOrbitV z
  obtain ⟨hn,hv1,hvU⟩ := h
  have hv1' : 1≤v := hv1
  have hvU' : v<φ^2 := hvU
  have hvpos : 0<v := by linarith
  have hu : u*v=1 := (golden_orbit_root_coordinates z).1.trans (by exact_mod_cast hn)
  have hd : v-u=Real.sqrt 5*(z 1:ℝ) := (golden_orbit_root_coordinates z).2
  have huEq : u=1/v := (eq_div_iff hvpos.ne').2 hu
  have hup : 0<u := by rw [huEq]; positivity
  have hu1 : u≤1 := by
    have hm := mul_le_mul_of_nonneg_left hv1' hup.le
    linarith
  have hWp : 0<ψ^2 := by
    have huv := golden_orbit_root_scale.2.2.2.2.1
    rw [huv]
    positivity
  have hWu : ψ^2<u := by
    by_contra hh
    have hm := mul_le_mul_of_nonneg_right (le_of_not_gt hh) hvpos.le
    have hm' := mul_lt_mul_of_pos_left hvU' hWp
    have hp : ψ^2*φ^2=1 := by rw [mul_comm,golden_orbit_root_scale.2.2.2.1]
    linarith
  have hlo : 0≤v-u := by linarith
  have hhi : v-u<Real.sqrt 5 := by linarith only [hvU',hWu,golden_orbit_root_scale.2.2.2.2.2.1]
  have hs : 0<Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨huEq,?_,?_⟩
  · by_contra hh
    have hm := mul_neg_of_pos_of_neg hs (lt_of_not_ge hh)
    linarith
  · by_contra hh
    have hm := mul_le_mul_of_nonneg_left (le_of_not_gt hh) hs.le
    linarith

/-- The original half-open representative is exactly the actual vector (1,0).
Math Workspace anchor: h-9366cef6ead83550 -/
theorem golden_one_half_open_iff (z : Fin 2 → ℤ) :
    goldenOneHalfOpen z ↔ z=![1,0] := by
  constructor
  · intro h
    obtain ⟨_,hy0,hy1⟩ := golden_one_half_open_bound z h
    have hy0' : 0≤z 1 := by exact_mod_cast hy0
    have hy1' : z 1<1 := by exact_mod_cast hy1
    have hy : z 1=0 := by omega
    obtain ⟨hn,hv,_⟩ := h
    have hx : (z 0)^2=1 := by simpa [goldenOrbitForm,hy] using hn
    have hx1 : z 0=1 := by
      rcases sq_eq_one_iff.mp hx with hh|hh
      · exact hh
      · norm_num [goldenOrbitV,hy,hh] at hv
    funext i
    fin_cases i <;> simp [hx1,hy]
  · rintro rfl
    refine ⟨by norm_num [goldenOrbitForm],by norm_num [goldenOrbitV],?_⟩
    simpa [goldenOrbitV] using golden_orbit_root_scale.2.2.2.2.2.2

private theorem golden_orbit_form_neg (z : Fin 2 → ℤ) :
    goldenOrbitForm (-z)=goldenOrbitForm z := by
  simp [goldenOrbitForm]

private theorem golden_orbit_v_neg (z : Fin 2 → ℤ) :
    goldenOrbitV (-z)= -goldenOrbitV z := by
  simp [goldenOrbitV]
  ring

/-- An actual positive-v norm-one solution is carried into the unique
half-open representative by an actual integer power, without assuming the
unproved general representation-orbit theorem.
Math Workspace anchor: h-9366cef6ead83550 -/
theorem golden_one_positive_normalizes (z : Fin 2 → ℤ)
    (h : goldenOrbitForm z=1) (hv : 0<goldenOrbitV z) :
    ∃ k : ℤ, goldenOrbitAct (goldenOrbitMatrix^k) z=![1,0] := by
  have hU : 1<φ^2 := golden_orbit_root_scale.2.2.2.2.2.2
  have hUp : 0<φ^2 := by linarith
  obtain ⟨k,hlo,hhi⟩ := exists_mem_Ico_zpow hv hU
  have hkpos : 0<(φ^2)^k := zpow_pos hUp _
  have hlo' : 1≤goldenOrbitV z/(φ^2)^k := (le_div_iff₀ hkpos).2 (by simpa using hlo)
  have hhi' : goldenOrbitV z/(φ^2)^k<φ^2 := (div_lt_iff₀ hkpos).2 (by
    rw [zpow_add₀ hUp.ne',zpow_one] at hhi
    simpa [mul_comm] using hhi)
  have hvscale : goldenOrbitV (goldenOrbitAct (goldenOrbitMatrix^(-k)) z)=goldenOrbitV z/(φ^2)^k := by
    rw [golden_orbit_power_scale,zpow_neg,div_eq_mul_inv,mul_comm]
  refine ⟨-k,(golden_one_half_open_iff _).1 ⟨?_,?_,?_⟩⟩
  · rw [golden_orbit_power_preserves,h]
  · rw [hvscale]; exact hlo'
  · rw [hvscale]; exact hhi'

/-- Every actual integer norm-one representation is normalized with an
optional common sign and a genuine integer power of the basic matrix.
Math Workspace anchor: h-9366cef6ead83550 -/
theorem golden_one_normalizes (z : Fin 2 → ℤ) (h : goldenOrbitForm z=1) :
    ∃ k : ℤ, goldenOrbitAct (goldenOrbitMatrix^k) z=![1,0] ∨
      goldenOrbitAct (goldenOrbitMatrix^k) z= -(![1,0]:Fin 2→ℤ) := by
  have hvne : goldenOrbitV z≠0 := by
    intro hz
    have hp := (golden_orbit_root_coordinates z).1
    rw [hz,mul_zero,h] at hp
    norm_num at hp
  rcases lt_or_gt_of_ne hvne with hn|hp
  · obtain ⟨k,hk⟩ := golden_one_positive_normalizes (-z) (by rw [golden_orbit_form_neg,h])
      (by rw [golden_orbit_v_neg]; linarith)
    refine ⟨k,Or.inr ?_⟩
    rw [golden_orbit_act_neg] at hk
    have he := congrArg Neg.neg hk
    simpa only [neg_neg] using he
  · obtain ⟨k,hk⟩ := golden_one_positive_normalizes z h hp
    exact ⟨k,Or.inl hk⟩

/-- All and only the actual integer representations are the signed
integer powers of the source's genuine matrix applied to (1,0).
Math Workspace anchor: h-9366cef6ead83550 -/
theorem golden_one_full_orbit (x y : ℤ) :
    x^2-x*y-y^2=1 ↔ ∃ k : ℤ, (![x,y]:Fin 2→ℤ)=goldenOrbitAct (goldenOrbitMatrix^k) ![1,0] ∨
      (![x,y]:Fin 2→ℤ)= -(goldenOrbitAct (goldenOrbitMatrix^k) ![1,0]) := by
  constructor
  · intro h
    let z : Fin 2→ℤ := ![x,y]
    have hz : goldenOrbitForm z=1 := by simpa [z,goldenOrbitForm] using h
    obtain ⟨k,hk⟩ := golden_one_normalizes z hz
    have hm : goldenOrbitAct (goldenOrbitMatrix^(-k)) (goldenOrbitAct (goldenOrbitMatrix^k) z)=z := by
      rw [←golden_orbit_act_mul,←zpow_add,neg_add_cancel,zpow_zero,golden_orbit_act_one]
    refine ⟨-k,?_⟩
    rcases hk with hk|hk
    · rw [hk] at hm
      exact Or.inl hm.symm
    · rw [hk,golden_orbit_act_neg] at hm
      exact Or.inr hm.symm
  · rintro ⟨k,hk⟩
    have hbase : goldenOrbitForm (![1,0]:Fin 2→ℤ)=1 := by norm_num [goldenOrbitForm]
    have hpow := (golden_orbit_power_preserves k ![1,0]).trans hbase
    have hp : goldenOrbitForm (![x,y]:Fin 2→ℤ)=1 := by
      rcases hk with hk|hk
      · rw [hk]; exact hpow
      · rw [hk,golden_orbit_form_neg]; exact hpow
    simpa [goldenOrbitForm] using hp

#check goldenOrbitForm
#print axioms goldenOrbitForm
#check goldenOrbitU
#print axioms goldenOrbitU
#check goldenOrbitV
#print axioms goldenOrbitV
#check golden_orbit_root_scale
#print axioms golden_orbit_root_scale
#check golden_orbit_root_coordinates
#print axioms golden_orbit_root_coordinates
#check goldenOrbitMatrix
#print axioms goldenOrbitMatrix
#check golden_orbit_matrix_literal
#print axioms golden_orbit_matrix_literal
#check goldenOrbitAct
#print axioms goldenOrbitAct
#check golden_orbit_step_coordinates
#print axioms golden_orbit_step_coordinates
#check golden_orbit_step_preserves
#print axioms golden_orbit_step_preserves
#check golden_orbit_step_scale
#print axioms golden_orbit_step_scale
#check golden_orbit_power_preserves
#print axioms golden_orbit_power_preserves
#check golden_orbit_power_scale
#print axioms golden_orbit_power_scale
#check goldenOneHalfOpen
#print axioms goldenOneHalfOpen
#check golden_one_half_open_bound
#print axioms golden_one_half_open_bound
#check golden_one_half_open_iff
#print axioms golden_one_half_open_iff
#check golden_one_positive_normalizes
#print axioms golden_one_positive_normalizes
#check golden_one_normalizes
#print axioms golden_one_normalizes
#check golden_one_full_orbit
#print axioms golden_one_full_orbit

end MathLibrary.ClassicalNumberTheory
