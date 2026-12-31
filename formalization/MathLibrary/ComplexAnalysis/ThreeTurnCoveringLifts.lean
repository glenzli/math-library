import MathLibrary.ComplexAnalysis.LogarithmPathContinuation
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.GroupTheory.OrderOfElement

namespace MathLibrary.ComplexAnalysis
open Complex Set Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-73485306c522551e -/
noncomputable def threeTurnAngle (t : I) : ℂ := 6*(Real.pi:ℂ)*Complex.I*((t:ℝ):ℂ)

/-- Math Workspace anchor: h-73485306c522551e -/
noncomputable def threeTurnPath (t : I) : ({0}ᶜ : Set ℂ) :=
  ⟨2*exp (threeTurnAngle t),mul_ne_zero (by norm_num) (exp_ne_zero _)⟩

/-- Math Workspace anchor: h-73485306c522551e -/
noncomputable def threeTurnExpLift (x : ℂ) (t : I) : ℂ := x+threeTurnAngle t

/-- Math Workspace anchor: h-73485306c522551e -/
noncomputable def threeTurnPowerLift (m : ℕ) (x : ({0}ᶜ : Set ℂ)) (t : I) : ({0}ᶜ : Set ℂ) :=
  ⟨(x:ℂ)*exp (threeTurnAngle t/(m:ℂ)),mul_ne_zero x.property (exp_ne_zero _)⟩

/-- Math Workspace anchor: h-73485306c522551e -/
noncomputable def threeTurnPowerFactor (m : ℕ) : ℂ := exp (6*(Real.pi:ℂ)*Complex.I/(m:ℂ))

private theorem angle_cont : Continuous threeTurnAngle := by unfold threeTurnAngle; fun_prop

private theorem angle_zero : threeTurnAngle 0=0 := by simp [threeTurnAngle]
private theorem angle_one : threeTurnAngle 1=6*(Real.pi:ℂ)*Complex.I := by simp [threeTurnAngle]

/-- Math Workspace anchor: h-73485306c522551e -/
theorem three_turn_path_continuous : Continuous threeTurnPath :=
  (continuous_const.mul (continuous_exp.comp angle_cont)).subtype_mk _

/-- Math Workspace anchor: h-73485306c522551e -/
theorem three_turn_path_endpoints : (threeTurnPath 0:ℂ)=2 ∧ (threeTurnPath 1:ℂ)=2 := by
  constructor
  · simp [threeTurnPath,angle_zero]
  · change 2*exp (threeTurnAngle 1)=2
    rw [angle_one,show 6*(Real.pi:ℂ)*Complex.I=((3:ℤ):ℂ)*(2*(Real.pi:ℂ)*Complex.I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I,mul_one]

/-- Math Workspace anchor: h-73485306c522551e -/
theorem three_turn_exp_fiber (x : ℂ) :
    exp x=2 ↔ ∃ k : ℤ,x=log 2+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
  calc
    exp x=2 ↔ exp x=exp (log 2) := by rw [exp_log (by norm_num : (2:ℂ)≠0)]
    _ ↔ _ := exp_eq_exp_iff_exists_int

/-- Math Workspace anchor: h-73485306c522551e -/
theorem three_turn_exp_lift_unique (x : ℂ) (hx : exp x=2) :
    Continuous (threeTurnExpLift x) ∧ threeTurnExpLift x 0=x ∧
    (∀ t,exp (threeTurnExpLift x t)=(threeTurnPath t:ℂ)) ∧
    threeTurnExpLift x 1=x+6*(Real.pi:ℂ)*Complex.I ∧
    ∀ u : I→ℂ,Continuous u→u 0=x→(∀ t,exp (u t)=(threeTurnPath t:ℂ))→
      u=threeTurnExpLift x := by
  have hc : Continuous (threeTurnExpLift x) := continuous_const.add angle_cont
  have h0 : threeTurnExpLift x 0=x := by simp [threeTurnExpLift,angle_zero]
  have hp (t : I) : exp (threeTurnExpLift x t)=(threeTurnPath t:ℂ) := by
    simp [threeTurnExpLift,exp_add,hx,threeTurnPath]
  refine ⟨hc,h0,hp,by simp [threeTurnExpLift,angle_one],?_⟩
  intro u hu hu0 hup
  refine Complex.isCoveringMap_exp.eq_of_comp_eq hu hc ?_ 0 ?_
  · funext t
    apply Subtype.ext
    exact (hup t).trans (hp t).symm
  · rw [hu0,h0]

private theorem pow_factor_of_root {m : ℕ} (hm : 0<m) (x : ({0}ᶜ : Set ℂ))
    (hx : (x:ℂ)^m=2) (t : I) : (threeTurnPowerLift m x t:ℂ)^m=(threeTurnPath t:ℂ) := by
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  change ((x:ℂ)*exp (threeTurnAngle t/(m:ℂ)))^m=2*exp (threeTurnAngle t)
  rw [mul_pow,hx,←exp_nat_mul,mul_div_cancel₀ _ hmC]

/-- Math Workspace anchor: h-73485306c522551e -/
theorem three_turn_power_lift_unique (m : ℕ) (hm : 2≤m) (x : ({0}ᶜ : Set ℂ))
    (hx : (x:ℂ)^m=2) :
    Continuous (threeTurnPowerLift m x) ∧ threeTurnPowerLift m x 0=x ∧
    (∀ t,(threeTurnPowerLift m x t:ℂ)^m=(threeTurnPath t:ℂ)) ∧
    (threeTurnPowerLift m x 1:ℂ)=(x:ℂ)*threeTurnPowerFactor m ∧
    ∀ u : I→({0}ᶜ : Set ℂ), Continuous u→u 0=x→
      (∀ t,(u t:ℂ)^m=(threeTurnPath t:ℂ))→u=threeTurnPowerLift m x := by
  have hm0 : 0<m := by omega
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm0.ne'
  have hc : Continuous (threeTurnPowerLift m x) :=
    (continuous_const.mul (continuous_exp.comp (angle_cont.div_const (m:ℂ)))).subtype_mk _
  have h0 : threeTurnPowerLift m x 0=x := by
    apply Subtype.ext
    simp [threeTurnPowerLift,angle_zero]
  have hp := pow_factor_of_root hm0 x hx
  refine ⟨hc,h0,hp,by simp [threeTurnPowerLift,angle_one,threeTurnPowerFactor],?_⟩
  intro u hu hu0 hup
  refine (isCoveringMap_npow m hmC).eq_of_comp_eq hu hc ?_ 0 ?_
  · funext t
    apply Subtype.ext
    exact (hup t).trans (hp t).symm
  · rw [hu0,h0]

private theorem factor_as_cube (m : ℕ) :
    threeTurnPowerFactor m=(exp (2*(Real.pi:ℂ)*Complex.I/(m:ℂ)))^3 := by
  unfold threeTurnPowerFactor
  rw [←exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Math Workspace anchor: h-73485306c522551e -/
theorem three_turn_factor_order (m : ℕ) (hm : 2≤m) :
    orderOf (threeTurnPowerFactor m)=m/Nat.gcd m 3 ∧
    ∀ j : ℕ,threeTurnPowerFactor m ^j=1 ↔ m∣3*j := by
  have hm0 : m≠0 := by omega
  have hprim := Complex.isPrimitiveRoot_exp m hm0
  constructor
  · rw [factor_as_cube,orderOf_pow' _ (by norm_num : (3:ℕ)≠0),←hprim.eq_orderOf]
  · intro j
    rw [factor_as_cube,←pow_mul,hprim.pow_eq_one_iff_dvd]

/-- Math Workspace anchor: h-73485306c522551e -/
noncomputable def threeTurnRepeatedEndpoint (m : ℕ) (x : ({0}ᶜ : Set ℂ)) (j : ℕ) :
    ({0}ᶜ : Set ℂ) :=
  ⟨(x:ℂ)*threeTurnPowerFactor m ^j,mul_ne_zero x.property (pow_ne_zero _ (exp_ne_zero _))⟩

/-- Math Workspace anchor: h-73485306c522551e -/
theorem three_turn_repeated_actual_lift (m : ℕ) (hm : 2≤m) (x : ({0}ᶜ : Set ℂ))
    (hx : (x:ℂ)^m=2) (j : ℕ) :
    (threeTurnRepeatedEndpoint m x j:ℂ)^m=2 ∧
    threeTurnPowerLift m (threeTurnRepeatedEndpoint m x j) 1=threeTurnRepeatedEndpoint m x (j+1) := by
  have hf : threeTurnPowerFactor m ^m=1 := by
    exact ((three_turn_factor_order m hm).2 m).mpr (dvd_mul_left m 3)
  constructor
  · change ((x:ℂ)*threeTurnPowerFactor m ^j)^m=2
    rw [mul_pow,hx,pow_right_comm,hf,one_pow,mul_one]
  · apply Subtype.ext
    change (x:ℂ)*threeTurnPowerFactor m ^j * exp (threeTurnAngle 1/(m:ℂ))=
      (x:ℂ)*threeTurnPowerFactor m ^(j+1)
    rw [angle_one]
    change (x:ℂ)*threeTurnPowerFactor m ^j*threeTurnPowerFactor m=(x:ℂ)*threeTurnPowerFactor m ^(j+1)
    rw [pow_succ]
    ring

/-- Math Workspace anchor: h-73485306c522551e -/
theorem three_turn_minimal_return (m : ℕ) (hm : 2≤m) (x : ({0}ᶜ : Set ℂ)) :
    let n := m/Nat.gcd m 3
    0<n ∧ threeTurnRepeatedEndpoint m x n=x ∧
      ∀ j : ℕ,0<j→threeTurnRepeatedEndpoint m x j=x→n≤j := by
  dsimp
  have horder := (three_turn_factor_order m hm).1
  have hpos : 0<orderOf (threeTurnPowerFactor m) := by
    have hfin := isOfFinOrder_iff_pow_eq_one.mpr ⟨m,by omega,
      ((three_turn_factor_order m hm).2 m).mpr (dvd_mul_left m 3)⟩
    exact hfin.orderOf_pos
  refine ⟨horder ▸ hpos,?_,?_⟩
  · apply Subtype.ext
    change (x:ℂ)*threeTurnPowerFactor m ^(m/Nat.gcd m 3)=(x:ℂ)
    rw [←horder,pow_orderOf_eq_one,mul_one]
  · intro j hj he
    have h := congrArg Subtype.val he
    change (x:ℂ)*threeTurnPowerFactor m ^j=(x:ℂ) at h
    have h1 : threeTurnPowerFactor m ^j=1 := mul_left_cancel₀ x.property (h.trans (mul_one _).symm)
    exact horder ▸ orderOf_le_of_pow_eq_one hj h1

end MathLibrary.ComplexAnalysis
