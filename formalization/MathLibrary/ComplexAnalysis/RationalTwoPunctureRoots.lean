import MathLibrary.ComplexAnalysis.WindingLogarithmRootCriterion
import MathLibrary.ComplexAnalysis.DeletedSquareCoveringCounterexample
import MathLibrary.ComplexAnalysis.DiskCauchyFormula
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter Real intervalIntegral
open scoped Topology

/-- Math Workspace anchor: h-e269cc13d02fbe6d -/
noncomputable def deletedRationalPower (z : ℂ) : ℂ := 3*z^12/(z-1)^8

private theorem domain_open : IsOpen deletedSquareDomain :=
  (isClosed_singleton.isOpen_compl : IsOpen ({0}ᶜ : Set ℂ)).inter
    (isClosed_singleton.isOpen_compl : IsOpen ({1}ᶜ : Set ℂ))

private theorem domain_connected : IsConnected deletedSquareDomain := by
  have he : deletedSquareDomain=({0,1}ᶜ : Set ℂ) := by ext z; simp [deletedSquareDomain]
  rw [he]
  exact (Set.finite_singleton (1:ℂ)).insert 0 |>.countable.isConnected_compl_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)

private theorem base_mem : (2:ℂ)∈deletedSquareDomain := by constructor <;> norm_num

/-- Math Workspace anchor: h-e269cc13d02fbe6d -/
theorem deleted_rational_power_holomorphic :
    DifferentiableOn ℂ deletedRationalPower deletedSquareDomain ∧
    ∀ z∈deletedSquareDomain,deletedRationalPower z≠0 := by
  refine ⟨?_,?_⟩
  · exact ((differentiable_id.fun_pow 12).const_mul 3).differentiableOn.div
      (((differentiable_id.sub_const 1).fun_pow 8).differentiableOn)
      (fun z hz=>pow_ne_zero _ (sub_ne_zero.mpr hz.2))
  · intro z hz
    exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hz.1))
      (pow_ne_zero _ (sub_ne_zero.mpr hz.2))

/-- Math Workspace anchor: h-e269cc13d02fbe6d -/
theorem deleted_rational_log_derivative (z : ℂ) (hz : z∈deletedSquareDomain) :
    deriv deletedRationalPower z/deletedRationalPower z=12/z-8/(z-1) := by
  have hz0 : z≠0 := hz.1
  have hz1 : z-1≠0 := sub_ne_zero.mpr hz.2
  have hd1 := (hasDerivAt_pow 12 z).const_mul (3:ℂ)
  have hd2 := ((hasDerivAt_id z).sub_const (1:ℂ)).fun_pow 8
  have hd := hd1.div hd2 (pow_ne_zero _ hz1)
  change deriv ((fun w=>3*w^12)/(fun w=>(id w-1)^8)) z /(3*z^12/(z-1)^8)=_
  rw [hd.deriv]
  simp only [id_eq,mul_one]
  field_simp [hz0,hz1,pow_ne_zero 12 hz0,pow_ne_zero 8 hz1]
  ring

private theorem circle_zero_domain (z : ℂ) (hz : z∈sphere (0:ℂ) (1/3:ℝ)) :
    z∈deletedSquareDomain := by
  constructor
  · intro he; subst z; simp at hz
  · intro he; subst z; simp at hz

private theorem circle_one_domain (z : ℂ) (hz : z∈sphere (1:ℂ) (1/3:ℝ)) :
    z∈deletedSquareDomain := by
  constructor
  · intro he; subst z; simp at hz
  · intro he; subst z; simp at hz

private theorem shifted_circle_inv_outside {a c : ℂ} {r : ℝ} (hr : 0≤r)
    (ha : a∉closedBall c r) :
    circleIntegral (fun z : ℂ=>(z-a)⁻¹) c r=0 := by
  have hd : DifferentiableOn ℂ (fun z : ℂ=>(z-a)⁻¹) (closedBall c r) :=
    (differentiable_id.sub_const a).differentiableOn.inv
      (fun z hz=>sub_ne_zero.mpr (ne_of_mem_of_not_mem hz ha))
  exact (hd.diffContOnCl_ball Subset.rfl).circleIntegral_eq_zero hr

private theorem rational_circle_integral {c : ℂ}
    (hc : sphere c (1/3:ℝ)⊆deletedSquareDomain) :
    complexLineIntegral (fun z=>deriv deletedRationalPower z/deletedRationalPower z)
      (circleMap c (1/3)) 0 (2*π)=
      12*circleIntegral (fun z : ℂ=>(z-0)⁻¹) c (1/3)-
      8*circleIntegral (fun z : ℂ=>(z-1)⁻¹) c (1/3) := by
  have hr : 0≤(1/3:ℝ) := by norm_num
  have h0 : ContinuousOn (fun z : ℂ=>(12:ℂ)*(z-0)⁻¹) (sphere c (1/3)) :=
    continuousOn_const.mul ((continuous_id.sub continuous_const).continuousOn.inv₀
      (fun z hz=>sub_ne_zero.mpr (hc hz).1))
  have h1 : ContinuousOn (fun z : ℂ=>(8:ℂ)*(z-1)⁻¹) (sphere c (1/3)) :=
    continuousOn_const.mul ((continuous_id.sub continuous_const).continuousOn.inv₀
      (fun z hz=>sub_ne_zero.mpr (hc hz).2))
  rw [complexLineIntegral_circleMap_eq]
  have he : EqOn (fun z=>deriv deletedRationalPower z/deletedRationalPower z)
      (fun z=>(12:ℂ)*(z-0)⁻¹-8*(z-1)⁻¹) (sphere c (1/3)) := by
    intro z hz
    change deriv deletedRationalPower z/deletedRationalPower z=12*(z-0)⁻¹-8*(z-1)⁻¹
    rw [deleted_rational_log_derivative z (hc hz)]
    simp only [sub_zero,div_eq_mul_inv]
  rw [circleIntegral.integral_congr hr he,circleIntegral.integral_sub (h0.circleIntegrable hr)
    (h1.circleIntegrable hr),circleIntegral.integral_const_mul,circleIntegral.integral_const_mul]

private theorem winding_circle {c : ℂ} (hc : sphere c (1/3:ℝ)⊆deletedSquareDomain) :
    IsPiecewiseC1CurveOn (circleMap c (1/3)) 0 (2*π) ∧
    MapsTo (circleMap c (1/3)) (Icc 0 (2*π)) deletedSquareDomain ∧
    IsClosedComplexCurveOn (circleMap c (1/3)) 0 (2*π) :=
  ⟨isPiecewiseC1CurveOn_of_contDiffOn Real.two_pi_pos (contDiff_circleMap c (1/3)).contDiffOn,
    fun t _=>hc (circleMap_mem_sphere c (by norm_num) t),
    by simpa only [zero_add] using ((periodic_circleMap c (1/3)) 0).symm⟩

/-- Math Workspace anchor: h-e269cc13d02fbe6d -/
theorem deleted_rational_windings :
    holomorphicCurveWinding deletedRationalPower (circleMap 0 (1/3)) 0 (2*π)=12 ∧
    holomorphicCurveWinding deletedRationalPower (circleMap 1 (1/3)) 0 (2*π)= -8 := by
  obtain ⟨hγ0,hm0,hc0⟩ := winding_circle circle_zero_domain
  obtain ⟨hγ1,hm1,hc1⟩ := winding_circle circle_one_domain
  have ha0 : (0:ℂ)∈ball (0:ℂ) (1/3) := mem_ball_self (by norm_num)
  have ha1 : (1:ℂ)∈ball (1:ℂ) (1/3) := mem_ball_self (by norm_num)
  have hn0 : (1:ℂ)∉closedBall (0:ℂ) (1/3) := by norm_num [mem_closedBall,dist_eq_norm]
  have hn1 : (0:ℂ)∉closedBall (1:ℂ) (1/3) := by norm_num [mem_closedBall,dist_eq_norm]
  have hW0 := (holomorphic_curve_winding_integral domain_open deleted_rational_power_holomorphic.1
    deleted_rational_power_holomorphic.2 hγ0 hm0 hc0).1
  have hW1 := (holomorphic_curve_winding_integral domain_open deleted_rational_power_holomorphic.1
    deleted_rational_power_holomorphic.2 hγ1 hm1 hc1).1
  rw [rational_circle_integral circle_zero_domain,circleIntegral.integral_sub_inv_of_mem_ball ha0,
    shifted_circle_inv_outside (by norm_num) hn0,mul_zero,sub_zero,
    mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero] at hW0
  rw [rational_circle_integral circle_one_domain,shifted_circle_inv_outside (by norm_num) hn1,
    circleIntegral.integral_sub_inv_of_mem_ball ha1,mul_zero,zero_sub,←neg_mul,
    mul_div_cancel_right₀ _ Complex.two_pi_I_ne_zero] at hW1
  exact ⟨by exact_mod_cast hW0,by exact_mod_cast hW1⟩

private theorem rational_winding_criterion (m : ℕ) (hm : 2≤m) :
    ((∃ L : ℂ→ℂ,DifferentiableOn ℂ L deletedSquareDomain ∧ ∀ z∈deletedSquareDomain,exp (L z)=deletedRationalPower z) ↔
      ∀ γ : ℝ→ℂ,∀ u v : ℝ,IsPiecewiseC1CurveOn γ u v→MapsTo γ (Icc u v) deletedSquareDomain→
        IsClosedComplexCurveOn γ u v→holomorphicCurveWinding deletedRationalPower γ u v=0) ∧
    ((∃ h : ℂ→ℂ,DifferentiableOn ℂ h deletedSquareDomain ∧ ∀ z∈deletedSquareDomain,h z^m=deletedRationalPower z) ↔
      HasWindingMultiples deletedSquareDomain deletedRationalPower m) :=
  holomorphic_log_and_root_unprescribed_iff domain_open domain_connected
    deleted_rational_power_holomorphic.1 deleted_rational_power_holomorphic.2 hm

/-- Math Workspace anchor: h-e269cc13d02fbe6d -/
theorem deleted_rational_no_log :
    ¬ ∃ L : ℂ→ℂ,DifferentiableOn ℂ L deletedSquareDomain ∧
      ∀ z∈deletedSquareDomain,exp (L z)=deletedRationalPower z := by
  intro h
  have hw := (rational_winding_criterion 2 (by norm_num)).1.mp h
  obtain ⟨hγ,hm,hc⟩ := winding_circle circle_zero_domain
  have hz := hw _ _ _ hγ hm hc
  rw [deleted_rational_windings.1] at hz
  norm_num at hz

private theorem rational_root_order {m : ℕ} (hm : 2≤m)
    (h : ∃ f : ℂ→ℂ,DifferentiableOn ℂ f deletedSquareDomain ∧
      ∀ z∈deletedSquareDomain,f z^m=deletedRationalPower z) : m=2 ∨ m=4 := by
  have hw := (rational_winding_criterion m hm).2.mp h
  obtain ⟨hγ0,hm0,hc0⟩ := winding_circle circle_zero_domain
  obtain ⟨hγ1,hm1,hc1⟩ := winding_circle circle_one_domain
  obtain ⟨n,hn⟩ := hw _ _ _ hγ0 hm0 hc0
  obtain ⟨k,hk⟩ := hw _ _ _ hγ1 hm1 hc1
  rw [deleted_rational_windings.1] at hn
  rw [deleted_rational_windings.2] at hk
  have hn' : (12:ℤ)=(m:ℤ)*n := by exact_mod_cast hn
  have hk' : (8:ℤ)=(m:ℤ)*(-k) := by
    have h' : (-8:ℤ)=(m:ℤ)*k := by exact_mod_cast hk
    simpa [mul_neg] using congrArg Neg.neg h'
  have hd12 : m∣12 := by exact_mod_cast (show (m:ℤ)∣(12:ℤ) from ⟨n,hn'⟩)
  have hd8 : m∣8 := by exact_mod_cast (show (m:ℤ)∣(8:ℤ) from ⟨-k,hk'⟩)
  have hd4 : m∣4 := Nat.dvd_sub hd12 hd8
  have hm4 := Nat.le_of_dvd (by norm_num : 0<4) hd4
  interval_cases m <;> norm_num at *

/-- Math Workspace anchor: h-e269cc13d02fbe6d -/
noncomputable def deletedRationalRoot (m : ℕ) (j : Fin m) (z : ℂ) : ℂ :=
  exp (2*(π:ℂ)*Complex.I/(m:ℂ))^j.val *
    ((Real.rpow 3 (1/(m:ℝ)) : ℝ):ℂ) * (z^(12/m)/(z-1)^(8/m))

private theorem positive_real_root (m : ℕ) (hm : 2≤m) :
    0 < Real.rpow 3 (1/(m:ℝ)) ∧ (Real.rpow 3 (1/(m:ℝ)))^m=3 := by
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _,?_⟩
  have hmR : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
  rw [←Real.rpow_natCast]
  change ((3:ℝ) ^ (1/(m:ℝ))) ^ (m:ℝ)=3
  rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤3),one_div_mul_cancel hmR,Real.rpow_one]

private theorem rational_root_holomorphic (m : ℕ) (_hm : 2≤m) (j : Fin m) :
    DifferentiableOn ℂ (deletedRationalRoot m j) deletedSquareDomain := by
  exact (((differentiable_id.fun_pow (12/m)).differentiableOn.div
    (((differentiable_id.sub_const 1).fun_pow (8/m)).differentiableOn)
    (fun z hz=>pow_ne_zero _ (sub_ne_zero.mpr hz.2))).const_mul _)

private theorem rational_root_power (m : ℕ) (hm : 2≤m) (horder : m=2 ∨ m=4)
    (j : Fin m) {z : ℂ} (_hz : z∈deletedSquareDomain) :
    deletedRationalRoot m j z^m=deletedRationalPower z := by
  have hm0 : m≠0 := by omega
  let ω := exp (2*(π:ℂ)*Complex.I/(m:ℂ))
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm0
  have hc : (((Real.rpow 3 (1/(m:ℝ)) : ℝ):ℂ))^m=3 := by exact_mod_cast (positive_real_root m hm).2
  have hd12 : m∣12 := by rcases horder with rfl|rfl <;> norm_num
  have hd8 : m∣8 := by rcases horder with rfl|rfl <;> norm_num
  change (ω^j.val*((Real.rpow 3 (1/(m:ℝ)) : ℝ):ℂ)*(z^(12/m)/(z-1)^(8/m)))^m=_
  rw [mul_pow,mul_pow,pow_right_comm ω,hω.pow_eq_one,one_pow,one_mul,hc,div_pow,
    ←pow_mul,←pow_mul,Nat.div_mul_cancel hd12,Nat.div_mul_cancel hd8]
  unfold deletedRationalPower
  ring

/-- Math Workspace anchor: h-e269cc13d02fbe6d -/
theorem deleted_rational_root_iff (m : ℕ) (hm : 2≤m) :
    (∃ h : ℂ→ℂ,DifferentiableOn ℂ h deletedSquareDomain ∧
      ∀ z∈deletedSquareDomain,h z^m=deletedRationalPower z) ↔ m=2 ∨ m=4 := by
  constructor
  · exact rational_root_order hm
  · intro ho
    let j : Fin m := ⟨0,by omega⟩
    exact ⟨deletedRationalRoot m j,rational_root_holomorphic m hm j,fun z hz=>rational_root_power m hm ho j hz⟩

/-- Math Workspace anchor: h-e269cc13d02fbe6d -/
theorem deleted_rational_all_roots (m : ℕ) (hm : 2≤m) (ho : m=2 ∨ m=4) :
    (∀ j : Fin m,DifferentiableOn ℂ (deletedRationalRoot m j) deletedSquareDomain ∧
      ∀ z∈deletedSquareDomain,deletedRationalRoot m j z^m=deletedRationalPower z) ∧
    ∀ h : ℂ→ℂ,DifferentiableOn ℂ h deletedSquareDomain→
      (∀ z∈deletedSquareDomain,h z^m=deletedRationalPower z)→
      ∃! j : Fin m, EqOn h (deletedRationalRoot m j) deletedSquareDomain := by
  have hm0 : m≠0 := by omega
  letI : NeZero m := ⟨hm0⟩
  let ω := exp (2*(π:ℂ)*Complex.I/(m:ℂ))
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm0
  have hvalid (j : Fin m) : DifferentiableOn ℂ (deletedRationalRoot m j) deletedSquareDomain ∧
      ∀ z∈deletedSquareDomain,deletedRationalRoot m j z^m=deletedRationalPower z :=
    ⟨rational_root_holomorphic m hm j,fun z hz=>rational_root_power m hm ho j hz⟩
  refine ⟨hvalid,?_⟩
  intro h hh hp
  let B : ℂ := ((Real.rpow 3 (1/(m:ℝ)) : ℝ):ℂ)*((2:ℂ)^(12/m)/((2:ℂ)-1)^(8/m))
  let j₀ : Fin m := ⟨0,by omega⟩
  have hbase (j : Fin m) : deletedRationalRoot m j 2=ω^j.val*B := by unfold deletedRationalRoot B ω; ring
  have hb : B=deletedRationalRoot m j₀ 2 := by rw [hbase]; simp [j₀]
  have hbpow : B^m=deletedRationalPower 2 := by rw [hb]; exact (hvalid j₀).2 2 base_mem
  have hb0 : B≠0 := by
    intro he
    rw [he,zero_pow hm0] at hbpow
    exact deleted_rational_power_holomorphic.2 2 base_mem hbpow.symm
  have hr : (h 2/B)^m=1 := by
    rw [div_pow,hp 2 base_mem,hbpow]
    exact div_self (deleted_rational_power_holomorphic.2 2 base_mem)
  obtain ⟨j,hj,he⟩ := hω.eq_pow_of_pow_eq_one hr
  let i : Fin m := ⟨j,hj⟩
  have hval : deletedRationalRoot m i 2=h 2 := by rw [hbase]; change ω^j*B=h 2; rw [he,div_mul_cancel₀ _ hb0]
  have hW := (rational_winding_criterion m hm).2.mp ⟨h,hh,hp⟩
  obtain ⟨q,hq,hq2,hqp,huniq⟩ := (holomorphic_root_winding_iff domain_open domain_connected
    deleted_rational_power_holomorphic.1 deleted_rational_power_holomorphic.2 hm base_mem (hp 2 base_mem)).mp hW
  have heh := huniq h hh rfl hp
  have hei := huniq (deletedRationalRoot m i) (hvalid i).1 hval (hvalid i).2
  have hei' : EqOn h (deletedRationalRoot m i) deletedSquareDomain :=
    fun z hz=>(heh hz).trans (hei hz).symm
  refine ⟨i,hei',?_⟩
  intro k hk
  have hk2 := (hk base_mem).symm.trans hval.symm
  rw [hbase,hbase] at hk2
  exact Fin.ext (hω.pow_inj k.isLt i.isLt (mul_right_cancel₀ hb0 hk2))

end MathLibrary.ComplexAnalysis
