import MathLibrary.ComplexAnalysis.Chapter9Winding
import MathLibrary.ComplexAnalysis.HolomorphicLogarithmAndRoots
import Mathlib.Analysis.Calculus.Deriv.ZPow

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-dd33bc55320a8f7d -/
noncomputable def powerWindingCircle (t : ℝ) : ℂ :=
  exp (2*(Real.pi:ℂ)*Complex.I*(t:ℂ))

private noncomputable def powerWindingAngle (k : ℤ) (t : ℝ) : ℂ :=
  (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I*(t:ℂ))

private theorem circle_ne (t : ℝ) : powerWindingCircle t≠0 := exp_ne_zero _
private theorem circle_cont : Continuous powerWindingCircle := by unfold powerWindingCircle; fun_prop
private theorem angle_cont (k : ℤ) : Continuous (powerWindingAngle k) := by unfold powerWindingAngle; fun_prop
private theorem angle_zero (k : ℤ) : powerWindingAngle k 0=0 := by simp [powerWindingAngle]
private theorem angle_one (k : ℤ) : powerWindingAngle k 1=(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by simp [powerWindingAngle]
private theorem circle_zero : powerWindingCircle 0=1 := by simp [powerWindingCircle]
private theorem circle_one : powerWindingCircle 1=1 := by simp [powerWindingCircle,exp_two_pi_mul_I]
private theorem circle_power (k : ℤ) (t : ℝ) :
    powerWindingCircle t^k=exp (powerWindingAngle k t) := by
  exact (exp_int_mul _ k).symm

/-- Math Workspace anchor: h-dd33bc55320a8f7d -/
theorem punctured_integer_power_holomorphic (k : ℤ) :
    DifferentiableOn ℂ (fun z : ℂ=>z^k) ({0}ᶜ : Set ℂ) ∧
    (∀ z : ℂ,z≠0→z^k≠0) ∧
    ∀ z : ℂ,z≠0→deriv (fun w : ℂ=>w^k) z / z^k=(k:ℂ)/z := by
  refine ⟨fun z hz=>(hasDerivAt_zpow k z (Or.inl hz)).differentiableAt.differentiableWithinAt,
    fun z hz=>zpow_ne_zero _ hz,?_⟩
  intro z hz
  rw [(hasDerivAt_zpow k z (Or.inl hz)).deriv,zpow_sub₀ hz,zpow_one]
  field_simp [hz,zpow_ne_zero k hz]

/-- Math Workspace anchor: h-dd33bc55320a8f7d -/
theorem punctured_integer_power_winding (k : ℤ) :
    curveWindingNumber (fun t=>powerWindingCircle t^k) 0 1=k := by
  let θ : ℝ→ℝ := fun t=>(k:ℝ)*(2*Real.pi*t)
  have hθ : IsContinuousArgumentOn (fun t=>powerWindingCircle t^k) 0 1 θ := by
    refine ⟨by dsimp [θ]; fun_prop,fun t _=>zpow_ne_zero _ (circle_ne t),?_⟩
    intro t ht
    rw [circle_power]
    have he : powerWindingAngle k t=(θ t:ℂ)*Complex.I := by
      unfold powerWindingAngle θ
      push_cast
      ring
    rw [he,norm_exp]
    have hre : ((θ t:ℂ)*Complex.I).re=0 := by simp [mul_re]
    rw [hre,Real.exp_zero,ofReal_one,one_mul]
  rw [curveWindingNumber,curveArgumentChange_eq zero_le_one hθ]
  dsimp [θ]
  simp only [mul_one,mul_zero,sub_zero]
  exact mul_div_cancel_right₀ _ (by positivity : (2*Real.pi:ℝ)≠0)

private theorem unit_circle_path_cont : Continuous (fun t:I=>powerWindingCircle (t:ℝ)) :=
  circle_cont.comp continuous_subtype_val
private theorem power_angle_path_cont (k : ℤ) : Continuous (fun t:I=>powerWindingAngle k (t:ℝ)) :=
  (angle_cont k).comp continuous_subtype_val

/-- Math Workspace anchor: h-dd33bc55320a8f7d -/
theorem punctured_integer_power_log_iff (k : ℤ) :
    (∃ L : ℂ→ℂ, DifferentiableOn ℂ L ({0}ᶜ : Set ℂ) ∧
      ∀ z : ℂ,z≠0→exp (L z)=z^k) ↔ k=0 := by
  constructor
  · rintro ⟨L,hLd,hLe⟩
    let u : I→ℂ := fun t=>L (powerWindingCircle (t:ℝ))
    let v : I→ℂ := fun t=>L 1+powerWindingAngle k (t:ℝ)
    have hu : Continuous u :=
      hLd.continuousOn.comp_continuous unit_circle_path_cont (fun t=>circle_ne t)
    have hv : Continuous v := continuous_const.add (power_angle_path_cont k)
    have he : (fun w : ℂ=>(⟨exp w,exp_ne_zero w⟩ : {z : ℂ // z≠0})) ∘ u =
        (fun w : ℂ=>(⟨exp w,exp_ne_zero w⟩ : {z : ℂ // z≠0})) ∘ v := by
      funext t
      apply Subtype.ext
      change exp (L (powerWindingCircle t))=exp (L 1+powerWindingAngle k t)
      rw [hLe _ (circle_ne _),circle_power,exp_add,hLe 1 one_ne_zero,one_zpow,one_mul]
    have h0 : u 0=v 0 := by simp [u,v,circle_zero,angle_zero]
    have h := Complex.isCoveringMap_exp.eq_of_comp_eq hu hv he 0 h0
    have h1 := congrFun h 1
    have h1' : L 1=L 1+(k:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
      simpa [u,v,circle_one,angle_one] using h1
    have hk : (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)=0 := by linear_combination -h1'
    have hk0 : (k:ℂ)=0 := (mul_eq_zero.mp hk).resolve_right Complex.two_pi_I_ne_zero
    exact_mod_cast hk0
  · intro hk
    subst k
    exact ⟨fun _=>0,differentiableOn_const _,fun _ _=>by simp⟩

/-- Math Workspace anchor: h-dd33bc55320a8f7d -/
theorem punctured_integer_power_root_iff (m : ℕ) (hm : 2≤m) (k : ℤ) :
    (∃ h : ℂ→ℂ,DifferentiableOn ℂ h ({0}ᶜ : Set ℂ) ∧
      ∀ z : ℂ,z≠0→h z^m=z^k) ↔ (m:ℤ)∣k := by
  have hmC : (m:ℂ)≠0 := by exact_mod_cast (show m≠0 by omega)
  constructor
  · rintro ⟨h,hd,hh⟩
    have hn (z : ℂ) (hz : z≠0) : h z≠0 := by
      intro he
      have H:=hh z hz
      rw [he,zero_pow (by omega : m≠0)] at H
      exact zpow_ne_zero k hz H.symm
    let u : I→{z : ℂ // z≠0} := fun t=>⟨h (powerWindingCircle t),hn _ (circle_ne _)⟩
    let v : I→{z : ℂ // z≠0} := fun t=>
      ⟨h 1*exp (powerWindingAngle k t/(m:ℂ)),mul_ne_zero (hn _ one_ne_zero) (exp_ne_zero _)⟩
    have hu : Continuous u :=
      (hd.continuousOn.comp_continuous unit_circle_path_cont (fun t=>circle_ne t)).subtype_mk _
    have hv : Continuous v :=
      (continuous_const.mul (continuous_exp.comp ((power_angle_path_cont k).div_const _))).subtype_mk _
    have he : (fun w : {z : ℂ // z≠0}=>(⟨(w:ℂ)^m,pow_ne_zero m w.property⟩ : {z : ℂ // z≠0})) ∘ u =
        (fun w : {z : ℂ // z≠0}=>(⟨(w:ℂ)^m,pow_ne_zero m w.property⟩ : {z : ℂ // z≠0})) ∘ v := by
      funext t
      apply Subtype.ext
      change h (powerWindingCircle t)^m=(h 1*exp (powerWindingAngle k t/(m:ℂ)))^m
      rw [hh _ (circle_ne _),circle_power,mul_pow,hh 1 one_ne_zero,one_zpow,one_mul,
        ←exp_nat_mul,mul_div_cancel₀ _ hmC]
    have h0 : u 0=v 0 := by apply Subtype.ext; simp [u,v,circle_zero,angle_zero]
    have huv := (isCoveringMap_npow m hmC).eq_of_comp_eq hu hv he 0 h0
    have hend := congrArg Subtype.val (congrFun huv 1)
    have h1 : h 1=h 1*exp ((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)/(m:ℂ)) := by
      simpa [u,v,circle_one,angle_one] using hend
    have hex : exp ((k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)/(m:ℂ))=1 :=
      mul_left_cancel₀ (hn 1 one_ne_zero) (h1.symm.trans (mul_one _).symm)
    obtain ⟨n,hn'⟩ := exp_eq_one_iff.mp hex
    have he' : (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)=((n:ℂ)*(2*(Real.pi:ℂ)*Complex.I))*(m:ℂ) :=
      (div_eq_iff hmC).mp hn'
    have he'' : (k:ℂ)*(2*(Real.pi:ℂ)*Complex.I)=((m:ℂ)*(n:ℂ))*(2*(Real.pi:ℂ)*Complex.I) := by
      linear_combination he'
    have hk : k=(m:ℤ)*n := by exact_mod_cast (mul_right_cancel₀ Complex.two_pi_I_ne_zero he'')
    exact ⟨n,hk⟩
  · rintro ⟨n,rfl⟩
    refine ⟨fun z=>z^n,(punctured_integer_power_holomorphic n).1,?_⟩
    intro z hz
    rw [Int.mul_comm,zpow_mul]
    simp

/-- Math Workspace anchor: h-dd33bc55320a8f7d -/
theorem punctured_square_root_not_log :
    (∃ h : ℂ→ℂ,DifferentiableOn ℂ h ({0}ᶜ : Set ℂ) ∧ ∀ z : ℂ,z≠0→h z^2=z^(2:ℤ)) ∧
    ¬(∃ L : ℂ→ℂ,DifferentiableOn ℂ L ({0}ᶜ : Set ℂ) ∧ ∀ z : ℂ,z≠0→exp (L z)=z^(2:ℤ)) ∧
    ¬ IsSimplyConnected ({0}ᶜ : Set ℂ) := by
  refine ⟨⟨id,differentiableOn_id,fun z _=>by simp [zpow_ofNat]⟩,?_ ,?_⟩
  · intro h
    have he := (punctured_integer_power_log_iff 2).mp h
    norm_num at he
  · intro hs
    have hOpen : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    obtain ⟨L,hLd,hLe⟩ := simply_connected_holomorphic_logarithm hOpen hs
      (punctured_integer_power_holomorphic 1).1 (fun z hz=>zpow_ne_zero _ hz)
    have he := (punctured_integer_power_log_iff 1).mp ⟨L,hLd,hLe⟩
    norm_num at he

end MathLibrary.ComplexAnalysis
