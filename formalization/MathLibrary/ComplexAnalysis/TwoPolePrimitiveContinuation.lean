import MathLibrary.ComplexAnalysis.LogarithmPathContinuation

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
def twoPoleDomain : Set ℂ := {z | z≠Complex.I ∧ z≠-Complex.I}

/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
noncomputable def twoPoleIntegrand (z : ℂ) : ℂ := (1+z^2)⁻¹

/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
noncomputable def twoPoleInitialPrimitive (z : ℂ) : ℂ :=
  (log ((z-Complex.I)/(-Complex.I))-log ((z+Complex.I)/Complex.I))/(2*Complex.I)

/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
noncomputable def twoPoleRepresentative (γ Lp Lm : I→ℂ) (offset : ℂ) (t : I) (z : ℂ) : ℂ :=
  (liftedLogRepresentative (fun s=>γ s-Complex.I) Lp t (z-Complex.I)-
    liftedLogRepresentative (fun s=>γ s+Complex.I) Lm t (z+Complex.I)-
    (log (-Complex.I)-log Complex.I))/(2*Complex.I)+offset

private theorem twoPole_half_deriv {z c a : ℂ} (hc : c≠0)
    (hz : (z-a)/c∈slitPlane) : HasDerivAt (fun w : ℂ=>log ((w-a)/c)) (z-a)⁻¹ z := by
  have h := (hasDerivAt_log hz).comp z (((hasDerivAt_id z).sub_const a).div_const c)
  have hne : z-a≠0 := by
    intro he
    have hh := slitPlane_ne_zero hz
    simp [he] at hh
  have hval : c/(z-a)*c⁻¹=(z-a)⁻¹ := by field_simp [hc,hne]
  simpa [Function.comp_def,hval] using h

private theorem twoPole_partial_fraction {z : ℂ} (hp : z-Complex.I≠0) (hm : z+Complex.I≠0) :
    ((z-Complex.I)⁻¹-(z+Complex.I)⁻¹)/(2*Complex.I)=twoPoleIntegrand z := by
  have hfac : (z-Complex.I)*(z+Complex.I)=1+z^2 := by ring_nf; rw [I_sq]; ring
  have hne : 1+z^2≠0 := by rw [←hfac]; exact mul_ne_zero hp hm
  unfold twoPoleIntegrand
  field_simp [hp,hm,hne,I_ne_zero]
  ring_nf
  simp

/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
theorem twoPole_representative_derivative {γ Lp Lm : I→ℂ} (offset : ℂ) (t : I)
    (hp : γ t-Complex.I≠0) (hm : γ t+Complex.I≠0) :
    ∀ᶠ z in 𝓝 (γ t), HasDerivAt (twoPoleRepresentative γ Lp Lm offset t) (twoPoleIntegrand z) z := by
  have hps : ∀ᶠ z in 𝓝 (γ t), (z-Complex.I)/(γ t-Complex.I)∈slitPlane :=
    ((continuous_id.sub continuous_const).div_const _).continuousAt.eventually_mem
      (isOpen_slitPlane.mem_nhds (by simp [hp]))
  have hms : ∀ᶠ z in 𝓝 (γ t), (z+Complex.I)/(γ t+Complex.I)∈slitPlane :=
    ((continuous_id.add continuous_const).div_const _).continuousAt.eventually_mem
      (isOpen_slitPlane.mem_nhds (by simp [hm]))
  filter_upwards [hps,hms] with z hzp hzm
  have hd₁ := (twoPole_half_deriv hp hzp).const_add (Lp t)
  have hd₂ := (twoPole_half_deriv hm (by simpa [sub_neg_eq_add] using hzm : (z-(-Complex.I))/(γ t+Complex.I)∈slitPlane)).const_add (Lm t)
  have hne₁ : z-Complex.I≠0 := by
    intro he
    have hh:=slitPlane_ne_zero hzp
    simp [he] at hh
  have hne₂ : z+Complex.I≠0 := by
    intro he
    have hh:=slitPlane_ne_zero hzm
    simp [he] at hh
  have hd := (((hd₁.sub hd₂).sub_const (log (-Complex.I)-log Complex.I)).div_const (2*Complex.I)).add_const offset
  simp only [sub_neg_eq_add,twoPole_partial_fraction hne₁ hne₂] at hd
  exact hd

private theorem twoPole_rep0 {γ Lp Lm : I→ℂ} (hγ : γ 0=0)
    (hp : Lp 0=log (-Complex.I)) (hm : Lm 0=log Complex.I) (offset : ℂ) :
    twoPoleRepresentative γ Lp Lm offset 0=fun z=>twoPoleInitialPrimitive z+offset := by
  funext z
  simp only [twoPoleRepresentative,liftedLogRepresentative,hγ,zero_sub,zero_add,hp,hm,twoPoleInitialPrimitive]
  congr 1
  ring

private theorem twoPole_rep1 {γ Lp Lm : I→ℂ} (hγ : γ 1=0)
    (offset Δp Δm : ℂ) (hp : Lp 1=log (-Complex.I)+Δp) (hm : Lm 1=log Complex.I+Δm) :
    twoPoleRepresentative γ Lp Lm offset 1=fun z=>twoPoleInitialPrimitive z+offset+(Δp-Δm)/(2*Complex.I) := by
  funext z
  simp only [twoPoleRepresentative,liftedLogRepresentative,hγ,zero_sub,zero_add,hp,hm,twoPoleInitialPrimitive]
  ring

/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
theorem twoPole_initial_normalized :
    twoPoleInitialPrimitive 0=0 ∧ ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt twoPoleInitialPrimitive (twoPoleIntegrand z) z := by
  constructor
  · simp [twoPoleInitialPrimitive,I_ne_zero]
  · let γ : I→ℂ := fun _=>0
    let Lp : I→ℂ := fun _=>log (-Complex.I)
    let Lm : I→ℂ := fun _=>log Complex.I
    have hd := twoPole_representative_derivative (γ:=γ) (Lp:=Lp) (Lm:=Lm) 0 0
      (by simp [γ,I_ne_zero]) (by simp [γ,I_ne_zero])
    have h := twoPole_rep0 (γ:=γ) (Lp:=Lp) (Lm:=Lm) rfl rfl rfl 0
    simp only [add_zero] at h
    simpa [γ,h] using hd

/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
theorem twoPole_initial_germ_unique {f : ℂ→ℂ} (h0 : f 0=0)
    (hf : ∀ᶠ z in 𝓝 (0:ℂ),HasDerivAt f (twoPoleIntegrand z) z) :
    (f : Germ (𝓝 (0:ℂ)) ℂ)=(twoPoleInitialPrimitive : Germ (𝓝 (0:ℂ)) ℂ) := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hf.and twoPole_initial_normalized.2)
  have hEq : EqOn f twoPoleInitialPrimitive (ball (0:ℂ) r) :=
    isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (fun z hz=>(hball hz).1.differentiableAt.differentiableWithinAt)
      (fun z hz=>(hball hz).2.differentiableAt.differentiableWithinAt)
      (fun z hz=>(hball hz).1.deriv.trans (hball hz).2.deriv.symm)
      (mem_ball_self hr) (h0.trans twoPole_initial_normalized.1.symm)
  apply Germ.coe_eq.mpr
  filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
  exact hEq hz

/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
theorem twoPole_actual_continuation_from_lifts {γ Lp Lm : I→ℂ}
    (hc : Continuous γ) (hp : Continuous Lp) (hm : Continuous Lm)
    (hn : ∀ t,γ t∈twoPoleDomain)
    (hep : ∀ t,exp (Lp t)=γ t-Complex.I)
    (hem : ∀ t,exp (Lm t)=γ t+Complex.I) (offset : ℂ) :
    IsAnalyticContinuationAlong twoPoleDomain γ
      (twoPoleRepresentative γ Lp Lm offset 0 : Germ (𝓝 (γ 0)) ℂ)
      (fun t=>(twoPoleRepresentative γ Lp Lm offset t : Germ (𝓝 (γ t)) ℂ)) := by
  let γp := fun t=>γ t-Complex.I
  let γm := fun t=>γ t+Complex.I
  have hnp (t : I) : γp t≠0 := sub_ne_zero.mpr (hn t).1
  have hnm (t : I) : γm t≠0 := by
    change γ t+Complex.I≠0
    rw [←sub_neg_eq_add]
    exact sub_ne_zero.mpr (hn t).2
  have hcp : IsAnalyticContinuationAlong ({0}ᶜ : Set ℂ) γp
      (liftedLogRepresentative γp Lp 0 : Germ (𝓝 (γp 0)) ℂ)
      (fun t=>(liftedLogRepresentative γp Lp t : Germ (𝓝 (γp t)) ℂ)) :=
    log_continuation_from_lift (hc.sub continuous_const) hp hnp hep
  have hcm : IsAnalyticContinuationAlong ({0}ᶜ : Set ℂ) γm
      (liftedLogRepresentative γm Lm 0 : Germ (𝓝 (γm 0)) ℂ)
      (fun t=>(liftedLogRepresentative γm Lm t : Germ (𝓝 (γm t)) ℂ)) :=
    log_continuation_from_lift (hc.add continuous_const) hm hnm hem
  refine ⟨hc,fun t _=>hn t,rfl,?_⟩
  intro t
  obtain ⟨cp,rp,fp,Jp,_,hUp,hDp,hJp,htp,hmp,hrepP⟩ := hcp.2.2.2 t
  obtain ⟨cm,rm,fm,Jm,_,hUm,hDm,hJm,htm,hmm,hrepM⟩ := hcm.2.2.2 t
  let V : Set ℂ := (fun z=>z-Complex.I) ⁻¹' ball cp rp ∩ (fun z=>z+Complex.I) ⁻¹' ball cm rm
  have hV : IsOpen V := (isOpen_ball.preimage (continuous_id.sub continuous_const)).inter
    (isOpen_ball.preimage (continuous_id.add continuous_const))
  have htV : γ t∈V := ⟨hmp htp,hmm htm⟩
  obtain ⟨r,hr,hBV⟩ := Metric.isOpen_iff.mp hV (γ t) htV
  let f : ℂ→ℂ := fun z=>(fp (z-Complex.I)-fm (z+Complex.I)-(log (-Complex.I)-log Complex.I))/(2*Complex.I)+offset
  let J := Jp∩Jm∩γ ⁻¹' ball (γ t) r
  refine ⟨γ t,r,f,J,hr,?_,?_,(hJp.inter hJm).inter (isOpen_ball.preimage hc),
    ⟨⟨htp,htm⟩,mem_ball_self hr⟩,fun s hs=>hs.2,?_⟩
  · intro z hz
    have hh:=hBV hz
    exact ⟨sub_ne_zero.mp (hUp hh.1),sub_ne_zero.mp (by simpa [sub_neg_eq_add] using hUm hh.2)⟩
  · intro z hz
    have hh:=hBV hz
    have hdp := (hDp.differentiableAt (isOpen_ball.mem_nhds hh.1)).comp z (differentiableAt_id.sub_const Complex.I)
    have hdm := (hDm.differentiableAt (isOpen_ball.mem_nhds hh.2)).comp z (differentiableAt_id.add_const Complex.I)
    exact (((hdp.sub hdm).sub_const _).div_const _).add_const offset |>.differentiableWithinAt
  · intro s hs
    have hep := Germ.coe_eq.mp (hrepP s hs.1.1)
    have hem := Germ.coe_eq.mp (hrepM s hs.1.2)
    have hpp := (continuous_id.sub continuous_const).continuousAt.eventually_mem hep
    have hmm := (continuous_id.add continuous_const).continuousAt.eventually_mem hem
    apply Germ.coe_eq.mpr
    filter_upwards [hpp,hmm] with z hz₁ hz₂
    change liftedLogRepresentative γp Lp s (z-Complex.I)=fp (z-Complex.I) at hz₁
    change liftedLogRepresentative γm Lm s (z+Complex.I)=fm (z+Complex.I) at hz₂
    change (liftedLogRepresentative γp Lp s (z-Complex.I)-liftedLogRepresentative γm Lm s (z+Complex.I)-(log (-Complex.I)-log Complex.I))/(2*Complex.I)+offset=f z
    rw [hz₁,hz₂]

/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
theorem twoPole_continuation_all_paths {γ : I→ℂ} (hc : Continuous γ)
    (h0 : γ 0=0) (hn : ∀ t,γ t∈twoPoleDomain) :
    ∃ G : ∀ t:I,Germ (𝓝 (γ t)) ℂ,
      IsAnalyticContinuationAlong twoPoleDomain γ
        (twoPoleInitialPrimitive : Germ (𝓝 (γ 0)) ℂ) G ∧
      ∀ t,∃ f : ℂ→ℂ, G t=(f : Germ (𝓝 (γ t)) ℂ) ∧
        ∀ᶠ z in 𝓝 (γ t), HasDerivAt f (twoPoleIntegrand z) z := by
  have hp (t : I) : γ t-Complex.I≠0 := sub_ne_zero.mpr (hn t).1
  have hm (t : I) : γ t+Complex.I≠0 := by rw [←sub_neg_eq_add]; exact sub_ne_zero.mpr (hn t).2
  obtain ⟨Lp,hLp,hLp0,hLpe⟩ := continuous_log_lift_along_path (hc.sub continuous_const) hp
    (l₀:=log (-Complex.I)) (by rw [h0,zero_sub,exp_log (neg_ne_zero.mpr I_ne_zero)])
  obtain ⟨Lm,hLm,hLm0,hLme⟩ := continuous_log_lift_along_path (hc.add continuous_const) hm
    (l₀:=log Complex.I) (by change exp (log Complex.I)=γ 0+Complex.I; rw [h0,zero_add,exp_log I_ne_zero])
  have hcont := twoPole_actual_continuation_from_lifts hc hLp hLm hn hLpe hLme 0
  have hi := twoPole_rep0 h0 hLp0 hLm0 0
  simp only [add_zero] at hi
  rw [hi] at hcont
  exact ⟨_,hcont,fun t=>⟨_,rfl,twoPole_representative_derivative 0 t (hp t) (hm t)⟩⟩

/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
noncomputable def twoPolePositiveLoop (t : I) : ℂ := Complex.I-Complex.I*windingRootLoop 1 t
/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
noncomputable def twoPoleNegativeLoop (t : I) : ℂ := -Complex.I+Complex.I*windingRootLoop 1 t

private theorem unit_loop_norm (t:I) : ‖windingRootLoop 1 t‖=1 := by
  unfold windingRootLoop
  rw [norm_exp]
  simp [mul_re,mul_im]

private theorem unit_loop_exp (t : I) : exp (oneTurnLogLift t)=windingRootLoop 1 t := by
  simp [oneTurnLogLift,windingRootLoop,mul_assoc]

private theorem pos_loop_other_slit (t:I) : twoPolePositiveLoop t+Complex.I∈slitPlane := by
  apply mem_slitPlane_iff.mpr
  right
  intro he
  have hh := abs_re_le_norm (windingRootLoop 1 t)
  rw [unit_loop_norm] at hh
  simp [twoPolePositiveLoop,mul_im] at he
  have hbound := le_abs_self (windingRootLoop 1 t).re
  linarith

private theorem neg_loop_other_slit (t:I) : twoPoleNegativeLoop t-Complex.I∈slitPlane := by
  apply mem_slitPlane_iff.mpr
  right
  intro he
  have hh := abs_re_le_norm (windingRootLoop 1 t)
  rw [unit_loop_norm] at hh
  simp [twoPoleNegativeLoop,mul_im] at he
  have hbound := le_abs_self (windingRootLoop 1 t).re
  linarith

private theorem pos_loop_domain (t:I) : twoPolePositiveLoop t∈twoPoleDomain := by
  have h : windingRootLoop 1 t≠0 := exp_ne_zero _
  constructor
  · intro he
    apply mul_ne_zero I_ne_zero h
    change Complex.I-Complex.I*windingRootLoop 1 t=Complex.I at he
    linear_combination -he
  · intro he
    have hh:=slitPlane_ne_zero (pos_loop_other_slit t)
    simp [he] at hh

private theorem neg_loop_domain (t:I) : twoPoleNegativeLoop t∈twoPoleDomain := by
  have h : windingRootLoop 1 t≠0 := exp_ne_zero _
  constructor
  · intro he
    have hh:=slitPlane_ne_zero (neg_loop_other_slit t)
    simp [he] at hh
  · intro he
    apply mul_ne_zero I_ne_zero h
    change -Complex.I+Complex.I*windingRootLoop 1 t=-Complex.I at he
    linear_combination he

/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
theorem twoPole_loop_endpoints : twoPolePositiveLoop 0=0 ∧ twoPolePositiveLoop 1=0 ∧
    twoPoleNegativeLoop 0=0 ∧ twoPoleNegativeLoop 1=0 := by
  simp [twoPolePositiveLoop,twoPoleNegativeLoop,(winding_root_loop_endpoints 1).1,(winding_root_loop_endpoints 1).2]

/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
theorem twoPole_positive_loop_increment (offset : ℂ) :
    ∃ G : ∀ t:I,Germ (𝓝 (twoPolePositiveLoop t)) ℂ,
      IsAnalyticContinuationAlong twoPoleDomain twoPolePositiveLoop
        ((fun z=>twoPoleInitialPrimitive z+offset) : Germ (𝓝 (twoPolePositiveLoop 0)) ℂ) G ∧
      transportComplexGerm twoPole_loop_endpoints.2.1 (G 1)=
        ((fun z=>twoPoleInitialPrimitive z+offset+(Real.pi:ℂ)) : Germ (𝓝 (0:ℂ)) ℂ) := by
  let Lp := fun t=>log (-Complex.I)+oneTurnLogLift t
  let Lm := fun t=>log (twoPolePositiveLoop t+Complex.I)
  have hc : Continuous twoPolePositiveLoop := by unfold twoPolePositiveLoop windingRootLoop; fun_prop
  have hcp : Continuous Lp := by unfold Lp oneTurnLogLift; fun_prop
  have hcm : Continuous Lm := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ContinuousAt.comp (f:=fun s:I=>twoPolePositiveLoop s+Complex.I)
      (differentiableAt_log (pos_loop_other_slit t)).continuousAt (hc.continuousAt.add continuousAt_const)
  have hep (t : I) : exp (Lp t)=twoPolePositiveLoop t-Complex.I := by
    rw [show Lp t=log (-Complex.I)+oneTurnLogLift t from rfl,exp_add,
      exp_log (neg_ne_zero.mpr I_ne_zero),unit_loop_exp,twoPolePositiveLoop]
    ring
  have hem (t : I) : exp (Lm t)=twoPolePositiveLoop t+Complex.I := exp_log (slitPlane_ne_zero (pos_loop_other_slit t))
  have hcont := twoPole_actual_continuation_from_lifts hc hcp hcm pos_loop_domain hep hem offset
  have h0 := twoPole_rep0 (γ:=twoPolePositiveLoop) (Lp:=Lp) (Lm:=Lm) twoPole_loop_endpoints.1
    (by simp [Lp,oneTurnLogLift]) (by simp [Lm,twoPole_loop_endpoints.1]) offset
  have h1 := twoPole_rep1 (γ:=twoPolePositiveLoop) (Lp:=Lp) (Lm:=Lm) twoPole_loop_endpoints.2.1
    offset (2*(Real.pi:ℂ)*Complex.I) 0 (by simp [Lp,oneTurnLogLift]) (by simp [Lm,twoPole_loop_endpoints.2.1])
  rw [h0] at hcont
  refine ⟨_,hcont,?_⟩
  rw [transportComplexGerm_coe,h1]
  have he : (2*(Real.pi:ℂ)*Complex.I-0)/(2*Complex.I)=(Real.pi:ℂ) := by field_simp [I_ne_zero]; ring
  rw [he]

/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
theorem twoPole_negative_loop_increment (offset : ℂ) :
    ∃ G : ∀ t:I,Germ (𝓝 (twoPoleNegativeLoop t)) ℂ,
      IsAnalyticContinuationAlong twoPoleDomain twoPoleNegativeLoop
        ((fun z=>twoPoleInitialPrimitive z+offset) : Germ (𝓝 (twoPoleNegativeLoop 0)) ℂ) G ∧
      transportComplexGerm twoPole_loop_endpoints.2.2.2 (G 1)=
        ((fun z=>twoPoleInitialPrimitive z+offset-(Real.pi:ℂ)) : Germ (𝓝 (0:ℂ)) ℂ) := by
  let Lp := fun t=>log (twoPoleNegativeLoop t-Complex.I)
  let Lm := fun t=>log Complex.I+oneTurnLogLift t
  have hc : Continuous twoPoleNegativeLoop := by unfold twoPoleNegativeLoop windingRootLoop; fun_prop
  have hcp : Continuous Lp := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ContinuousAt.comp (f:=fun s:I=>twoPoleNegativeLoop s-Complex.I)
      (differentiableAt_log (neg_loop_other_slit t)).continuousAt (hc.continuousAt.sub continuousAt_const)
  have hcm : Continuous Lm := by unfold Lm oneTurnLogLift; fun_prop
  have hep (t : I) : exp (Lp t)=twoPoleNegativeLoop t-Complex.I := exp_log (slitPlane_ne_zero (neg_loop_other_slit t))
  have hem (t : I) : exp (Lm t)=twoPoleNegativeLoop t+Complex.I := by
    rw [show Lm t=log Complex.I+oneTurnLogLift t from rfl,exp_add,
      exp_log I_ne_zero,unit_loop_exp,twoPoleNegativeLoop]
    ring
  have hcont := twoPole_actual_continuation_from_lifts hc hcp hcm neg_loop_domain hep hem offset
  have h0 := twoPole_rep0 (γ:=twoPoleNegativeLoop) (Lp:=Lp) (Lm:=Lm) twoPole_loop_endpoints.2.2.1
    (by simp [Lp,twoPole_loop_endpoints.2.2.1]) (by simp [Lm,oneTurnLogLift]) offset
  have h1 := twoPole_rep1 (γ:=twoPoleNegativeLoop) (Lp:=Lp) (Lm:=Lm) twoPole_loop_endpoints.2.2.2
    offset 0 (2*(Real.pi:ℂ)*Complex.I) (by simp [Lp,twoPole_loop_endpoints.2.2.2]) (by simp [Lm,oneTurnLogLift])
  rw [h0] at hcont
  refine ⟨_,hcont,?_⟩
  rw [transportComplexGerm_coe,h1]
  have he : (0-2*(Real.pi:ℂ)*Complex.I)/(2*Complex.I)=-(Real.pi:ℂ) := by field_simp [I_ne_zero]; ring
  rw [he]
  rfl

/-- Math Workspace anchor: h-d441f14b4812e0a0 -/
theorem twoPole_successive_loops_cancel :
    ∃ (Gp : ∀ t:I,Germ (𝓝 (twoPolePositiveLoop t)) ℂ)
      (Gm : ∀ t:I,Germ (𝓝 (twoPoleNegativeLoop t)) ℂ),
      IsAnalyticContinuationAlong twoPoleDomain twoPolePositiveLoop
        (twoPoleInitialPrimitive : Germ (𝓝 (twoPolePositiveLoop 0)) ℂ) Gp ∧
      IsAnalyticContinuationAlong twoPoleDomain twoPoleNegativeLoop
        (transportComplexGerm twoPole_loop_endpoints.2.2.1.symm
          (transportComplexGerm twoPole_loop_endpoints.2.1 (Gp 1))) Gm ∧
      transportComplexGerm twoPole_loop_endpoints.2.2.2 (Gm 1)=
        (twoPoleInitialPrimitive : Germ (𝓝 (0:ℂ)) ℂ) := by
  obtain ⟨Gp,hp,hpe⟩ := twoPole_positive_loop_increment 0
  obtain ⟨Gm,hm,hme⟩ := twoPole_negative_loop_increment (Real.pi:ℂ)
  refine ⟨Gp,Gm,?_,?_,?_⟩
  · simpa using hp
  · rw [hpe,transportComplexGerm_coe]
    simpa using hm
  · simpa using hme

end MathLibrary.ComplexAnalysis
