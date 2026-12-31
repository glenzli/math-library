import MathLibrary.ComplexAnalysis.SquareRootWindingContinuation
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology unitInterval

/-- Math Workspace anchor: h-7d02abd16a61dcee -/
theorem continuous_log_lift_along_path {γ : I→ℂ}
    (hc : Continuous γ) (hn : ∀ t,γ t≠0) {l₀ : ℂ} (h₀ : exp l₀=γ 0) :
    ∃ L : I→ℂ, Continuous L ∧ L 0=l₀ ∧ ∀ t, exp (L t)=γ t := by
  let U : Set ℂ := {0}ᶜ
  let p : (exp ⁻¹' U)→U := U.restrictPreimage exp
  let η : C(I,U) := ⟨fun t=>⟨γ t,hn t⟩,hc.subtype_mk _⟩
  let e : exp ⁻¹' U := ⟨l₀,exp_ne_zero _⟩
  have hcov : IsCoveringMap p := Complex.isCoveringMapOn_exp.isCoveringMap_restrictPreimage
  obtain ⟨Γ,hΓ,hΓ0⟩ := hcov.exists_path_lifts η e (Subtype.ext h₀.symm)
  refine ⟨fun t=>(Γ t:ℂ),continuous_subtype_val.comp Γ.continuous,?_,?_⟩
  · exact congrArg Subtype.val hΓ0
  · intro t
    exact congrArg Subtype.val (congrFun hΓ t)

/-- Math Workspace anchor: h-7d02abd16a61dcee -/
noncomputable def liftedLogRepresentative (γ L : I→ℂ) (t : I) (z : ℂ) : ℂ :=
  L t+log (z/γ t)

private theorem log_ratio_slit {c z : ℂ} (hc : c≠0) (hz : z∈ball c (‖c‖/2)) :
    z/c∈slitPlane := by
  apply ball_one_subset_slitPlane
  rw [mem_ball_iff_norm,show z/c-1=(z-c)/c by field_simp [hc],norm_div,
    div_lt_one (norm_pos_iff.mpr hc)]
  have h := mem_ball_iff_norm.mp hz
  linarith [norm_nonneg c]

private theorem log_disk_punctured {c : ℂ} (_hc : c≠0) :
    ball c (‖c‖/2)⊆({0}ᶜ : Set ℂ) := by
  intro z hz he
  subst z
  have h := mem_ball_iff_norm.mp hz
  rw [zero_sub,norm_neg] at h
  linarith [norm_nonneg c]

private theorem lifted_log_holomorphic {γ L : I→ℂ} (t : I) (hn : γ t≠0) :
    DifferentiableOn ℂ (liftedLogRepresentative γ L t) (ball (γ t) (‖γ t‖/2)) := by
  intro z hz
  exact (((differentiableAt_log (log_ratio_slit hn hz)).comp z
    (differentiableAt_id.div_const (γ t))).const_add (L t)).differentiableWithinAt

private theorem lifted_log_exp {γ L : I→ℂ} (t : I) (hn : γ t≠0) (hL : exp (L t)=γ t)
    {z : ℂ} (hz : z∈ball (γ t) (‖γ t‖/2)) : exp (liftedLogRepresentative γ L t z)=z := by
  rw [liftedLogRepresentative,exp_add,hL,exp_log (slitPlane_ne_zero (log_ratio_slit hn hz))]
  field_simp [hn]

private theorem lifted_log_center {γ L : I→ℂ} (t : I) (hn : γ t≠0) :
    liftedLogRepresentative γ L t (γ t)=L t := by simp [liftedLogRepresentative,hn]

private theorem log_eq_of_exp_eq_of_im_sub {a b : ℂ} (he : exp a=exp b)
    (hh : (a-b).im∈Ioo (-Real.pi) Real.pi) : a=b := by
  have he' : exp (a-b)=exp 0 := by rw [exp_sub,he,div_self (exp_ne_zero _),exp_zero]
  have h := exp_inj_of_neg_pi_lt_of_le_pi hh.1 hh.2.le
    (show -Real.pi<(0:ℂ).im by simpa using Real.pi_pos)
    (show (0:ℂ).im≤Real.pi by simpa using Real.pi_pos.le) he'
  exact sub_eq_zero.mp h

private theorem log_germ_unique {z : ℂ} {f g : ℂ→ℂ}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (hfe : ∀ᶠ w in 𝓝 z,exp (f w)=w) (hge : ∀ᶠ w in 𝓝 z,exp (g w)=w)
    (he : f z=g z) : (f : Germ (𝓝 z) ℂ)=(g : Germ (𝓝 z) ℂ) := by
  have hc := continuous_im.continuousAt.comp (hf.sub hg)
  have h0 : (f z-g z).im∈Ioo (-Real.pi) Real.pi := by
    rw [he,sub_self,zero_im]
    exact ⟨by linarith [Real.pi_pos],Real.pi_pos⟩
  apply Germ.coe_eq.mpr
  filter_upwards [hfe,hge,hc.eventually_mem (isOpen_Ioo.mem_nhds h0)] with w hwf hwg hwn
  exact log_eq_of_exp_eq_of_im_sub (hwf.trans hwg.symm) hwn

/-- Math Workspace anchor: h-7d02abd16a61dcee -/
theorem normalized_log_germ_at_one {f : ℂ→ℂ} (hf : ContinuousAt f 1)
    (he : ∀ᶠ w in 𝓝 (1:ℂ), exp (f w)=w) (h0 : f 1=0) :
    (f : Germ (𝓝 (1:ℂ)) ℂ)=(log : Germ (𝓝 (1:ℂ)) ℂ) := by
  have h1 : (1:ℂ)∈slitPlane := by simp
  refine log_germ_unique hf (differentiableAt_log h1).continuousAt he ?_ ?_
  · filter_upwards [isOpen_slitPlane.mem_nhds h1] with w hw
    exact exp_log (slitPlane_ne_zero hw)
  · simp [h0]

/-- Math Workspace anchor: h-7d02abd16a61dcee -/
theorem log_continuation_from_lift {γ L : I→ℂ} (hc : Continuous γ) (hl : Continuous L)
    (hn : ∀ t,γ t≠0) (he : ∀ t,exp (L t)=γ t) :
    IsAnalyticContinuationAlong ({0}ᶜ : Set ℂ) γ
      (liftedLogRepresentative γ L 0 : Germ (𝓝 (γ 0)) ℂ)
      (fun t=>(liftedLogRepresentative γ L t : Germ (𝓝 (γ t)) ℂ)) := by
  refine ⟨hc,fun t _=>hn t,rfl,?_⟩
  intro t
  let B := ball (γ t) (‖γ t‖/2)
  let v := liftedLogRepresentative γ L t
  have hr : 0<‖γ t‖/2 := half_pos (norm_pos_iff.mpr (hn t))
  have htB : γ t∈B := mem_ball_self hr
  have hv : DifferentiableOn ℂ v B := lifted_log_holomorphic t (hn t)
  have hvc := (hv.differentiableAt (isOpen_ball.mem_nhds htB)).continuousAt
  have hnearB : ∀ᶠ s in 𝓝 t,γ s∈B := hc.continuousAt.eventually_mem (isOpen_ball.mem_nhds htB)
  have hct := continuous_im.continuousAt.comp ((hvc.comp hc.continuousAt).sub hl.continuousAt)
  have hcenter : (v (γ t)-L t).im∈Ioo (-Real.pi) Real.pi := by
    rw [show v (γ t)=L t from lifted_log_center t (hn t),sub_self,zero_im]
    exact ⟨by linarith [Real.pi_pos],Real.pi_pos⟩
  have hnear := hnearB.and (hct.eventually_mem (isOpen_Ioo.mem_nhds hcenter))
  obtain ⟨J,hJ,hJo,htJ⟩ := _root_.mem_nhds_iff.mp
    (show {s:I|γ s∈B ∧ (v (γ s)-L s).im∈Ioo (-Real.pi) Real.pi}∈𝓝 t from hnear)
  refine ⟨γ t,‖γ t‖/2,v,J,hr,log_disk_punctured (hn t),hv,hJo,htJ,fun s hs=>(hJ hs).1,?_⟩
  intro s hs
  have hsB := (hJ hs).1
  have hsame : v (γ s)=L s :=
    log_eq_of_exp_eq_of_im_sub ((lifted_log_exp t (hn t) (he t) hsB).trans (he s).symm) (hJ hs).2
  have hss : γ s∈ball (γ s) (‖γ s‖/2) := mem_ball_self (half_pos (norm_pos_iff.mpr (hn s)))
  refine log_germ_unique
    ((lifted_log_holomorphic s (hn s)).differentiableAt (isOpen_ball.mem_nhds hss)).continuousAt
    ((hv.differentiableAt (isOpen_ball.mem_nhds hsB)).continuousAt) ?_ ?_ ?_
  · filter_upwards [isOpen_ball.mem_nhds hss] with z hz
    exact lifted_log_exp s (hn s) (he s) hz
  · filter_upwards [isOpen_ball.mem_nhds hsB] with z hz
    exact lifted_log_exp t (hn t) (he t) hz
  · exact (lifted_log_center s (hn s)).trans hsame.symm

/-- Math Workspace anchor: h-7d02abd16a61dcee -/
theorem log_continuation_all_punctured_paths {γ : I→ℂ} (hc : Continuous γ)
    (hn : ∀ t,γ t≠0) (h₀ : γ 0=1) :
    ∃ G : ∀ t:I,Germ (𝓝 (γ t)) ℂ,
      IsAnalyticContinuationAlong ({0}ᶜ : Set ℂ) γ (log : Germ (𝓝 (γ 0)) ℂ) G := by
  obtain ⟨L,hL,hL0,hLe⟩ := continuous_log_lift_along_path hc hn (l₀:=0) (by simpa using h₀.symm)
  have hcont := log_continuation_from_lift hc hL hn hLe
  have hfun : liftedLogRepresentative γ L 0=log := by
    funext z
    simp [liftedLogRepresentative,h₀,hL0]
  rw [hfun] at hcont
  exact ⟨_,hcont⟩

/-- Math Workspace anchor: h-7d02abd16a61dcee -/
noncomputable def oneTurnLogLift (t : I) : ℂ := 2*(Real.pi:ℂ)*Complex.I*((t:ℝ):ℂ)

private theorem one_log_lift_cont : Continuous oneTurnLogLift := by
  unfold oneTurnLogLift
  fun_prop

private theorem one_log_loop_cont : Continuous (windingRootLoop 1) := by
  unfold windingRootLoop
  fun_prop

private theorem one_log_loop_ne (t : I) : windingRootLoop 1 t≠0 := exp_ne_zero _

private theorem one_log_lift_exp (t : I) : exp (oneTurnLogLift t)=windingRootLoop 1 t := by
  simp [oneTurnLogLift,windingRootLoop,mul_assoc]

private theorem one_log_lift_rep0 : liftedLogRepresentative (windingRootLoop 1) oneTurnLogLift 0=log := by
  funext z
  simp [liftedLogRepresentative,oneTurnLogLift,(winding_root_loop_endpoints 1).1]

/-- Math Workspace anchor: h-7d02abd16a61dcee -/
theorem logarithm_one_turn_actual_continuation :
    IsAnalyticContinuationAlong ({0}ᶜ : Set ℂ) (windingRootLoop 1)
      (log : Germ (𝓝 (windingRootLoop 1 0)) ℂ)
      (fun t=>(liftedLogRepresentative (windingRootLoop 1) oneTurnLogLift t :
        Germ (𝓝 (windingRootLoop 1 t)) ℂ)) := by
  have h := log_continuation_from_lift one_log_loop_cont one_log_lift_cont one_log_loop_ne one_log_lift_exp
  rwa [one_log_lift_rep0] at h

/-- Math Workspace anchor: h-7d02abd16a61dcee -/
theorem logarithm_one_turn_terminal :
    transportComplexGerm (winding_root_loop_endpoints 1).2
      (liftedLogRepresentative (windingRootLoop 1) oneTurnLogLift 1 :
        Germ (𝓝 (windingRootLoop 1 1)) ℂ)=
      ((fun z=>2*(Real.pi:ℂ)*Complex.I+log z) : Germ (𝓝 (1:ℂ)) ℂ) := by
  rw [transportComplexGerm_coe]
  congr 1
  funext z
  simp [liftedLogRepresentative,oneTurnLogLift,(winding_root_loop_endpoints 1).2]

/-- Math Workspace anchor: h-7d02abd16a61dcee -/
theorem no_global_normalized_log_germ :
    ¬ ∃ F : ℂ→ℂ, DifferentiableOn ℂ F ({0}ᶜ : Set ℂ) ∧
      (F : Germ (𝓝 (1:ℂ)) ℂ)=(log : Germ (𝓝 (1:ℂ)) ℂ) := by
  rintro ⟨F,hF,hg⟩
  let γ := windingRootLoop 1
  have h₀ : γ 0=1 := (winding_root_loop_endpoints 1).1
  have h₁ : γ 1=1 := (winding_root_loop_endpoints 1).2
  have hc : IsAnalyticContinuationAlong ({0}ᶜ : Set ℂ) γ
      (log : Germ (𝓝 (γ 0)) ℂ) (fun t=>(F : Germ (𝓝 (γ t)) ℂ)) := by
    refine ⟨one_log_loop_cont,fun t _=>one_log_loop_ne t,?_,?_⟩
    · change (F : Germ (𝓝 (γ 0)) ℂ)=(log : Germ (𝓝 (γ 0)) ℂ)
      rw [h₀]
      exact hg
    · intro t
      have ho : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
      obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp ho (γ t) (one_log_loop_ne t)
      let J := γ ⁻¹' ball (γ t) r
      exact ⟨γ t,r,F,J,hr,hball,hF.mono hball,
        isOpen_ball.preimage one_log_loop_cont,mem_ball_self hr,fun _ h=>h,fun _ _=>rfl⟩
  have h := analytic_continuation_fixed_path_unique hc logarithm_one_turn_actual_continuation
  have h1 := congrFun h 1
  have ht := congrArg (transportComplexGerm h₁) h1
  rw [show h₁=(winding_root_loop_endpoints 1).2 from rfl,transportComplexGerm_coe,logarithm_one_turn_terminal] at ht
  have hval := congrArg (complexGermValue 1) (hg.symm.trans ht)
  simp only [complexGermValue_coe,log_one,add_zero] at hval
  exact (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hval.symm

end MathLibrary.ComplexAnalysis
