import MathLibrary.ComplexAnalysis.AnalyticContinuationHomotopy
import MathLibrary.ComplexAnalysis.SimplyConnectedAndBiholomorphic

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter
open scoped Topology unitInterval

private noncomputable def pathAsComplex {U : Set ℂ} {a b : U} (p : Path a b) (t : I) : ℂ := p t

private theorem pathAsComplex_source {U : Set ℂ} {a b : U} (p : Path a b) :
    pathAsComplex p 0=(a:ℂ) := congrArg Subtype.val p.source

private theorem pathAsComplex_target {U : Set ℂ} {a b : U} (p : Path a b) :
    pathAsComplex p 1=(b:ℂ) := congrArg Subtype.val p.target

private theorem pathAsComplex_cont {U : Set ℂ} {a b : U} (p : Path a b) :
    Continuous (pathAsComplex p) := continuous_subtype_val.comp p.continuous

private theorem transport_trans {x y z : ℂ} (h : x=y) (k : y=z) (g : Germ (𝓝 x) ℂ) :
    transportComplexGerm k (transportComplexGerm h g)=transportComplexGerm (h.trans k) g := by
  subst y; subst z; rfl

private theorem transport_same_family {γ : I→ℂ} (G : ∀ t:I,Germ (𝓝 (γ t)) ℂ)
    {s t : I} {x : ℂ} (hst : s=t) (hs : γ s=x) (ht : γ t=x) :
    transportComplexGerm hs (G s)=transportComplexGerm ht (G t) := by
  subst t; rfl

/-- Math Workspace anchor: h-fbba687e0995350a -/
def GermPathContinuation {U : Set ℂ} {a b : U} (p : Path a b)
    (g₀ : Germ (𝓝 (a:ℂ)) ℂ) (g₁ : Germ (𝓝 (b:ℂ)) ℂ) : Prop :=
  ∃ G : ∀ t:I,Germ (𝓝 (pathAsComplex p t)) ℂ,
    IsAnalyticContinuationAlong U (pathAsComplex p) (G 0) G ∧
    transportComplexGerm (pathAsComplex_source p) (G 0)=g₀ ∧
    transportComplexGerm (pathAsComplex_target p) (G 1)=g₁

private theorem continuation_pullback {U : Set ℂ} {γ η : I→ℂ}
    {G : ∀ t:I,Germ (𝓝 (γ t)) ℂ} {g₀ : Germ (𝓝 (γ 0)) ℂ}
    (hG : IsAnalyticContinuationAlong U γ g₀ G)
    (ρ : I→I) (hc : Continuous ρ) (he : ∀ t,γ (ρ t)=η t) :
    IsAnalyticContinuationAlong U η (transportComplexGerm (he 0) (G (ρ 0)))
      (fun t=>transportComplexGerm (he t) (G (ρ t))) := by
  have hη : γ∘ρ=η := funext he
  refine ⟨hη ▸ hG.1.comp hc,fun t _=>he t ▸ hG.2.1 (mem_univ (ρ t)),rfl,?_⟩
  intro t
  obtain ⟨c,r,f,J,hr,hU,hf,hJo,htJ,hmap,hrep⟩ := hG.2.2.2 (ρ t)
  refine ⟨c,r,f,ρ⁻¹'J,hr,hU,hf,hJo.preimage hc,htJ,?_,?_⟩
  · intro s hs
    rw [←he s]
    exact hmap hs
  · intro s hs
    change transportComplexGerm (he s) (G (ρ s))=(f : Germ (𝓝 (η s)) ℂ)
    rw [hrep (ρ s) hs,transportComplexGerm_coe]

private noncomputable def firstHalf (t : I) : I :=
  ⟨(t:ℝ)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
private noncomputable def secondHalf (t : I) : I :=
  ⟨((t:ℝ)+1)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩

private theorem firstHalf_cont : Continuous firstHalf := by unfold firstHalf; fun_prop
private theorem secondHalf_cont : Continuous secondHalf := by unfold secondHalf; fun_prop
private theorem firstHalf_zero : firstHalf 0=0 := by apply Subtype.ext; norm_num [firstHalf]
private theorem secondHalf_one : secondHalf 1=1 := by apply Subtype.ext; norm_num [secondHalf]
private theorem half_common : firstHalf 1=secondHalf 0 := by apply Subtype.ext; norm_num [firstHalf,secondHalf]

private theorem trans_firstHalf {U : Set ℂ} {a b c : U} (p : Path a b) (q : Path b c) (t : I) :
    pathAsComplex (p.trans q) (firstHalf t)=pathAsComplex p t := by
  apply congrArg Subtype.val
  rw [Path.trans_apply,dif_pos (show (firstHalf t:ℝ)≤1/2 by change (t:ℝ)/2≤1/2; linarith [t.property.2])]
  congr 1
  apply Subtype.ext
  change 2*((t:ℝ)/2)=t
  ring

private theorem trans_secondHalf {U : Set ℂ} {a b c : U} (p : Path a b) (q : Path b c) (t : I) :
    pathAsComplex (p.trans q) (secondHalf t)=pathAsComplex q t := by
  apply congrArg Subtype.val
  rw [Path.trans_apply]
  split_ifs with h
  · have ht : t=0 := by
      apply Subtype.ext
      change ((t:ℝ)+1)/2≤1/2 at h
      change (t:ℝ)=0
      linarith [t.property.1]
    subst t
    rw [show (⟨2*(secondHalf 0:ℝ),_⟩:I)=1 by apply Subtype.ext; norm_num [secondHalf]]
    simp
  · congr 1
    apply Subtype.ext
    change 2*(((t:ℝ)+1)/2)-1=t
    ring

/-- Math Workspace anchor: h-fbba687e0995350a -/
theorem germ_path_endpoint_unique {U : Set ℂ} {a b : U} {p : Path a b}
    {g₀ : Germ (𝓝 (a:ℂ)) ℂ} {g h : Germ (𝓝 (b:ℂ)) ℂ}
    (hg : GermPathContinuation p g₀ g) (hh : GermPathContinuation p g₀ h) : g=h := by
  obtain ⟨G,hG,hG0,hG1⟩ := hg
  obtain ⟨H,hH,hH0,hH1⟩ := hh
  have h0 : G 0=H 0 := by
    have he := congrArg (transportComplexGerm (pathAsComplex_source p).symm) (hG0.trans hH0.symm)
    simpa only [transportComplexGerm_cancel] using he
  have h := analytic_continuation_fixed_path_unique hG (h0.symm ▸ hH)
  exact hG1.symm.trans ((congrArg (fun G : ∀ t:I,Germ (𝓝 (pathAsComplex p t)) ℂ=>
    transportComplexGerm (pathAsComplex_target p) (G 1)) h).trans hH1)

/-- Math Workspace anchor: h-fbba687e0995350a -/
theorem germ_path_split {U : Set ℂ} {a b c : U} {p : Path a b} {q : Path b c}
    {g₀ : Germ (𝓝 (a:ℂ)) ℂ} {g₁ : Germ (𝓝 (c:ℂ)) ℂ}
    (h : GermPathContinuation (p.trans q) g₀ g₁) :
    ∃ g : Germ (𝓝 (b:ℂ)) ℂ,GermPathContinuation p g₀ g ∧ GermPathContinuation q g g₁ := by
  obtain ⟨G,hG,h0,h1⟩ := h
  let ep := trans_firstHalf p q
  let eq := trans_secondHalf p q
  let GP := fun t:I=>transportComplexGerm (ep t) (G (firstHalf t))
  let GQ := fun t:I=>transportComplexGerm (eq t) (G (secondHalf t))
  let g := transportComplexGerm (pathAsComplex_target p) (GP 1)
  have hp := continuation_pullback hG firstHalf firstHalf_cont ep
  have hq := continuation_pullback hG secondHalf secondHalf_cont eq
  refine ⟨g,⟨GP,hp,?_,rfl⟩,⟨GQ,hq,?_,?_⟩⟩
  · change transportComplexGerm (pathAsComplex_source p)
      (transportComplexGerm (ep 0) (G (firstHalf 0)))=g₀
    rw [transport_trans]
    exact (transport_same_family G firstHalf_zero _ _).trans h0
  · change transportComplexGerm (pathAsComplex_source q)
      (transportComplexGerm (eq 0) (G (secondHalf 0)))=
        transportComplexGerm (pathAsComplex_target p) (transportComplexGerm (ep 1) (G (firstHalf 1)))
    rw [transport_trans,transport_trans]
    exact transport_same_family G half_common.symm _ _
  · change transportComplexGerm (pathAsComplex_target q)
      (transportComplexGerm (eq 1) (G (secondHalf 1)))=g₁
    rw [transport_trans]
    exact (transport_same_family G secondHalf_one _ _).trans h1

/-- Math Workspace anchor: h-fbba687e0995350a -/
theorem germ_path_reverse {U : Set ℂ} {a b : U} {p : Path a b}
    {g₀ : Germ (𝓝 (a:ℂ)) ℂ} {g₁ : Germ (𝓝 (b:ℂ)) ℂ}
    (h : GermPathContinuation p g₀ g₁) : GermPathContinuation p.symm g₁ g₀ := by
  obtain ⟨G,hG,h0,h1⟩ := h
  let ρ := unitInterval.symm
  have he (t : I) : pathAsComplex p (ρ t)=pathAsComplex p.symm t := rfl
  let H := fun t:I=>transportComplexGerm (he t) (G (ρ t))
  refine ⟨H,continuation_pullback hG ρ unitInterval.continuous_symm he,?_,?_⟩
  · change transportComplexGerm (pathAsComplex_source p.symm)
      (transportComplexGerm (he 0) (G (ρ 0)))=g₁
    rw [transport_trans]
    exact (transport_same_family G (by simp [ρ] : ρ 0=1) _ _).trans h1
  · change transportComplexGerm (pathAsComplex_target p.symm)
      (transportComplexGerm (he 1) (G (ρ 1)))=g₀
    rw [transport_trans]
    exact (transport_same_family G (by simp [ρ] : ρ 1=0) _ _).trans h0

private theorem germ_path_holomorphic_function {U V : Set ℂ} {a b : U} {p : Path a b}
    {f : ℂ→ℂ} (hVo : IsOpen V) (hVU : V⊆U) (hf : DifferentiableOn ℂ f V)
    (hp : ∀ t, pathAsComplex p t∈V) :
    GermPathContinuation p (f : Germ (𝓝 (a:ℂ)) ℂ) (f : Germ (𝓝 (b:ℂ)) ℂ) := by
  let G := fun t:I=>(f : Germ (𝓝 (pathAsComplex p t)) ℂ)
  refine ⟨G,⟨pathAsComplex_cont p,fun t _=>(p t).property,rfl,?_⟩,?_,?_⟩
  · intro t
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hVo (pathAsComplex p t) (hp t)
    let J := pathAsComplex p ⁻¹' ball (pathAsComplex p t) r
    exact ⟨pathAsComplex p t,r,f,J,hr,hball.trans hVU,hf.mono hball,
      isOpen_ball.preimage (pathAsComplex_cont p),mem_ball_self hr,fun _ hs=>hs,fun _ _=>rfl⟩
  · exact transportComplexGerm_coe _ _
  · exact transportComplexGerm_coe _ _

private theorem germ_path_refl {U : Set ℂ} {a : U} {g : Germ (𝓝 (a:ℂ)) ℂ}
    (hg : IsHolomorphicGermAt U a g) : GermPathContinuation (Path.refl a) g g := by
  obtain ⟨V,f,hVo,ha,hVU,hf,he⟩ := hg
  rw [he]
  exact germ_path_holomorphic_function hVo hVU hf (fun _=>ha)

private theorem germ_path_end_holomorphic {U : Set ℂ} {a b : U} {p : Path a b}
    {g₀ : Germ (𝓝 (a:ℂ)) ℂ} {g : Germ (𝓝 (b:ℂ)) ℂ}
    (h : GermPathContinuation p g₀ g) : IsHolomorphicGermAt U b g := by
  obtain ⟨G,hG,_,hEnd⟩ := h
  obtain ⟨V,f,hVo,hb,hVU,hf,hrep⟩ := continuation_germs_holomorphic hG 1
  refine ⟨V,f,hVo,?_,hVU,hf,?_⟩
  · rwa [←pathAsComplex_target p]
  · rw [←hEnd,hrep,transportComplexGerm_coe]

/-- Math Workspace anchor: h-fbba687e0995350a -/
theorem loop_return_implies_path_independent {U : Set ℂ} {a : U}
    {g₀ : Germ (𝓝 (a:ℂ)) ℂ}
    (hall : ∀ (b : U) (p : Path a b),∃ g,GermPathContinuation p g₀ g)
    (hloop : ∀ (p : Path a a) g,GermPathContinuation p g₀ g→g=g₀)
    {b : U} {p q : Path a b} {g h : Germ (𝓝 (b:ℂ)) ℂ}
    (hg : GermPathContinuation p g₀ g) (hh : GermPathContinuation q g₀ h) : g=h := by
  obtain ⟨e,he⟩ := hall a (p.trans q.symm)
  have he0 := hloop _ _ he
  rw [he0] at he
  obtain ⟨m,hp,hq⟩ := germ_path_split he
  have hqr := germ_path_reverse hq
  rw [Path.symm_symm] at hqr
  exact (germ_path_endpoint_unique hg hp).trans (germ_path_endpoint_unique hqr hh)

private theorem local_path_in_ball {U : Set ℂ} {b w : U} {c : ℂ} {r : ℝ}
    (hb : (b:ℂ)∈ball c r) (hw : (w:ℂ)∈ball c r) (hBU : ball c r⊆U) :
    ∃ q : Path b w,∀ t, pathAsComplex q t∈ball c r := by
  have hconn := (convex_ball c r).isPathConnected ⟨b,hb⟩
  have hj := hconn.joinedIn (b:ℂ) hb (w:ℂ) hw
  let p := hj.somePath
  refine ⟨{ toFun := fun t=>⟨p t,hBU (hj.somePath_mem t)⟩
            continuous_toFun := p.continuous.subtype_mk _
            source' := Subtype.ext p.source
            target' := Subtype.ext p.target },fun t=>hj.somePath_mem t⟩

/-- Math Workspace anchor: h-fbba687e0995350a -/
theorem analytic_monodromy_global_iff {U : Set ℂ} (hU : IsOpen U) (hconn : IsConnected U)
    (a : U) (g₀ : Germ (𝓝 (a:ℂ)) ℂ) (_hg₀ : IsHolomorphicGermAt U a g₀)
    (hall : ∀ (b : U) (p : Path a b),∃ g,GermPathContinuation p g₀ g) :
    (∃ F : ℂ→ℂ,DifferentiableOn ℂ F U ∧ (F : Germ (𝓝 (a:ℂ)) ℂ)=g₀) ↔
    (∀ (p : Path a a) g,GermPathContinuation p g₀ g→g=g₀) := by
  classical
  constructor
  · rintro ⟨F,hF,hgF⟩ p g hg
    have h := germ_path_holomorphic_function (p:=p) hU subset_rfl hF (fun t=>(p t).property)
    rw [hgF] at h
    exact germ_path_endpoint_unique hg h
  · intro hloop
    letI : PathConnectedSpace U :=
      isPathConnected_iff_pathConnectedSpace.mp (hU.isConnected_iff_isPathConnected.mp hconn)
    let P : ∀ b:U,Path a b := fun b=>PathConnectedSpace.somePath a b
    choose g hg using fun b:U=>hall b (P b)
    have hga : g a=g₀ := hloop _ _ (hg a)
    let F : ℂ→ℂ := fun z=>if hz : z∈U then complexGermValue z (g ⟨z,hz⟩) else 0
    have hF (b : U) : F b=complexGermValue b (g b) := by simp [F]
    have hlocal (b : U) :
        ∃ r>0,∃ f : ℂ→ℂ, ball (b:ℂ) r⊆U ∧ DifferentiableOn ℂ f (ball (b:ℂ) r) ∧
          (f : Germ (𝓝 (b:ℂ)) ℂ)=g b ∧ EqOn F f (ball (b:ℂ) r) := by
      obtain ⟨V,f,hVo,hbV,hVU,hf,hrep⟩ := germ_path_end_holomorphic (hg b)
      obtain ⟨r,hr,hBV⟩ := Metric.isOpen_iff.mp hVo (b:ℂ) hbV
      have hBU := hBV.trans hVU
      have hfb := hf.mono hBV
      refine ⟨r,hr,f,hBU,hfb,hrep.symm,?_⟩
      intro z hz
      let w : U := ⟨z,hBU hz⟩
      obtain ⟨q,hq⟩ := local_path_in_ball (b:=b) (w:=w) (mem_ball_self hr) hz hBU
      obtain ⟨e,he⟩ := hall w ((P b).trans q)
      obtain ⟨m,hm,hqm⟩ := germ_path_split he
      have hm' := germ_path_endpoint_unique hm (hg b)
      rw [hm'] at hqm
      have hqf := germ_path_holomorphic_function isOpen_ball hBU hfb hq
      rw [←hrep] at hqf
      have heq : e=(f : Germ (𝓝 (w:ℂ)) ℂ) := germ_path_endpoint_unique hqm hqf
      have heW : e=g w := loop_return_implies_path_independent hall hloop he (hg w)
      have hgW : g w=(f : Germ (𝓝 (w:ℂ)) ℂ) := heW.symm.trans heq
      rw [show z=(w:ℂ) from rfl,hF,hgW,complexGermValue_coe]
    refine ⟨F,?_,?_⟩
    · intro z hz
      obtain ⟨r,hr,f,_,hf,_,he⟩ := hlocal ⟨z,hz⟩
      have hd := (hf.differentiableAt (ball_mem_nhds z hr))
      have heq : F=ᶠ[𝓝 z] f := by
        filter_upwards [ball_mem_nhds z hr] with w hw
        exact he hw
      exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt
    · obtain ⟨r,hr,f,_,_,hfg,he⟩ := hlocal a
      have heq : (F : Germ (𝓝 (a:ℂ)) ℂ)=(f : Germ (𝓝 (a:ℂ)) ℂ) := by
        apply Germ.coe_eq.mpr
        filter_upwards [ball_mem_nhds (a:ℂ) hr] with z hz
        exact he hz
      exact heq.trans (hfg.trans hga)

/-- Math Workspace anchor: h-fbba687e0995350a -/
theorem analytic_monodromy_global_unique {U : Set ℂ} (hU : IsOpen U) (hconn : IsConnected U)
    (a : U) {F H : ℂ→ℂ} (hF : DifferentiableOn ℂ F U) (hH : DifferentiableOn ℂ H U)
    (he : (F : Germ (𝓝 (a:ℂ)) ℂ)=(H : Germ (𝓝 (a:ℂ)) ℂ)) : EqOn F H U :=
  (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hH.analyticOnNhd hU)
    hconn.isPreconnected a.property (Germ.coe_eq.mp he)

/-- Math Workspace anchor: h-fbba687e0995350a -/
theorem analytic_monodromy_simply_connected {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsConnected U) (hs : IsSimplyConnected U)
    (a : U) (g₀ : Germ (𝓝 (a:ℂ)) ℂ) (hg₀ : IsHolomorphicGermAt U a g₀)
    (hall : ∀ (b : U) (p : Path a b),∃ g,GermPathContinuation p g₀ g) :
    ∃ F : ℂ→ℂ,DifferentiableOn ℂ F U ∧ (F : Germ (𝓝 (a:ℂ)) ℂ)=g₀ := by
  classical
  letI : SimplyConnectedSpace U := hs.simplyConnectedSpace
  apply (analytic_monodromy_global_iff hU hconn a g₀ hg₀ hall).mpr
  intro p g hg
  obtain ⟨D⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl a)
  let H : I×I→ℂ := fun st=>(D st:ℂ)
  have hH : Continuous H := continuous_subtype_val.comp D.continuous
  have ha (s : I) : H (s,0)=(a:ℂ) := congrArg Subtype.val (D.source s)
  have hb (s : I) : H (s,1)=(a:ℂ) := congrArg Subtype.val (D.target s)
  choose e he using fun s : I=>hall a (D.eval s)
  choose G hG hG0 hG1 using he
  have hc (s : I) : IsAnalyticContinuationAlong U (fun t=>H (s,t))
      (transportComplexGerm (ha s).symm g₀) (G s) := by
    have hstart : transportComplexGerm (ha s) (G s 0)=g₀ := hG0 s
    have h0 := congrArg (transportComplexGerm (ha s).symm) hstart
    have h' : G s 0=transportComplexGerm (ha s).symm g₀ := by
      simpa only [transportComplexGerm_cancel] using h0
    exact h' ▸ hG s
  have hend := analytic_continuation_fixed_endpoint_homotopy hH ha hb hc 0 1
  have heq : e 0=e 1 := (hG1 0).symm.trans (hend.trans (hG1 1))
  have he (s : I) : GermPathContinuation (D.eval s) g₀ (e s) := ⟨G s,hG s,hG0 s,hG1 s⟩
  have he0 : GermPathContinuation p g₀ (e 0) := by
    simpa only [Path.Homotopy.eval_zero] using he 0
  have he1 : GermPathContinuation (Path.refl a) g₀ (e 1) := by
    simpa only [Path.Homotopy.eval_one] using he 1
  exact (germ_path_endpoint_unique hg he0).trans (heq.trans (germ_path_endpoint_unique he1 (germ_path_refl hg₀)))

end MathLibrary.ComplexAnalysis
