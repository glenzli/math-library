-- Candidate Theorem18.1: actual nonnegative closed form realization via its Hilbert form norm.
import MathLibrary.FunctionalAnalysis.UnboundedAdjointOrthogonalRange
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
variable {H V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The actual form is the difference of the complete form inner product and
original-space inner product. A dense injective contractive inclusion models
exactly the textbook closed form norm, even when V is not H-closed. -/
def closedFormValue (J:V →L[ℂ] H) (v u:V):ℂ:=⟪v,u⟫-⟪J v,J u⟫

def closedFormResolvent (J:V →L[ℂ] H):H →L[ℂ] H:=J.comp J.adjoint

theorem closedForm_adjoint_injective (J:V →L[ℂ] H) (hd:DenseRange J) : Function.Injective J.adjoint := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [LinearMap.mem_ker] at hf
  change J.adjoint f=0 at hf
  apply hd.eq_zero_of_inner_left ℂ
  intro v
  rw [←J.adjoint_inner_left v f]
  change ⟪J.adjoint f,v⟫=0
  rw [hf,inner_zero_left]

theorem closedForm_adjoint_dense (J:V →L[ℂ] H) (hi:Function.Injective J) : DenseRange J.adjoint := by
  change Dense (J.adjoint.range:Set V)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [←J.orthogonal_ker,LinearMap.ker_eq_bot.mpr hi,Submodule.bot_orthogonal_eq_top]

theorem closedForm_resolvent_injective (J:V →L[ℂ] H) (hi:Function.Injective J) (hd:DenseRange J) :
    Function.Injective (closedFormResolvent J) := hi.comp (closedForm_adjoint_injective J hd)

theorem closedForm_resolvent_dense (J:V →L[ℂ] H) (hi:Function.Injective J) (hd:DenseRange J) :
    DenseRange (closedFormResolvent J) := hd.comp (closedForm_adjoint_dense J hi) J.continuous

theorem closedForm_resolvent_inner (J:V →L[ℂ] H) (f g:H) :
    ⟪closedFormResolvent J f,g⟫=⟪J.adjoint f,J.adjoint g⟫ ∧
    ⟪J.adjoint f,J.adjoint g⟫=⟪f,closedFormResolvent J g⟫ := by
  exact ⟨(J.adjoint_inner_right (J.adjoint f) g).symm,J.adjoint_inner_left (J.adjoint g) f⟩

theorem closedForm_resolvent_selfadjoint_positive (J:V →L[ℂ] H) :
    IsSelfAdjoint (closedFormResolvent J) ∧ ∀ f:H,0≤(⟪f,closedFormResolvent J f⟫).re := by
  constructor
  · apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    exact (closedForm_resolvent_inner J f g).1.trans (closedForm_resolvent_inner J f g).2
  · intro f
    rw [←(closedForm_resolvent_inner J f f).2]
    have h : (⟪J.adjoint f,J.adjoint f⟫).re=‖J.adjoint f‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
    rw [h]
    positivity

omit [CompleteSpace H] [CompleteSpace V] in
theorem closedFormValue_nonnegative (J:V →L[ℂ] H) (hJ:‖J‖≤1) (u:V) : 0≤(closedFormValue J u u).re := by
  have h1 : (⟪u,u⟫).re=‖u‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  have h2 : (⟪J u,J u⟫).re=‖J u‖^2 := (norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  rw [closedFormValue,Complex.sub_re,h1,h2]
  have hn : ‖J u‖≤‖u‖ := (J.le_opNorm u).trans (by nlinarith [norm_nonneg u])
  nlinarith [norm_nonneg (J u),norm_nonneg u]

theorem closedForm_lift_variational (J:V →L[ℂ] H) (hJ:‖J‖≤1) (f:H) :
    (∀ v:V,⟪v,J.adjoint f⟫=⟪J v,f⟫) ∧ ‖J.adjoint f‖≤‖f‖ ∧
    ∀ u:V,(∀ v:V,⟪v,u⟫=⟪J v,f⟫)→u=J.adjoint f := by
  have hn : ‖J.adjoint‖=‖J‖ := LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint J
  refine ⟨fun _=>J.adjoint_inner_right _ _,?_,?_⟩
  · exact (J.adjoint.le_opNorm f).trans (by rw [hn]; nlinarith [norm_nonneg f])
  · intro u hu
    apply ext_inner_left ℂ
    intro v
    rw [hu,J.adjoint_inner_right]

/-- A real shift with full range is sufficient for a densely-defined symmetric operator. -/
theorem partialSelfadjoint_of_real_shift (A:H →ₗ.[ℂ] H) (hd:Dense (A.domain:Set H))
    (hs:A≤A.adjoint) (hm:Function.Surjective (partialShift A (-1))) : IsSelfAdjoint A := by
  have hker : (LinearMap.ker (partialShift A.adjoint (-1))).map A.adjoint.domain.subtype=⊥ := by
    have h:=unboundedAdjoint_shift_orthogonal_range A hd (-1)
    rw [LinearMap.range_eq_top.mpr hm,Submodule.top_orthogonal_eq_bot] at h
    simpa using h.symm
  apply LinearPMap.isSelfAdjoint_def.mpr
  symm
  apply LinearPMap.eq_of_le_of_domain_eq hs
  apply le_antisymm hs.1
  intro y hy
  let v:A.adjoint.domain:=⟨y,hy⟩
  obtain ⟨x,hx⟩:=hm (partialShift A.adjoint (-1) v)
  let u:A.adjoint.domain:=Submodule.inclusion hs.1 x
  have hu : partialShift A.adjoint (-1) u=partialShift A (-1) x := by
    simp only [partialShift_apply]
    rw [←LinearPMap.apply_comp_inclusion hs x]
    rfl
  have hw : v-u∈LinearMap.ker (partialShift A.adjoint (-1)) := by
    rw [LinearMap.mem_ker,map_sub,hu,hx,sub_self]
  have hw' : (↑(v-u):H)∈(LinearMap.ker (partialShift A.adjoint (-1))).map A.adjoint.domain.subtype:=⟨v-u,hw,rfl⟩
  rw [hker,Submodule.mem_bot] at hw'
  change y-(x:H)=0 at hw'
  rw [sub_eq_zero.mp hw']
  exact x.property

def closedFormOperator (J:V →L[ℂ] H) (hi:Function.Injective J) (hd:DenseRange J) : H →ₗ.[ℂ] H :=
  let T:=closedFormResolvent J
  let E:=LinearEquiv.ofInjective T.toLinearMap (closedForm_resolvent_injective J hi hd)
  ⟨LinearMap.range T.toLinearMap,E.symm.toLinearMap-T.range.subtype⟩

/-- Actual exact graph formula, Riesz form solution, and selfadjointness. -/
theorem closedFormOperator_properties (J:V →L[ℂ] H) (hi:Function.Injective J) (hd:DenseRange J) (hJ:‖J‖≤1) :
    let A:=closedFormOperator J hi hd
    IsSelfAdjoint A ∧
    (∀ x:A.domain,0≤(⟪(x:H),A x⟫).re) ∧
    Dense {u:V | J u∈A.domain} ∧
    (∀ u:V,∀ f:H,(J u,f)∈A.graph ↔ ∀ v:V,closedFormValue J v u=⟪J v,f⟫) ∧
    (∀ x:A.domain,∃ u:V,J u=(x:H)) ∧
    (∀ f:H,∃ x:A.domain,(x:H)=J (J.adjoint f) ∧ A x+(x:H)=f) ∧
    (∀ x:A.domain,closedFormResolvent J (A x+(x:H))=(x:H)) := by
  let T:=closedFormResolvent J
  let E:=LinearEquiv.ofInjective T.toLinearMap (closedForm_resolvent_injective J hi hd)
  let A:=closedFormOperator J hi hd
  have he (f:H) : (E f:H)=T f:=rfl
  have hA (f:H) : A (E f)=f-T f := by
    change E.symm (E f)-(E f:H)=f-T f
    rw [E.symm_apply_apply,he]
  have hAd : Dense (A.domain:Set H) := closedForm_resolvent_dense J hi hd
  have hf : A.IsFormalAdjoint A := by
    intro x y
    obtain ⟨f,rfl⟩:=E.surjective x
    obtain ⟨g,rfl⟩:=E.surjective y
    change ⟪A (E f),(E g:H)⟫=⟪(E f:H),A (E g)⟫
    rw [hA,hA,he,he,inner_sub_left,inner_sub_right]
    have hh := (closedForm_resolvent_inner J f g).1.trans (closedForm_resolvent_inner J f g).2
    exact congrArg (fun z:ℂ=>z-⟪T f,T g⟫) hh.symm
  have hs:A≤A.adjoint:=LinearPMap.IsFormalAdjoint.le_adjoint hAd hf
  have hm:Function.Surjective (partialShift A (-1)) := by
    intro f
    refine ⟨E f,?_⟩
    rw [partialShift_apply,hA,he,neg_smul,one_smul]
    abel
  have hself := partialSelfadjoint_of_real_shift A hAd hs hm
  refine ⟨hself,?_,?_,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨f,rfl⟩:=E.surjective x
    change 0≤(⟪(E f:H),A (E f)⟫).re
    rw [hA,he,inner_sub_right,Complex.sub_re]
    have h:= (closedForm_resolvent_inner J f f).1
    change ⟪T f,f⟫=⟪J.adjoint f,J.adjoint f⟫ at h
    rw [h]
    have h1 : (⟪J.adjoint f,J.adjoint f⟫).re=‖J.adjoint f‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
    have h2 : (⟪T f,T f⟫).re=‖T f‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
    rw [h1,h2]
    have hn : ‖T f‖≤‖J.adjoint f‖ := by
      change ‖J (J.adjoint f)‖≤‖J.adjoint f‖
      exact (J.le_opNorm (J.adjoint f)).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ (norm_nonneg (J.adjoint f)))
    nlinarith [norm_nonneg (T f),norm_nonneg (J.adjoint f)]
  · have hset : {u:V|J u∈A.domain}=Set.range J.adjoint := by
      ext u
      constructor
      · intro hu
        change ∃ f:H,T f=J u at hu
        obtain ⟨f,hf⟩:=hu
        exact ⟨f,hi hf⟩
      · rintro ⟨f,rfl⟩
        exact ⟨f,rfl⟩
    rw [hset]
    exact closedForm_adjoint_dense J hi
  · intro u f
    constructor
    · intro hg
      obtain ⟨x,hx,hfx⟩:=A.mem_graph_iff.mp hg
      obtain ⟨g,rfl⟩:=E.surjective x
      change T g=J u at hx
      have hu : J.adjoint g=u := hi hx
      rw [hA] at hfx
      intro v
      rw [closedFormValue,←hu,J.adjoint_inner_right,←inner_sub_right]
      exact congrArg (fun h:H=>⟪J v,h⟫) hfx
    · intro h
      have hu : u=J.adjoint (f+J u) := by
        apply ext_inner_left ℂ
        intro v
        rw [J.adjoint_inner_right,inner_add_right]
        have hh:=h v
        rw [closedFormValue,sub_eq_iff_eq_add] at hh
        exact hh
      have heq : T (f+J u)=J u := congrArg J hu.symm
      exact A.mem_graph_iff.mpr ⟨E (f+J u),heq,by rw [hA,heq,add_sub_cancel_right]⟩
  · intro x
    obtain ⟨f,rfl⟩:=E.surjective x
    exact ⟨J.adjoint f,rfl⟩
  · intro f
    exact ⟨E f,rfl,by rw [hA,he,sub_add_cancel]⟩
  · intro x
    obtain ⟨f,rfl⟩:=E.surjective x
    change T (A (E f)+(E f:H))=(E f:H)
    rw [hA,he,sub_add_cancel]

/-- Any operator realizing the same form graph with domain in V is equal to the constructed one. -/
theorem closedFormOperator_unique (J:V →L[ℂ] H) (hi:Function.Injective J) (hd:DenseRange J) (hJ:‖J‖≤1)
    (B:H →ₗ.[ℂ] H) (hdom:∀ x:B.domain,∃ u:V,J u=(x:H))
    (hB:∀ (u:V) (f:H),(J u,f)∈B.graph ↔ ∀ v:V,closedFormValue J v u=⟪J v,f⟫) :
    B=closedFormOperator J hi hd := by
  let A:=closedFormOperator J hi hd
  have h:=closedFormOperator_properties J hi hd hJ
  have hA:=h.2.2.2.1
  have hAdom:=h.2.2.2.2.1
  apply LinearPMap.eq_of_eq_graph
  ext p
  constructor
  · intro hp
    obtain ⟨x,hx,hfx⟩:=B.mem_graph_iff.mp hp
    obtain ⟨u,hu⟩:=hdom x
    have hpair:(J u,B x)∈B.graph:=B.mem_graph_iff.mpr ⟨x,hu.symm,rfl⟩
    have hp' : (J u,B x)∈A.graph:=(hA u (B x)).mpr ((hB u (B x)).mp hpair)
    have he:(J u,B x)=p:=Prod.ext (hu.trans hx) hfx
    rwa [he] at hp'
  · intro hp
    obtain ⟨x,hx,hfx⟩:=A.mem_graph_iff.mp hp
    obtain ⟨u,hu⟩:=hAdom x
    have hpair:(J u,A x)∈A.graph:=A.mem_graph_iff.mpr ⟨x,hu.symm,rfl⟩
    have hp' : (J u,A x)∈B.graph:=(hB u (A x)).mpr ((hA u (A x)).mp hpair)
    have he:(J u,A x)=p:=Prod.ext (hu.trans hx) hfx
    rwa [he] at hp'
end MathLibrary.FunctionalAnalysis
