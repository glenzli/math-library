-- Candidate Ex18.2: semibounded closed form, real shift, coercive variational inverse.
import MathLibrary.FunctionalAnalysis.ClosedFormRepresentation

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
variable {H V:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- Any real shift with full range suffices for a densely-defined symmetric operator. -/
theorem partialSelfadjoint_of_real_shift_parameter (A:H →ₗ.[ℂ] H) (hd:Dense (A.domain:Set H))
    (hs:A≤A.adjoint) (r:ℝ) (hm:Function.Surjective (partialShift A (r:ℂ))) : IsSelfAdjoint A := by
  have hker : (LinearMap.ker (partialShift A.adjoint (r:ℂ))).map A.adjoint.domain.subtype=⊥ := by
    have h:=unboundedAdjoint_shift_orthogonal_range A hd (r:ℂ)
    rw [LinearMap.range_eq_top.mpr hm,Submodule.top_orthogonal_eq_bot] at h
    simpa using h.symm
  apply LinearPMap.isSelfAdjoint_def.mpr
  symm
  apply LinearPMap.eq_of_le_of_domain_eq hs
  apply le_antisymm hs.1
  intro y hy
  let v:A.adjoint.domain:=⟨y,hy⟩
  obtain ⟨x,hx⟩:=hm (partialShift A.adjoint (r:ℂ) v)
  let u:A.adjoint.domain:=Submodule.inclusion hs.1 x
  have hu : partialShift A.adjoint (r:ℂ) u=partialShift A (r:ℂ) x := by
    simp only [partialShift_apply]
    rw [←LinearPMap.apply_comp_inclusion hs x]
    rfl
  have hw : v-u∈LinearMap.ker (partialShift A.adjoint (r:ℂ)) := by
    rw [LinearMap.mem_ker,map_sub,hu,hx,sub_self]
  have hw' : (↑(v-u):H)∈(LinearMap.ker (partialShift A.adjoint (r:ℂ))).map A.adjoint.domain.subtype:=⟨v-u,hw,rfl⟩
  rw [hker,Submodule.mem_bot] at hw'
  change y-(x:H)=0 at hw'
  rw [sub_eq_zero.mp hw']
  exact x.property

omit [CompleteSpace H] [CompleteSpace V] in
def semiboundedFormValue (J:V →L[ℂ] H) (c:ℝ) (v u:V):ℂ:=closedFormValue J v u-(c:ℂ)*⟪J v,J u⟫

def semiboundedFormOperator (J:V →L[ℂ] H) (hi:Function.Injective J) (hd:DenseRange J) (c:ℝ) : H →ₗ.[ℂ] H :=
  let B:=closedFormOperator J hi hd
  ⟨B.domain,B.toFun-(c:ℂ) • B.domain.subtype⟩

theorem semiboundedFormOperator_properties (J:V →L[ℂ] H) (hi:Function.Injective J) (hd:DenseRange J)
    (hJ:‖J‖≤1) (c:ℝ) :
    let A:=semiboundedFormOperator J hi hd c
    let B:=closedFormOperator J hi hd
    IsSelfAdjoint A ∧ A.domain=B.domain ∧
    (∀ x:A.domain,-c*‖(x:H)‖^2≤(⟪(x:H),A x⟫).re) ∧
    (∀ u:V,∀ f:H,(J u,f)∈A.graph ↔ ∀ v:V,semiboundedFormValue J c v u=⟪J v,f⟫) ∧
    (∀ x:A.domain,∃ u:V,J u=(x:H)) := by
  let B:=closedFormOperator J hi hd
  let A:=semiboundedFormOperator J hi hd c
  have h:=closedFormOperator_properties J hi hd hJ
  have hB:=h.1
  have hBd:Dense (B.domain:Set H):=hB.dense_domain
  have hdom:A.domain=B.domain:=rfl
  have hA (x:A.domain):A x=B x-(c:ℂ) • (x:H):=rfl
  have hb : B.IsFormalAdjoint B := by
    have hb:=LinearPMap.adjoint_isFormalAdjoint hBd
    rw [LinearPMap.isSelfAdjoint_def.mp hB] at hb
    exact hb
  have hf:A.IsFormalAdjoint A := by
    intro x y
    have hxy:=hb x y
    rw [hA,hA,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,starRingEnd_apply,Complex.star_def,Complex.conj_ofReal,hxy]
  have hs:A≤A.adjoint:=LinearPMap.IsFormalAdjoint.le_adjoint hBd hf
  have hm : Function.Surjective (partialShift A ((-(c+1):ℝ):ℂ)) := by
    intro f
    obtain ⟨x,hx,hfx⟩:=h.2.2.2.2.2.1 f
    refine ⟨x,?_⟩
    rw [partialShift_apply,hA,Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_one,neg_smul,add_smul,one_smul]
    calc
      _=B x+(x:H):=by abel
      _=f:=hfx
  refine ⟨partialSelfadjoint_of_real_shift_parameter A hBd hs (-(c+1)) hm,rfl,?_,?_,h.2.2.2.2.1⟩
  · intro x
    have hb:=h.2.1 x
    rw [hA,inner_sub_right,inner_smul_right,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have hdiag:(⟪(x:H),(x:H)⟫).re=‖(x:H)‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
    rw [hdiag]
    linarith
  · intro u f
    have hgraph:=h.2.2.2.1 u (f+(c:ℂ) • J u)
    constructor
    · intro hg
      obtain ⟨x,hx,hfx⟩:=A.mem_graph_iff.mp hg
      have hbg : (J u,f+(c:ℂ) • J u)∈B.graph := by
        refine B.mem_graph_iff.mpr ⟨x,hx,?_⟩
        rw [hA,hx,sub_eq_iff_eq_add] at hfx
        exact hfx
      have hq:=hgraph.mp hbg
      intro v
      rw [semiboundedFormValue,hq v,inner_add_right,inner_smul_right,add_sub_cancel_right]
    · intro hq
      have hbg : (J u,f+(c:ℂ) • J u)∈B.graph := by
        apply hgraph.mpr
        intro v
        have hh:=hq v
        rw [semiboundedFormValue,sub_eq_iff_eq_add] at hh
        rw [inner_add_right,inner_smul_right]
        exact hh
      obtain ⟨x,hx,hfx⟩:=B.mem_graph_iff.mp hbg
      refine A.mem_graph_iff.mpr ⟨x,hx,?_⟩
      rw [hA,hfx,hx,add_sub_cancel_right]

/-- Bounded positive coercive operator on the actual complete form space. -/
def formShiftOperator (J:V →L[ℂ] H) (δ:ℝ):V →L[ℂ] V:=
  1+((δ-1:ℝ):ℂ) • J.adjoint.comp J

theorem formShift_variational (J:V →L[ℂ] H) (δ:ℝ) (v u:V) :
    ⟪v,formShiftOperator J δ u⟫=closedFormValue J v u+(δ:ℂ)*⟪J v,J u⟫ := by
  change ⟪v,u+((δ-1:ℝ):ℂ) • J.adjoint (J u)⟫=_
  rw [inner_add_right,inner_smul_right,J.adjoint_inner_right,closedFormValue,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem formShift_quadratic_bounds (J:V →L[ℂ] H) (hJ:‖J‖≤1) (δ:ℝ) (u:V) :
    min 1 δ*‖u‖^2≤(⟪u,formShiftOperator J δ u⟫).re ∧
      (⟪u,formShiftOperator J δ u⟫).re≤max 1 δ*‖u‖^2 := by
  have hn : ‖J u‖≤‖u‖ := (J.le_opNorm u).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ (norm_nonneg u))
  have hsq:‖J u‖^2≤‖u‖^2:=pow_le_pow_left₀ (norm_nonneg _) hn _
  have h1:(⟪u,u⟫).re=‖u‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  have h2:(⟪J u,J u⟫).re=‖J u‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
  rw [formShift_variational,closedFormValue,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,h1,h2]
  by_cases h:δ≤1
  · rw [min_eq_right h,max_eq_left h]
    constructor <;> nlinarith [sq_nonneg ‖J u‖,sq_nonneg ‖u‖]
  · have hh : 1≤δ:=le_of_lt (lt_of_not_ge h)
    rw [min_eq_left hh,max_eq_right hh]
    constructor <;> nlinarith [sq_nonneg ‖J u‖,sq_nonneg ‖u‖]

theorem formShift_bijective (J:V →L[ℂ] H) (hJ:‖J‖≤1) (δ:ℝ) (hδ:0<δ) :
    Function.Bijective (formShiftOperator J δ) := by
  let Q:=formShiftOperator J δ
  let k:=min 1 δ
  have hk:0<k:=lt_min (by norm_num) hδ
  have hlow (u:V):k*‖u‖≤‖Q u‖ := by
    by_cases h0:u=0
    · simp [h0]
    · have hn:0<‖u‖:=norm_pos_iff.mpr h0
      apply (mul_le_mul_iff_left₀ hn).mp
      calc
        k*‖u‖*‖u‖≤(⟪u,Q u⟫).re:=by rw [mul_assoc,←pow_two]; exact (formShift_quadratic_bounds J hJ δ u).1
        _≤‖⟪u,Q u⟫‖:=Complex.re_le_norm _
        _≤‖Q u‖*‖u‖:=by rw [mul_comm]; exact norm_inner_le_norm _ _
  let K:NNReal:=⟨1/k,by positivity⟩
  have ha:AntilipschitzWith K Q:=Q.antilipschitz_of_bound fun u=>by
    change ‖u‖≤(1/k)*‖Q u‖
    rw [one_div,mul_comm,←div_eq_mul_inv,le_div_iff₀ hk]
    linarith [hlow u]
  have hclosed:IsClosed (range Q):=ha.isClosed_range Q.uniformContinuous
  letI : CompleteSpace Q.range:=hclosed.completeSpace_coe
  have hsym:Q.IsSymmetric:=by
    intro x y
    change ⟪x+((δ-1:ℝ):ℂ) • J.adjoint (J x),y⟫=⟪x,y+((δ-1:ℝ):ℂ) • J.adjoint (J y)⟫
    rw [inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,starRingEnd_apply,Complex.star_def,Complex.conj_ofReal,J.adjoint_inner_left,J.adjoint_inner_right]
  have horth:Q.range.orthogonal=⊥:=by
    rw [Q.orthogonal_range,ContinuousLinearMap.isSelfAdjoint_iff'.mp (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hsym),LinearMap.ker_eq_bot.mpr ha.injective]
  exact ⟨ha.injective,LinearMap.range_eq_top.mp (Submodule.orthogonal_eq_bot_iff.mp horth)⟩

/-- Actual shifted variational inverse. Build genuine bounded linear maps on V
and H, prove domain preservation and two-sided inverse identities. -/
theorem semiboundedForm_source_exercise_18_2 (J:V →L[ℂ] H) (hi:Function.Injective J)
    (hd:DenseRange J) (hJ:‖J‖≤1) (c β:ℝ) (hβ:c<β) :
    let A:=semiboundedFormOperator J hi hd c
    ∃ R:H →L[ℂ] H,
      (∀ f:H,∃! u:V,∀ v:V,semiboundedFormValue J c v u+(β:ℂ)*⟪J v,J u⟫=⟪J v,f⟫) ∧
      (∀ f:H,∀ u:V,(∀ v:V,semiboundedFormValue J c v u+(β:ℂ)*⟪J v,J u⟫=⟪J v,f⟫)→J u=R f) ∧
      (∀ f:H,∃ x:A.domain,(x:H)=R f ∧ A x+(β:ℂ) • (x:H)=f) ∧
      (∀ x:A.domain,R (A x+(β:ℂ) • (x:H))=(x:H)) ∧ ‖R‖≤1/(β-c) := by
  let A:=semiboundedFormOperator J hi hd c
  let δ:=β-c
  have hδ:0<δ:=sub_pos.mpr hβ
  let Q:=formShiftOperator J δ
  let E:V ≃L[ℂ] V:=ContinuousLinearEquiv.ofBijective Q (LinearMap.ker_eq_bot.mpr (formShift_bijective J hJ δ hδ).1) (LinearMap.range_eq_top.mpr (formShift_bijective J hJ δ hδ).2)
  let R:H →L[ℂ] H:=J.comp (E.symm.toContinuousLinearMap.comp J.adjoint)
  have hp:=semiboundedFormOperator_properties J hi hd hJ c
  have hR (f:H):∀ v:V,semiboundedFormValue J c v (E.symm (J.adjoint f))+(β:ℂ)*⟪J v,J (E.symm (J.adjoint f))⟫=⟪J v,f⟫ := by
    intro v
    let u:=E.symm (J.adjoint f)
    have hE : Q u=J.adjoint f:=E.apply_symm_apply _
    have he:=formShift_variational J δ v u
    change ⟪v,Q u⟫=closedFormValue J v u+(δ:ℂ)*⟪J v,J u⟫ at he
    rw [hE,J.adjoint_inner_right] at he
    change semiboundedFormValue J c v u+(β:ℂ)*⟪J v,J u⟫=⟪J v,f⟫
    rw [he,semiboundedFormValue]
    dsimp only [δ]
    push_cast
    ring
  have hu (f:H) (u:V) (h:∀ v:V,semiboundedFormValue J c v u+(β:ℂ)*⟪J v,J u⟫=⟪J v,f⟫) : u=E.symm (J.adjoint f) := by
    apply E.injective
    rw [E.apply_symm_apply]
    change Q u=J.adjoint f
    apply ext_inner_left ℂ
    intro v
    rw [formShift_variational,J.adjoint_inner_right,←h v,semiboundedFormValue]
    dsimp only [δ]
    push_cast
    ring
  have hn (f:H):‖R f‖≤(1/δ)*‖f‖ := by
    let u:=E.symm (J.adjoint f)
    have hre:=congrArg Complex.re (hR f u)
    change (semiboundedFormValue J c u u+(β:ℂ)*⟪J u,J u⟫).re=(⟪J u,f⟫).re at hre
    have hq:=closedFormValue_nonnegative J hJ u
    have hdiag:(⟪J u,J u⟫).re=‖J u‖^2:=(norm_sq_eq_re_inner (𝕜:=ℂ) _).symm
    have hlow : δ*‖J u‖^2≤(⟪J u,f⟫).re := by
      simp only [semiboundedFormValue,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hdiag] at hre
      dsimp only [δ]
      linarith
    have hc:=hlow.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜:=ℂ) (J u) f))
    change ‖J u‖≤(1/δ)*‖f‖
    by_cases hz:J u=0
    · rw [hz,norm_zero]; positivity
    · have hz':0<‖J u‖:=norm_pos_iff.mpr hz
      rw [one_div,mul_comm,←div_eq_mul_inv,le_div_iff₀ hδ]
      apply (mul_le_mul_iff_right₀ hz').mp
      rw [sq] at hc
      nlinarith
  refine ⟨R,?_,?_,?_,?_,ContinuousLinearMap.opNorm_le_bound R (by positivity) hn⟩
  · intro f
    exact ⟨E.symm (J.adjoint f),hR f,fun u h=>hu f u h⟩
  · intro f u h
    rw [hu f u h]
    rfl
  · intro f
    let u:=E.symm (J.adjoint f)
    have hq : ∀ v:V,semiboundedFormValue J c v u=⟪J v,f-(β:ℂ) • J u⟫ := by
      intro v
      rw [inner_sub_right,inner_smul_right,←hR f v]
      ring
    have hg : (J u,f-(β:ℂ) • J u)∈A.graph:=(hp.2.2.2.1 u _).mpr hq
    obtain ⟨x,hx,hAx⟩:=A.mem_graph_iff.mp hg
    refine ⟨x,hx,?_⟩
    rw [hAx,hx,sub_add_cancel]
  · intro x
    obtain ⟨u,hu'⟩:=hp.2.2.2.2 x
    have hq:∀ v:V,semiboundedFormValue J c v u=⟪J v,A x⟫ :=
      (hp.2.2.2.1 u _).mp (A.mem_graph_iff.mpr ⟨x,hu'.symm,rfl⟩)
    have hq' : ∀ v:V,semiboundedFormValue J c v u+(β:ℂ)*⟪J v,J u⟫=⟪J v,A x+(β:ℂ) • (x:H)⟫ := by
      intro v
      rw [hq,hu',inner_add_right,inner_smul_right]
    change J (E.symm (J.adjoint (A x+(β:ℂ) • (x:H))))=(x:H)
    rw [←hu _ u hq',hu']
end MathLibrary.FunctionalAnalysis
