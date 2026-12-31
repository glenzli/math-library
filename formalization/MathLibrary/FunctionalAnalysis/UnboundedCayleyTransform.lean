-- Candidate Corollary 17.3: genuine Cayley transform, exact domain recovery,
-- and the converse from an arbitrary surjective complex linear isometry.
import MathLibrary.FunctionalAnalysis.UnboundedSelfadjointResolvent

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace MathLibrary.FunctionalAnalysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

def cayleyDifference (U:H ≃ₗᵢ[ℂ] H) : H →ₗ[ℂ] H :=
  LinearMap.id - U.toLinearEquiv.toLinearMap

omit [CompleteSpace H] in
@[simp] theorem cayleyDifference_apply (U:H ≃ₗᵢ[ℂ] H) (x:H) :
    cayleyDifference U x=x-U x := rfl

theorem cayley_shift_norm_equal (A:H →ₗ.[ℂ] H) (hA:IsSelfAdjoint A) (x:A.domain) :
    ‖partialShift A Complex.I x‖=‖partialShift A (-Complex.I) x‖ := by
  have hd:=hA.dense_domain
  have hs:A≤A.adjoint := by rw [LinearPMap.isSelfAdjoint_def.mp hA]
  have hm:=partialShift_norm_sq A hd hs Complex.I x
  have hp:=partialShift_norm_sq A hd hs (-Complex.I) x
  have he : ‖partialShift A Complex.I x‖ ^ 2=‖partialShift A (-Complex.I) x‖ ^ 2 := by
    simp only [Complex.I_re,Complex.I_im,Complex.neg_re,Complex.neg_im,neg_zero,abs_one,abs_neg] at hm hp
    exact hm.trans hp.symm
  nlinarith [norm_nonneg (partialShift A Complex.I x),norm_nonneg (partialShift A (-Complex.I) x)]

/-- Forward direction: the Cayley transform is a genuine unitary equivalence,
with no fixed nonzero vector and recoverable original unbounded domain. -/
theorem unboundedCayley_forward (A:H →ₗ.[ℂ] H) (hA:IsSelfAdjoint A) :
    ∃ U:H ≃ₗᵢ[ℂ] H,
      (∀ x:A.domain,U (partialShift A (-Complex.I) x)=partialShift A Complex.I x) ∧
      Function.Injective (cayleyDifference U) ∧
      A.domain=LinearMap.range (cayleyDifference U) ∧
      (∀ h:H, ∃ x:A.domain,(x:H)=h-U h ∧ A x=Complex.I • (h+U h)) := by
  have hd:=hA.dense_domain
  have hs:A≤A.adjoint:=by rw [LinearPMap.isSelfAdjoint_def.mp hA]
  let Em:=LinearEquiv.ofBijective (partialShift A Complex.I)
    ⟨partialShift_injective A hd hs Complex.I (by simp),partialSelfadjoint_surjective A hA Complex.I (by simp)⟩
  let Ep:=LinearEquiv.ofBijective (partialShift A (-Complex.I))
    ⟨partialShift_injective A hd hs (-Complex.I) (by simp),partialSelfadjoint_surjective A hA (-Complex.I) (by simp)⟩
  let E:=Ep.symm.trans Em
  let U:H ≃ₗᵢ[ℂ] H:=⟨E, fun y=>by
    change ‖Em (Ep.symm y)‖=‖y‖
    calc
      _=‖Ep (Ep.symm y)‖ := cayley_shift_norm_equal A hA _
      _=‖y‖ := by rw [Ep.apply_symm_apply]⟩
  have hU (x:A.domain) : U (partialShift A (-Complex.I) x)=partialShift A Complex.I x := by
    change Em (Ep.symm (Ep x))=Em x
    rw [Ep.symm_apply_apply]
  have hdiff (x:A.domain) : cayleyDifference U (partialShift A (-Complex.I) x)=(2*Complex.I) • (x:H) := by
    rw [cayleyDifference_apply,hU,partialShift_apply,partialShift_apply,neg_smul,mul_smul,two_smul]
    abel
  have hsum (x:A.domain) : partialShift A (-Complex.I) x+U (partialShift A (-Complex.I) x)=2 • A x := by
    rw [hU,partialShift_apply,partialShift_apply,neg_smul,two_smul]
    abel
  have hz : (2*Complex.I:ℂ)≠0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hD (h:H) : cayleyDifference U h ∈ A.domain := by
    obtain ⟨x,rfl⟩:=Ep.surjective h
    change cayleyDifference U (partialShift A (-Complex.I) x)∈A.domain
    rw [hdiff]
    exact A.domain.smul_mem _ x.property
  refine ⟨U,hU,?_,?_,?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro h hh
    rw [LinearMap.mem_ker] at hh
    obtain ⟨x,rfl⟩:=Ep.surjective h
    change cayleyDifference U (partialShift A (-Complex.I) x)=0 at hh
    rw [hdiff,smul_eq_zero] at hh
    have hx : x=0 := Subtype.ext (hh.resolve_left hz)
    rw [hx,map_zero]
  · apply le_antisymm
    · intro x hx
      let u:A.domain:=⟨x,hx⟩
      refine ⟨partialShift A (-Complex.I) ((2*Complex.I)⁻¹ • u),?_⟩
      rw [hdiff]
      change (2*Complex.I) • ((2*Complex.I)⁻¹ • x)=x
      rw [smul_smul,mul_inv_cancel₀ hz,one_smul]
    · rintro y ⟨h,rfl⟩
      exact hD h
  · intro h
    obtain ⟨x,rfl⟩:=Ep.surjective h
    change ∃ u:A.domain,(u:H)=partialShift A (-Complex.I) x-U (partialShift A (-Complex.I) x) ∧
      A u=Complex.I • (partialShift A (-Complex.I) x+U (partialShift A (-Complex.I) x))
    refine ⟨(2*Complex.I) • x,?_,?_⟩
    · exact (hdiff x).symm
    · rw [hsum,LinearPMap.map_smul,mul_smul]
      simp [two_smul,smul_add]

/-- Conversely the image of I-U is dense when U is unitary and I-U is injective. -/
theorem cayleyDifference_dense (U:H ≃ₗᵢ[ℂ] H) (hi:Function.Injective (cayleyDifference U)) :
    Dense (LinearMap.range (cayleyDifference U):Set H) := by
  let K:=LinearMap.range (cayleyDifference U)
  have hK:K.orthogonal=⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have h:= (Submodule.mem_orthogonal K y).mp hy (cayleyDifference U y) (LinearMap.mem_range_self _ y)
    rw [cayleyDifference_apply,inner_sub_left,sub_eq_zero] at h
    have hreal := congrArg Complex.re h
    have hn : ‖U y-y‖ ^ 2=0 := by
      rw [@norm_sub_sq ℂ,U.norm_map]
      change ‖y‖ ^ 2 - 2*(⟪U y,y⟫).re+‖y‖ ^ 2=0
      have hdiag : (⟪y,y⟫).re=‖y‖ ^ 2 := (norm_sq_eq_re_inner (𝕜:=ℂ) y).symm
      rw [←hreal,hdiag]
      ring
    have he : U y=y := sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hn))
    apply hi
    rw [cayleyDifference_apply,he,sub_self,map_zero]
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← K.orthogonal_orthogonal_eq_closure,hK,Submodule.bot_orthogonal_eq_top]

/-- The reverse Cayley construction on exactly ran(I-U), with the original
unitary U and not a total operator on all of H. -/
theorem unboundedCayley_reverse (U:H ≃ₗᵢ[ℂ] H) (hi:Function.Injective (cayleyDifference U)) :
    ∃ A:H →ₗ.[ℂ] H, IsSelfAdjoint A ∧
      A.domain=LinearMap.range (cayleyDifference U) ∧
      (∀ h:H,∃ x:A.domain,(x:H)=h-U h ∧ A x=Complex.I • (h+U h)) ∧
      (∀ x:A.domain,U (partialShift A (-Complex.I) x)=partialShift A Complex.I x) := by
  let M:=cayleyDifference U
  let E:=LinearEquiv.ofInjective M hi
  let Q:H →ₗ[ℂ] H:=Complex.I • (LinearMap.id+U.toLinearEquiv.toLinearMap)
  let A:H →ₗ.[ℂ] H:=⟨LinearMap.range M,Q.comp E.symm.toLinearMap⟩
  have hd:Dense (A.domain:Set H):=cayleyDifference_dense U hi
  have hx (h:H) : (E h:H)=h-U h := rfl
  have hA (h:H) : A (E h)=Complex.I • (h+U h) := by
    change Q (E.symm (E h))=_
    rw [E.symm_apply_apply]
    rfl
  have hformal:A.IsFormalAdjoint A := by
    intro x y
    obtain ⟨a,rfl⟩:=E.surjective x
    obtain ⟨b,rfl⟩:=E.surjective y
    change ⟪A (E a),(E b:H)⟫=⟪(E a:H),A (E b)⟫
    rw [hA,hA,hx,hx]
    rw [inner_smul_left,inner_smul_right,inner_add_left,inner_sub_left,inner_sub_right,inner_sub_right,
      inner_add_right,inner_add_right,U.inner_map_map]
    have hstar : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
    rw [hstar]
    ring
  have hs:A≤A.adjoint:=LinearPMap.IsFormalAdjoint.le_adjoint hd hformal
  have hminus (h:H) : partialShift A Complex.I (E h)=(2*Complex.I) • U h := by
    rw [partialShift_apply,hA,hx,smul_add,smul_sub,mul_smul,two_smul]
    abel
  have hplus (h:H) : partialShift A (-Complex.I) (E h)=(2*Complex.I) • h := by
    rw [partialShift_apply,hA,hx,neg_smul,smul_add,smul_sub,mul_smul,two_smul]
    abel
  have hz:(2*Complex.I:ℂ)≠0:=mul_ne_zero (by norm_num) Complex.I_ne_zero
  have hm:Function.Surjective (partialShift A Complex.I) := by
    intro y
    obtain ⟨h,hh⟩:=U.surjective ((2*Complex.I)⁻¹ • y)
    refine ⟨E h,?_⟩
    rw [hminus,hh,smul_smul,mul_inv_cancel₀ hz,one_smul]
  have hp:Function.Surjective (partialShift A (-Complex.I)) := by
    intro y
    refine ⟨E ((2*Complex.I)⁻¹ • y),?_⟩
    rw [hplus,smul_smul,mul_inv_cancel₀ hz,one_smul]
  refine ⟨A,partialSelfadjoint_of_two_ranges A hd hs hm hp,rfl,fun h=>⟨E h,hx h,hA h⟩,?_⟩
  intro x
  obtain ⟨h,rfl⟩:=E.surjective x
  rw [hplus,hminus,map_smul]
end MathLibrary.FunctionalAnalysis
