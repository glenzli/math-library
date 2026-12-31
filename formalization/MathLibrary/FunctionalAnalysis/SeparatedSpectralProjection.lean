-- Exercise 16.5: actual continuous characteristic function and spectral orthogonal projection.
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Topology.LocallyConstant.Algebra

set_option autoImplicit false
noncomputable section
open Set Function
open scoped Topology
namespace MathLibrary.FunctionalAnalysis
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
local notation "Op" => H →L[ℂ] H

omit [CompleteSpace H] [Nontrivial H] in
/-- The two given compact pieces are complementary clopen sets in the true
spectrum subtype. No assumed continuity of the indicator. -/
theorem separatedSpectrum_clopen (A:Op) (K₁ K₂:Set ℂ)
    (hK:spectrum ℂ A=K₁∪K₂) (h₁:IsCompact K₁) (h₂:IsCompact K₂)
    (hd:Disjoint K₁ K₂) :
    IsClopen ((Subtype.val : spectrum ℂ A→ℂ) ⁻¹' K₁) := by
  let U : Set (spectrum ℂ A) := Subtype.val ⁻¹' K₁
  let V : Set (spectrum ℂ A) := Subtype.val ⁻¹' K₂
  have hcomp : Uᶜ=V := by
    ext x
    change (¬(x:ℂ)∈K₁)↔(x:ℂ)∈K₂
    constructor
    · intro hx
      have he := congrArg (fun s:Set ℂ=>(x:ℂ)∈s) hK
      have hk : (x:ℂ)∈K₁∪K₂ := he.mp x.property
      exact hk.resolve_left hx
    · intro hx hbad
      exact (Set.disjoint_left.mp hd hbad) hx
  have hu:IsClosed U := h₁.isClosed.preimage continuous_subtype_val
  have hv:IsClosed V := h₂.isClosed.preimage continuous_subtype_val
  refine ⟨hu,?_⟩
  apply isClosed_compl_iff.mp
  rw [hcomp]
  exact hv

omit [Nontrivial H] in
/-- All source conclusions: the actual clopen characteristic function on
σ(A), its true continuous functional calculus, actual orthogonal projection,
nonzero/complement nonzero, precise norms and commutation with A. -/
theorem separatedSpectrum_exercise_16_5 (A:Op) (hA:IsSelfAdjoint A)
    (K₁ K₂:Set ℂ) (hK:spectrum ℂ A=K₁∪K₂)
    (h₁:IsCompact K₁) (h₂:IsCompact K₂) (hd:Disjoint K₁ K₂)
    (hn₁:K₁.Nonempty) (hn₂:K₂.Nonempty) :
    ∃ e:ContinuousMap (spectrum ℂ A) ℂ,
      (∀ x:spectrum ℂ A,(x:ℂ)∈K₁→e x=1) ∧
      (∀ x:spectrum ℂ A,(x:ℂ)∈K₂→e x=0) ∧
      IsStarProjection (cfcHom hA.isStarNormal e) ∧
      cfcHom hA.isStarNormal e≠0 ∧ cfcHom hA.isStarNormal e≠1 ∧
      ‖cfcHom hA.isStarNormal e‖=1 ∧ ‖1-cfcHom hA.isStarNormal e‖=1 ∧
      Commute (cfcHom hA.isStarNormal e) A := by
  let U:Set (spectrum ℂ A):=Subtype.val ⁻¹' K₁
  have hU:IsClopen U:=separatedSpectrum_clopen A K₁ K₂ hK h₁ h₂ hd
  let e:ContinuousMap (spectrum ℂ A) ℂ:=(LocallyConstant.charFn ℂ hU).toContinuousMap
  have he1 (x:spectrum ℂ A) (hx:(x:ℂ)∈K₁) : e x=1 := by
    change LocallyConstant.charFn ℂ hU x=1
    exact (LocallyConstant.charFn_eq_one ℂ x hU).2 hx
  have he0 (x:spectrum ℂ A) (hx:(x:ℂ)∉K₁) : e x=0 := by
    change LocallyConstant.charFn ℂ hU x=0
    exact (LocallyConstant.charFn_eq_zero ℂ x hU).2 hx
  have he2 (x:spectrum ℂ A) (hx:(x:ℂ)∈K₂) : e x=0 :=
    he0 x (fun h=>Set.disjoint_left.mp hd h hx)
  have hproj : IsStarProjection e := by
    rw [isStarProjection_iff']
    constructor
    · ext x
      change e x*e x=e x
      by_cases hx:(x:ℂ)∈K₁
      · rw [he1 x hx,mul_one]
      · rw [he0 x hx,mul_zero]
    · ext x
      rw [ContinuousMap.star_apply]
      by_cases hx:(x:ℂ)∈K₁
      · rw [he1 x hx,star_one]
      · rw [he0 x hx,star_zero]
  let φ : ContinuousMap (spectrum ℂ A) ℂ→⋆ₐ[ℂ] Op := cfcHom hA.isStarNormal
  have hφ : Injective φ := cfcHom_injective hA.isStarNormal
  obtain ⟨a,ha⟩:=hn₁
  obtain ⟨b,hb⟩:=hn₂
  let x : spectrum ℂ A := ⟨a,by rw [hK];exact Or.inl ha⟩
  let y : spectrum ℂ A := ⟨b,by rw [hK];exact Or.inr hb⟩
  have hx : e x=1:=he1 x ha
  have hy : e y=0:=he2 y hb
  have hne0 : φ e≠0 := by
    intro h
    have he : e=0 := hφ (by simpa using h)
    have htest:=congrArg (fun f:ContinuousMap (spectrum ℂ A) ℂ=>f x) he
    change e x=0 at htest
    rw [hx] at htest
    exact one_ne_zero htest
  have hne1 : φ e≠1 := by
    intro h
    have he : e=1 := hφ (by simpa using h)
    have htest:=congrArg (fun f:ContinuousMap (spectrum ℂ A) ℂ=>f y) he
    change e y=1 at htest
    rw [hy] at htest
    exact zero_ne_one htest
  have hen : ‖e‖=1 := by
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ zero_le_one).mpr
      intro z
      by_cases hz:(z:ℂ)∈K₁
      · simp [he1 z hz]
      · simp [he0 z hz]
    · have h:=ContinuousMap.norm_coe_le_norm e x
      rwa [hx,norm_one] at h
  have hcompln : ‖(1-e:ContinuousMap (spectrum ℂ A) ℂ)‖=1 := by
    apply le_antisymm
    · apply (ContinuousMap.norm_le _ zero_le_one).mpr
      intro z
      change ‖1-e z‖≤1
      by_cases hz:(z:ℂ)∈K₁
      · simp [he1 z hz]
      · simp [he0 z hz]
    · have h:=ContinuousMap.norm_coe_le_norm (1-e) y
      change ‖1-e y‖≤‖(1-e:ContinuousMap (spectrum ℂ A) ℂ)‖ at h
      rwa [hy,sub_zero,norm_one] at h
  have hnorm : ‖φ e‖=1 := (norm_cfcHom A e hA.isStarNormal).trans hen
  have hnorm' : ‖1-φ e‖=1 := by
    have he : 1-φ e=φ (1-e) := by rw [map_sub,map_one]
    rw [he]
    exact (norm_cfcHom A (1-e) hA.isStarNormal).trans hcompln
  have hc : Commute (φ e) A := by
    let idK : ContinuousMap (spectrum ℂ A) ℂ :=
      (ContinuousMap.id ℂ).restrict (spectrum ℂ A)
    have hc₀ : Commute e idK := mul_comm _ _
    have hc₁ := hc₀.map φ
    have hid : φ idK=A := cfcHom_id hA.isStarNormal
    rw [hid] at hc₁
    exact hc₁
  exact ⟨e,he1,he2,hproj.map φ,hne0,hne1,hnorm,hnorm',hc⟩

end MathLibrary.FunctionalAnalysis
