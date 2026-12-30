import MathLibrary.FunctionalAnalysis.BidualCanonical
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Module.HahnBanach

set_option autoImplicit false
noncomputable section
open Set
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- For a point outside a closed subspace, a genuine continuous dual readout
separates the point and annihilates the subspace. We take a norming functional
on the actual quotient, then pull it back by the quotient map. -/
theorem closedSubspace_exists_annihilating_dual (M : Submodule 𝕜 X)
    (hM : IsClosed (M : Set X)) (x : X) (hx : x ∉ M) :
    ∃ f : StrongDual 𝕜 X, (∀ m : M, f m = 0) ∧ f x ≠ 0 := by
  letI : IsClosed (M : Set X) := hM
  let q : X →L[𝕜] (X ⧸ M) := M.mkQ.mkContinuous 1
    (fun y => by simpa only [Submodule.mkQ_apply, one_mul] using Submodule.Quotient.norm_mk_le M y)
  have hq (y : X) : q y = Submodule.Quotient.mk y := rfl
  have hqx : q x ≠ 0 := by
    rw [hq, ne_eq, Submodule.Quotient.mk_eq_zero]
    exact hx
  obtain ⟨g,hg⟩ := exists_dual_vector'' 𝕜 (q x)
  refine ⟨g.comp q, ?_, ?_⟩
  · intro m
    rw [ContinuousLinearMap.comp_apply, hq, (Submodule.Quotient.mk_eq_zero M).mpr m.property, map_zero]
  · rw [ContinuousLinearMap.comp_apply, hg.2]
    exact_mod_cast norm_ne_zero_iff.mpr hqx

/-- The source's criterion in the original normed space.
Math Workspace anchor: h-29f161b8a8ea4b60 用泛函判定是否属于闭子空间 -/
theorem closedSubspace_mem_of_annihilators (M : Submodule 𝕜 X)
    (hM : IsClosed (M : Set X)) (x : X)
    (hx : ∀ f : StrongDual 𝕜 X, (∀ m : M, f m = 0) → f x = 0) : x ∈ M := by
  by_contra hnot
  obtain ⟨f,hf,hfne⟩ := closedSubspace_exists_annihilating_dual M hM x hnot
  exact hfne (hx f hf)

/-- Restriction is the actual continuous linear map between concrete duals. -/
def closedSubspaceDualRestriction (M : Submodule 𝕜 X) : StrongDual 𝕜 X →L[𝕜] StrongDual 𝕜 M :=
  (ContinuousLinearMap.compL 𝕜 M X 𝕜).flip M.subtypeL

theorem closedSubspaceDualRestriction_apply (M : Submodule 𝕜 X)
    (f : StrongDual 𝕜 X) (m : M) :
    closedSubspaceDualRestriction M f m = f m := rfl

set_option backward.isDefEq.respectTransparency false in
theorem closedSubspaceDualRestriction_norm_le (M : Submodule 𝕜 X)
    (f : StrongDual 𝕜 X) : @norm (M →L[𝕜] 𝕜) (by infer_instance) (closedSubspaceDualRestriction M f) ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro m
  change ‖f (m : X)‖ ≤ ‖f‖ * ‖m‖
  exact f.le_opNorm (m : X)

theorem closedSubspaceDualRestriction_surjective (M : Submodule 𝕜 X) :
    Function.Surjective (closedSubspaceDualRestriction M) := by
  intro g
  obtain ⟨f,hf,_⟩ := exists_extension_norm_eq M g
  refine ⟨f, ContinuousLinearMap.ext fun m => ?_⟩
  rw [closedSubspaceDualRestriction_apply]
  exact hf m

/-- A genuinely reflexive Banach space has genuinely reflexive closed
subspaces with the inherited norm; no complementedness assumption.
Math Workspace anchor: h-8b1fdcad2e032c31 闭子空间继承反射性 -/
theorem closedSubspace_banachReflexive [CompleteSpace X]
    (hX : BanachReflexive 𝕜 X) (M : Submodule 𝕜 X) (hM : IsClosed (M : Set X)) :
    @BanachReflexive 𝕜 M _ _ _ hM.completeSpace_coe := by
  letI : CompleteSpace M := hM.completeSpace_coe
  intro Ψ
  let R := closedSubspaceDualRestriction M
  obtain ⟨x,hx⟩ := hX (Ψ.comp R)
  have heval (f : StrongDual 𝕜 X) : Ψ (R f) = f x := by
    have he := congrArg (fun F : StrongDual 𝕜 (StrongDual 𝕜 X) => F f) hx
    change NormedSpace.inclusionInDoubleDual 𝕜 X x f = Ψ (R f) at he
    rw [NormedSpace.dual_def] at he
    exact he.symm
  have hxM : x ∈ M := by
    apply closedSubspace_mem_of_annihilators M hM x
    intro f hf
    have hzero : R f = 0 := by
      apply ContinuousLinearMap.ext
      intro m
      exact hf m
    rw [← heval f, hzero]
    exact Ψ.map_zero
  refine ⟨⟨x,hxM⟩, ?_⟩
  apply ContinuousLinearMap.ext
  intro g
  obtain ⟨f,hf⟩ := closedSubspaceDualRestriction_surjective M g
  change NormedSpace.inclusionInDoubleDual 𝕜 M ⟨x,hxM⟩ g = Ψ g
  rw [NormedSpace.dual_def, ← hf]
  change f x = Ψ (R f)
  exact (heval f).symm

end MathLibrary.FunctionalAnalysis
