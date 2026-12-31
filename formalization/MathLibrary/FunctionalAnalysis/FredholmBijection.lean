-- Lemma 14.3: standard Fredholm direction plus true stabilized kernel.
import MathLibrary.FunctionalAnalysis.FredholmChains
import Mathlib.Analysis.Normed.Operator.FredholmAlternative

set_option autoImplicit false
noncomputable section
open Module End Function
namespace MathLibrary.FunctionalAnalysis
variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
local notation "Op" => X →L[𝕜] X

/-- Direct reuse of Mathlib's compact-operator nonzero spectral alternative
at the scalar 1; no repeat proof of its injective-to-invertible direction. -/
theorem fredholmDefect_injective_unit (K:Op) (hK:IsCompactOperator K)
    (hi:Injective (fredholmDefect K)) : IsUnit (fredholmDefect K) := by
  have hn : ¬ HasEigenvalue K.toLinearMap (1:𝕜) := by
    rw [hasEigenvalue_iff]
    intro h
    apply h
    apply le_antisymm _ bot_le
    intro x hx
    have he : K x=x := by simpa using mem_eigenspace_iff.mp hx
    have hz : fredholmDefect K x=0 := by rw [fredholmDefect_apply,he,sub_self]
    simpa only [Submodule.mem_bot] using hi (hz.trans (map_zero (fredholmDefect K)).symm)
  have hr := (hK.hasEigenvalue_or_mem_resolventSet (show (1:𝕜)≠0 by exact one_ne_zero)).resolve_left hn
  rw [spectrum.mem_resolventSet_iff,map_one] at hr
  exact hr

omit [CompleteSpace X] in
/-- The opposite direction follows from the already-proved exact stabilized
kernel/range direct sum rather than reproving the Riesz argument. -/
theorem fredholmDefect_surjective_injective (K:Op) (hK:IsCompactOperator K)
    (hs:Surjective (fredholmDefect K)) : Injective (fredholmDefect K) := by
  obtain ⟨n,hn⟩ := fredholmChain_source_ex14_4 K hK
  have hsplit := (hn (n+1) (by omega)).2.2
  have hp : Surjective ((fredholmDefect K)^(n+1):Op) := by
    rw [ContinuousLinearMap.coe_pow']
    exact hs.iterate (n+1)
  have hY : fredholmChainY K (n+1)=⊤ :=
    LinearMap.range_eq_top.mpr hp
  rw [hY] at hsplit
  have hN : fredholmChainN K (n+1)=⊥ := eq_bot_of_isCompl_top hsplit
  change Injective (fredholmDefect K).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  have hle := fredholmChainN_mono K (show 1≤n+1 by omega)
  change LinearMap.ker ((fredholmDefect K)^1).toLinearMap ≤ fredholmChainN K (n+1) at hle
  rw [pow_one,hN] at hle
  exact hle

/-- Original source statement, with an actual everywhere-defined bounded
continuous-linear inverse, not merely a set-theoretic inverse. -/
theorem fredholmDefect_source_14_3 (K:Op) (hK:IsCompactOperator K) :
    (Injective (fredholmDefect K) ↔ Surjective (fredholmDefect K)) ∧
    (Injective (fredholmDefect K) → ∃ S:Op,
      (fredholmDefect K)*S=1 ∧ S*(fredholmDefect K)=1) := by
  refine ⟨⟨fun hi => (ContinuousLinearMap.isUnit_iff_bijective.mp
    (fredholmDefect_injective_unit K hK hi)).2,
    fredholmDefect_surjective_injective K hK⟩,fun hi=>?_⟩
  exact isUnit_iff_exists.mp (fredholmDefect_injective_unit K hK hi)

end MathLibrary.FunctionalAnalysis
