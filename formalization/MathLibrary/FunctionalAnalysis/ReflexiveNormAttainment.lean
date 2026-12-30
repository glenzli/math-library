import MathLibrary.FunctionalAnalysis.BidualCanonical
import Mathlib.Analysis.Normed.Module.HahnBanach

set_option autoImplicit false
noncomputable section
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]

/-- The norming-functional theorem applied to X* gives an element of its
actual continuous dual. True reflexivity brings this element back to X
through the isometric canonical evaluation map. No weak-limit approximations
or extra assumptions are required. -/
theorem reflexive_dual_attains_norm_value (hX : BanachReflexive 𝕜 X)
    (f : StrongDual 𝕜 X) : ∃ x : X, ‖x‖ ≤ 1 ∧ f x = (‖f‖ : 𝕜) := by
  obtain ⟨Φ,hΦ,hval⟩ := exists_dual_vector'' 𝕜 f
  obtain ⟨x,hx⟩ := hX Φ
  have hn : ‖NormedSpace.inclusionInDoubleDual 𝕜 X x‖ = ‖x‖ :=
    (NormedSpace.inclusionInDoubleDualLi (E := X) 𝕜).norm_map x
  rw [← hx, hn] at hΦ
  rw [← hx, NormedSpace.dual_def] at hval
  exact ⟨x,hΦ,hval⟩

/-- The source's norm-attainment statement on the actual closed unit ball.
Math Workspace anchor: h-7655438eb57f4821 给定泛函在反射空间上取到范数 -/
theorem reflexive_dual_attains_norm (hX : BanachReflexive 𝕜 X)
    (f : StrongDual 𝕜 X) : ∃ x : X, ‖x‖ ≤ 1 ∧ ‖f x‖ = ‖f‖ := by
  obtain ⟨x,hx,hv⟩ := reflexive_dual_attains_norm_value hX f
  refine ⟨x,hx,?_⟩
  rw [hv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]

end MathLibrary.FunctionalAnalysis
