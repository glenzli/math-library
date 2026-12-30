import MathLibrary.FunctionalAnalysis.BidualCanonical
import Mathlib.Analysis.InnerProductSpace.Dual

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- The source's second Riesz functional, made linear by conjugating the
value of the conjugate-linear first Riesz map. -/
def hilbertBidualReadout (Φ : StrongDual 𝕜 (StrongDual 𝕜 H)) : StrongDual 𝕜 H :=
  ({ toFun := fun y => starRingEnd 𝕜 (Φ (InnerProductSpace.toDual 𝕜 H y))
     map_add' := by
       intro x y
       rw [map_add, map_add, map_add]
     map_smul' := by
       intro a y
       rw [(InnerProductSpace.toDual 𝕜 H).map_smulₛₗ, map_smul, smul_eq_mul, map_mul]
       simp only [starRingEnd_apply, star_star, RingHom.id_apply, smul_eq_mul]
   } : H →ₗ[𝕜] 𝕜).mkContinuous ‖Φ‖ (fun y => by
      change ‖starRingEnd 𝕜 (Φ (InnerProductSpace.toDual 𝕜 H y))‖ ≤ ‖Φ‖*‖y‖
      rw [RCLike.norm_conj]
      simpa only [(InnerProductSpace.toDual 𝕜 H).norm_map] using Φ.le_opNorm (InnerProductSpace.toDual 𝕜 H y))

theorem hilbertBidualReadout_apply (Φ : StrongDual 𝕜 (StrongDual 𝕜 H)) (y : H) :
    hilbertBidualReadout Φ y = starRingEnd 𝕜 (Φ (InnerProductSpace.toDual 𝕜 H y)) := rfl

theorem hilbertBidualReadout_bound (Φ : StrongDual 𝕜 (StrongDual 𝕜 H)) (y : H) :
    ‖hilbertBidualReadout Φ y‖ ≤ ‖Φ‖*‖y‖ := by
  rw [hilbertBidualReadout_apply, RCLike.norm_conj]
  simpa only [(InnerProductSpace.toDual 𝕜 H).norm_map] using Φ.le_opNorm (InnerProductSpace.toDual 𝕜 H y)

/-- The actual canonical evaluation inclusion is onto, with the source's
two Riesz representations and required conjugation in the complex case.
Math Workspace anchor: h-fbd0395cfacfc555 Hilbert 空间是反射的 -/
theorem hilbert_banachReflexive : BanachReflexive 𝕜 H := by
  intro Φ
  obtain ⟨x,hx⟩ := (InnerProductSpace.toDual 𝕜 H).surjective (hilbertBidualReadout Φ)
  refine ⟨x, ?_⟩
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨y,rfl⟩ := (InnerProductSpace.toDual 𝕜 H).surjective f
  have hh := congrArg (fun g : StrongDual 𝕜 H => g y) hx
  change InnerProductSpace.toDual 𝕜 H x y = hilbertBidualReadout Φ y at hh
  rw [InnerProductSpace.toDual_apply_apply, hilbertBidualReadout_apply] at hh
  have hc := congrArg (starRingEnd 𝕜) hh
  rw [inner_conj_symm, starRingEnd_apply, starRingEnd_apply, star_star] at hc
  rw [NormedSpace.dual_def, InnerProductSpace.toDual_apply_apply]
  exact hc

end MathLibrary.FunctionalAnalysis
