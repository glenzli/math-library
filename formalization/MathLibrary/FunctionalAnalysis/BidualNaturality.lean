import MathLibrary.FunctionalAnalysis.BidualCanonical
import Mathlib.Analysis.Normed.Operator.Bilinear

set_option autoImplicit false
noncomputable section
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- The actual bounded transpose between continuous duals, not a Hilbert
adjoint: precomposition by T.
Math Workspace anchor: h-acf04cf17caf148c 换空间时，典范映射跟着谁走 -/
def dualPullback (T : X →L[𝕜] Y) : StrongDual 𝕜 Y →L[𝕜] StrongDual 𝕜 X :=
  (ContinuousLinearMap.compL 𝕜 X Y 𝕜).flip T

def bidualPushforward (T : X →L[𝕜] Y) :
    StrongDual 𝕜 (StrongDual 𝕜 X) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) :=
  dualPullback (dualPullback T)

theorem dualPullback_apply (T : X →L[𝕜] Y) (g : StrongDual 𝕜 Y) (x : X) :
    dualPullback T g x = g (T x) := rfl

theorem bidualPushforward_apply (T : X →L[𝕜] Y)
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) (g : StrongDual 𝕜 Y) :
    bidualPushforward T Φ g = Φ (dualPullback T g) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The exact first dual operator norm equality, with both inequalities as
in the paired solution.
Math Workspace anchor: h-9a2a87535ce64bff 换空间时，典范映射跟着谁走的解 -/
theorem dualPullback_norm (T : X →L[𝕜] Y) : ‖dualPullback T‖ = ‖T‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro g
    change ‖g.comp T‖ ≤ ‖T‖ * ‖g‖
    simpa only [mul_comm] using g.opNorm_comp_le T
  · apply ContinuousLinearMap.opNorm_le_bound T (dualPullback T).opNorm_nonneg
    intro x
    apply NormedSpace.norm_le_dual_bound 𝕜 (T x) (mul_nonneg (dualPullback T).opNorm_nonneg (norm_nonneg x))
    intro g
    calc
      ‖g (T x)‖ = ‖dualPullback T g x‖ := rfl
      _ ≤ ‖dualPullback T g‖ * ‖x‖ := (dualPullback T g).le_opNorm x
      _ ≤ (‖dualPullback T‖ * ‖g‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right ((dualPullback T).le_opNorm g) (norm_nonneg _)
      _ = (‖dualPullback T‖ * ‖x‖) * ‖g‖ := by ring

/-- Naturality of the actual canonical evaluation embeddings.
Math Workspace anchor: h-acf04cf17caf148c 换空间时，典范映射跟着谁走 -/
theorem bidual_naturality (T : X →L[𝕜] Y) :
    (bidualPushforward T).comp (NormedSpace.inclusionInDoubleDual 𝕜 X) =
      (NormedSpace.inclusionInDoubleDual 𝕜 Y).comp T := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro g
  rfl

theorem dualPullback_inverse (T : X →L[𝕜] Y) (S : Y →L[𝕜] X)
    (hTS : Function.RightInverse S T) (g : StrongDual 𝕜 Y) :
    dualPullback S (dualPullback T g) = g := by
  apply ContinuousLinearMap.ext
  intro y
  change g (T (S y)) = g y
  rw [hTS y]

theorem bidualPushforward_inverse (T : X →L[𝕜] Y) (S : Y →L[𝕜] X)
    (hST : Function.LeftInverse S T) (Φ : StrongDual 𝕜 (StrongDual 𝕜 X)) :
    bidualPushforward S (bidualPushforward T Φ) = Φ := by
  apply ContinuousLinearMap.ext
  intro f
  change Φ (dualPullback T (dualPullback S f)) = Φ f
  rw [dualPullback_inverse S T hST f]

/-- Transport actual canonical reflexivity through a bounded linear inverse. -/
theorem banachReflexive_of_bounded_inverse [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[𝕜] Y) (S : Y →L[𝕜] X)
    (hTS : Function.RightInverse S T)
    (hX : BanachReflexive 𝕜 X) : BanachReflexive 𝕜 Y := by
  intro Ψ
  obtain ⟨x,hx⟩ := hX (bidualPushforward S Ψ)
  refine ⟨T x, ?_⟩
  have hn := congrArg (fun A : X →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 Y) => A x)
    (bidual_naturality T)
  change bidualPushforward T (NormedSpace.inclusionInDoubleDual 𝕜 X x) =
    NormedSpace.inclusionInDoubleDual 𝕜 Y (T x) at hn
  rw [hx, bidualPushforward_inverse S T hTS] at hn
  exact hn.symm

/-- Both directions of the original isomorphism claim.
Math Workspace anchor: h-9a2a87535ce64bff 换空间时，典范映射跟着谁走的解 -/
theorem banachReflexive_iff_bounded_inverse [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[𝕜] Y) (S : Y →L[𝕜] X)
    (hST : Function.LeftInverse S T) (hTS : Function.RightInverse S T) :
    BanachReflexive 𝕜 X ↔ BanachReflexive 𝕜 Y :=
  ⟨banachReflexive_of_bounded_inverse T S hTS,
    banachReflexive_of_bounded_inverse S T hST⟩

end MathLibrary.FunctionalAnalysis
