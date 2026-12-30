import Mathlib.Analysis.Normed.Module.DoubleDual

set_option autoImplicit false

noncomputable section
open Set
namespace MathLibrary.FunctionalAnalysis
variable (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Reflexivity of a Banach space means surjectivity of the actual canonical
continuous evaluation map, not algebraic reflexivity or an arbitrary equivalence.
Math Workspace anchor: h-495198453cd83245 典范映射和反射性 -/
def BanachReflexive [CompleteSpace X] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)

/-- The existing Mathlib evaluation map is exactly the linear isometric inclusion
of the source. The closed-image conclusion uses completeness of the source.
Math Workspace anchor: h-35fc5b08c48465ca 典范映射保持范数 -/
theorem canonicalBidual_closedRange [CompleteSpace X] :
    IsClosed (Set.range (NormedSpace.inclusionInDoubleDual 𝕜 X)) := by
  have hi : Isometry (NormedSpace.inclusionInDoubleDual 𝕜 X) :=
    (NormedSpace.inclusionInDoubleDualLi (E := X) 𝕜).isometry
  have hc : Topology.IsClosedEmbedding (NormedSpace.inclusionInDoubleDual 𝕜 X) :=
    hi.isClosedEmbedding
  exact hc.isClosed_range

end MathLibrary.FunctionalAnalysis
