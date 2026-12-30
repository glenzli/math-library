import Mathlib.Analysis.Normed.Operator.Compact
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false
noncomputable section
open Set Metric
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Exact standard definition via the closed unit ball, without completeness. -/
example (T : X →L[𝕜] Y) :
    IsCompactOperator T ↔ IsCompact (closure (T '' closedBall 0 1)) :=
  isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one

/-- Standard finite nets quantify all positive radii with a finite set of
centres in the actual normed target space. -/
example (s : Set Y) : TotallyBounded s ↔
    ∀ ε > 0, ∃ t : Set Y, t.Finite ∧ s ⊆ ⋃ y ∈ t, ball y ε :=
  Metric.totallyBounded_iff

/-- Compactness implies total boundedness, while the converse uses
completeness of the target alone.
Math Workspace anchor: h-89a3fedda64e66d6 有限网判据 -/
theorem compactOperator_finiteNetCriterion (T : X →L[𝕜] Y) :
    (IsCompactOperator T → TotallyBounded (T '' closedBall 0 1)) ∧
    (CompleteSpace Y → TotallyBounded (T '' closedBall 0 1) → IsCompactOperator T) := by
  let h := isCompactOperator_iff_isCompact_closure_image_closedBall
    T.toLinearMap (r := 1) zero_lt_one
  refine ⟨fun hT => (h.mp hT).totallyBounded.subset subset_closure,?_⟩
  intro hY hT
  letI : CompleteSpace Y := hY
  exact h.mpr (hT.closure.isCompact_of_isClosed isClosed_closure)

/-- Restrict the actual image to its finite-dimensional range, then compose
the compact map into that proper space with the continuous inclusion.
No completeness assumption on either ambient normed space.
Math Workspace anchor: h-0edd6a9c6e23ae01 有限秩算子紧 -/
theorem finiteRank_isCompactOperator (T : X →L[𝕜] Y)
    (hT : FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)) : IsCompactOperator T := by
  let R := LinearMap.range T.toLinearMap
  letI : FiniteDimensional 𝕜 R := hT
  letI : ProperSpace R := FiniteDimensional.proper_rclike 𝕜 R
  let F : X →L[𝕜] R := T.codRestrict R (fun x => ⟨x,rfl⟩)
  have hc : IsCompactOperator F := isCompactOperator_of_locallyCompactSpace_dom F
  have h := hc.clm_comp R.subtypeL
  change IsCompactOperator (R.subtypeL.comp F) at h
  have he : R.subtypeL.comp F = T := by ext x; rfl
  rwa [he] at h

end MathLibrary.FunctionalAnalysis
