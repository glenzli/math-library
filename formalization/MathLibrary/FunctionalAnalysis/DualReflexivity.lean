import MathLibrary.FunctionalAnalysis.ClosedSubspaceReflexivity

set_option autoImplicit false
noncomputable section
open Set
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X]

/-- A functional on the actual bidual restricts along the canonical inclusion,
giving a genuine continuous linear functional on the original space.
Math Workspace anchor: h-60bcf81284e5b10e 传给对偶，也能传回来 -/
def tripleDualRestriction
    (Λ : StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))) : StrongDual 𝕜 X :=
  Λ.comp (NormedSpace.inclusionInDoubleDual 𝕜 X)

theorem tripleDualRestriction_apply
    (Λ : StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))) (x : X) :
    tripleDualRestriction Λ x = Λ (NormedSpace.inclusionInDoubleDual 𝕜 X x) := rfl

/-- Boundedness holds for the actual functional; the composition is a
continuous linear map, so its own operator norm is a valid bound. -/
theorem tripleDualRestriction_norm_bound
    (Λ : StrongDual 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 X))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖tripleDualRestriction Λ x‖ ≤ C * ‖x‖ :=
  ⟨‖tripleDualRestriction Λ‖, (tripleDualRestriction Λ).opNorm_nonneg,
    fun x => (tripleDualRestriction Λ).le_opNorm x⟩

variable [CompleteSpace X]

/-- Forward direction of the original solution, including actual dual
completeness supplied by the standard normed continuous-dual instances.
Math Workspace anchor: h-137c00eba65e91df 传给对偶，也能传回来的解 -/
theorem banachReflexive_dual (hX : BanachReflexive 𝕜 X) :
    BanachReflexive 𝕜 (StrongDual 𝕜 X) := by
  intro Λ
  refine ⟨tripleDualRestriction Λ, ?_⟩
  apply ContinuousLinearMap.ext
  intro Φ
  obtain ⟨x,rfl⟩ := hX Φ
  rfl

/-- Conversely, reflexivity of X* forces the closed canonical range of X
to be all of X**. We use the already proved annihilator criterion without
postulating a complement or finite-dimensionality. -/
theorem banachReflexive_of_dual (hD : BanachReflexive 𝕜 (StrongDual 𝕜 X)) :
    BanachReflexive 𝕜 X := by
  intro Φ
  let M := (NormedSpace.inclusionInDoubleDual 𝕜 X).toLinearMap.range
  have hM : IsClosed (M : Set (StrongDual 𝕜 (StrongDual 𝕜 X))) :=
    canonicalBidual_closedRange 𝕜 X
  have hmem : Φ ∈ M := by
    apply closedSubspace_mem_of_annihilators (𝕜 := 𝕜) M hM Φ
    intro Λ hΛ
    obtain ⟨f,hf⟩ := hD Λ
    have hf0 : f = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      have hx : NormedSpace.inclusionInDoubleDual 𝕜 X x ∈ M := ⟨x,rfl⟩
      have hzero := hΛ ⟨_,hx⟩
      change Λ (NormedSpace.inclusionInDoubleDual 𝕜 X x) = 0 at hzero
      rw [← hf] at hzero
      change f x = 0 at hzero
      exact hzero
    rw [← hf, hf0, NormedSpace.dual_def]
    exact Φ.map_zero
  exact hmem

/-- Both directions of true Banach reflexivity equivalence with its actual
continuous dual.
Math Workspace anchor: h-60bcf81284e5b10e 传给对偶，也能传回来
Math Workspace anchor: h-137c00eba65e91df 传给对偶，也能传回来的解 -/
theorem banachReflexive_iff_dual :
    BanachReflexive 𝕜 X ↔ BanachReflexive 𝕜 (StrongDual 𝕜 X) :=
  ⟨banachReflexive_dual, banachReflexive_of_dual⟩

end MathLibrary.FunctionalAnalysis
