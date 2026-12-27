import MathLibrary.Topology.PerfectStoneCech
import MathLibrary.Topology.GDeltaCompleteCovers
import MathLibrary.Topology.CompleteCoversGDelta

/-!
# Čech completeness is preserved and reflected by perfect surjections
-/

open Set Filter Topology TopologicalSpace

namespace MathLibrary.Topology.PerfectCechCompleteness

open PerfectStoneCech GDeltaCompleteCovers CompleteCoversGDelta

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private theorem betaMap_surjective {f : X → Y} (hf : Continuous f)
    (hs : Function.Surjective f) : Function.Surjective (betaMap f hf) := by
  have hsub : range (stoneCechUnit : Y → StoneCech Y) ⊆ range (betaMap f hf) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨stoneCechUnit x,
      stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp hf) x⟩
  have hd0 : DenseRange (stoneCechUnit : Y → StoneCech Y) := denseRange_stoneCechUnit
  have hd : Dense (range (betaMap f hf)) := hd0.mono hsub
  have hc : IsClosed (range (betaMap f hf)) :=
    (isCompact_range (continuous_stoneCechExtend (continuous_stoneCechUnit.comp hf))).isClosed
  rw [← range_eq_univ, ← hc.closure_eq, hd.closure_eq]

/-- Math Workspace anchor: h-dee2962b0d2e43ea
A proper surjection preserves and reflects the Gδ property of the
canonical images in the Stone–Čech compactifications. -/
theorem stoneCech_gdelta_iff_of_proper_surjective
    [T35Space X] [T35Space Y] {f : X → Y}
    (hf : IsProperMap f) (hs : Function.Surjective f) :
    IsGδ (range (stoneCechUnit : X → StoneCech X)) ↔
      IsGδ (range (stoneCechUnit : Y → StoneCech Y)) := by
  let p := betaMap f hf.continuous
  have hp : Continuous p := continuous_stoneCechExtend (continuous_stoneCechUnit.comp hf.continuous)
  have hpre : p ⁻¹' range (stoneCechUnit : Y → StoneCech Y) =
      range (stoneCechUnit : X → StoneCech X) := betaMap_preimage_range hf
  constructor
  · intro hX
    have hsurj : Function.Surjective p := betaMap_surjective hf.continuous hs
    obtain ⟨U, hUo, hUeq⟩ := hX.eq_iInter_nat
    let V : ℕ → Set (StoneCech Y) := fun n => (p '' (U n)ᶜ)ᶜ
    have hVo (n : ℕ) : IsOpen (V n) := by
      have hc : IsCompact ((U n)ᶜ) := (hUo n).isClosed_compl.isCompact
      exact (hc.image hp).isClosed.isOpen_compl
    have heq : range (stoneCechUnit : Y → StoneCech Y) = ⋂ n, V n := by
      ext y
      constructor
      · intro hy
        apply mem_iInter.mpr
        intro n
        rintro ⟨x, hx, rfl⟩
        have hx' : x ∈ p ⁻¹' range (stoneCechUnit : Y → StoneCech Y) := hy
        rw [hpre, hUeq] at hx'
        exact hx (mem_iInter.mp hx' n)
      · intro hy
        obtain ⟨x, rfl⟩ := hsurj y
        have hx : x ∈ ⋂ n, U n := by
          apply mem_iInter.mpr
          intro n
          by_contra hnot
          exact (mem_iInter.mp hy n) ⟨x, hnot, rfl⟩
        rw [← hUeq, ← hpre] at hx
        exact hx
    rw [heq]
    exact IsGδ.iInter_of_isOpen hVo
  · intro hY
    rw [← hpre]
    exact isGδ_induced hp hY

/-- Math Workspace anchor: h-dee2962b0d2e43ea
A Gδ compactification witness on the source of a proper surjection
gives the actual Stone–Čech Gδ witness on the target. -/
theorem stoneCech_gdelta_target_of_source_witness
    [T35Space X] [T35Space Y] {f : X → Y}
    (hf : IsProperMap f) (hs : Function.Surjective f)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {e : X → K} (he : IsDenseEmbedding e) (hG : IsGδ (range e)) :
    IsGδ (range (stoneCechUnit : Y → StoneCech Y)) := by
  obtain ⟨U, hU⟩ := exists_complete_open_covers_of_gdelta_compactification he hG
  exact (stoneCech_gdelta_iff_of_proper_surjective hf hs).mp
    (stoneCech_isGdelta_of_complete_open_covers hU)

/-- Math Workspace anchor: h-dee2962b0d2e43ea
A Gδ compactification witness on the target of a proper surjection
gives the actual Stone–Čech Gδ witness on the source. -/
theorem stoneCech_gdelta_source_of_target_witness
    [T35Space X] [T35Space Y] {f : X → Y}
    (hf : IsProperMap f) (hs : Function.Surjective f)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {e : Y → K} (he : IsDenseEmbedding e) (hG : IsGδ (range e)) :
    IsGδ (range (stoneCechUnit : X → StoneCech X)) := by
  obtain ⟨U, hU⟩ := exists_complete_open_covers_of_gdelta_compactification he hG
  exact (stoneCech_gdelta_iff_of_proper_surjective hf hs).mpr
    (stoneCech_isGdelta_of_complete_open_covers hU)

end MathLibrary.Topology.PerfectCechCompleteness
