import MathLibrary.Topology.SamuelCompactification
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Extensions from the Samuel compactification to compact metric targets
-/

open Set Filter Topology TopologicalSpace

namespace MathLibrary.Topology.SamuelCompactTarget

open SamuelCompactification

variable {X K : Type*} [MetricSpace X] [MetricSpace K]

/-- Reindex a tuple of actual uniformly continuous readings by composition
with a uniformly continuous map. -/
private def cubeMap (p : X → K) (hp : UniformContinuous p)
    (z : Coordinates X → unitInterval) : Coordinates K → unitInterval :=
  fun f => z ⟨f.val ∘ p, f.property.comp hp⟩

private theorem cubeMap_continuous (p : X → K) (hp : UniformContinuous p) :
    Continuous (cubeMap p hp) :=
  continuous_pi (fun _ => continuous_apply _)

private theorem cubeMap_mem_closure (p : X → K) (hp : UniformContinuous p) (z : Samuel X) :
    cubeMap p hp z.val ∈ closure (range (evaluation : K → Coordinates K → unitInterval)) := by
  have hsub : range (evaluation : X → Coordinates X → unitInterval) ⊆
      (cubeMap p hp) ⁻¹' closure (range (evaluation : K → Coordinates K → unitInterval)) := by
    rintro _ ⟨x, rfl⟩
    apply subset_closure
    exact ⟨p x, rfl⟩
  exact closure_minimal hsub
    (isClosed_closure.preimage (cubeMap_continuous p hp)) z.property

/-- The genuine map between evaluation closures, induced by pullback of all
unit-interval coordinates. -/
def samuelMap (p : X → K) (hp : UniformContinuous p) (z : Samuel X) : Samuel K :=
  ⟨cubeMap p hp z.val, cubeMap_mem_closure p hp z⟩

theorem samuelMap_continuous (p : X → K) (hp : UniformContinuous p) :
    Continuous (samuelMap p hp) :=
  ((cubeMap_continuous p hp).comp continuous_subtype_val).subtype_mk _

theorem samuelMap_unit (p : X → K) (hp : UniformContinuous p) (x : X) :
    samuelMap p hp (samuelUnit x) = samuelUnit (p x) :=
  Subtype.ext rfl

private theorem samuelUnit_surjective (K : Type*) [MetricSpace K] [CompactSpace K] :
    Function.Surjective (samuelUnit : K → Samuel K) := by
  have hclosed : IsClosed (range (samuelUnit : K → Samuel K)) :=
    (isCompact_range samuelUnit_isDenseEmbedding.continuous).isClosed
  rw [← range_eq_univ, ← hclosed.closure_eq]
  exact samuelUnit_isDenseEmbedding.dense.closure_range

/-- A compact metric space has no extra points in its Samuel compactification.
The homeomorphism is the original evaluation embedding, not an arbitrary one. -/
noncomputable def compactSamuelHomeomorph (K : Type*) [MetricSpace K] [CompactSpace K] :
    K ≃ₜ Samuel K :=
  (Equiv.ofBijective samuelUnit
    ⟨samuelUnit_isDenseEmbedding.injective, samuelUnit_surjective K⟩).toHomeomorphOfIsInducing
      samuelUnit_isDenseEmbedding.isInducing

theorem compactSamuelHomeomorph_apply (K : Type*) [MetricSpace K] [CompactSpace K] (y : K) :
    compactSamuelHomeomorph K y = samuelUnit y := rfl

/-- Math Workspace anchor: h-e4fbc71c07940853
A map into a compact metric space admits a unique continuous extension from
the actual Samuel compactification precisely when it is uniformly continuous. -/
theorem samuel_unique_extension_compact_iff [CompactSpace K] (p : X → K) :
    (∃! q : Samuel X → K, Continuous q ∧ ∀ x, q (samuelUnit x) = p x)
      ↔ UniformContinuous p := by
  constructor
  · rintro ⟨q, ⟨hq, he⟩, -⟩
    have hu : UniformContinuous (q ∘ (samuelUnit : X → Samuel X)) :=
      (CompactSpace.uniformContinuous_of_continuous hq).comp uniformContinuous_samuelUnit
    have heq : q ∘ samuelUnit = p := funext he
    rwa [heq] at hu
  · intro hp
    let e := compactSamuelHomeomorph K
    let q : Samuel X → K := e.symm ∘ samuelMap p hp
    have hq : Continuous q := e.symm.continuous.comp (samuelMap_continuous p hp)
    have he (x : X) : q (samuelUnit x) = p x := by
      change e.symm (samuelMap p hp (samuelUnit x)) = p x
      rw [samuelMap_unit, ← compactSamuelHomeomorph_apply K]
      exact e.symm_apply_apply _
    refine ⟨q, ⟨hq, he⟩, ?_⟩
    intro q' hq'
    apply samuelUnit_isDenseEmbedding.dense.equalizer hq'.1 hq
    funext x
    exact (hq'.2 x).trans (he x).symm

end MathLibrary.Topology.SamuelCompactTarget
