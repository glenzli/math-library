import Mathlib.Topology.UnitInterval
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.DenseEmbedding

/-!
# The Samuel compactification as the closure of all uniformly continuous readings
-/

open Set Filter Topology TopologicalSpace Metric

namespace MathLibrary.Topology.SamuelCompactification

/-- All uniformly continuous unit-interval-valued functions on the given metric space. -/
abbrev Coordinates (X : Type*) [MetricSpace X] :=
  { f : X → unitInterval // UniformContinuous f }

/-- The evaluation map into the actual product of unit intervals. -/
def evaluation {X : Type*} [MetricSpace X] (x : X) : Coordinates X → unitInterval :=
  fun f => f.val x

/-- The actual Samuel compactification, with the subspace topology and uniformity
of the closure of the evaluation image in the product of unit intervals. -/
abbrev Samuel (X : Type*) [MetricSpace X] :=
  ↥(closure (range (evaluation : X → Coordinates X → unitInterval)))

def samuelUnit {X : Type*} [MetricSpace X] (x : X) : Samuel X :=
  ⟨evaluation x, subset_closure (mem_range_self x)⟩

theorem uniformContinuous_evaluation {X : Type*} [MetricSpace X] :
    UniformContinuous (evaluation : X → Coordinates X → unitInterval) :=
  uniformContinuous_pi.mpr (fun f => f.property)

theorem uniformContinuous_samuelUnit {X : Type*} [MetricSpace X] :
    UniformContinuous (samuelUnit : X → Samuel X) :=
  uniformContinuous_evaluation.subtype_mk (fun x => subset_closure (mem_range_self x))

instance samuelCompactSpace (X : Type*) [MetricSpace X] : CompactSpace (Samuel X) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

private theorem denseRange_samuelUnit {X : Type*} [MetricSpace X] :
    DenseRange (samuelUnit : X → Samuel X) := by
  let h : range (evaluation : X → Coordinates X → unitInterval) ⊆
      closure (range (evaluation : X → Coordinates X → unitInterval)) := subset_closure
  have hd : DenseRange (Set.inclusion h) := (denseRange_inclusion_iff h).mpr subset_rfl
  exact hd.comp Set.rangeFactorization_surjective.denseRange (continuous_inclusion h)

private noncomputable def distanceCoordinate {X : Type*} [MetricSpace X] (x : X) :
    Coordinates X :=
  ⟨fun y => ⟨min 1 (dist y x), ⟨le_min zero_le_one dist_nonneg, min_le_left _ _⟩⟩,
    ((LipschitzWith.dist_left x).const_min 1).uniformContinuous.subtype_mk _⟩

private theorem samuelUnit_injective {X : Type*} [MetricSpace X] :
    Function.Injective (samuelUnit : X → Samuel X) := by
  intro x y h
  have he := congrArg (fun z : Samuel X => (z.val (distanceCoordinate x) : ℝ)) h
  change min 1 (dist x x) = min 1 (dist y x) at he
  rw [dist_self, min_eq_right zero_le_one] at he
  by_cases hd : dist y x ≤ 1
  · rw [min_eq_right hd] at he
    exact (eq_of_dist_eq_zero he.symm).symm
  · rw [min_eq_left (le_of_lt (lt_of_not_ge hd))] at he
    norm_num at he

/-- Math Workspace anchor: h-ab0c9556c1dc6c07
The actual evaluation map into this compactification is a dense embedding.
The clipped distance readings induce all original small metric neighborhoods. -/
theorem samuelUnit_isDenseEmbedding {X : Type*} [MetricSpace X] :
    IsDenseEmbedding (samuelUnit : X → Samuel X) := by
  refine IsDenseEmbedding.mk' _ uniformContinuous_samuelUnit.continuous
    denseRange_samuelUnit samuelUnit_injective ?_
  intro x s hs
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
  let δ := min r (1/2)
  have hδ : 0 < δ := lt_min hr (by norm_num)
  have hδr : δ ≤ r := min_le_left _ _
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let U : Set (Samuel X) := { z | (z.val (distanceCoordinate x) : ℝ) < δ }
  have ho : IsOpen U := isOpen_lt
    (continuous_subtype_val.comp ((continuous_apply (distanceCoordinate x)).comp continuous_subtype_val))
    continuous_const
  have hu : samuelUnit x ∈ U := by
    change min 1 (dist x x) < δ
    simpa using hδ
  refine ⟨U, ho.mem_nhds hu, ?_⟩
  intro y hy
  change min 1 (dist y x) < δ at hy
  have hdy : dist y x < δ := (min_lt_iff.mp hy).resolve_left (not_lt_of_ge hδ1)
  exact hball (mem_ball.mpr (hdy.trans_le hδr))

/-- Math Workspace anchor: h-ab0c9556c1dc6c07
A function to the unit interval extends continuously over the actual Samuel
compactification precisely when it is uniformly continuous. -/
theorem samuel_extension_iff {X : Type*} [MetricSpace X] (g : X → unitInterval) :
    (∃ h : Samuel X → unitInterval, Continuous h ∧ ∀ x, h (samuelUnit x) = g x)
      ↔ UniformContinuous g := by
  constructor
  · rintro ⟨h, hc, he⟩
    have hu : UniformContinuous (h ∘ (samuelUnit : X → Samuel X)) :=
      (CompactSpace.uniformContinuous_of_continuous hc).comp uniformContinuous_samuelUnit
    have heq : h ∘ samuelUnit = g := funext he
    rwa [heq] at hu
  · intro hg
    let f : Coordinates X := ⟨g, hg⟩
    exact ⟨fun z => z.val f, (continuous_apply f).comp continuous_subtype_val, fun _ => rfl⟩

end MathLibrary.Topology.SamuelCompactification
