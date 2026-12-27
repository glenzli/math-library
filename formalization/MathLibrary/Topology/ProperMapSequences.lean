import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A sequential criterion for proper maps of proper metric spaces
-/

open Set Filter Topology Metric Function Bornology

namespace MathLibrary.Topology.ProperMapSequences

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [ProperSpace X] [ProperSpace Y]

/-- Math Workspace anchor: h-5a00738a2a9ac43d
A continuous map which is not proper has an actual counterexample
sequence escaping every ball at a rate greater than each natural index,
while its entire image is contained in a single compact closed ball. -/
theorem nonproper_fixed_ball_sequence {f : X → Y} (hf : Continuous f)
    (hn : ¬ IsProperMap f) (o : X) (p : Y) :
    ∃ (a : ℕ → X) (R : ℝ),
      (∀ n : ℕ, (n : ℝ) < dist o (a n)) ∧
      (∀ n, f (a n) ∈ closedBall p R) ∧
      Tendsto (fun n => dist o (a n)) atTop atTop ∧
      (¬ Tendsto (fun n => dist p (f (a n))) atTop atTop) ∧
      IsCompact (closedBall p R) := by
  classical
  have hn' : ¬ ∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K) :=
    fun h => hn (isProperMap_iff_isCompact_preimage.mpr ⟨hf,fun _ hK => h _ hK⟩)
  push Not at hn'
  obtain ⟨K,hK,hnot⟩ := hn'
  have hc : IsClosed (f ⁻¹' K) := hK.isClosed.preimage hf
  have hnb : ¬ IsBounded (f ⁻¹' K) :=
    fun hB => hnot (isCompact_of_isClosed_isBounded hc hB)
  have hex (n : ℕ) : ∃ x : X, f x ∈ K ∧ (n : ℝ) < dist o x := by
    by_contra hn
    push Not at hn
    apply hnb
    refine (isBounded_iff_subset_closedBall o).mpr ⟨n,?_⟩
    intro x hx
    exact mem_closedBall'.mpr (hn x hx)
  choose a ha hd using hex
  obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall p).mp hK.isBounded
  have hR' (n : ℕ) : f (a n) ∈ closedBall p R := hR (ha n)
  have hdiv : Tendsto (fun n => dist o (a n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (hd n).le) tendsto_natCast_atTop_atTop
  refine ⟨a,R,hd,hR',hdiv,?_,isCompact_closedBall p R⟩
  intro hg
  obtain ⟨n,hh⟩ := ((tendsto_atTop.mp hg) (R+1)).exists
  have hle := mem_closedBall'.mp (hR' n)
  linarith

/-- Math Workspace anchor: h-5a00738a2a9ac43d
Proper maps preserve the escape-to-infinity behavior of every actual
sequence in a proper metric space. -/
theorem proper_preserves_escape {f : X → Y} (hf : IsProperMap f) (o : X) (p : Y)
    (a : ℕ → X) (ha : Tendsto (fun n => dist o (a n)) atTop atTop) :
    Tendsto (fun n => dist p (f (a n))) atTop atTop := by
  have hseq : Tendsto a atTop (cocompact X) := by
    rw [← comap_dist_left_atTop_eq_cocompact o]
    exact tendsto_comap_iff.mpr ha
  have hf' : Tendsto f (cocompact X) (cocompact Y) :=
    (isProperMap_iff_tendsto_cocompact.mp hf).2
  exact (tendsto_dist_left_cocompact_atTop p).comp (hf'.comp hseq)

/-- Math Workspace anchor: h-5a00738a2a9ac43d
The precise sequential criterion: a continuous map of proper metric
spaces is proper if and only if it takes every sequence escaping to
infinity (measured from one fixed center) to one escaping to infinity. -/
theorem proper_iff_escaping_sequences {f : X → Y} (hf : Continuous f) (o : X) (p : Y) :
    IsProperMap f ↔
      ∀ a : ℕ → X, Tendsto (fun n => dist o (a n)) atTop atTop →
        Tendsto (fun n => dist p (f (a n))) atTop atTop := by
  constructor
  · intro h a ha
    exact proper_preserves_escape h o p a ha
  · intro h
    by_contra hn
    obtain ⟨a,R,_,_,ha,hb,_⟩ := nonproper_fixed_ball_sequence hf hn o p
    exact hb (h a ha)

/-- Math Workspace anchor: h-5a00738a2a9ac43d
Equivalently, the preimage of every compact set is compact exactly
when every distance-divergent sequence has distance-divergent image. -/
theorem compact_preimages_iff_escaping_sequences {f : X → Y} (hf : Continuous f)
    (o : X) (p : Y) :
    (∀ K : Set Y, IsCompact K → IsCompact (f ⁻¹' K)) ↔
      ∀ a : ℕ → X, Tendsto (fun n => dist o (a n)) atTop atTop →
        Tendsto (fun n => dist p (f (a n))) atTop atTop := by
  rw [← proper_iff_escaping_sequences hf o p, isProperMap_iff_isCompact_preimage]
  exact ⟨fun h => ⟨hf,fun _ hK => h _ hK⟩,fun h _ hK => h.2 hK⟩

end MathLibrary.Topology.ProperMapSequences
