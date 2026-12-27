import MathLibrary.Topology.FellCompactMetrizable
import MathLibrary.Topology.KuratowskiTruncatedDistance
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/-!
# The explicit truncated-distance series metric on the Fell hyperspace
-/

open Set Filter Topology TopologicalSpace Metric
open scoped BigOperators

namespace MathLibrary.Topology.FellTruncatedMetric

open FellOnePoint FellCompactMetrizable KuratowskiLimits KuratowskiTruncatedDistance

variable {X : Type*} [MetricSpace X]

/-- The supremum of real distances on the closed ball of radius n+1. -/
noncomputable def deviation (o : X) (n : ℕ) (F G : Fell X) : ℝ :=
  sSup ((fun x => dist (truncatedDistance F.carrier x) (truncatedDistance G.carrier x)) ''
    closedBall o ((n+1 : ℕ) : ℝ))

/-- The textbook series with zero-based indexing (j = n+1). -/
noncomputable def fellDistance (o : X) (F G : Fell X) : ℝ :=
  ∑' n : ℕ, (1/2 : ℝ)^(n+1) * deviation o n F G

private theorem rho_dist_le_one (F G : Fell X) (x : X) :
    dist (truncatedDistance F.carrier x) (truncatedDistance G.carrier x) ≤ 1 := by
  rw [Real.dist_eq, abs_le]
  obtain ⟨h₁, h₂⟩ := truncatedDistance_bounds F.carrier x
  obtain ⟨h₃, h₄⟩ := truncatedDistance_bounds G.carrier x
  constructor <;> linarith

private theorem deviation_bdd (o : X) (n : ℕ) (F G : Fell X) :
    BddAbove ((fun x => dist (truncatedDistance F.carrier x) (truncatedDistance G.carrier x)) ''
      closedBall o ((n+1 : ℕ) : ℝ)) :=
  ⟨1, by rintro _ ⟨x, -, rfl⟩; exact rho_dist_le_one F G x⟩

private theorem deviation_le_of_ballwise (o : X) (n : ℕ) (F G : Fell X) {b : ℝ}
    (h : ∀ x ∈ closedBall o ((n+1 : ℕ) : ℝ),
      dist (truncatedDistance F.carrier x) (truncatedDistance G.carrier x) ≤ b) :
    deviation o n F G ≤ b := by
  apply csSup_le
  · exact ⟨_, o, mem_closedBall_self (by positivity), rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact h x hx

private theorem dist_le_deviation (o : X) (n : ℕ) (F G : Fell X) {x : X}
    (hx : x ∈ closedBall o ((n+1 : ℕ) : ℝ)) :
    dist (truncatedDistance F.carrier x) (truncatedDistance G.carrier x) ≤ deviation o n F G :=
  le_csSup (deviation_bdd o n F G) ⟨x, hx, rfl⟩

private theorem deviation_bounds (o : X) (n : ℕ) (F G : Fell X) :
    0 ≤ deviation o n F G ∧ deviation o n F G ≤ 1 :=
  ⟨dist_nonneg.trans (dist_le_deviation o n F G (mem_closedBall_self (by positivity) : o ∈ _)),
    deviation_le_of_ballwise o n F G (fun x _ => rho_dist_le_one F G x)⟩

private theorem deviation_self (o : X) (n : ℕ) (F : Fell X) : deviation o n F F = 0 :=
  le_antisymm (deviation_le_of_ballwise o n F F (fun _ _ => by simp)) (deviation_bounds o n F F).1

private theorem deviation_comm (o : X) (n : ℕ) (F G : Fell X) :
    deviation o n F G = deviation o n G F := by
  unfold deviation
  simp only [dist_comm (truncatedDistance F.carrier _) (truncatedDistance G.carrier _)]

private theorem deviation_triangle (o : X) (n : ℕ) (F G H : Fell X) :
    deviation o n F H ≤ deviation o n F G + deviation o n G H := by
  apply deviation_le_of_ballwise
  intro x hx
  exact (dist_triangle _ (truncatedDistance G.carrier x) _).trans
    (add_le_add (dist_le_deviation o n F G hx) (dist_le_deviation o n G H hx))

private theorem summable_weight : Summable (fun n : ℕ => (1/2 : ℝ)^(n+1)) := by
  simpa [pow_succ] using summable_geometric_two.mul_right (1/2 : ℝ)

private theorem summable_fellDistance (o : X) (F G : Fell X) :
    Summable (fun n : ℕ => (1/2 : ℝ)^(n+1) * deviation o n F G) := by
  apply summable_weight.of_nonneg_of_le
  · intro n; exact mul_nonneg (by positivity) (deviation_bounds o n F G).1
  · intro n
    exact mul_le_of_le_one_right (by positivity) (deviation_bounds o n F G).2

private theorem term_le_fellDistance (o : X) (n : ℕ) (F G : Fell X) :
    (1/2 : ℝ)^(n+1) * deviation o n F G ≤ fellDistance o F G :=
  (summable_fellDistance o F G).le_tsum n
    (fun k _ => mul_nonneg (by positivity) (deviation_bounds o k F G).1)

private theorem fellDistance_self (o : X) (F : Fell X) : fellDistance o F F = 0 := by
  simp [fellDistance, deviation_self]

private theorem fellDistance_comm (o : X) (F G : Fell X) :
    fellDistance o F G = fellDistance o G F := by
  unfold fellDistance
  simp only [deviation_comm o _ F G]

private theorem fellDistance_triangle (o : X) (F G H : Fell X) :
    fellDistance o F H ≤ fellDistance o F G + fellDistance o G H := by
  unfold fellDistance
  rw [← (summable_fellDistance o F G).tsum_add (summable_fellDistance o G H)]
  apply (summable_fellDistance o F H).tsum_le_tsum
  · intro n
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (deviation_triangle o n F G H) (by positivity)
  · exact (summable_fellDistance o F G).add (summable_fellDistance o G H)

private theorem fellDistance_eq_zero (o : X) (F G : Fell X) :
    fellDistance o F G = 0 → F = G := by
  intro h
  apply Fell.ext
  ext x
  obtain ⟨n, hn⟩ := exists_nat_ge (dist x o)
  have hx : x ∈ closedBall o ((n+1 : ℕ) : ℝ) := by
    apply mem_closedBall.mpr
    push_cast
    linarith
  have hd := term_le_fellDistance o n F G
  rw [h] at hd
  have hd0 : deviation o n F G ≤ 0 :=
    nonpos_of_mul_nonpos_right hd (by positivity)
  have hv := dist_le_deviation o n F G hx
  have he : truncatedDistance F.carrier x = truncatedDistance G.carrier x :=
    eq_of_dist_eq_zero (le_antisymm (hv.trans hd0) dist_nonneg)
  rw [← truncatedDistance_eq_zero_iff F.closed, ← truncatedDistance_eq_zero_iff G.closed, he]

@[implicit_reducible] private noncomputable def seriesMetric (o : X) : MetricSpace (Fell X) where
  dist := fellDistance o
  dist_self := fellDistance_self o
  dist_comm := fellDistance_comm o
  dist_triangle := fellDistance_triangle o
  eq_of_dist_eq_zero := fellDistance_eq_zero o _ _

private theorem fell_tendsto_iff_kuratowski [ProperSpace X] (F : ℕ → Fell X) (A : Fell X) :
    Tendsto F atTop (𝓝 A) ↔ KuratowskiConverges (fun n => (F n).carrier) A.carrier := by
  change Tendsto F atTop (@nhds _ (generateFrom (fellSubbase X)) A) ↔ _
  rw [tendsto_nhds_generateFrom_iff, kuratowski_iff_hit_miss _ A.closed]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro U ho hU
      have he := h {G : Fell X | (G.carrier ∩ U).Nonempty}
        (Or.inl ⟨U, ho, rfl⟩) (by simpa [inter_comm] using hU)
      simpa [inter_comm] using he
    · intro K hk hd
      have he := h {G : Fell X | Disjoint G.carrier K}
        (Or.inr ⟨K, hk, rfl⟩) hd.symm
      simpa [disjoint_comm] using he
  · rintro ⟨hh, hm⟩ _ (⟨U, hu, rfl⟩ | ⟨K, hk, rfl⟩) ha
    · simpa [inter_comm] using hh U hu (by simpa [inter_comm] using ha)
    · simpa [disjoint_comm] using hm K hk ha.symm

private theorem series_tendsto_zero [ProperSpace X] (o : X) (F : ℕ → Fell X) (A : Fell X)
    (h : ∀ K : Set X, IsCompact K →
      TendstoUniformlyOn (fun n => truncatedDistance (F n).carrier)
        (truncatedDistance A.carrier) atTop K) :
    Tendsto (fun m => fellDistance o (F m) A) atTop (𝓝 0) := by
  have hdev (n : ℕ) : Tendsto (fun m => deviation o n (F m) A) atTop (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro b hb
      exact Eventually.of_forall fun m => hb.trans_le (deviation_bounds o n (F m) A).1
    · intro b hb
      have he := Metric.tendstoUniformlyOn_iff.mp
        (h _ (isCompact_closedBall o ((n+1 : ℕ) : ℝ))) (b/2) (half_pos hb)
      filter_upwards [he] with m hm
      have hle := deviation_le_of_ballwise o n (F m) A (b := b/2) fun x hx =>
        by simpa [dist_comm] using (hm x hx).le
      linarith
  have hs := tendsto_tsum_of_dominated_convergence
    (f := fun m n : ℕ => (1/2 : ℝ)^(n+1) * deviation o n (F m) A)
    (g := fun _ : ℕ => (0 : ℝ)) summable_weight
    (fun n => by simpa using (hdev n).const_mul ((1/2 : ℝ)^(n+1)))
    (Eventually.of_forall fun m n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (deviation_bounds o n (F m) A).1)]
      exact mul_le_of_le_one_right (by positivity) (deviation_bounds o n (F m) A).2)
  simpa [fellDistance] using hs

private theorem seriesMetric_topology [ProperSpace X] (o : X) :
    (seriesMetric o).toUniformSpace.toTopologicalSpace = instFellTopology X := by
  letI : Nonempty X := ⟨o⟩
  obtain ⟨hcpt, _, hmet⟩ := fell_compact_t2_metrizable (X := X)
  letI : @MetrizableSpace (Fell X) (instFellTopology X) := hmet
  have hseq : @SequentialSpace (Fell X) (instFellTopology X) := inferInstance
  let t := (seriesMetric o).toUniformSpace.toTopologicalSpace
  have hT2 : @T2Space (Fell X) t := by
    letI : MetricSpace (Fell X) := seriesMetric o
    exact inferInstance
  have hc : @Continuous (Fell X) (Fell X) (instFellTopology X) t id := by
    apply @SeqContinuous.continuous (Fell X) (Fell X) (instFellTopology X) t hseq id
    intro f a hf
    change Tendsto f atTop (@nhds _ t a)
    have hkur := (fell_tendsto_iff_kuratowski f a).mp hf
    have hu := (kuratowski_iff_truncated_distance (fun n => (f n).carrier) a.closed).2.mp
      ((kuratowski_iff_truncated_distance (fun n => (f n).carrier) a.closed).1.mp hkur)
    have hs := series_tendsto_zero o f a hu
    rw [@Metric.tendsto_nhds _ _ (seriesMetric o).toPseudoMetricSpace]
    intro ε hε
    have he := tendsto_order.mp hs
    exact he.2 ε hε
  have hHomeo : @IsHomeomorph (Fell X) (Fell X) (instFellTopology X) t id :=
    (@isHomeomorph_iff_continuous_bijective (Fell X) (Fell X) (instFellTopology X) t id hcpt hT2).mpr
      ⟨hc, Function.bijective_id⟩
  have hi := @IsHomeomorph.isInducing (Fell X) (Fell X) (instFellTopology X) t id hHomeo
  have he := @IsInducing.eq_induced (Fell X) (Fell X) (instFellTopology X) t id hi
  rw [@induced_id _ t] at he
  exact he.symm

/-- Math Workspace anchor: h-daf86625026055f9
The explicit geometric series of local truncated-distance suprema is a
metric on the real Fell hyperspace, and the resulting topology is exactly
the independently generated Fell topology. -/
theorem fellDistance_is_compatible_metric [ProperSpace X] (o : X) :
    ∃ m : MetricSpace (Fell X), m.toUniformSpace.toTopologicalSpace = instFellTopology X ∧
      ∀ F G, m.toDist.dist F G = fellDistance o F G :=
  ⟨seriesMetric o, seriesMetric_topology o, fun _ _ => rfl⟩

end MathLibrary.Topology.FellTruncatedMetric
