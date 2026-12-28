import MathLibrary.Topology.BiinvariantCosetMetric
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Completeness of the coset metric of a complete metric group

The exact quotient metric is the one established in 194.1. No proper
metric or existence of distance-minimizing representatives is assumed.
We choose representatives successively with prescribed strict bounds
on consecutive distances, and then use the summable geometric bounds.
-/

open Set Filter Topology Metric
open MathLibrary.Topology.BiinvariantCosetMetric

namespace MathLibrary.Topology.CompleteCosetQuotient

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
variable (H : Subgroup G) (hright : ∀ a x y : G, dist (x * a) (y * a) = dist x y)
variable (hH : IsClosed (H : Set G))

/-- A sequence with strict consecutive quotient bounds has compatible
representatives satisfying the same strict bounds. -/
theorem lift_controlled (u : ℕ → G ⧸ H) (B : ℕ → ℝ) :
    letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
    (∀ n, dist (u n) (u (n + 1)) < B n) →
      ∃ v : ℕ → G, (∀ n, QuotientGroup.mk (v n) = u n) ∧
        ∀ n, dist (v n) (v (n + 1)) < B n := by
  letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
  intro hu
  classical
  let F := fun n : ℕ => {x : G // QuotientGroup.mk x = u n}
  have step (n : ℕ) (x : F n) :
      ∃ y : F (n + 1), dist (x : G) (y : G) < B n := by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (u (n + 1))
    have hd : cosetDist H (QuotientGroup.mk (x : G)) (QuotientGroup.mk y) < B n := by
      rw [x.property, hy]
      exact hu n
    obtain ⟨h, hh⟩ := (cosetDist_mk_lt_iff H hright _ _ _).mp hd
    refine ⟨⟨y * (h : G), ?_⟩, hh⟩
    rw [mk_mul_subgroup H y h, hy]
  choose next hnext using step
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (u 0)
  let v : ∀ n, F n := Nat.rec (⟨x, hx⟩ : F 0) next
  refine ⟨fun n => (v n).val, fun n => (v n).property, ?_⟩
  intro n
  exact hnext n (v n)

variable [CompleteSpace G]

/-- Completeness of the genuine metric on the coset space.
Math Workspace anchor: h-7ae13b669cd1384a
-/
theorem quotient_complete :
    letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
    CompleteSpace (G ⧸ H) := by
  letI : MetricSpace (G ⧸ H) := quotientMetric H hright hH
  refine Metric.complete_of_convergent_controlled_sequences (fun n => ((1 : ℝ) / 2) ^ n)
    (by intro n; positivity) ?_
  intro u hu
  have hcon : ∀ n, dist (u n) (u (n + 1)) < ((1 : ℝ) / 2) ^ n :=
    fun n => hu n n (n + 1) le_rfl (Nat.le_succ n)
  obtain ⟨v, hv, hd⟩ := lift_controlled H hright hH u _ hcon
  have hc : CauchySeq v :=
    cauchySeq_of_dist_le_of_summable _ (fun n => (hd n).le) summable_geometric_two
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨QuotientGroup.mk g, ?_⟩
  have hcont : Continuous (QuotientGroup.mk : G → G ⧸ H) := QuotientGroup.continuous_mk
  have ht := hcont.continuousAt.tendsto.comp hg
  exact ht.congr (fun n => hv n)

end MathLibrary.Topology.CompleteCosetQuotient
