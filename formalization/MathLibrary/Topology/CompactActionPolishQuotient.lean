import MathLibrary.Topology.CompactActionInvariantComplete
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Polish orbit quotients of compact group actions
-/

open Set Filter Topology TopologicalSpace Metric Function MulAction
open MathLibrary.Topology.CompactActionInvariantMetric
open MathLibrary.Topology.CompactActionInvariantComplete

namespace MathLibrary.Topology.CompactActionPolishQuotient

section Isometric

variable {G X : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [MetricSpace X] [MulAction G X] [ContinuousSMul G X]

/-- The actual nonempty compact orbit of a point. -/
def orbitCompact (x : X) : NonemptyCompacts X :=
  ⟨⟨orbit G x, isCompact_range (continuous_id.smul continuous_const)⟩,
    ⟨x, mem_orbit_self x⟩⟩

@[simp] theorem coe_orbitCompact (x : X) :
    (orbitCompact (G := G) x : Set X) = orbit G x := rfl

theorem orbitCompact_eq_iff {x y : X} :
    orbitCompact (G := G) x = orbitCompact (G := G) y ↔ orbitRel G X x y := by
  rw [orbitRel_apply, ← orbit_eq_iff]
  exact ⟨fun h => congrArg (fun K : NonemptyCompacts X => (K : Set X)) h,
    fun h => NonemptyCompacts.ext h⟩

/-- The real orbit quotient to its actual compact orbit in the hyperspace. -/
def quotientOrbit : Quotient (orbitRel G X) → NonemptyCompacts X :=
  Quotient.lift orbitCompact (fun _ _ h => orbitCompact_eq_iff.mpr h)

@[simp] theorem quotientOrbit_mk (x : X) :
    quotientOrbit (G := G) (Quotient.mk (orbitRel G X) x) = orbitCompact (G := G) x := rfl

variable [IsIsometricSMul G X]

theorem orbitCompact_dist_le (x y : X) :
    dist (orbitCompact (G := G) x) (orbitCompact (G := G) y) ≤ dist x y := by
  rw [Metric.NonemptyCompacts.dist_eq]
  apply hausdorffDist_le_of_mem_dist dist_nonneg
  · rintro _ ⟨g, rfl⟩
    exact ⟨g • y, mem_orbit y g, le_of_eq (dist_smul g x y)⟩
  · rintro _ ⟨g, rfl⟩
    exact ⟨g • x, mem_orbit x g, by rw [dist_smul, dist_comm]⟩

/-- Math Workspace anchor: h-3fe6108ade75437b
The actual Hausdorff distance between two compact orbits is the achieved
minimum distance from the first representative to the second orbit. -/
theorem orbitCompact_dist_min (x y : X) :
    ∃ g : G, dist (orbitCompact (G := G) x) (orbitCompact (G := G) y) = dist x (g • y) ∧
      ∀ h : G, dist x (g • y) ≤ dist x (h • y) := by
  have hc : Continuous (fun g : G => dist x (g • y)) :=
    continuous_const.dist (continuous_id.smul continuous_const)
  obtain ⟨g, _, hg⟩ := (isCompact_univ : IsCompact (univ : Set G)).exists_isMinOn
    Set.univ_nonempty hc.continuousOn
  have he : orbitCompact (G := G) (g • y) = orbitCompact (G := G) y :=
    orbitCompact_eq_iff.mpr (orbitRel_apply.mpr (mem_orbit y g))
  refine ⟨g, le_antisymm ?_ ?_, fun h => hg (mem_univ h)⟩
  · rw [← he]
    exact orbitCompact_dist_le x (g • y)
  · by_contra! h
    have hfin : hausdorffEDist (orbit G x) (orbit G y) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded
        (orbitCompact (G := G) x).nonempty (orbitCompact (G := G) y).nonempty
        (orbitCompact (G := G) x).isCompact.isBounded
        (orbitCompact (G := G) y).isCompact.isBounded
    obtain ⟨z, hz, hzx⟩ := exists_dist_lt_of_hausdorffDist_lt
      (mem_orbit_self x : x ∈ orbit G x) h hfin
    obtain ⟨k, rfl⟩ := hz
    exact (not_lt_of_ge (hg (mem_univ k))) hzx

private theorem quotientOrbit_continuous :
    Continuous (quotientOrbit (G := G) : Quotient (orbitRel G X) → NonemptyCompacts X) := by
  apply Continuous.quotient_lift
  apply LipschitzWith.continuous (K := 1)
  exact LipschitzWith.of_dist_le_mul (fun x y => by simpa using orbitCompact_dist_le (G := G) x y)

omit [IsIsometricSMul G X] in
private theorem quotientOrbit_injective :
    Injective (quotientOrbit (G := G) : Quotient (orbitRel G X) → NonemptyCompacts X) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective b
  exact Quotient.sound (orbitCompact_eq_iff.mp hab)

/-- Math Workspace anchor: h-3fe6108ade75437b
The quotient with its actual quotient topology is a closed subspace of
the Hausdorff hyperspace. -/
theorem quotientOrbit_closedEmbedding :
    IsClosedEmbedding (quotientOrbit (G := G) : Quotient (orbitRel G X) → NonemptyCompacts X) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    quotientOrbit_continuous quotientOrbit_injective
  intro A hA
  apply closure_subset_iff_isClosed.mp
  intro K hK
  obtain ⟨x, hx⟩ := K.nonempty
  have hnear (ε : ℝ) (hε : 0 < ε) :
      ∃ z : X, Quotient.mk (orbitRel G X) z ∈ A ∧ dist x z < ε ∧
        dist K (orbitCompact (G := G) z) < ε := by
    obtain ⟨L, ⟨a, ha, rfl⟩, hL⟩ := Metric.mem_closure_iff.mp hK ε hε
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective a
    have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty
      (orbitCompact (G := G) y).nonempty K.isCompact.isBounded
      (orbitCompact (G := G) y).isCompact.isBounded
    obtain ⟨z, hz, hxz⟩ := exists_dist_lt_of_hausdorffDist_lt hx hL hfin
    have hzrel : orbitRel G X z y := orbitRel_apply.mpr hz
    have hq : Quotient.mk (orbitRel G X) z = Quotient.mk (orbitRel G X) y :=
      Quotient.sound hzrel
    have he := (orbitCompact_eq_iff (G := G)).mpr hzrel
    exact ⟨z, hq ▸ ha, hxz, by rwa [he]⟩
  have hpre : IsClosed ((Quotient.mk (orbitRel G X)) ⁻¹' A) :=
    hA.preimage continuous_quot_mk
  have hxcl : x ∈ closure ((Quotient.mk (orbitRel G X)) ⁻¹' A) :=
    Metric.mem_closure_iff.mpr fun ε hε => by
      obtain ⟨z, hz, hdist, _⟩ := hnear ε hε
      exact ⟨z, hz, hdist⟩
  rw [hpre.closure_eq] at hxcl
  have hEq : K = orbitCompact (G := G) x := by
    by_contra hne
    let r := dist K (orbitCompact (G := G) x)
    have hr : 0 < r := dist_pos.mpr hne
    obtain ⟨z, _, hxz, hKz⟩ := hnear (r/3) (by positivity)
    have hz := orbitCompact_dist_le (G := G) z x
    rw [dist_comm z x] at hz
    have ht := dist_triangle K (orbitCompact (G := G) z) (orbitCompact (G := G) x)
    change r ≤ _ at ht
    linarith
  exact ⟨Quotient.mk (orbitRel G X) x, hxcl, hEq.symm⟩

/-- The actual Hausdorff metric pulled back to the orbit quotient, keeping
its quotient topology. This is not registered as a global instance. -/
@[reducible] noncomputable def quotientMetric :
    MetricSpace (Quotient (orbitRel G X)) :=
  quotientOrbit_closedEmbedding.isEmbedding.comapMetricSpace quotientOrbit

/-- Math Workspace anchor: h-3fe6108ade75437b
The explicitly constructed quotient metric induces the actual quotient topology. -/
theorem quotientMetric_topology :
    (quotientMetric (G := G) (X := X)).toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (Quotient (orbitRel G X))) := rfl

/-- Math Workspace anchor: h-3fe6108ade75437b
The distance in the actual quotient metric is the Hausdorff distance of
the corresponding compact orbits. -/
theorem quotientMetric_dist_eq (a b : Quotient (orbitRel G X)) :
    (quotientMetric (G := G) (X := X)).toDist.dist a b =
      hausdorffDist (↑(quotientOrbit a) : Set X) (↑(quotientOrbit b) : Set X) := rfl

/-- Math Workspace anchor: h-3fe6108ade75437b
In the quotient metric the formula with the minimum of representative
distances is exact. -/
theorem quotientMetric_dist_min (x y : X) :
    ∃ g : G, (quotientMetric (G := G) (X := X)).toDist.dist
      (Quotient.mk (orbitRel G X) x) (Quotient.mk (orbitRel G X) y) =
      dist x (g • y) ∧ ∀ h : G, dist x (g • y) ≤ dist x (h • y) :=
  orbitCompact_dist_min x y

/-- Math Workspace anchor: h-3fe6108ade75437b
The actual Hausdorff quotient metric is complete for a complete source metric. -/
theorem quotientMetric_complete [CompleteSpace X] :
    @CompleteSpace (Quotient (orbitRel G X)) (quotientMetric (G := G) (X := X)).toUniformSpace := by
  letI := quotientMetric (G := G) (X := X)
  have h : Isometry (quotientOrbit (G := G) : Quotient (orbitRel G X) → NonemptyCompacts X) :=
    Isometry.of_dist_eq fun _ _ => rfl
  exact h.isUniformInducing.completeSpace quotientOrbit_closedEmbedding.isClosed_range.isComplete

end Isometric

/-- Math Workspace anchor: h-3fe6108ade75437b
The actual orbit quotient topology of a Polish space acted on by a compact
group continuously is Polish. -/
theorem compact_action_quotient_polish {G X : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [TopologicalSpace X] [PolishSpace X] [MulAction G X]
    [ContinuousSMul G X] : PolishSpace (Quotient (orbitRel G X)) := by
  letI := upgradeIsCompletelyMetrizable X
  let d : MetricSpace X := inferInstance
  have hcomp : @CompleteSpace X d.toUniformSpace := inferInstance
  letI : MetricSpace X := @invariantMetric G X _ _ _ d _ _
  letI : CompleteSpace X := @invariantMetric_complete G X _ _ _ d _ _ hcomp
  letI : IsIsometricSMul G X :=
    ⟨fun g => isometry_iff_dist_eq.mpr (fun x y => @invariantMetric_smul G X _ _ _ d _ _ g x y)⟩
  letI : MetricSpace (Quotient (orbitRel G X)) := quotientMetric
  letI : CompleteSpace (Quotient (orbitRel G X)) := quotientMetric_complete
  haveI : SecondCountableTopology (Quotient (orbitRel G X)) :=
    (quotientOrbit_closedEmbedding (G := G) (X := X)).isEmbedding.secondCountableTopology
  infer_instance

end MathLibrary.Topology.CompactActionPolishQuotient
