import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Continuous surjective interval images are locally connected

Uniform continuity and compactness yield a finite family of small
compact connected images of (possibly clipped) closed real intervals.
The union of the members containing a point is preconnected, lies in
its prescribed neighborhood, and is a neighborhood because the
remaining finitely many compact members are closed. This establishes
the local connectedness asserted in the source.
-/

open Set Filter Topology TopologicalSpace Metric
open scoped unitInterval

namespace MathLibrary.Topology.IntervalImageLocalConnected

variable {X : Type*} [MetricSpace X]

private theorem interval_closedBall_preconnected (t : I) (r : ℝ) :
    IsPreconnected (closedBall t r) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have he : (Subtype.val : I → ℝ) '' closedBall t r =
      Icc (0:ℝ) 1 ∩ closedBall t.val r := by
    ext y
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s.property,hs⟩
    · rintro ⟨hy,hyb⟩
      exact ⟨⟨y,hy⟩,hyb,rfl⟩
  rw [he, Real.closedBall_eq_Icc, Set.Icc_inter_Icc]
  exact isPreconnected_Icc

/-- Math Workspace anchor: h-422aaf79aea2ac6a a continuous surjective unit-interval map yields finite
covers by nonempty compact connected sets of strictly small diameter. -/
theorem interval_image_small_connected_cover {p : I → X} (hp : Continuous p)
    (hs : Function.Surjective p) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (Set X),
      (∀ A ∈ F, IsCompact A ∧ IsConnected A ∧ Metric.diam A < ε) ∧
      (⋃ A ∈ F, A) = univ := by
  classical
  obtain ⟨δ,hδ,huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hp) (ε/2) (half_pos hε)
  let r := δ / 3
  have hr : 0 < r := by dsimp [r]; positivity
  have hrδ : 2*r < δ := by dsimp [r]; linarith
  have hcov : (univ : Set I) ⊆ ⋃ t : I, ball t r :=
    fun t _ => mem_iUnion.mpr ⟨t,mem_ball_self hr⟩
  obtain ⟨K,hK⟩ := isCompact_univ.elim_finite_subcover (fun t : I => ball t r)
    (fun _ => isOpen_ball) hcov
  let A (t : I) := p '' (closedBall t r)
  let F := K.image A
  have hAc (t : I) : IsCompact (A t) := isClosed_closedBall.isCompact.image hp
  have hAconn (t : I) : IsConnected (A t) :=
    ⟨⟨p t,⟨t,mem_closedBall_self hr.le,rfl⟩⟩,
      (interval_closedBall_preconnected t r).image p hp.continuousOn⟩
  have hAdiam (t : I) : Metric.diam (A t) < ε := by
    apply (Metric.diam_le_of_forall_dist_le (half_pos hε).le ?_).trans_lt (by linarith)
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    have hab : dist a b < δ := by
      have hh : dist a b ≤ 2*r := by
        have h₁ := mem_closedBall.mp ha
        have h₂ := mem_closedBall.mp hb
        linarith [dist_triangle_right a b t]
      exact hh.trans_lt hrδ
    exact (huc hab).le
  refine ⟨F,?_,eq_univ_iff_forall.mpr ?_⟩
  · intro U hU
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hU
    exact ⟨hAc t,hAconn t,hAdiam t⟩
  · intro x
    obtain ⟨t,rfl⟩ := hs x
    obtain ⟨u,hu,hut⟩ := mem_iUnion₂.mp (hK (mem_univ t))
    exact mem_iUnion₂.mpr ⟨A u,Finset.mem_image.mpr ⟨u,hu,rfl⟩,
      ⟨t,ball_subset_closedBall hut,rfl⟩⟩

private theorem locallyConnected_of_small_compact_connected_cover
    (h : ∀ ε > 0, ∃ F : Finset (Set X),
      (∀ A ∈ F, IsCompact A ∧ IsConnected A ∧ Metric.diam A < ε) ∧
        (⋃ A ∈ F, A) = univ) : LocallyConnectedSpace X := by
  classical
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨F,hF,hcov⟩ := h r hr
  let J := {A : ↥F // x ∈ A.val}
  let V : Set X := ⋃ j : J, j.val.val
  have hVconn : IsPreconnected V := by
    apply isPreconnected_iUnion
    · exact ⟨x,mem_iInter.mpr (fun j => j.property)⟩
    · intro j
      exact (hF j.val.val j.val.property).2.1.isPreconnected
  have hVsub : V ⊆ U := by
    intro y hy
    obtain ⟨j,hjy⟩ := mem_iUnion.mp hy
    have hprops := hF j.val.val j.val.property
    have hd : dist y x ≤ Metric.diam j.val.val :=
      Metric.dist_le_diam_of_mem hprops.1.isBounded hjy j.property
    exact hball (mem_ball.mpr (hd.trans_lt hprops.2.2))
  let G := F.filter (fun A => x ∉ A)
  let W : Set X := (⋃ A ∈ G, A)ᶜ
  have hWopen : IsOpen W := by
    have hc : IsClosed (⋃ A ∈ G, A) :=
      isClosed_biUnion_finset fun A hA => (hF A (Finset.mem_filter.mp hA).1).1.isClosed
    exact hc.isOpen_compl
  have hxW : x ∈ W := by
    intro hx
    obtain ⟨A,hA,hxA⟩ := mem_iUnion₂.mp hx
    exact (Finset.mem_filter.mp hA).2 hxA
  have hWV : W ⊆ V := by
    intro y hy
    have hy' : y ∈ ⋃ A ∈ F, A := by rw [hcov]; trivial
    obtain ⟨A,hA,hyA⟩ := mem_iUnion₂.mp hy'
    have hxA : x ∈ A := by
      by_contra hx'
      exact hy (mem_iUnion₂.mpr ⟨A,Finset.mem_filter.mpr ⟨hA,hx'⟩,hyA⟩)
    exact mem_iUnion.mpr ⟨⟨⟨A,hA⟩,hxA⟩,hyA⟩
  exact ⟨V,Filter.mem_of_superset (hWopen.mem_nhds hxW) hWV,hVconn,hVsub⟩

/-- Math Workspace anchor: h-422aaf79aea2ac6a actual continuous surjective interval image is nonempty,
compact, connected, and locally connected. -/
theorem interval_image_properties {p : I → X} (hp : Continuous p)
    (hs : Function.Surjective p) :
    Nonempty X ∧ CompactSpace X ∧ ConnectedSpace X ∧ LocallyConnectedSpace X := by
  refine ⟨⟨p 0⟩, ?_, hs.connectedSpace hp, ?_⟩
  · exact ⟨hs.range_eq ▸ isCompact_range hp⟩
  · exact locallyConnected_of_small_compact_connected_cover
      (fun _ hε => interval_image_small_connected_cover hp hs hε)

end MathLibrary.Topology.IntervalImageLocalConnected
