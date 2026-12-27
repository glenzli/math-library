import MathLibrary.Topology.CompactIsometry
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Algebra.Group.Defs

/-!
# Compactness of the isometry group in its uniform metric
-/

open Set Filter Topology Metric TopologicalSpace BoundedContinuousFunction

namespace MathLibrary.Topology.CompactIsometryGroup

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Realize an isometric equivalence as a bounded continuous map. -/
noncomputable def toBounded (e : X ≃ᵢ X) : X →ᵇ X :=
  BoundedContinuousFunction.mkOfCompact ⟨e, e.continuous⟩

@[simp] private theorem toBounded_apply (e : X ≃ᵢ X) (x : X) : toBounded e x = e x := rfl

private theorem toBounded_injective : Function.Injective (toBounded (X := X)) := by
  intro e f h
  apply IsometryEquiv.ext
  intro x
  have hh := congrArg (fun b : X →ᵇ X => b x) h
  simpa only [toBounded_apply] using hh

/-- The uniform metric on the existing group of isometric equivalences.
Not installed globally: opt in by using this explicit metric. -/
@[reducible] noncomputable def uniformMetric (X : Type*) [MetricSpace X] [CompactSpace X] :
    MetricSpace (X ≃ᵢ X) :=
  MetricSpace.induced toBounded toBounded_injective inferInstance

noncomputable local instance uniformMetricInst : MetricSpace (X ≃ᵢ X) := uniformMetric X

/-- Math Workspace anchor: h-d70dcfeb9e92a91f
The introduced metric is exactly the supremum of pointwise distances. -/
theorem uniform_dist_eq_iSup (e f : X ≃ᵢ X) :
    dist e f = ⨆ x, dist (e x) (f x) := by
  change dist (toBounded e) (toBounded f) = _
  simp only [BoundedContinuousFunction.dist_eq_iSup, toBounded_apply]

private theorem dist_apply_le (e f : X ≃ᵢ X) (x : X) : dist (e x) (f x) ≤ dist e f :=
  BoundedContinuousFunction.dist_coe_le_dist (f := toBounded e) (g := toBounded f) x

private theorem uniform_dist_le {e f : X ≃ᵢ X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, dist (e x) (f x) ≤ r) : dist e f ≤ r :=
  (BoundedContinuousFunction.dist_le (f := toBounded e) (g := toBounded f) hr).mpr h

/-- Math Workspace anchor: h-d70dcfeb9e92a91f
On a nonempty compact domain, the supremum distance actually attains its
maximum at some point. -/
theorem uniform_dist_attained [Nonempty X] (e f : X ≃ᵢ X) :
    ∃ x : X, dist e f = dist (e x) (f x) := by
  obtain ⟨x, _, hx⟩ := (isCompact_univ : IsCompact (univ : Set X)).exists_isMaxOn
    Set.univ_nonempty (e.continuous.dist f.continuous).continuousOn
  exact ⟨x, le_antisymm
    (uniform_dist_le dist_nonneg (fun y => hx (mem_univ y))) (dist_apply_le e f x)⟩

private theorem range_toBounded :
    range (toBounded (X := X)) = {f : X →ᵇ X | Isometry f} := by
  ext f
  constructor
  · rintro ⟨e, rfl⟩
    exact e.isometry
  · intro hf
    have hh : Isometry (f : X → X) := hf
    obtain ⟨e, he⟩ := MathLibrary.Topology.CompactIsometry.exists_isometryEquiv_of_isometry hh
    refine ⟨e, ?_⟩
    ext x
    exact he x

omit [CompactSpace X] in
private theorem closed_isometric_maps : IsClosed {f : X →ᵇ X | Isometry f} := by
  have he : {f : X →ᵇ X | Isometry f} =
      ⋂ x : X, ⋂ y : X, {f : X →ᵇ X | dist (f x) (f y) = dist x y} := by
    ext f
    simp only [mem_setOf_eq, mem_iInter, isometry_iff_dist_eq]
  rw [he]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const

omit [CompactSpace X] in
private theorem equicontinuous_isometric_maps :
    Equicontinuous ((↑) : {f : X →ᵇ X | Isometry f} → X → X) := by
  intro x
  apply Metric.equicontinuousAt_iff_pair.mpr
  intro ε hε
  refine ⟨ball x (ε/2), ball_mem_nhds x (half_pos hε), ?_⟩
  intro y hy z hz f
  have hf : Isometry (f.val : X → X) := f.property
  change dist (f.val y) (f.val z) < ε
  rw [hf.dist_eq]
  have ht := dist_triangle y x z
  rw [dist_comm x z] at ht
  have hy' : dist y x < ε/2 := hy
  have hz' : dist z x < ε/2 := hz
  linarith

private theorem compact_group : CompactSpace (X ≃ᵢ X) := by
  have hcompact : IsCompact {f : X →ᵇ X | Isometry f} :=
    arzela_ascoli₁ _ closed_isometric_maps equicontinuous_isometric_maps
  have he : Isometry (toBounded (X := X)) := isometry_iff_dist_eq.mpr fun _ _ => rfl
  apply isCompact_univ_iff.mp
  apply he.isEmbedding.isCompact_iff.mpr
  rw [image_univ, range_toBounded]
  exact hcompact

private theorem mul_lipschitz :
    LipschitzWith 2 (fun p : (X ≃ᵢ X) × (X ≃ᵢ X) => p.1 * p.2) := by
  apply LipschitzWith.of_dist_le_mul
  rintro ⟨e,f⟩ ⟨e',f'⟩
  rw [NNReal.coe_ofNat, Prod.dist_eq]
  apply uniform_dist_le (mul_nonneg (by norm_num) (le_trans dist_nonneg (le_max_left _ _)))
  intro x
  simp only [IsometryEquiv.mul_apply]
  have ht := dist_triangle (e (f x)) (e (f' x)) (e' (f' x))
  rw [e.dist_eq] at ht
  have h₁ := dist_apply_le f f' x
  have h₂ := dist_apply_le e e' (f' x)
  linarith [le_max_left (dist e e') (dist f f'),
    le_max_right (dist e e') (dist f f')]

private theorem inv_lipschitz :
    LipschitzWith 1 (fun e : X ≃ᵢ X => e⁻¹) := by
  apply LipschitzWith.of_dist_le_mul
  intro e f
  simp only [NNReal.coe_one, one_mul]
  apply uniform_dist_le dist_nonneg
  intro x
  calc
    dist (e⁻¹ x) (f⁻¹ x) = dist (e (e⁻¹ x)) (e (f⁻¹ x)) := (e.dist_eq _ _).symm
    _ = dist x (e (f⁻¹ x)) := by rw [IsometryEquiv.apply_inv_self]
    _ = dist (f (f⁻¹ x)) (e (f⁻¹ x)) := by rw [IsometryEquiv.apply_inv_self]
    _ ≤ dist f e := dist_apply_le f e _
    _ = dist e f := dist_comm _ _

/-- Math Workspace anchor: h-d70dcfeb9e92a91f
For a compact metric space, its group of surjective isometries equipped with
the uniform metric is compact and is a topological group. -/
theorem compact_isometry_group :
    CompactSpace (X ≃ᵢ X) ∧ IsTopologicalGroup (X ≃ᵢ X) := by
  letI : ContinuousMul (X ≃ᵢ X) := ⟨mul_lipschitz.continuous⟩
  letI : ContinuousInv (X ≃ᵢ X) := ⟨inv_lipschitz.continuous⟩
  exact ⟨compact_group, IsTopologicalGroup.mk⟩

end MathLibrary.Topology.CompactIsometryGroup
