import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# The standard Baire space, including absence of compact neighborhoods

Mathlib already formalizes the first-difference metric and prefix cylinders
on products of discrete spaces. The source uses one-based numbering of
coordinates, so we scale the existing zero-based distance by one half.
The crucial nowhere-local-compactness argument uses an unrestricted
coordinate projection on a cylinder contained in a hypothetical compact
neighborhood.
-/

open Set Filter Topology TopologicalSpace

namespace MathLibrary.Topology.BaireSpaceStructure

noncomputable def baireDist (x y : ℕ → ℕ) : ℝ :=
  PiNat.metricSpaceNatNat.dist x y / 2

@[implicit_reducible]
noncomputable def baireMetric : MetricSpace (ℕ → ℕ) := by
  apply MetricSpace.ofDistTopology baireDist
  · intro x
    change PiNat.metricSpaceNatNat.dist x x / 2 = 0
    rw [@dist_self _ PiNat.metricSpaceNatNat.toPseudoMetricSpace]
    norm_num
  · intro x y
    unfold baireDist
    rw [@dist_comm _ PiNat.metricSpaceNatNat.toPseudoMetricSpace x y]
  · intro x y z
    unfold baireDist
    have h := @dist_triangle _ PiNat.metricSpaceNatNat.toPseudoMetricSpace x y z
    linarith
  · intro U
    rw [PiNat.isOpen_iff_dist (E := fun _ => ℕ)]
    constructor
    · intro h x hx
      obtain ⟨ε,hε,hsub⟩ := h x hx
      refine ⟨ε/2, half_pos hε, fun y hy => hsub y ?_⟩
      change PiNat.metricSpaceNatNat.dist x y < ε
      change PiNat.metricSpaceNatNat.dist x y / 2 < ε/2 at hy
      linarith
    · intro h x hx
      obtain ⟨ε,hε,hsub⟩ := h x hx
      refine ⟨2*ε, by positivity, fun y hy => hsub y ?_⟩
      change PiNat.metricSpaceNatNat.dist x y < 2*ε at hy
      change PiNat.metricSpaceNatNat.dist x y / 2 < ε
      linarith
  · intro x y h
    unfold baireDist at h
    apply @eq_of_dist_eq_zero _ PiNat.metricSpaceNatNat x y
    linarith

theorem baireMetric_exact (x y : ℕ → ℕ) (h : x ≠ y) :
    baireMetric.dist x y = (1/2 : ℝ)^(PiNat.firstDiff x y + 1) := by
  change PiNat.dist.dist x y / 2 = _
  rw [PiNat.dist_eq_of_ne h, pow_succ]
  ring

theorem baireMetric_ultrametric (x y z : ℕ → ℕ) :
    baireMetric.dist x z ≤ max (baireMetric.dist x y) (baireMetric.dist y z) := by
  change PiNat.dist.dist x z / 2 ≤ max (PiNat.dist.dist x y / 2) (PiNat.dist.dist y z / 2)
  rcases le_max_iff.mp (PiNat.dist_triangle_nonarch x y z) with h | h
  · exact (show PiNat.dist.dist x z / 2 ≤ PiNat.dist.dist x y / 2 by linarith).trans
      (le_max_left _ _)
  · exact (show PiNat.dist.dist x z / 2 ≤ PiNat.dist.dist y z / 2 by linarith).trans
      (le_max_right _ _)

theorem baireMetric_complete :
    @CompleteSpace (ℕ → ℕ) baireMetric.toUniformSpace := by
  apply @Metric.complete_of_cauchySeq_tendsto (ℕ → ℕ) baireMetric.toPseudoMetricSpace
  intro u hu
  have hC : CauchySeq u := by
    change @CauchySeq (ℕ → ℕ) ℕ PiNat.metricSpaceNatNat.toUniformSpace _ u
    apply (@Metric.cauchySeq_iff _ ℕ PiNat.metricSpaceNatNat.toPseudoMetricSpace _ _ u).mpr
    intro ε hε
    obtain ⟨N, hN⟩ :=
      (@Metric.cauchySeq_iff _ ℕ baireMetric.toPseudoMetricSpace _ _ u).mp hu _ (half_pos hε)
    refine ⟨N, fun i hi j hj => ?_⟩
    have hh := hN i hi j hj
    change PiNat.metricSpaceNatNat.dist (u i) (u j) / 2 < ε/2 at hh
    linarith
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hC
  exact ⟨f, hf⟩

theorem clopen_cylinder (x : ℕ → ℕ) (n : ℕ) : IsClopen (PiNat.cylinder x n) := by
  constructor
  · rw [PiNat.cylinder_eq_pi]
    exact isClosed_set_pi (fun _ _ => isClosed_singleton)
  · exact PiNat.isOpen_cylinder (fun _ => ℕ) x n

theorem cylinder_clopen_basis :
    IsTopologicalBasis {U : Set (ℕ → ℕ) | IsClopen U} :=
  (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).of_isOpen_of_subset
    (fun _ hU => hU.isOpen)
    (by rintro U ⟨x,n,rfl⟩; exact clopen_cylinder x n)

theorem no_compact_neighborhood (x : ℕ → ℕ) (K : Set (ℕ → ℕ))
    (hxK : K ∈ 𝓝 x) : ¬ IsCompact K := by
  intro hK
  obtain ⟨U, ⟨y,n,rfl⟩, hxU, hUK⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).mem_nhds_iff.mp hxK
  have hu : (fun f : ℕ → ℕ => f n) '' K = univ := by
    apply eq_univ_of_forall
    intro k
    refine ⟨Function.update y n k, hUK ?_, by simp⟩
    intro j hj
    exact Function.update_of_ne (Nat.ne_of_lt hj) k y
  have h := hK.image (continuous_apply n)
  rw [hu, isCompact_iff_finite] at h
  exact infinite_univ.not_finite h

/-- Math Workspace anchor: h-e95f365b8df9f7d1

 the Baire space is nonempty, its one-based first-difference
metric is complete and compatible with the product topology, the space is
separable with a clopen basis, and no point has a compact neighborhood. -/
theorem baire_space_properties :
    Nonempty (ℕ → ℕ) ∧
      baireMetric.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (ℕ → ℕ)) ∧
      @CompleteSpace (ℕ → ℕ) baireMetric.toUniformSpace ∧
      SeparableSpace (ℕ → ℕ) ∧
      IsTopologicalBasis {U : Set (ℕ → ℕ) | IsClopen U} ∧
      ∀ (x : ℕ → ℕ) (K : Set (ℕ → ℕ)), K ∈ 𝓝 x → ¬ IsCompact K :=
  ⟨⟨fun _ => 0⟩, rfl, baireMetric_complete, inferInstance,
    cylinder_clopen_basis, no_compact_neighborhood⟩

end MathLibrary.Topology.BaireSpaceStructure
