import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact

/-!
# Compact sup-distance and the compact-open topology

For arbitrary topological source and metric target, use the actual supremum
of distances on a compact set (zero on the empty set). Compactness makes the
strict supremum bound equivalent to all pointwise strict bounds, and the
existing compact-convergence uniformity gives precisely the corresponding
neighborhood basis. No local compactness of the source is needed.
-/

open Set Topology Filter UniformSpace
open scoped Uniformity

namespace MathLibrary.Topology.CompactOpenUniformNeighborhood

variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]

noncomputable def compactReadout (K : Set X) (f g : C(X, Y)) : ℝ :=
  sSup ((fun x => dist (f x) (g x)) '' K)

@[simp] theorem compactReadout_empty (f g : C(X, Y)) :
    compactReadout ∅ f g = 0 := by
  simp [compactReadout, Real.sSup_empty]

theorem compactReadout_max {K : Set X} (hK : IsCompact K) (hKn : K.Nonempty)
    (f g : C(X, Y)) :
    ∃ x ∈ K, compactReadout K f g = dist (f x) (g x) ∧
      ∀ y ∈ K, dist (f y) (g y) ≤ dist (f x) (g x) :=
  hK.exists_sSup_image_eq_and_ge hKn (f.continuous.dist g.continuous).continuousOn

theorem dist_le_compactReadout {K : Set X} (hK : IsCompact K) {x : X} (hx : x ∈ K)
    (f g : C(X, Y)) :
    dist (f x) (g x) ≤ compactReadout K f g := by
  obtain ⟨y, _, heq, hmax⟩ := compactReadout_max hK ⟨x, hx⟩ f g
  exact heq ▸ hmax x hx

theorem compactReadout_nonneg {K : Set X} (hK : IsCompact K) (f g : C(X, Y)) :
    0 ≤ compactReadout K f g := by
  rcases K.eq_empty_or_nonempty with rfl | hKn
  · simp
  · obtain ⟨x, _, heq, _⟩ := compactReadout_max hK hKn f g
    rw [heq]
    exact dist_nonneg

theorem compactReadout_le {K : Set X} (hK : IsCompact K) (f g : C(X, Y)) {a : ℝ}
    (ha : 0 ≤ a) (h : ∀ x ∈ K, dist (f x) (g x) ≤ a) :
    compactReadout K f g ≤ a := by
  rcases K.eq_empty_or_nonempty with rfl | hKn
  · simpa using ha
  · obtain ⟨x, hx, heq, _⟩ := compactReadout_max hK hKn f g
    rw [heq]
    exact h x hx

theorem compactReadout_mono {K L : Set X} (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ L) (f g : C(X, Y)) :
    compactReadout K f g ≤ compactReadout L f g :=
  compactReadout_le hK f g (compactReadout_nonneg hL f g)
    (fun _ hx => dist_le_compactReadout hL (hKL hx) f g)

theorem compactReadout_symm (K : Set X) (f g : C(X, Y)) :
    compactReadout K f g = compactReadout K g f := by
  unfold compactReadout
  have h : (fun x => dist (f x) (g x)) = (fun x => dist (g x) (f x)) :=
    funext fun x => dist_comm (f x) (g x)
  rw [h]

theorem compactReadout_triangle {K : Set X} (hK : IsCompact K)
    (f g h : C(X, Y)) :
    compactReadout K f h ≤ compactReadout K f g + compactReadout K g h :=
  compactReadout_le hK f h
    (add_nonneg (compactReadout_nonneg hK f g) (compactReadout_nonneg hK g h))
    (fun x hx => (dist_triangle (f x) (g x) (h x)).trans
      (add_le_add (dist_le_compactReadout hK hx f g) (dist_le_compactReadout hK hx g h)))

theorem compactReadout_eq_zero_iff {K : Set X} (hK : IsCompact K) (f g : C(X, Y)) :
    compactReadout K f g = 0 ↔ EqOn f g K := by
  constructor
  · intro h x hx
    exact dist_le_zero.mp (h ▸ dist_le_compactReadout hK hx f g)
  · intro h
    apply le_antisymm (compactReadout_le hK f g le_rfl ?_) (compactReadout_nonneg hK f g)
    intro x hx
    rw [h hx, dist_self]

theorem compactReadout_lt_iff {K : Set X} (hK : IsCompact K) (f g : C(X, Y))
    {ε : ℝ} (hε : 0 < ε) :
    compactReadout K f g < ε ↔ ∀ x ∈ K, dist (f x) (g x) < ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKn
  · simp [hε]
  · exact hK.sSup_lt_iff_of_continuous hKn
      (f.continuous.dist g.continuous).continuousOn ε

/-- Math Workspace anchor: h-372fb5916b7bbe72

The exact compact sup-distance neighborhoods form a
neighborhood basis for the existing compact-open topology. -/
theorem nhds_hasBasis_compactReadout (f : C(X, Y)) :
    (𝓝 f).HasBasis (fun p : Set X × ℝ => IsCompact p.1 ∧ 0 < p.2)
      (fun p => {g : C(X, Y) | compactReadout p.1 f g < p.2}) := by
  have h := nhds_basis_uniformity' (x := f)
    (Metric.uniformity_basis_dist (α := Y)).compactConvergenceUniformity
  refine h.congr (fun _ => Iff.rfl) ?_
  intro p hp
  ext g
  change (∀ x ∈ p.1, dist (f x) (g x) < p.2) ↔ compactReadout p.1 f g < p.2
  exact (compactReadout_lt_iff hp.1 f g hp.2).symm

end MathLibrary.Topology.CompactOpenUniformNeighborhood
