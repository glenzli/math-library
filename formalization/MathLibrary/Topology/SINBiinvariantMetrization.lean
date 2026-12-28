import MathLibrary.Topology.BiinvariantMetricSIN
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Algebra.IsUniformGroup.Defs

/-!
# A countably based SIN group admits a compatible bi-invariant metric

Rather than duplicating the dyadic chain metrization proof in Mathlib,
we metrize the actual right uniformity. Taking the bounded supremum over
all two-sided translates makes the metric bi-invariant; the SIN condition
is what ensures that this supremum still induces the original topology.
-/

open Set Filter Topology Metric
open scoped Uniformity
open MathLibrary.Topology.CompactSINGroup
open MathLibrary.Topology.BiinvariantMetricSIN

namespace MathLibrary.Topology.SINBiinvariantMetrization

section Metric

variable {G : Type*} [Group G] [MetricSpace G]

/-- The bounded supremum of all two-sided translated distances. -/
noncomputable def biDist (x y : G) : ℝ :=
  sSup {r : ℝ | ∃ a b : G, r = min 1 (dist (a * x * b) (a * y * b))}

private theorem biDist_bdd (x y : G) :
    BddAbove {r : ℝ | ∃ a b : G, r = min 1 (dist (a * x * b) (a * y * b))} :=
  ⟨1, by rintro r ⟨a, b, rfl⟩; exact min_le_left _ _⟩

private theorem biDist_nonneg (x y : G) : 0 ≤ biDist x y := by
  apply Real.sSup_nonneg
  rintro r ⟨a, b, rfl⟩
  exact le_min (by norm_num) dist_nonneg

private theorem term_le_biDist (x y a b : G) :
    min 1 (dist (a * x * b) (a * y * b)) ≤ biDist x y :=
  le_csSup (biDist_bdd x y) ⟨a, b, rfl⟩

private theorem min_dist_le_biDist (x y : G) : min 1 (dist x y) ≤ biDist x y := by
  simpa using term_le_biDist x y 1 1

private theorem biDist_self (x : G) : biDist x x = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (biDist_nonneg x x)
  rintro r ⟨a, b, rfl⟩
  simp

private theorem biDist_comm (x y : G) : biDist x y = biDist y x := by
  unfold biDist
  apply congrArg sSup
  ext r
  constructor <;> rintro ⟨a, b, rfl⟩ <;> exact ⟨a, b, by rw [dist_comm]⟩

private theorem trunc_triangle {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : w ≤ u + v) :
    min 1 w ≤ min 1 u + min 1 v := by
  by_cases h1 : u ≤ 1
  · by_cases h2 : v ≤ 1
    · rw [min_eq_right h1, min_eq_right h2]
      exact (min_le_right _ _).trans hw
    · rw [min_eq_left (le_of_not_ge h2)]
      exact (min_le_left _ _).trans (by linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) hu])
  · rw [min_eq_left (le_of_not_ge h1)]
    exact (min_le_left _ _).trans (by linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) hv])

private theorem biDist_triangle (x y z : G) :
    biDist x z ≤ biDist x y + biDist y z := by
  apply Real.sSup_le _ (add_nonneg (biDist_nonneg x y) (biDist_nonneg y z))
  rintro r ⟨a, b, rfl⟩
  exact (trunc_triangle dist_nonneg dist_nonneg (dist_triangle _ (a * y * b) _)).trans
    (add_le_add (term_le_biDist x y a b) (term_le_biDist y z a b))

private theorem biDist_zero (x y : G) (h : biDist x y = 0) : x = y := by
  by_contra hn
  have hp := lt_min (by norm_num : (0 : ℝ) < 1) (dist_pos.mpr hn)
  exact (hp.trans_le (min_dist_le_biDist x y)).ne' h

theorem biDist_left (a x y : G) : biDist (a * x) (a * y) = biDist x y := by
  unfold biDist
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨c, b, rfl⟩
    exact ⟨c * a, b, by simp [mul_assoc]⟩
  · rintro ⟨c, b, rfl⟩
    exact ⟨c * a⁻¹, b, by simp [mul_assoc]⟩

theorem biDist_right (a x y : G) : biDist (x * a) (y * a) = biDist x y := by
  unfold biDist
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨c, b, rfl⟩
    exact ⟨c, a * b, by simp [mul_assoc]⟩
  · rintro ⟨c, b, rfl⟩
    exact ⟨c, a⁻¹ * b, by simp [mul_assoc]⟩

variable [IsTopologicalGroup G]

private theorem biDist_topology (hSIN : SIN G)
    (huni : 𝓤 G = comap (fun p : G × G => p.2 * p.1⁻¹) (𝓝 (1 : G))) (s : Set G) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, biDist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hs x hx
    refine ⟨min 1 r, lt_min (by norm_num) hr, ?_⟩
    intro y hy
    apply hb
    rw [mem_ball, dist_comm]
    by_contra! hxy
    exact ((min_dist_le_biDist x y).trans_lt hy).not_ge (min_le_min le_rfl hxy)
  · intro hs
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨ε, hε, hball⟩ := hs x hx
    have hE : {p : G × G | dist p.1 p.2 < ε / 2} ∈ 𝓤 G :=
      Metric.dist_mem_uniformity (half_pos hε)
    rw [huni] at hE
    obtain ⟨V, hV, hsub⟩ := Filter.mem_comap.mp hE
    obtain ⟨W, hWV, hW, h1W⟩ := _root_.mem_nhds_iff.mp hV
    obtain ⟨U, hU, h1U, hUW, hconj⟩ := hSIN W hW h1W
    let N := (fun y : G => y * x⁻¹) ⁻¹' U
    have hN : IsOpen N := hU.preimage (continuous_id.mul continuous_const)
    have hxN : x ∈ N := by simpa [N] using h1U
    obtain ⟨δ, hδ, hδN⟩ := Metric.isOpen_iff.mp hN x hxN
    refine ⟨δ, hδ, ?_⟩
    intro y hy
    apply hball y
    have hyU : y * x⁻¹ ∈ U := hδN hy
    have hbound : biDist x y ≤ ε / 2 := by
      apply Real.sSup_le _ (half_pos hε).le
      rintro r ⟨a, b, rfl⟩
      have haU : a * (y * x⁻¹) * a⁻¹ ∈ U := by
        rw [← hconj a]
        exact mem_image_of_mem _ hyU
      have hapeq : (a * y * b) * (a * x * b)⁻¹ = a * (y * x⁻¹) * a⁻¹ := by group
      have hp : (a * x * b, a * y * b) ∈
          (fun p : G × G => p.2 * p.1⁻¹) ⁻¹' V := by
        change (a * y * b) * (a * x * b)⁻¹ ∈ V
        rw [hapeq]
        exact hWV (hUW haU)
      exact (min_le_right _ _).trans (show dist (a * x * b) (a * y * b) < ε / 2 from hsub hp).le
    exact hbound.trans_lt (half_lt_self hε)

/-- A genuine compatible metric from the invariant supremum. -/
noncomputable abbrev biMetric (hSIN : SIN G)
    (huni : 𝓤 G = comap (fun p : G × G => p.2 * p.1⁻¹) (𝓝 (1 : G))) : MetricSpace G :=
  MetricSpace.ofDistTopology biDist biDist_self biDist_comm biDist_triangle
    (biDist_topology hSIN huni) biDist_zero

end Metric

/-- The algebraic invariance of the actual distance of a chosen metric. -/
def BiInvariant {G : Type*} [Group G] (m : MetricSpace G) : Prop :=
  letI : MetricSpace G := m
  (∀ a x y : G, dist (a * x) (a * y) = dist x y) ∧
    (∀ a x y : G, dist (x * a) (y * a) = dist x y)

section Topology

variable {G : Type*} [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- The complete equivalence in the original topology.
Math Workspace anchor: h-53bf12ce81967b8e
-/
theorem compatible_biinvariant_iff :
    (∃ m : MetricSpace G, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = t ∧
      BiInvariant m) ↔ (IsCountablyGenerated (𝓝 (1 : G)) ∧ SIN G) := by
  constructor
  · rintro ⟨m, hm, hbi⟩
    rw [← hm]
    letI : MetricSpace G := m
    letI : TopologicalSpace G := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    exact ⟨inferInstance, (sin_and_countable_basis_of_biinvariant_metric hbi.1 hbi.2).1⟩
  · rintro ⟨hc, hSIN⟩
    letI : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
    letI : IsCountablyGenerated (𝓝 (1 : G)) := hc
    letI : IsCountablyGenerated (𝓤 G) := by
      change IsCountablyGenerated (comap (fun p : G × G => p.2 * p.1⁻¹) (𝓝 (1 : G)))
      infer_instance
    letI : MetricSpace G := UniformSpace.metricSpace G
    have hu : 𝓤 G = comap (fun p : G × G => p.2 * p.1⁻¹) (𝓝 (1 : G)) := rfl
    exact ⟨biMetric hSIN hu, rfl, ⟨biDist_left, biDist_right⟩⟩

end Topology

end MathLibrary.Topology.SINBiinvariantMetrization
