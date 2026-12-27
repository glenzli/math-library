import MathLibrary.Topology.CompactSINGroup
import Mathlib.Topology.MetricSpace.Basic

/-!
# A bi-invariant metric gives a countable conjugation-invariant neighborhood basis
-/

open Set Metric Filter Topology TopologicalSpace

namespace MathLibrary.Topology.BiinvariantMetricSIN

open CompactSINGroup

variable {G : Type*} [Group G] [MetricSpace G]

private theorem conjugate_dist_one
    (hleft : ∀ a x y : G, dist (a * x) (a * y) = dist x y)
    (hright : ∀ a x y : G, dist (x * a) (y * a) = dist x y)
    (a x : G) : dist (a * x * a⁻¹) 1 = dist x 1 := by
  calc
    dist (a * x * a⁻¹) 1 = dist (a * x * a⁻¹) (a * 1 * a⁻¹) := by simp
    _ = dist (a * x) (a * 1) := hright a⁻¹ _ _
    _ = dist x 1 := hleft a _ _

/-- Math Workspace anchor: h-cfa750565a6dbdee
Every open ball centered at the identity is invariant under conjugation
when the metric is both left and right invariant. -/
theorem conjugate_image_ball_one
    (hleft : ∀ a x y : G, dist (a * x) (a * y) = dist x y)
    (hright : ∀ a x y : G, dist (x * a) (y * a) = dist x y)
    (a : G) (r : ℝ) :
    (fun x => a * x * a⁻¹) '' ball (1 : G) r = ball (1 : G) r := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa only [mem_ball, conjugate_dist_one hleft hright] using hx
  · intro hz
    refine ⟨a⁻¹ * z * a, ?_, by group⟩
    have hh := conjugate_dist_one hleft hright a⁻¹ z
    rw [inv_inv] at hh
    change dist (a⁻¹ * z * a) 1 < r
    rwa [hh]

/-- Math Workspace anchor: h-cfa750565a6dbdee
A group with a bi-invariant metric, endowed with its induced topology,
is SIN and has the explicit countable identity neighborhood basis
of balls of radii 1/n for positive natural numbers. -/
theorem sin_and_countable_basis_of_biinvariant_metric
    (hleft : ∀ a x y : G, dist (a * x) (a * y) = dist x y)
    (hright : ∀ a x y : G, dist (x * a) (y * a) = dist x y) :
    SIN G ∧ (𝓝 (1 : G)).HasBasis (fun n : ℕ => 0 < n)
      (fun n : ℕ => ball (1 : G) (1 / (n : ℝ))) := by
  refine ⟨?_, Metric.nhds_basis_ball_inv_nat_pos⟩
  intro W hW h1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW 1 h1
  exact ⟨ball 1 r, isOpen_ball, mem_ball_self hr, hball,
    fun a => conjugate_image_ball_one hleft hright a r⟩

end MathLibrary.Topology.BiinvariantMetricSIN
