import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalHomeomorph
import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalLocalAtlas
import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalMetric

/-! # Short normal coordinates of a compact embedded hypersurface -/

open Metric Set
open scoped Topology

namespace MathLibrary.GeometricMeasureTheory

local notation "E[" m "]" => EuclideanSpace ℝ (Fin (m + 1))

/-- A compact boundaryless embedded C² hypersurface and its continuous unit
normal admit a single normal band whose actual image is the metric tube.
The normal map is a homeomorphism, covered in both directions by C¹
coordinate charts. Its base point is the unique nearest point, at distance
equal to the absolute value of the normal parameter.

Math Workspace anchor: h-179fb3f230b5ee6c
-/
theorem exists_short_normal_coordinates {m : ℕ} {M : Set (E[m])} {ν : M → E[m]}
    (hM : IsCompact M)
    (charts : ∀ x : M, Nonempty (ShortNormalEmbeddedChart m M ν x))
    (hνcont : Continuous ν) (hν : ∀ x, ‖ν x‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧
      BijOn (shortNormalMap ν) {z : M × ℝ | |z.2| < δ} (shortNormalMetricTube M δ) ∧
      (∀ z : M × ℝ, |z.2| < δ →
        infDist (shortNormalMap ν z) M = |z.2| ∧
        ∀ x : M, dist (shortNormalMap ν z) (x : E[m]) = |z.2| ↔ x = z.1) ∧
      (∀ z : M × ℝ, |z.2| < δ →
        ∃ (x : M) (c : ShortNormalEmbeddedChart m M ν x) (d : ShortNormalLocalChart c),
          z ∈ d.neighborhood.source) ∧
      ∃ h : {z : M × ℝ | |z.2| < δ} ≃ₜ shortNormalMetricTube M δ,
        ∀ z : {z : M × ℝ | |z.2| < δ}, (h z : E[m]) = shortNormalMap ν z := by
  obtain ⟨ρ, hρ, hatlas⟩ := exists_uniform_short_normal_local_atlas hM charts hνcont hν
  have hlocal (x : M) : ∃ V : Set (M × ℝ),
      IsOpen V ∧ (x, 0) ∈ V ∧ InjOn (shortNormalMap ν) V := by
    obtain ⟨_, _, d, hmem⟩ := hatlas (x, 0) (by simpa using hρ)
    refine ⟨d.neighborhood.source, d.neighborhood.open_source, hmem, ?_⟩
    intro a ha b hb hab
    apply d.neighborhood.injOn ha hb
    exact (d.eqOn_neighborhood ha).symm.trans (hab.trans (d.eqOn_neighborhood hb))
  obtain ⟨σ, hσ, hinj⟩ := exists_uniform_injOn_short_normal hM ν hν hlocal
  let δ := min ρ σ
  have hδ : 0 < δ := lt_min hρ hσ
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδσ : δ ≤ σ := min_le_right _ _
  have hinj' : InjOn (shortNormalMap ν) {z : M × ℝ | |z.2| < δ} :=
    hinj.mono fun _ hz => lt_of_lt_of_le hz hδσ
  obtain ⟨hbij, hnearest⟩ := short_normal_band_metric hM charts hν hinj'
  have hcover (z : M × ℝ) (hz : |z.2| < δ) := hatlas z (hz.trans_le hδρ)
  have hD : IsOpen {z : M × ℝ | |z.2| < δ} := isOpen_lt continuous_snd.abs continuous_const
  refine ⟨δ, hδ, hbij, hnearest, hcover, ?_⟩
  apply exists_homeomorph_of_bijOn_local_homeomorph (shortNormalMap ν) hD hbij
  intro z hz
  obtain ⟨_, _, d, hd⟩ := hcover z hz
  exact ⟨d.neighborhood, hd, d.eqOn_neighborhood⟩

end MathLibrary.GeometricMeasureTheory
