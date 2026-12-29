import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalEmbeddedChart
import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalNearest
import MathLibrary.GeometricMeasureTheory.ShortNormalCoordinates.ShortNormalUniformInjectivity

/-! # The actual image and nearest points of an injective short normal band -/

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "E[" m "]" => EuclideanSpace ℝ (Fin (m + 1))

variable {m : ℕ} {M : Set (E[m])} {ν : M → E[m]}

/-- The actual open metric tube, expressed as the union of open balls centered
on the hypersurface. In particular, it is empty when the hypersurface is empty. -/
def shortNormalMetricTube (M : Set (E[m])) (δ : ℝ) : Set (E[m]) :=
  {y | ∃ x : M, dist y (x : E[m]) < δ}

theorem shortNormalMetricTube_eq_infDist (hM : IsCompact M) (hne : M.Nonempty) (δ : ℝ) :
    shortNormalMetricTube M δ = {y | infDist y M < δ} := by
  ext y
  constructor
  · rintro ⟨x, hx⟩
    exact (infDist_le_dist_of_mem x.property).trans_lt hx
  · intro hy
    obtain ⟨x, hx, heq⟩ := hM.exists_infDist_eq_dist hne y
    exact ⟨⟨x, hx⟩, heq ▸ hy⟩

private theorem express_nearest_point (charts : ∀ x : M, Nonempty (ShortNormalEmbeddedChart m M ν x))
    (hν : ∀ x, ‖ν x‖ = 1) (x : M) (y : E[m])
    (hmin : ∀ z : M, dist y (x : E[m]) ≤ dist y (z : E[m])) :
    ∃ t : ℝ, y = shortNormalMap ν (x, t) ∧ |t| = dist y (x : E[m]) := by
  obtain ⟨c⟩ := charts x
  have hAt : c.position c.center = (x : E[m]) := congrArg Subtype.val c.center_eq
  have hporth (u : EuclideanSpace ℝ (Fin m)) :
      inner ℝ (fderiv ℝ c.position c.center u) (ν x) = 0 := by
    rw [real_inner_comm, ← congrArg ν c.center_eq]
    exact c.orthogonal.self_of_nhds u
  exact short_normal_nearest_point x hmin hAt
    (c.smooth.differentiableAt (by norm_num)) c.regular
    (Eventually.of_forall fun u => (c.coordinates u).property) (hν x) hporth

private theorem closest_short_coordinate (hM : IsCompact M)
    (charts : ∀ x : M, Nonempty (ShortNormalEmbeddedChart m M ν x))
    (hν : ∀ x, ‖ν x‖ = 1) {δ : ℝ} {y : E[m]} (hy : y ∈ shortNormalMetricTube M δ) :
    ∃ z : M × ℝ, |z.2| < δ ∧ shortNormalMap ν z = y ∧
      infDist y M = dist y (z.1 : E[m]) := by
  obtain ⟨x, hx⟩ := hy
  obtain ⟨p, hp, hmin⟩ := hM.exists_infDist_eq_dist ⟨x, x.property⟩ y
  have hmin' (w : M) : dist y p ≤ dist y (w : E[m]) := by
    rw [← hmin]
    exact infDist_le_dist_of_mem w.property
  obtain ⟨t, ht, hdist⟩ := express_nearest_point charts hν ⟨p, hp⟩ y hmin'
  exact ⟨(⟨p, hp⟩, t), hdist.trans_lt ((hmin' x).trans_lt hx), ht.symm, hmin⟩

/-- An injective normal band parametrizes the actual metric tube, with the
initial point of each normal segment its unique closest point. -/
theorem short_normal_band_metric (hM : IsCompact M)
    (charts : ∀ x : M, Nonempty (ShortNormalEmbeddedChart m M ν x))
    (hν : ∀ x, ‖ν x‖ = 1) {δ : ℝ}
    (hinj : InjOn (shortNormalMap ν) {z : M × ℝ | |z.2| < δ}) :
    BijOn (shortNormalMap ν) {z : M × ℝ | |z.2| < δ} (shortNormalMetricTube M δ) ∧
      ∀ z : M × ℝ, |z.2| < δ →
        infDist (shortNormalMap ν z) M = |z.2| ∧
        ∀ x : M, dist (shortNormalMap ν z) (x : E[m]) = |z.2| ↔ x = z.1 := by
  have hmaps : MapsTo (shortNormalMap ν) {z : M × ℝ | |z.2| < δ} (shortNormalMetricTube M δ) :=
    fun z hz => ⟨z.1, (shortNormalMap_dist_base ν hν z).trans_lt hz⟩
  refine ⟨⟨hmaps, hinj, ?_⟩, ?_⟩
  · intro y hy
    obtain ⟨z, hz, heq, -⟩ := closest_short_coordinate hM charts hν hy
    exact ⟨z, hz, heq⟩
  · intro z hz
    let y := shortNormalMap ν z
    obtain ⟨w, hw, hwy, hdw⟩ := closest_short_coordinate hM charts hν (hmaps hz)
    have hwz : w = z := hinj hw hz hwy
    have hd : infDist y M = |z.2| := by
      rw [hwz] at hdw
      exact hdw.trans (shortNormalMap_dist_base ν hν z)
    refine ⟨hd, fun x => ⟨?_, ?_⟩⟩
    · intro hdx
      have hmin (w : M) : dist y (x : E[m]) ≤ dist y (w : E[m]) := by
        rw [hdx, ← hd]
        exact infDist_le_dist_of_mem w.property
      obtain ⟨t, ht, hdt⟩ := express_nearest_point charts hν x y hmin
      have hxz : (x, t) = z := hinj ((hdt.trans hdx).trans_lt hz) hz ht.symm
      exact congrArg Prod.fst hxz
    · rintro rfl
      exact shortNormalMap_dist_base ν hν z

end MathLibrary.GeometricMeasureTheory
