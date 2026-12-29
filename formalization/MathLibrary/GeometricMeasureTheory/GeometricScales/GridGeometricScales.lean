import MathLibrary.GeometricMeasureTheory.GeometricScales.BoxGeometricScales
import MathLibrary.GeometricMeasureTheory.GridDiameterComparison.GridBoxDimensions
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace MathLibrary.GeometricMeasureTheory

open Filter Bornology
open scoped Topology

variable {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}

/-- The true half-open grid and diameter counts have asymptotically equal
logarithmic ratios along the geometric scale sequence.

Math Workspace anchor: h-28fe57e84d3b4eef
-/
theorem euclidean_geometric_gridExponent_sub_tendsto_zero (hd : 0 < d) {a : ℝ} (ha : 1 < a)
    (hE : IsBounded E) (hne : E.Nonempty) :
    Tendsto (fun n => sampledCoveringExponent a (fun r => gridCoverCount r E) n -
      sampledCoveringExponent a (fun r => diameterCoveringNumber r E) n) atTop (𝓝 0) := by
  simpa only [Function.comp_def, sampledCoveringExponent_at_scale, gridCoveringExponent, boxCoveringExponent] using
    (gridCoveringExponent_sub_tendsto_zero hd hE hne).comp (geometricBoxScale_tendsto ha)

/-- Sampling the true half-open grid count gives the same lower and upper
box dimensions as the full diameter-scale filter.

Math Workspace anchor: h-28fe57e84d3b4eef
-/
theorem euclidean_boxDimensions_eq_geometric_gridCount (hd : 0 < d) {a : ℝ} (ha : 1 < a)
    (hE : IsBounded E) (hne : E.Nonempty) :
    lowerBoxDimension E = liminf (sampledCoveringExponent a (fun r => gridCoverCount r E)) atTop ∧
    upperBoxDimension E = limsup (sampledCoveringExponent a (fun r => gridCoverCount r E)) atTop := by
  let u := sampledCoveringExponent a (fun r => diameterCoveringNumber r E)
  let w := sampledCoveringExponent a (fun r => gridCoverCount r E)
  let v := fun n : ℕ => w n - u n
  have hv : Tendsto v atTop (𝓝 0) := euclidean_geometric_gridExponent_sub_tendsto_zero hd ha hE hne
  have hAdd : u + v = w := by
    funext n
    change u n + (w n - u n) = w n
    ring
  have hu : ∀ᶠ n : ℕ in atTop, 0 ≤ u n ∧ u n ≤ (d : ℝ) + 1 :=
    euclidean_sampledDiameterExponent_eventually_interval hd ha hE hne
  have huAbove := isBoundedUnder_of_eventually_le (hu.mono fun _ h => h.2)
  have huBelow := isBoundedUnder_of_eventually_ge (hu.mono fun _ h => h.1)
  have hvAbove : IsBoundedUnder (· ≤ ·) atTop v := hv.isBoundedUnder_le
  have hvBelow : IsBoundedUnder (· ≥ ·) atTop v := hv.isBoundedUnder_ge
  have hLo : liminf w atTop = liminf u atTop := by
    rw [← hAdd]
    apply le_antisymm
    · simpa only [add_comm v u, hv.limsup_eq, zero_add] using
        liminf_add_le (u := v) (v := u) hvBelow hvAbove huBelow huAbove.isCoboundedUnder_ge
    · simpa only [hv.liminf_eq, add_zero] using
        le_liminf_add huBelow huAbove hvBelow hvAbove.isCoboundedUnder_ge
  have hHi : limsup w atTop = limsup u atTop := by
    rw [← hAdd]
    apply le_antisymm
    · simpa only [hv.limsup_eq, add_zero] using
        limsup_add_le huBelow huAbove hvBelow.isCoboundedUnder_le hvAbove
    · simpa only [hv.liminf_eq, add_zero] using
        le_limsup_add huAbove huBelow.isCoboundedUnder_le hvAbove hvBelow
  obtain ⟨hL, hU⟩ := euclidean_boxDimensions_eq_geometric_diameterCount hd ha hE hne
  exact ⟨hL.trans hLo.symm, hU.trans hHi.symm⟩

/-- Power bounds for the actual occupied half-open grid cells at the geometric
scales determine the common box dimension.

Math Workspace anchor: h-28fe57e84d3b4eef
-/
theorem euclidean_hasBoxDimension_of_geometric_grid_power_bounds (hd : 0 < d)
    (hE : IsBounded E) (hne : E.Nonempty) {a c₁ c₂ s : ℝ} (ha : 1 < a)
    (hc₁ : 0 < c₁) (hcc : c₁ ≤ c₂)
    (hPower : ∀ᶠ n : ℕ in atTop,
      c₁ * a ^ ((n : ℝ) * s) ≤ (gridCoverCount (geometricBoxScale a n) E : ℝ) ∧
        (gridCoverCount (geometricBoxScale a n) E : ℝ) ≤ c₂ * a ^ ((n : ℝ) * s)) :
    HasBoxDimension E s := by
  have hT := sampledCoveringExponent_tendsto_of_geometric_power_bounds
    (s := s) (K := fun r => gridCoverCount r E) ha hc₁ hcc hPower
  obtain ⟨hL, hU⟩ := euclidean_boxDimensions_eq_geometric_gridCount hd ha hE hne
  exact ⟨hL.trans hT.liminf_eq, hU.trans hT.limsup_eq⟩

end MathLibrary.GeometricMeasureTheory
