import MathLibrary.GeometricMeasureTheory.HausdorffProducts.FrostmanProductMeasure

namespace MathLibrary.GeometricMeasureTheory

open Set MeasureTheory Metric
open scoped ENNReal NNReal
local notation "𝔼[" d "]" => EuclideanSpace ℝ (Fin d)

private theorem ambient_dimension_pos_of_dimH_pos {d : ℕ} {E : Set 𝔼[d]} (hE : 0 < dimH E) : 0 < d := by
  have hAmbient : dimH (univ : Set 𝔼[d]) = d := by
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
  have hBound := dimH_mono (subset_univ E)
  rw [hAmbient] at hBound
  by_contra! h
  have hdZero : (d : ℝ≥0∞) = 0 := by exact_mod_cast (show d = 0 by omega)
  exact hE.not_ge (hBound.trans_eq hdZero)

/-- For positive exponents strictly below the two factors' Hausdorff
dimensions, their sum is a lower bound on the dimension of the genuine
Euclidean product.

Math Workspace anchor: h-3c06dd106675ea2f
-/
theorem add_lower_exponents_le_dimH_euclideanProduct {d k : ℕ} {E : Set 𝔼[d]} {F : Set 𝔼[k]}
    (hEc : IsCompact E) (hFc : IsCompact F) {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b)
    (haDim : (a : ℝ≥0∞) < dimH E) (hbDim : (b : ℝ≥0∞) < dimH F) :
    (a : ℝ≥0∞) + (b : ℝ≥0∞) ≤ dimH (alignedEuclideanProduct E F) := by
  have hd := ambient_dimension_pos_of_dimH_pos (bot_le.trans_lt haDim)
  have hk := ambient_dimension_pos_of_dimH_pos (bot_le.trans_lt hbDim)
  have haReal : 0 < (a : ℝ) := ha
  have hbReal : 0 < (b : ℝ) := hb
  have hHa : 0 < μH[(a : ℝ)] E := by rw [hausdorffMeasure_of_lt_dimH haDim]; simp
  have hHb : 0 < μH[(b : ℝ)] F := by rw [hausdorffMeasure_of_lt_dimH hbDim]; simp
  obtain ⟨μ, C₁, hC₁, hSupportμ, hBallμ⟩ := exists_compact_frostman_probability hd hEc haReal hHa
  obtain ⟨ν, C₂, hC₂, hSupportν, hBallν⟩ := exists_compact_frostman_probability hk hFc hbReal hHb
  let π := euclideanProductMeasure (μ : Measure 𝔼[d]) (ν : Measure 𝔼[k])
  letI : IsProbabilityMeasure π := euclideanProductMeasure_isProbability _ _
  have hBorel := (isCompact_alignedEuclideanProduct hEc hFc).measurableSet
  have hSupport : π (alignedEuclideanProduct E F)ᶜ = 0 :=
    euclideanProductMeasure_compl_eq_zero _ _ hBorel hSupportμ hSupportν
  have hNonzero : π ≠ 0 := Measure.measure_univ_ne_zero.1 (by simp)
  have hBall (z : 𝔼[d+k]) (r : ℝ) (hr : 0 < r) :
      π (closedBall z r) ≤ ENNReal.ofReal ((C₁*C₂)*r^((a : ℝ)+(b : ℝ))) :=
    euclideanProductMeasure_closedBall_growth _ _ hC₁.le hBallμ hBallν z hr
  have hBound := (ball_mass_distribution_content_measure_and_dim π hBorel hSupport hNonzero
    (mul_pos hC₁ hC₂) (add_pos haReal hbReal) hBall).2.2
  simpa only [ENNReal.ofReal_add haReal.le hbReal.le, ENNReal.ofReal_coe_nnreal] using hBound

private theorem iSup_positive_exponents_below (D : ℝ≥0∞) :
    (⨆ a : {r : ℝ≥0 // 0 < r ∧ (r : ℝ≥0∞) < D}, (a.val : ℝ≥0∞)) = D := by
  refine le_antisymm (iSup_le fun a => a.property.2.le) ?_
  by_contra! h
  obtain ⟨r, hrLo, hrHi⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h
  have hrPos := ENNReal.coe_pos.1 (bot_le.trans_lt hrLo)
  exact hrLo.not_ge (le_iSup (fun a : {r : ℝ≥0 // 0 < r ∧ (r : ℝ≥0∞) < D} => (a.val : ℝ≥0∞))
    ⟨r, hrPos, hrHi⟩)

private theorem nonempty_positive_exponents_below {D : ℝ≥0∞} (hD : 0 < D) :
    Nonempty {r : ℝ≥0 // 0 < r ∧ (r : ℝ≥0∞) < D} := by
  obtain ⟨r, hrPos, hrLt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hD
  exact ⟨⟨r, ENNReal.coe_pos.1 hrPos, hrLt⟩⟩

/-- The zero-dimensional factor cases follow from the genuine isometric
slices in the product, in either order of the two factors.

Math Workspace anchor: h-3c06dd106675ea2f
-/
theorem dimH_euclideanProduct_lower_of_zero_factor {d k : ℕ}
    {E : Set 𝔼[d]} {F : Set 𝔼[k]} (hE : E.Nonempty) (hF : F.Nonempty)
    (hZero : dimH E = 0 ∨ dimH F = 0) :
    dimH E + dimH F ≤ dimH (alignedEuclideanProduct E F) := by
  rcases hZero with h | h
  · rw [h, zero_add]
    exact dimH_right_le_alignedEuclideanProduct F hE
  · rw [h, add_zero]
    exact dimH_left_le_alignedEuclideanProduct E hF

/-- The Hausdorff dimension of the true Euclidean Cartesian product of two
nonempty compact sets is at least the sum of their Hausdorff dimensions.

Math Workspace anchor: h-3c06dd106675ea2f
-/
theorem dimH_euclideanProduct_lower {d k : ℕ} {E : Set 𝔼[d]} {F : Set 𝔼[k]}
    (hE : E.Nonempty) (hF : F.Nonempty) (hEc : IsCompact E) (hFc : IsCompact F) :
    dimH E + dimH F ≤ dimH (alignedEuclideanProduct E F) := by
  by_cases h : dimH E = 0 ∨ dimH F = 0
  · exact dimH_euclideanProduct_lower_of_zero_factor hE hF h
  obtain ⟨hDimE, hDimF⟩ := not_or.1 h
  letI := nonempty_positive_exponents_below (pos_iff_ne_zero.2 hDimE)
  letI := nonempty_positive_exponents_below (pos_iff_ne_zero.2 hDimF)
  rw [← iSup_positive_exponents_below (dimH E), ← iSup_positive_exponents_below (dimH F)]
  exact ENNReal.iSup_add_iSup_le fun a b =>
    add_lower_exponents_le_dimH_euclideanProduct hEc hFc a.property.1 b.property.1 a.property.2 b.property.2

end MathLibrary.GeometricMeasureTheory
