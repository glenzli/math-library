import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Compactly supported bounded Lipschitz tests on a proper space -/

open Metric Set
open scoped NNReal

namespace MathLibrary.GeometricMeasureTheory

/-- A bounded Lipschitz test can be cut off without changing its values on a
compact set or raising its Lipschitz constant. The cutoff clamps the test in
a shrinking symmetric interval, which becomes the singleton zero outside
a sufficiently large ball. -/
theorem exists_compactSupport_bounded_lipschitz_eqOn {E : Type*}
    [NormedAddCommGroup E] [ProperSpace E] {s : Set E} (hs : IsCompact s)
    {L : ℝ≥0} (hL : 0 < L) {g : E → ℝ} (hg : LipschitzWith L g)
    (hgBound : ∀ x, |g x| ≤ 1) :
    ∃ h : E → ℝ, HasCompactSupport h ∧ LipschitzWith L h ∧
      (∀ x, |h x| ≤ 1) ∧ EqOn h g s := by
  obtain ⟨R, hR⟩ := hs.isBounded.exists_norm_le
  have hLReal : 0 < (L : ℝ) := by exact_mod_cast hL
  let r := R + 1 / (L : ℝ)
  let q (x : E) : ℝ := (L : ℝ) * (r - dist x 0)
  let c (x : E) : ℝ := min 1 (max 0 (q x))
  let h (x : E) : ℝ := max (-c x) (min (c x) (g x))
  have hqLip : LipschitzWith L q := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hdiff : q x - q y = (L : ℝ) * (dist y 0 - dist x 0) := by
      simp only [q]
      ring
    rw [Real.dist_eq, hdiff, abs_mul, abs_of_nonneg hLReal.le]
    apply mul_le_mul_of_nonneg_left _ hLReal.le
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm y x] using
      (LipschitzWith.dist_left (0 : E)).dist_le_mul y x
  have hcLip : LipschitzWith L c := (hqLip.const_max 0).const_min 1
  have hNegLip : LipschitzWith L (fun x => -c x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (-c x) (-c y) ≤ (L : ℝ) * dist x y
    have hdiff : -c x - -c y = c y - c x := by ring
    rw [Real.dist_eq, hdiff, ← Real.dist_eq, dist_comm (c y) (c x)]
    exact hcLip.dist_le_mul x y
  have hLip : LipschitzWith L h := by
    simpa only [max_self] using hNegLip.max (hcLip.min hg)
  have hcNonneg (x : E) : 0 ≤ c x := le_min zero_le_one (le_max_left _ _)
  have hcLeOne (x : E) : c x ≤ 1 := min_le_left _ _
  have hBound (x : E) : |h x| ≤ 1 := by
    apply abs_le.mpr
    change -1 ≤ max (-c x) (min (c x) (g x)) ∧ max (-c x) (min (c x) (g x)) ≤ 1
    exact ⟨(neg_le_neg (hcLeOne x)).trans (le_max_left _ _),
      max_le ((neg_nonpos.mpr (hcNonneg x)).trans zero_le_one)
        ((min_le_left _ _).trans (hcLeOne x))⟩
  have hSupp : tsupport h ⊆ closedBall (0 : E) r := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra hOutside
    have hDist : r < dist x 0 :=
      lt_of_not_ge fun hDist => hOutside (mem_closedBall.mpr hDist)
    have hqx : q x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hLReal.le (sub_nonpos.mpr hDist.le)
    have hcx : c x = 0 := by simp only [c, max_eq_left hqx, min_eq_right zero_le_one]
    have hhx : h x = 0 := by
      rw [show h x = max (-c x) (min (c x) (g x)) from rfl, hcx, neg_zero]
      exact max_eq_left (min_le_left _ _)
    exact hx hhx
  refine ⟨h, (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hSupp,
    hLip, hBound, ?_⟩
  intro x hx
  have hDist : dist x 0 ≤ R := by simpa only [dist_zero_right] using hR x hx
  have hReciprocal : (L : ℝ) * (1 / (L : ℝ)) = 1 := by
    rw [one_div, mul_inv_cancel₀ hLReal.ne']
  have hWidth : 1 / (L : ℝ) ≤ r - dist x 0 := by
    dsimp [r]
    linarith
  have hqOne : 1 ≤ q x := by
    simpa only [q, hReciprocal] using mul_le_mul_of_nonneg_left hWidth hLReal.le
  have hcOne : c x = 1 := min_eq_left (hqOne.trans (le_max_right _ _))
  have hgx := abs_le.mp (hgBound x)
  change max (-c x) (min (c x) (g x)) = g x
  rw [hcOne, min_eq_right hgx.2, max_eq_right hgx.1]

end MathLibrary.GeometricMeasureTheory
