import MathLibrary.GeometricMeasureTheory.BoxCovers.EuclideanBoxDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace MathLibrary.GeometricMeasureTheory

open Set Filter Metric Bornology
open scoped Topology

variable {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}

private theorem boxScaleFilter_neBot : NeBot boxScaleFilter := by
  change NeBot (𝓝[Ioo (0 : ℝ) 1] 0)
  rw [nhdsWithin_Ioo_eq_nhdsGT (by norm_num : (0 : ℝ) < 1)]
  infer_instance

private theorem eventually_mem_boxScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 :=
  self_mem_nhdsWithin

private theorem eventually_boxScale_lt {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r in boxScaleFilter, r < b :=
  nhdsWithin_le_nhds (Iio_mem_nhds hb)

private theorem euclidean_totallyBounded (hE : IsBounded E) : TotallyBounded E :=
  hE.isCompact_closure.totallyBounded.subset subset_closure

private theorem log_reciprocal_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < Real.log (1 / r) :=
  Real.log_pos ((lt_div_iff₀ hr.1).2 (by simpa only [one_mul] using hr.2))

private theorem log_dyadic_reciprocal (n : ℕ) :
    Real.log (1 / (2⁻¹ : ℝ)^n) = (n : ℝ) * Real.log 2 := by
  rw [one_div, inv_pow, inv_inv, Real.log_pow]

private theorem euclidean_boxExponent_boundedAbove (hd : 0 < d)
    (hE : IsBounded E) (hne : E.Nonempty) :
    boxScaleFilter.IsBoundedUnder (· ≤ ·) (boxCoveringExponent E) := by
  obtain ⟨R, hR, _, hCover⟩ := euclidean_diameterCoveringNumber_estimate hd hE hne
  let C := (2 * R * Real.sqrt d + 1)^d
  let B := max 0 (Real.log C / Real.log 2)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 ≤ B := le_max_left _ _
  refine isBoundedUnder_of_eventually_le (a := (d : ℝ) + B) ?_
  filter_upwards [eventually_mem_boxScales, eventually_boxScale_lt (by norm_num : (0 : ℝ) < 1 / 2)]
    with r hr hSmall
  have hCountPos : 0 < (diameterCoveringNumber r E : ℝ) := by
    exact_mod_cast (hCover r hr).1
  have hCount : (diameterCoveringNumber r E : ℝ) ≤ C * (1 / r)^d :=
    (Nat.cast_le.2 (hCover r hr).2.1).trans (hCover r hr).2.2
  have hScale : (2 : ℝ) ≤ 1 / r := (le_div_iff₀ hr.1).2 (by linarith)
  have hLogScale := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hScale
  have hLogC : Real.log C ≤ B * Real.log (1 / r) :=
    ((div_le_iff₀ hLogTwo).1 (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left hLogScale hB)
  have hLogCount := Real.log_le_log hCountPos hCount
  have hPow : 0 < (1 / r)^d := pow_pos (div_pos zero_lt_one hr.1) _
  rw [Real.log_mul hC.ne' hPow.ne', Real.log_pow (1 / r) d] at hLogCount
  apply (div_le_iff₀ (log_reciprocal_pos hr)).2
  rw [add_mul]
  linarith

/-- Below every scale cutoff there are actual ratios strictly below any
threshold above the lower box dimension.

Math Workspace anchor: h-9a553b620e07013a
-/
theorem euclidean_boxCoveringExponent_frequently_lt (hd : 0 < d)
    (hE : IsBounded E) (hne : E.Nonempty) {t : ℝ} (ht : lowerBoxDimension E < t) :
    ∃ᶠ r in boxScaleFilter, boxCoveringExponent E r < t := by
  letI := boxScaleFilter_neBot
  exact frequently_lt_of_liminf_lt
    (euclidean_boxExponent_boundedAbove hd hE hne).isCoboundedUnder_ge ht

/-- The good scales can be taken among the actual dyadic powers, with indices
arbitrarily far out, by first taking a strictly smaller ratio threshold.

Math Workspace anchor: h-9a553b620e07013a
-/
theorem euclidean_dyadic_boxCoveringExponent_frequently_lt (hd : 0 < d)
    (hE : IsBounded E) (hne : E.Nonempty) {t : ℝ} (ht : lowerBoxDimension E < t) :
    ∃ᶠ n : ℕ in atTop, boxCoveringExponent E ((2⁻¹ : ℝ)^n) < t := by
  obtain ⟨u, hu, hut⟩ := exists_between ht
  have huPos := (euclidean_boxDimensions_bounds hd hE hne).1.trans_lt hu
  have hDiff := sub_pos.mpr hut
  obtain ⟨M, hM⟩ := exists_nat_gt (u / (t - u))
  refine frequently_atTop.2 fun N => ?_
  let k := max (N + 1) M
  have hRadius : 0 < (2⁻¹ : ℝ)^k := by positivity
  obtain ⟨r, hSmall, hr, hRad⟩ := Filter.Frequently.exists (Filter.Frequently.and_eventually
    (euclidean_boxCoveringExponent_frequently_lt hd hE hne hu)
    (eventually_mem_boxScales.and (eventually_boxScale_lt hRadius)))
  obtain ⟨n, hnLo, hnHi⟩ := exists_nat_pow_near_of_lt_one hr.1 hr.2.le
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)
  have hk : k ≤ n := by
    by_contra! h
    have hPow : (2⁻¹ : ℝ)^k ≤ (2⁻¹ : ℝ)^(n + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact (hRad.trans_le hPow).not_ge hnLo.le
  refine ⟨n, (Nat.le_succ N).trans ((le_max_left _ _).trans hk), ?_⟩
  have hnPos : 0 < n := (Nat.succ_pos N).trans_le ((le_max_left _ _).trans hk)
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hnPos
  have hmLe : (M : ℝ) ≤ n := by exact_mod_cast (le_max_right (N + 1) M).trans hk
  have hThreshold : u * ((n : ℝ) + 1) < t * (n : ℝ) := by
    have hM' := (div_lt_iff₀ hDiff).1 hM
    have hn' := hM'.trans_le (mul_le_mul_of_nonneg_right hmLe hDiff.le)
    linarith
  have hCountDyadic := diameterCoveringNumber_antitone_scale hr.1 hnHi (euclidean_totallyBounded hE)
  have hCountPos : 0 < (diameterCoveringNumber ((2⁻¹ : ℝ)^n) E : ℝ) := by
    exact_mod_cast diameterCoveringNumber_pos (by positivity : 0 < (2⁻¹ : ℝ)^n)
      (euclidean_totallyBounded hE) hne
  have hLogCount := Real.log_le_log hCountPos (Nat.cast_le.2 hCountDyadic)
  have hLogR := (div_lt_iff₀ (log_reciprocal_pos hr)).1 hSmall
  have hLogRh : Real.log (1 / r) ≤ ((n : ℝ) + 1) * Real.log 2 := by
    calc
      _ ≤ Real.log (1 / (2⁻¹ : ℝ)^(n + 1)) :=
        Real.log_le_log (div_pos zero_lt_one hr.1)
          (one_div_le_one_div_of_le (by positivity) hnLo.le)
      _ = _ := by rw [log_dyadic_reciprocal, Nat.cast_add, Nat.cast_one]
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change Real.log (diameterCoveringNumber ((2⁻¹ : ℝ)^n) E : ℝ) /
    Real.log (1 / (2⁻¹ : ℝ)^n) < t
  rw [log_dyadic_reciprocal]
  apply (div_lt_iff₀ (mul_pos hnReal hLogTwo)).2
  calc
    _ ≤ Real.log (diameterCoveringNumber r E : ℝ) := hLogCount
    _ < u * Real.log (1 / r) := hLogR
    _ ≤ u * (((n : ℝ) + 1) * Real.log 2) := mul_le_mul_of_nonneg_left hLogRh huPos.le
    _ = (u * ((n : ℝ) + 1)) * Real.log 2 := (mul_assoc _ _ _).symm
    _ < (t * (n : ℝ)) * Real.log 2 := mul_lt_mul_of_pos_right hThreshold hLogTwo
    _ = _ := mul_assoc _ _ _

/-- At a good scale the covering count obeys the inverse-power bound.

Math Workspace anchor: h-9a553b620e07013a
-/
theorem diameterCoveringNumber_le_rpow_of_boxCoveringExponent_lt {X : Type*} [MetricSpace X]
    {A : Set X} (hA : TotallyBounded A) (hne : A.Nonempty) {r t : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (ht : boxCoveringExponent A r < t) :
    (diameterCoveringNumber r A : ℝ) ≤ r ^ (-t) := by
  have hNpos : 0 < (diameterCoveringNumber r A : ℝ) := by
    exact_mod_cast diameterCoveringNumber_pos hr.1 hA hne
  apply (Real.log_le_log_iff hNpos (Real.rpow_pos_of_pos hr.1 _)).1
  calc
    _ ≤ t * Real.log (1 / r) := ((div_lt_iff₀ (log_reciprocal_pos hr)).1 ht).le
    _ = _ := by rw [Real.log_rpow hr.1, one_div, Real.log_inv, mul_neg, neg_mul]

end MathLibrary.GeometricMeasureTheory
