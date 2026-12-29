import MathLibrary.GeometricMeasureTheory.MassDistribution.LineMassDistribution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import MathLibrary.GeometricMeasureTheory.CantorRetention.RetentionCantorProbability

/-!
# Hausdorff dimension for an arbitrary two-end retention ratio
-/

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Real Set
open scoped ENNReal Topology

/-- The exponent specified by the retention ratio. -/
noncomputable def retentionCantorExponent (a : ℝ) : ℝ :=
  Real.log 2 / Real.log (1 / a)

theorem retentionCantorExponent_pos {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    0 < retentionCantorExponent a := by
  have hb : 1 < 1 / a := (lt_div_iff₀ ha).2 (by linarith)
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos hb)

theorem retention_rpow_exponent {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    a ^ retentionCantorExponent a = (1 / 2 : ℝ) := by
  have hb : 1 < 1 / a := (lt_div_iff₀ ha).2 (by linarith)
  have h : (1 / a) ^ retentionCantorExponent a = (2 : ℝ) :=
    Real.rpow_logb (by linarith) (ne_of_gt hb) (by norm_num)
  rw [one_div, Real.inv_rpow ha.le] at h
  apply inv_injective
  simpa using h

private theorem retention_rpow_nat_pow {a : ℝ} (ha : 0 < a) (n : ℕ) (t : ℝ) :
    (a ^ n) ^ t = (a ^ t) ^ n := by
  rw [← Real.rpow_natCast_mul ha.le, mul_comm (n : ℝ), Real.rpow_mul_natCast ha.le]

/-- The chosen level puts the interval length between successive gap sizes.

Math Workspace anchor: h-290982d5499652ae
-/
theorem exists_retentionCantor_gap_scale {a r : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    (hr : 0 < r) (hr' : r < 1 - 2 * a) :
    ∃ n : ℕ, 0 < n ∧ (1 - 2 * a) * a ^ n ≤ r ∧ r < (1 - 2 * a) * a ^ (n - 1) := by
  let g := 1 - 2 * a
  have hg : 0 < g := by
    dsimp [g]
    linarith only [ha']
  have hratio : 0 < r / g := div_pos hr hg
  have hratio' : r / g < 1 := (div_lt_iff₀ hg).2 (by simpa [g] using hr')
  have hLim : Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha.le (ha'.trans (by norm_num))
  have hEventually : ∀ᶠ n : ℕ in atTop, a ^ n < r / g := hLim (Iio_mem_nhds hratio)
  obtain ⟨j, hj⟩ := hEventually.exists
  have hsome : ∃ n : ℕ, a ^ n ≤ r / g := ⟨j, hj.le⟩
  have hn := Nat.find_spec hsome
  have hnpos : 0 < Nat.find hsome := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, pow_zero] at hn
    exact (not_le_of_gt hratio') hn
  have hbefore : Nat.find hsome - 1 < Nat.find hsome := Nat.sub_lt hnpos Nat.one_pos
  have hprev : r / g < a ^ (Nat.find hsome - 1) := lt_of_not_ge (Nat.find_min hsome hbefore)
  refine ⟨Nat.find hsome, hnpos, ?_, ?_⟩
  · change g * a ^ Nat.find hsome ≤ r
    rw [mul_comm g]
    exact (le_div_iff₀ hg).1 hn
  · change r < g * a ^ (Nat.find hsome - 1)
    rw [mul_comm g]
    exact (div_lt_iff₀ hg).1 hprev

/-- At any scale smaller than the level gap, a closed interval can meet only
one retained interval from that level.

Math Workspace anchor: h-290982d5499652ae
-/
theorem retentionCantorProbability_Icc_le_level {a l u : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    {n : ℕ} (hShort : u - l < (1 - 2 * a) * a ^ (n - 1)) :
    retentionCantorProbability a (Icc l u) ≤ (1 / 2 : ℝ≥0∞) ^ n := by
  rw [← measure_inter_conull (s := Icc l u) (retentionCantorProbability_compl ha (by linarith))]
  by_cases h : (Icc l u ∩ retentionCantorSet a).Nonempty
  · obtain ⟨x, hxJ, hxC⟩ := h
    obtain ⟨w, hw, hxw⟩ := retentionCantorSet_subset_level a n hxC
    have hsub : Icc l u ∩ retentionCantorSet a ⊆ retentionCantorInterval a w := by
      intro y hy
      obtain ⟨v, hv, hyv⟩ := retentionCantorSet_subset_level a n hy.2
      have heq : w = v := by
        by_contra hne
        have hSep := retentionCantorInterval_separation ha ha' (hw.trans hv.symm) hne hxw hyv
        rw [hw] at hSep
        have hd : dist x y ≤ u - l := by
          have hyJ : y ∈ Icc l u := hy.1
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith only [hxJ.1, hyJ.2], by linarith only [hxJ.2, hyJ.1]⟩
        exact (not_le_of_gt hShort) (hSep.trans hd)
      exact heq ▸ hyv
    exact (measure_mono hsub).trans_eq (by rw [retentionCantorProbability_interval ha ha', hw])
  · rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty]
    exact bot_le

/-- The prescribed mass bound holds for all closed intervals below the first
gap, with the singleton case included.

Math Workspace anchor: h-290982d5499652ae
-/
theorem retentionCantorProbability_Icc_bound {a l u : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    (hlu : l ≤ u) (hShort : u - l < 1 - 2 * a) :
    retentionCantorProbability a (Icc l u) ≤
      ENNReal.ofReal ((1 - 2 * a) ^ (-retentionCantorExponent a)) *
        ENNReal.ofReal (u - l) ^ retentionCantorExponent a := by
  by_cases hSame : l = u
  · subst u
    rw [Icc_self, retentionCantorProbability_singleton ha ha']
    exact bot_le
  · have hr : 0 < u - l := sub_pos.2 (hlu.lt_of_ne hSame)
    have hg : 0 < 1 - 2 * a := by linarith
    obtain ⟨n, _, hn, hn'⟩ := exists_retentionCantor_gap_scale ha ha' hr hShort
    refine (retentionCantorProbability_Icc_le_level ha ha' hn').trans ?_
    have hp :
        ENNReal.ofReal ((a ^ n) ^ retentionCantorExponent a) = (1 / 2 : ℝ≥0∞) ^ n := by
      rw [retention_rpow_nat_pow ha, retention_rpow_exponent ha ha', ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
      norm_num
    rw [← hp, ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg hg.le, ← Real.inv_rpow hg.le, ← Real.mul_rpow (inv_nonneg.mpr hg.le) hr.le,
      mul_comm (1 - 2 * a)⁻¹, ← div_eq_mul_inv]
    apply Real.rpow_le_rpow (pow_nonneg ha.le _)
    · exact (le_div_iff₀ hg).2 (by simpa [mul_comm] using hn)
    · exact (retentionCantorExponent_pos ha ha').le

/-- Applying the interval mass-distribution principle gives the lower bound
for the actual Hausdorff dimension.

Math Workspace anchor: h-290982d5499652ae
-/
theorem retentionCantor_dimH_lower {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    ENNReal.ofReal (retentionCantorExponent a) ≤ dimH (retentionCantorSet a) := by
  have hg : 0 < 1 - 2 * a := by linarith
  exact (line_mass_distribution_measure_and_dim
    (retentionCantorProbability_full ha (by linarith))
    (A := (1 - 2 * a) ^ (-retentionCantorExponent a)) (r₀ := (1 - 2 * a) / 2)
    (Real.rpow_pos_of_pos hg _) (retentionCantorExponent_pos ha ha') (by positivity)
    (fun _ _ hlu hShort => retentionCantorProbability_Icc_bound ha ha' hlu (by linarith))).2

/-- The sum of the powers of diameters over the actual closed level cover is
exactly the stated cost.

Math Workspace anchor: h-290982d5499652ae
-/
theorem retentionCantor_level_cover_cost {a : ℝ} (ha : 0 < a) (n : ℕ) (t : ℝ) :
    (∑ w : Fin n → Bool, ediam (retentionCantorInterval a (List.ofFn w)) ^ t) =
      ENNReal.ofReal ((2 * a ^ t) ^ n) := by
  have hCount : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hTwo : ENNReal.ofReal ((2 : ℝ) ^ n) = (2 : ℝ≥0∞) ^ n := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ENNReal.ofReal_natCast (2 ^ n)
  calc
    _ = (2 : ℝ≥0∞) ^ n * ENNReal.ofReal (a ^ n) ^ t := by
      simp only [ediam_retentionCantorInterval ha, List.length_ofFn, Finset.sum_const,
        Finset.card_univ, hCount, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = ENNReal.ofReal ((2 : ℝ) ^ n * (a ^ n) ^ t) := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ n), hTwo,
        ENNReal.ofReal_rpow_of_pos (pow_pos ha _)]
    _ = _ := by rw [retention_rpow_nat_pow ha, mul_pow]

/-- All strictly larger exponents give zero Hausdorff measure using the
closed retained level covers, whose diameters tend to zero.

Math Workspace anchor: h-290982d5499652ae
-/
theorem retentionCantor_hausdorffMeasure_zero {a t : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    (ht : retentionCantorExponent a < t) : μH[t] (retentionCantorSet a) = 0 := by
  have ha1 : a < 1 := by linarith
  have hbase : 2 * a ^ t < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_gt ha ha1 ht
    rw [retention_rpow_exponent ha ha'] at h
    linarith
  have hSize : Tendsto (fun n : ℕ => ENNReal.ofReal (a ^ n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ((ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha1))
  have hCost : Tendsto (fun n : ℕ => ENNReal.ofReal ((2 * a ^ t) ^ n)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ((ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase))
  have h := Measure.hausdorffMeasure_le_liminf_sum t (retentionCantorSet a)
    (ι := fun n : ℕ => Fin n → Bool) (fun n : ℕ => ENNReal.ofReal (a ^ n)) hSize
    (fun _ w => retentionCantorInterval a (List.ofFn w))
    (Eventually.of_forall (fun _ w => by simp [ediam_retentionCantorInterval ha]))
    (Eventually.of_forall (fun n => by
      rw [← retentionCantorLevel_eq_iUnion]
      exact retentionCantorSet_subset_level a n))
  simp_rw [retentionCantor_level_cover_cost ha] at h
  exact le_antisymm (h.trans_eq hCost.liminf_eq) bot_le

/-- The actual two-end Cantor set has Hausdorff dimension log 2 / log (1/a).

Math Workspace anchor: h-290982d5499652ae
-/
theorem dimH_retentionCantorSet {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2) :
    dimH (retentionCantorSet a) = ENNReal.ofReal (Real.log 2 / Real.log (1 / a)) := by
  change dimH (retentionCantorSet a) = ENNReal.ofReal (retentionCantorExponent a)
  refine le_antisymm (dimH_le fun t hTop => ?_) (retentionCantor_dimH_lower ha ha')
  by_contra! hc
  have ht : retentionCantorExponent a < (t : ℝ) := by
    rw [← ENNReal.ofReal_coe_nnreal] at hc
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hc).1
  rw [retentionCantor_hausdorffMeasure_zero ha ha' ht] at hTop
  exact ENNReal.zero_ne_top hTop

end MathLibrary.GeometricMeasureTheory
