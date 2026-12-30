import MathLibrary.FunctionalAnalysis.IntegralNorm

/-!
# Incompleteness of the integral norm on continuous functions

The ramps of exercise 1.5 have shrinking transition intervals. Their limit
in the integral norm cannot be a continuous function.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

/-- The continuous ramp of slope `m` starting at the midpoint.

Math Workspace anchor: h-35bc7a268a71eb6a
-/
noncomputable def integralRamp (m : ℕ) : C(unitInterval, ℝ) :=
  ⟨fun t => min 1 (max 0 ((m : ℝ) * ((t : ℝ) - 1 / 2))),
    continuous_const.min (continuous_const.max
      (continuous_const.mul (continuous_subtype_val.sub continuous_const)))⟩

theorem integralRamp_range (m : ℕ) (t : unitInterval) :
    0 ≤ integralRamp m t ∧ integralRamp m t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem integralRamp_apply_of_le_half (m : ℕ) (t : unitInterval) (ht : (t : ℝ) ≤ 1 / 2) :
    integralRamp m t = 0 := by
  change min 1 (max 0 ((m : ℝ) * ((t : ℝ) - 1 / 2))) = 0
  rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr ht)),
    min_eq_right zero_le_one]

theorem integralRamp_apply_of_transition (m : ℕ) (hm : 0 < m) (t : unitInterval)
    (ht₀ : 1 / 2 ≤ (t : ℝ)) (ht₁ : (t : ℝ) ≤ 1 / 2 + 1 / (m : ℝ)) :
    integralRamp m t = (m : ℝ) * ((t : ℝ) - 1 / 2) := by
  have hmℝ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hle := (le_div_iff₀ hmℝ).1
    (show (t : ℝ) - 1 / 2 ≤ 1 / (m : ℝ) by linarith)
  change min 1 (max 0 ((m : ℝ) * ((t : ℝ) - 1 / 2))) = _
  rw [max_eq_right (mul_nonneg hmℝ.le (sub_nonneg.mpr ht₀)),
    min_eq_right (by simpa only [mul_comm] using hle)]

theorem integralRamp_apply_of_half_add_one_div_le (m : ℕ) (hm : 0 < m) (t : unitInterval)
    (ht : 1 / 2 + 1 / (m : ℝ) ≤ (t : ℝ)) : integralRamp m t = 1 := by
  have hmℝ : 0 < (m : ℝ) := by exact_mod_cast hm
  have hle : 1 ≤ (m : ℝ) * ((t : ℝ) - 1 / 2) := by
    simpa only [mul_comm] using (div_le_iff₀ hmℝ).1
      (show 1 / (m : ℝ) ≤ (t : ℝ) - 1 / 2 by linarith)
  change min 1 (max 0 ((m : ℝ) * ((t : ℝ) - 1 / 2))) = 1
  rw [max_eq_right (zero_le_one.trans hle), min_eq_left hle]

/-- The integral distance of two ramps is bounded by their larger transition width.

Math Workspace anchor: h-afe279dc4830ad54
-/
theorem integralRamp_distance_bound (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    ‖(show IntegralNormContinuousMap from integralRamp m - integralRamp k)‖ ≤
      max (1 / (m : ℝ)) (1 / (k : ℝ)) := by
  let r := max (1 / (m : ℝ)) (1 / (k : ℝ))
  let b := (1 / 2 : ℝ) + r
  have hr₀ : 0 ≤ r := (one_div_nonneg.mpr (Nat.cast_nonneg m)).trans (le_max_left _ _)
  have hhalf : (1 / 2 : ℝ) ≤ b := le_add_of_nonneg_right hr₀
  have hr₁ : r ≤ (1 / 2 : ℝ) := max_le
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm))
    (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk))
  have hb₁ : b ≤ 1 := by dsimp [b]; linarith
  let err : ℝ → ℝ := fun t => |extendUnitInterval (integralRamp m - integralRamp k) t|
  have hcont : Continuous err := (continuous_extendUnitInterval _).abs
  have herr {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      err t = |integralRamp m ⟨t, ht⟩ - integralRamp k ⟨t, ht⟩| := by
    simp only [err, extendUnitInterval, projIcc_of_mem zero_le_one ht, ContinuousMap.sub_apply]
  have hleft : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), err t) = 0 := by
    calc
      _ = ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
        rw [herr ⟨ht.1, ht.2.trans (by norm_num)⟩,
          integralRamp_apply_of_le_half m _ ht.2, integralRamp_apply_of_le_half k _ ht.2,
          sub_self, abs_zero]
      _ = 0 := intervalIntegral.integral_zero
  have hright : (∫ t in b..1, err t) = 0 := by
    calc
      _ = ∫ _ in b..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hb₁] at ht
        have hb₀ : 0 ≤ b := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hhalf
        have hmt : (1 / 2 : ℝ) + 1 / (m : ℝ) ≤ t := by
          have hmr : 1 / (m : ℝ) ≤ r := le_max_left _ _
          exact (add_le_add_right hmr (1 / 2)).trans ht.1
        have hkt : (1 / 2 : ℝ) + 1 / (k : ℝ) ≤ t := by
          have hkr : 1 / (k : ℝ) ≤ r := le_max_right _ _
          exact (add_le_add_right hkr (1 / 2)).trans ht.1
        rw [herr ⟨hb₀.trans ht.1, ht.2⟩,
          integralRamp_apply_of_half_add_one_div_le m (by omega) _ hmt,
          integralRamp_apply_of_half_add_one_div_le k (by omega) _ hkt,
          sub_self, abs_zero]
      _ = 0 := intervalIntegral.integral_zero
  have hmiddle : (∫ t in (1 / 2 : ℝ)..b, err t) ≤ r := by
    calc
      _ ≤ ∫ _ in (1 / 2 : ℝ)..b, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on hhalf (hcont.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun t ht => ?_
        have ht₀ : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1
        have ht₁ : t ≤ 1 := ht.2.trans hb₁
        rw [herr ⟨ht₀, ht₁⟩]
        have hmr := integralRamp_range m ⟨t, ht₀, ht₁⟩
        have hkr := integralRamp_range k ⟨t, ht₀, ht₁⟩
        exact abs_le.mpr ⟨by linarith [hmr.1, hkr.2], by linarith [hmr.2, hkr.1]⟩
      _ = r := by simp [intervalIntegral.integral_const, b]
  change (∫ t in (0 : ℝ)..1, err t) ≤ r
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 b) (hcont.intervalIntegrable b 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) b),
    hleft, hright, zero_add, add_zero]
  exact hmiddle

private theorem rampWidth_tendsto_zero :
    Tendsto (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
  (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)

/-- Starting at index two, the ramps form a Cauchy sequence in the integral norm.

Math Workspace anchor: h-afe279dc4830ad54
-/
theorem integralRamp_cauchy :
    CauchySeq (fun n : ℕ => (show IntegralNormContinuousMap from integralRamp (n + 2))) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp rampWidth_tendsto_zero ε hε
  have hwidth (n) (hn : N ≤ n) : 1 / ((n + 2 : ℕ) : ℝ) < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ 1 / ((n + 2 : ℕ) : ℝ))]
      using hN n hn
  refine ⟨N, fun n hn k hk => ?_⟩
  rw [dist_eq_norm]
  exact (integralRamp_distance_bound (n + 2) (k + 2) (by omega) (by omega)).trans_lt
    (max_lt_iff.mpr ⟨hwidth n hn, hwidth k hk⟩)

private theorem local_error_le_ramp_distance (m : ℕ) (f : IntegralNormContinuousMap)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hconst : ∀ t : unitInterval, (t : ℝ) ∈ Icc a b → integralRamp m t = c) :
    (∫ t in a..b, |extendUnitInterval f t - c|) ≤
      ‖(show IntegralNormContinuousMap from integralRamp m) - f‖ := by
  let g : C(unitInterval, ℝ) := f
  calc
    _ = ∫ t in a..b, |extendUnitInterval ((show IntegralNormContinuousMap from integralRamp m) - f) t| := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      have ht₀ : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans ht.1, ht.2.trans hb⟩
      change |g (projIcc 0 1 zero_le_one t) - c| =
        |integralRamp m (projIcc 0 1 zero_le_one t) - g (projIcc 0 1 zero_le_one t)|
      rw [projIcc_of_mem zero_le_one ht₀, hconst ⟨t, ht₀⟩ ht, abs_sub_comm]
    _ ≤ _ := integralNorm_subinterval_le _ ha hab hb

private theorem eqOn_const_of_integral_error_eq_zero {g : ℝ → ℝ} (hg : Continuous g)
    {a b c : ℝ} (hab : a < b) (hzero : (∫ t in a..b, |g t - c|) = 0) :
    EqOn g (fun _ => c) (Icc a b) := by
  have heq := eqOn_zero_of_nonneg_intervalIntegral_eq_zero hab
    (hg.sub continuous_const).abs.continuousOn (fun _ _ => abs_nonneg _) hzero
  intro t ht
  exact sub_eq_zero.mp (abs_eq_zero.mp (heq ht))

/-- A continuous integral-norm limit would be zero on the left and one on the right.

Math Workspace anchor: h-afe279dc4830ad54
-/
theorem integralRamp_no_limit :
    ¬ ∃ f : IntegralNormContinuousMap,
      Tendsto (fun n : ℕ => (show IntegralNormContinuousMap from integralRamp (n + 2))) atTop (𝓝 f) := by
  rintro ⟨f, hf⟩
  let g := extendUnitInterval (f : C(unitInterval, ℝ))
  have hg : Continuous g := continuous_extendUnitInterval _
  have herr : Tendsto (fun n : ℕ => ‖(show IntegralNormContinuousMap from integralRamp (n + 2)) - f‖)
      atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp hf
  have hleft : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), |g t - 0|) = 0 := by
    apply le_antisymm _ (intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => abs_nonneg _))
    apply ge_of_tendsto herr
    exact Eventually.of_forall fun n =>
      local_error_le_ramp_distance (n + 2) f le_rfl (by norm_num) (by norm_num) fun t ht =>
        integralRamp_apply_of_le_half _ t ht.2
  have hmid : g (1 / 2) = 0 :=
    eqOn_const_of_integral_error_eq_zero hg (by norm_num) hleft (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 (1 / 2))
  have hright (a : ℝ) (ha : 1 / 2 < a) (ha₁ : a < 1) : EqOn g (fun _ => 1) (Icc a 1) := by
    apply eqOn_const_of_integral_error_eq_zero hg ha₁
    apply le_antisymm _ (intervalIntegral.integral_nonneg ha₁.le (fun _ _ => abs_nonneg _))
    apply ge_of_tendsto herr
    have hwidth := Metric.tendsto_nhds.mp rampWidth_tendsto_zero (a - 1 / 2) (sub_pos.mpr ha)
    filter_upwards [hwidth] with n hn
    have hb : (1 / 2 : ℝ) + 1 / ((n + 2 : ℕ) : ℝ) ≤ a := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
      linarith
    exact local_error_le_ramp_distance (n + 2) f (by linarith) ha₁.le le_rfl fun t ht =>
      integralRamp_apply_of_half_add_one_div_le (n + 2) (by omega) t (hb.trans ht.1)
  have heventual : g =ᶠ[𝓝[>] (1 / 2 : ℝ)] fun _ => 1 := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    let a := (1 / 2 + t) / 2
    exact hright a (by dsimp [a]; linarith [ht.1]) (by dsimp [a]; linarith [ht.2])
      ⟨by dsimp [a]; linarith [ht.1], ht.2⟩
  have hconst := (tendsto_congr' heventual).mpr (tendsto_const_nhds (x := (1 : ℝ)))
  have hvalue : g (1 / 2) = 1 :=
    tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hconst
  exact zero_ne_one (hmid.symm.trans hvalue)

/-- The continuous functions on the unit interval are incomplete in their integral norm.

Math Workspace anchor: h-35bc7a268a71eb6a
-/
theorem integralNormContinuousMap_not_complete : ¬ CompleteSpace IntegralNormContinuousMap := by
  intro h
  letI := h
  exact integralRamp_no_limit (cauchySeq_tendsto_of_complete integralRamp_cauchy)

end MathLibrary.FunctionalAnalysis
