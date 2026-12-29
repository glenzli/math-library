import MathLibrary.Analysis.Darboux
import MathLibrary.FunctionalAnalysis.IntervalPowers
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The integral norm of continuous functions on the unit interval

This module formalizes example 1.13. The integral agrees with the closed-interval
Darboux integral used in the book.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace MathLibrary.FunctionalAnalysis

/-- Extend a continuous function on the unit interval by its endpoint values. -/
noncomputable def extendUnitInterval (f : C(unitInterval, ℝ)) (t : ℝ) : ℝ :=
  f (projIcc 0 1 zero_le_one t)

theorem continuous_extendUnitInterval (f : C(unitInterval, ℝ)) :
    Continuous (extendUnitInterval f) :=
  f.continuous.comp continuous_projIcc

@[simp]
theorem extendUnitInterval_apply_coe (f : C(unitInterval, ℝ)) (t : unitInterval) :
    extendUnitInterval f (t : ℝ) = f t := by
  simp [extendUnitInterval]

/-- The integral of the absolute value on the closed unit interval.

Math Workspace anchor: h-5bc8beddd99bccd6
-/
noncomputable def continuousIntegralNorm (f : C(unitInterval, ℝ)) : ℝ :=
  ∫ t in (0 : ℝ)..1, |extendUnitInterval f t|

/-- The integral here is the Darboux integral of the continuous absolute value.

Math Workspace anchor: h-5bc8beddd99bccd6
-/
theorem continuousIntegralNorm_eq_darboux (f : C(unitInterval, ℝ)) :
    continuousIntegralNorm f =
      Analysis.Darboux.orientedIntegral (fun t => |extendUnitInterval f t|) 0 1 :=
  (Analysis.Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn
    (continuous_extendUnitInterval f).abs.continuousOn).symm

/-- A continuous nonnegative function with zero integral on a nondegenerate interval
vanishes at every point of the closed interval.

Math Workspace anchor: h-5bc8beddd99bccd6
-/
theorem eqOn_zero_of_nonneg_intervalIntegral_eq_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hnonneg : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hint : (∫ t in a..b, g t) = 0) : EqOn g 0 (Icc a b) := by
  intro t ht
  refine le_antisymm (le_of_not_gt fun hpos => ?_) (hnonneg t ht)
  have hpositive := intervalIntegral.integral_pos hab hg
    (fun x hx => hnonneg x (Ioc_subset_Icc_self hx)) ⟨t, ht, hpos⟩
  rw [hint] at hpositive
  exact (lt_irrefl 0) hpositive

/-- The space of continuous functions on the unit interval with the integral norm.

Math Workspace anchor: h-5bc8beddd99bccd6
-/
def IntegralNormContinuousMap := C(unitInterval, ℝ)

noncomputable instance : AddCommGroup IntegralNormContinuousMap :=
  inferInstanceAs (AddCommGroup C(unitInterval, ℝ))

noncomputable instance : Module ℝ IntegralNormContinuousMap :=
  inferInstanceAs (Module ℝ C(unitInterval, ℝ))

private noncomputable def integralAddGroupNorm : AddGroupNorm IntegralNormContinuousMap where
  toFun f := continuousIntegralNorm f
  map_zero' := by
    change continuousIntegralNorm (0 : C(unitInterval, ℝ)) = 0
    simp [continuousIntegralNorm, extendUnitInterval]
  add_le' f g := by
    change continuousIntegralNorm ((f : C(unitInterval, ℝ)) + g) ≤
      continuousIntegralNorm f + continuousIntegralNorm g
    unfold continuousIntegralNorm
    have hf := (continuous_extendUnitInterval f).abs
    have hg := (continuous_extendUnitInterval g).abs
    rw [← intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    exact intervalIntegral.integral_mono_on zero_le_one
      ((continuous_extendUnitInterval ((f : C(unitInterval, ℝ)) + g)).abs.intervalIntegrable 0 1)
      ((hf.add hg).intervalIntegrable 0 1)
      (fun t _ => abs_add_le (extendUnitInterval f t) (extendUnitInterval g t))
  neg' f := by
    change continuousIntegralNorm (-(f : C(unitInterval, ℝ))) = continuousIntegralNorm f
    unfold continuousIntegralNorm
    apply intervalIntegral.integral_congr
    intro t _
    exact abs_neg (extendUnitInterval f t)
  eq_zero_of_map_eq_zero' f hf := by
    have heq := eqOn_zero_of_nonneg_intervalIntegral_eq_zero zero_lt_one
      (continuous_extendUnitInterval (f : C(unitInterval, ℝ))).abs.continuousOn
      (fun _ _ => abs_nonneg _) hf
    apply ContinuousMap.ext
    intro t
    have ht := heq t.property
    change |extendUnitInterval f (t : ℝ)| = 0 at ht
    rw [extendUnitInterval_apply_coe] at ht
    exact abs_eq_zero.mp ht

noncomputable instance instNormedAddCommGroupIntegralNormContinuousMap :
    NormedAddCommGroup IntegralNormContinuousMap :=
  integralAddGroupNorm.toNormedAddCommGroup

theorem integralNorm_eq_integral (f : IntegralNormContinuousMap) :
    ‖f‖ = ∫ t in (0 : ℝ)..1, |extendUnitInterval f t| := rfl

theorem integralNorm_smul (c : ℝ) (f : IntegralNormContinuousMap) :
    ‖c • f‖ = |c| * ‖f‖ := by
  rw [integralNorm_eq_integral, integralNorm_eq_integral, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  exact abs_mul c (extendUnitInterval f t)

noncomputable instance instNormedSpaceIntegralNormContinuousMap :
    NormedSpace ℝ IntegralNormContinuousMap where
  norm_smul_le c f := by
    simpa only [Real.norm_eq_abs] using (integralNorm_smul c f).le

/-- The integral norm is bounded above by the supremum norm.

Math Workspace anchor: h-5bc8beddd99bccd6
-/
theorem integralNorm_le_supNorm (f : C(unitInterval, ℝ)) :
    ‖(show IntegralNormContinuousMap from f)‖ ≤ ‖f‖ := by
  rw [integralNorm_eq_integral]
  calc
    _ ≤ ∫ _ in (0 : ℝ)..1, ‖f‖ := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuous_extendUnitInterval f).abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t _ => ?_
      simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (projIcc 0 1 zero_le_one t)
    _ = _ := by simp

/-- Restricting the integral of an absolute value to a subinterval can only decrease it. -/
theorem integralNorm_subinterval_le (f : IntegralNormContinuousMap) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ t in a..b, |extendUnitInterval f t|) ≤ ‖f‖ := by
  rw [integralNorm_eq_integral]
  exact intervalIntegral.integral_mono_interval ha hab hb
    (ae_of_all _ fun _ => abs_nonneg _) ((continuous_extendUnitInterval f).abs.intervalIntegrable _ _)

/-- The supremum norm of every power on the unit interval is one.

Math Workspace anchor: h-5bc8beddd99bccd6
-/
theorem supNorm_intervalPower (m : ℕ) : ‖intervalPower m‖ = 1 := by
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ zero_le_one).2 fun t => ?_
    change |(t : ℝ) ^ m| ≤ 1
    rw [abs_of_nonneg (pow_nonneg t.property.1 _)]
    simpa only [one_pow] using pow_le_pow_left₀ t.property.1 t.property.2 m
  · have h := (intervalPower m).norm_coe_le_norm (1 : unitInterval)
    change |(1 : ℝ) ^ m| ≤ ‖intervalPower m‖ at h
    rwa [one_pow, abs_one] at h

/-- The integral norm of the `m`th power is `1 / (m + 1)`.

Math Workspace anchor: h-5bc8beddd99bccd6
-/
theorem integralNorm_intervalPower (m : ℕ) :
    ‖(show IntegralNormContinuousMap from intervalPower m)‖ = 1 / ((m : ℝ) + 1) := by
  rw [integralNorm_eq_integral]
  calc
    _ = ∫ t in (0 : ℝ)..1, t ^ m := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      change |(projIcc 0 1 zero_le_one t : ℝ) ^ m| = _
      rw [projIcc_of_mem zero_le_one ht]
      exact abs_of_nonneg (pow_nonneg ht.1 _)
    _ = _ := by rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]

/-- The positive powers tend to zero in the integral norm.

Math Workspace anchor: h-5bc8beddd99bccd6
-/
theorem integralNorm_intervalPower_tendsto_zero :
    Tendsto (fun m : ℕ => (show IntegralNormContinuousMap from intervalPower (m + 1))) atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm, sub_zero, integralNorm_intervalPower]
  exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)

/-- The same positive powers do not tend to zero in the supremum norm.

Math Workspace anchor: h-5bc8beddd99bccd6
-/
theorem supNorm_intervalPower_not_tendsto_zero :
    ¬ Tendsto (fun m : ℕ => intervalPower (m + 1)) atTop (𝓝 0) := by
  intro h
  have hdist := tendsto_iff_dist_tendsto_zero.mp h
  simp only [dist_eq_norm, sub_zero, supNorm_intervalPower] at hdist
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hdist)

/-- No positive multiple of the supremum norm is bounded by the integral norm.

Math Workspace anchor: h-5bc8beddd99bccd6
-/
theorem integralNorm_no_positive_lower_bound :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ f : C(unitInterval, ℝ), c * ‖f‖ ≤
      ‖(show IntegralNormContinuousMap from f)‖ := by
  rintro ⟨c, hc, hbound⟩
  have hnorm := tendsto_iff_dist_tendsto_zero.mp integralNorm_intervalPower_tendsto_zero
  simp only [dist_eq_norm, sub_zero] at hnorm
  have hc₀ : c ≤ 0 := ge_of_tendsto hnorm <| Eventually.of_forall fun m => by
    simpa only [supNorm_intervalPower, mul_one] using hbound (intervalPower (m + 1))
  exact hc.not_ge hc₀

end MathLibrary.FunctionalAnalysis
