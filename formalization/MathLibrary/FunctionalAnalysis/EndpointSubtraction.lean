import MathLibrary.FunctionalAnalysis.VanishingSubspaces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Subtracting the left endpoint value

The image of a supremum-norm ball is described by the difference between a
function's maximum and minimum. A full sine period attains both endpoints of
the permitted range and gives the largest centered ball in the image.
-/

open Set

namespace MathLibrary.FunctionalAnalysis

local notation "IntervalFunction" => C(unitInterval, ℝ)
local notation "EndpointKernel" => vanishingAtZero

private theorem norm_sub_left_endpoint_le (f : IntervalFunction) :
    ‖f - ContinuousMap.const unitInterval (f 0)‖ ≤ 2 * ‖f‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  change ‖f t - f 0‖ ≤ 2 * ‖f‖
  exact (norm_sub_le (f t) (f 0)).trans (by linarith [f.norm_coe_le_norm t, f.norm_coe_le_norm 0])

/-- Subtract the value at zero, with codomain the complete endpoint kernel. -/
noncomputable def unitIntervalSubtractEndpoint : IntervalFunction →L[ℝ] EndpointKernel :=
  ({ toFun := fun f => ⟨f - ContinuousMap.const unitInterval (f 0),
       (mem_vanishingAtZero_iff _).2 (sub_self _)⟩
     map_add' f g := Subtype.ext (ContinuousMap.ext fun t => by
       change f t + g t - (f 0 + g 0) = f t - f 0 + (g t - g 0)
       ring)
     map_smul' a f := Subtype.ext (ContinuousMap.ext fun t => by
       change a * f t - a * f 0 = a * (f t - f 0)
       ring) } : IntervalFunction →ₗ[ℝ] EndpointKernel).mkContinuous 2 norm_sub_left_endpoint_le

@[simp]
theorem unitIntervalSubtractEndpoint_apply (f : IntervalFunction) (t : unitInterval) :
    (unitIntervalSubtractEndpoint f).val t = f t - f 0 := rfl

theorem unitIntervalSubtractEndpoint_norm_le (f : IntervalFunction) :
    ‖unitIntervalSubtractEndpoint f‖ ≤ 2 * ‖f‖ := norm_sub_left_endpoint_le f

@[simp]
theorem unitIntervalSubtractEndpoint_of_kernel (g : EndpointKernel) :
    unitIntervalSubtractEndpoint g.val = g := by
  apply Subtype.ext
  ext t
  rw [unitIntervalSubtractEndpoint_apply, (mem_vanishingAtZero_iff _).1 g.property, sub_zero]

theorem unitIntervalSubtractEndpoint_surjective : Function.Surjective unitIntervalSubtractEndpoint :=
  fun g => ⟨g.val, unitIntervalSubtractEndpoint_of_kernel g⟩

@[simp]
theorem unitIntervalSubtractEndpoint_const_shift (g : EndpointKernel) (a : ℝ) :
    unitIntervalSubtractEndpoint (g.val + ContinuousMap.const unitInterval a) = g := by
  apply Subtype.ext
  ext t
  change g.val t + a - (g.val 0 + a) = g.val t
  rw [(mem_vanishingAtZero_iff _).1 g.property]
  ring

theorem unitIntervalSubtractEndpoint_fiber (f : IntervalFunction) (g : EndpointKernel) :
    unitIntervalSubtractEndpoint f = g ↔ ∃ a : ℝ, f = g.val + ContinuousMap.const unitInterval a := by
  constructor
  · intro h
    refine ⟨f 0, ContinuousMap.ext fun t => ?_⟩
    have ht : f t - f 0 = g.val t := congrArg (fun x : EndpointKernel => x.val t) h
    change f t = g.val t + f 0
    linarith
  · rintro ⟨a, rfl⟩
    exact unitIntervalSubtractEndpoint_const_shift g a

/-- Maximum minus minimum on the compact unit interval. -/
noncomputable def unitIntervalOscillation (f : IntervalFunction) : ℝ := sSup (range f) - sInf (range f)

/-- The midpoint of the maximum and minimum of a real continuous function. -/
noncomputable def unitIntervalMidrange (f : IntervalFunction) : ℝ := (sSup (range f) + sInf (range f)) / 2

theorem unitInterval_extrema (f : IntervalFunction) :
    IsLeast (range f) (sInf (range f)) ∧ IsGreatest (range f) (sSup (range f)) := by
  have hcompact : IsCompact (range f) := isCompact_range f.continuous
  obtain ⟨m, hm⟩ := hcompact.exists_isLeast (range_nonempty f)
  obtain ⟨M, hM⟩ := hcompact.exists_isGreatest (range_nonempty f)
  rw [hm.csInf_eq, hM.csSup_eq]
  exact ⟨hm, hM⟩

/-- The norm of a constant shift is attained at one of the two extrema. -/
theorem unitInterval_const_shift_norm (f : IntervalFunction) (a : ℝ) :
    ‖f + ContinuousMap.const unitInterval a‖ = max |sSup (range f) + a| |sInf (range f) + a| := by
  obtain ⟨hmin, hmax⟩ := unitInterval_extrema f
  apply le_antisymm
  · refine (ContinuousMap.norm_le_of_nonempty _).2 fun t => ?_
    change |f t + a| ≤ _
    have htl := hmin.2 (mem_range_self t)
    have htu := hmax.2 (mem_range_self t)
    refine abs_le.mpr ⟨?_, ?_⟩
    · calc
        -max |sSup (range f) + a| |sInf (range f) + a| ≤ -|sInf (range f) + a| :=
          neg_le_neg (le_max_right _ _)
        _ ≤ sInf (range f) + a := neg_abs_le _
        _ ≤ f t + a := add_le_add htl le_rfl
    · exact (add_le_add htu (le_refl a)).trans ((le_abs_self _).trans (le_max_left _ _))
  · obtain ⟨tmin, htmin⟩ := hmin.1
    obtain ⟨tmax, htmax⟩ := hmax.1
    have hpoint (t : unitInterval) : |f t + a| ≤ ‖f + ContinuousMap.const unitInterval a‖ :=
      (f + ContinuousMap.const unitInterval a).norm_coe_le_norm t
    exact max_le (htmax ▸ hpoint tmax) (htmin ▸ hpoint tmin)

theorem unitInterval_half_oscillation_le_const_shift_norm (f : IntervalFunction) (a : ℝ) :
    unitIntervalOscillation f / 2 ≤ ‖f + ContinuousMap.const unitInterval a‖ := by
  rw [unitIntervalOscillation, unitInterval_const_shift_norm]
  have hM := (le_abs_self (sSup (range f) + a)).trans (le_max_left _ |sInf (range f) + a|)
  have hm := (neg_abs_le (sInf (range f) + a))
  have hl := le_max_right |sSup (range f) + a| |sInf (range f) + a|
  linarith

theorem unitInterval_midrange_shift_norm (f : IntervalFunction) :
    ‖f + ContinuousMap.const unitInterval (-unitIntervalMidrange f)‖ = unitIntervalOscillation f / 2 := by
  obtain ⟨hmin, hmax⟩ := unitInterval_extrema f
  have hle : sInf (range f) ≤ sSup (range f) := hmin.2 hmax.1
  rw [unitInterval_const_shift_norm, unitIntervalMidrange, unitIntervalOscillation]
  rw [abs_of_nonneg (by linarith : 0 ≤ sSup (range f) + -((sSup (range f) + sInf (range f)) / 2)),
    abs_of_nonpos (by linarith : sInf (range f) + -((sSup (range f) + sInf (range f)) / 2) ≤ 0)]
  have h₁ : sSup (range f) + -((sSup (range f) + sInf (range f)) / 2) =
      (sSup (range f) - sInf (range f)) / 2 := by ring
  have h₂ : -(sInf (range f) + -((sSup (range f) + sInf (range f)) / 2)) =
      (sSup (range f) - sInf (range f)) / 2 := by ring
  rw [h₁, h₂, max_self]

theorem unitInterval_oscillation_le_two_norm (f : IntervalFunction) :
    unitIntervalOscillation f ≤ 2 * ‖f‖ := by
  have hzero : f + ContinuousMap.const unitInterval (0 : ℝ) = f :=
    ContinuousMap.ext fun t => add_zero (f t)
  have h := unitInterval_half_oscillation_le_const_shift_norm f 0
  rw [hzero] at h
  linarith

/-- Exercise 8.1: the image consists of functions with oscillation less than `2 * r`.

Math Workspace anchor: h-7551039d085f9801
-/
theorem unitIntervalSubtractEndpoint_image_ball (r : ℝ) :
    unitIntervalSubtractEndpoint '' Metric.ball 0 r = {g : EndpointKernel | unitIntervalOscillation g.val < 2 * r} := by
  ext g
  change (∃ f ∈ Metric.ball (0 : IntervalFunction) r, unitIntervalSubtractEndpoint f = g) ↔
    unitIntervalOscillation g.val < 2 * r
  constructor
  · rintro ⟨f, hf, hfg⟩
    obtain ⟨a, ha⟩ := (unitIntervalSubtractEndpoint_fiber f g).1 hfg
    rw [Metric.mem_ball, dist_zero_right, ha] at hf
    linarith [unitInterval_half_oscillation_le_const_shift_norm g.val a]
  · intro h
    refine ⟨g.val + ContinuousMap.const unitInterval (-unitIntervalMidrange g.val), ?_,
      unitIntervalSubtractEndpoint_const_shift g _⟩
    rw [Metric.mem_ball, dist_zero_right, unitInterval_midrange_shift_norm]
    linarith

/-- The answer's sharpness witness, with one period and amplitude `r`. -/
noncomputable def unitIntervalSineWitness (r : ℝ) : EndpointKernel := by
  refine ⟨⟨fun t => r * Real.sin (2 * Real.pi * (t : ℝ)),
    (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)).const_mul r⟩, ?_⟩
  apply (mem_vanishingAtZero_iff _).2
  change r * Real.sin (2 * Real.pi * 0) = 0
  simp

@[simp]
theorem unitIntervalSineWitness_apply (r : ℝ) (t : unitInterval) :
    (unitIntervalSineWitness r).val t = r * Real.sin (2 * Real.pi * (t : ℝ)) := rfl

theorem unitIntervalSineWitness_extrema {r : ℝ} (hr : 0 ≤ r) :
    IsLeast (range (unitIntervalSineWitness r).val) (-r) ∧
    IsGreatest (range (unitIntervalSineWitness r).val) r := by
  have hbound (t : unitInterval) :
      -r ≤ (unitIntervalSineWitness r).val t ∧ (unitIntervalSineWitness r).val t ≤ r := by
    apply abs_le.mp
    rw [unitIntervalSineWitness_apply, abs_mul, abs_of_nonneg hr]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hr
  let tmin : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let tmax : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  constructor
  · refine ⟨⟨tmin, ?_⟩, ?_⟩
    · have htmin : 2 * Real.pi * (tmin : ℝ) = Real.pi / 2 + Real.pi := by
        change 2 * Real.pi * (3 / 4) = _
        ring
      rw [unitIntervalSineWitness_apply, htmin, Real.sin_add_pi, Real.sin_pi_div_two]
      ring
    · rintro _ ⟨t, rfl⟩
      exact (hbound t).1
  · refine ⟨⟨tmax, ?_⟩, ?_⟩
    · have htmax : 2 * Real.pi * (tmax : ℝ) = Real.pi / 2 := by
        change 2 * Real.pi * (1 / 4) = _
        ring
      rw [unitIntervalSineWitness_apply, htmax, Real.sin_pi_div_two, mul_one]
    · rintro _ ⟨t, rfl⟩
      exact (hbound t).2

theorem unitIntervalSineWitness_norm {r : ℝ} (hr : 0 ≤ r) : ‖unitIntervalSineWitness r‖ = r := by
  change ‖(unitIntervalSineWitness r).val‖ = r
  obtain ⟨hmin, hmax⟩ := unitIntervalSineWitness_extrema hr
  apply le_antisymm
  · refine (ContinuousMap.norm_le _ hr).2 fun t => ?_
    exact abs_le.mpr ⟨hmin.2 (mem_range_self t), hmax.2 (mem_range_self t)⟩
  · obtain ⟨t, ht⟩ := hmax.1
    have h := (unitIntervalSineWitness r).val.norm_coe_le_norm t
    simpa only [ht, Real.norm_eq_abs, abs_of_nonneg hr] using h

theorem unitIntervalSineWitness_oscillation {r : ℝ} (hr : 0 ≤ r) :
    unitIntervalOscillation (unitIntervalSineWitness r).val = 2 * r := by
  obtain ⟨hmin, hmax⟩ := unitIntervalSineWitness_extrema hr
  rw [unitIntervalOscillation, hmin.csInf_eq, hmax.csSup_eq]
  ring

/-- The largest centered open ball in the image has the original radius `r`.

Math Workspace anchor: h-d537799dd2005c1e
-/
theorem unitIntervalSubtractEndpoint_ball_subset_iff {r a : ℝ} (hr : 0 < r) :
    Metric.ball (0 : EndpointKernel) a ⊆ unitIntervalSubtractEndpoint '' Metric.ball 0 r ↔ a ≤ r := by
  rw [unitIntervalSubtractEndpoint_image_ball]
  constructor
  · intro h
    by_contra! hra
    have hw : unitIntervalSineWitness r ∈ Metric.ball (0 : EndpointKernel) a := by
      change dist (unitIntervalSineWitness r).val (0 : IntervalFunction) < a
      rw [dist_zero_right]
      change ‖unitIntervalSineWitness r‖ < a
      rwa [unitIntervalSineWitness_norm hr.le]
    have hbad := h hw
    change unitIntervalOscillation (unitIntervalSineWitness r).val < 2 * r at hbad
    rw [unitIntervalSineWitness_oscillation hr.le] at hbad
    exact (lt_irrefl _) hbad
  · intro ha g hg
    change dist g.val (0 : IntervalFunction) < a at hg
    rw [dist_zero_right] at hg
    change unitIntervalOscillation g.val < 2 * r
    linarith [unitInterval_oscillation_le_two_norm g.val]

end MathLibrary.FunctionalAnalysis
