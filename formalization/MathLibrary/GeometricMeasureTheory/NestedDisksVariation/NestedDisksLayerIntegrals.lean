import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "disk" R => ball (0 : Plane) R

/-- The sum of the two concentric open-disk indicators. -/
def nestedDisksFunction (r R : ℝ) (x : Plane) : ℝ :=
  (disk R).indicator (fun _ => 1) x + (disk r).indicator (fun _ => 1) x

/-- The actual strict superlevel set at height `t`. -/
def nestedDisksSuperlevel (r R t : ℝ) : Set Plane :=
  {x | t < nestedDisksFunction r R x}

theorem nested_disks_ball_volume_real {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure Plane).real (disk r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

theorem nested_disks_memLp (r R : ℝ) : MemLp (nestedDisksFunction r R) 2 volume := by
  have h (ρ : ℝ) : MemLp ((disk ρ).indicator (fun _ => (1 : ℝ))) 2 (volume : Measure Plane) :=
    memLp_indicator_const 2 measurableSet_ball 1 (Or.inr measure_ball_lt_top.ne)
  exact (h R).add (h r)

theorem nested_disks_function_nonneg (r R : ℝ) (x : Plane) : 0 ≤ nestedDisksFunction r R x :=
  add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) x)
    (indicator_nonneg (fun _ _ => zero_le_one) x)

private theorem nested_disks_square {r R : ℝ} (hrR : r ≤ R) :
    (fun x => nestedDisksFunction r R x ^ 2) =
      fun x => (disk R).indicator (fun _ => (1 : ℝ)) x + (disk r).indicator (fun _ => 3) x := by
  ext x
  by_cases hr : x ∈ disk r
  · have hR : x ∈ disk R := ball_subset_ball hrR hr
    norm_num [nestedDisksFunction, indicator_of_mem hr, indicator_of_mem hR]
  · by_cases hR : x ∈ disk R <;>
      norm_num [nestedDisksFunction, indicator_of_notMem hr, indicator_of_mem, indicator_of_notMem, hR]

/-- The square of the `L²` norm is the true Lebesgue integral of `u²`. -/
theorem nested_disks_integral_sq {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    (∫ x, nestedDisksFunction r R x ^ 2) = Real.pi * (R ^ 2 + 3 * r ^ 2) := by
  rw [nested_disks_square hrR, integral_add]
  · rw [integral_indicator_const _ measurableSet_ball,
      integral_indicator_const _ measurableSet_ball, nested_disks_ball_volume_real (hr.trans hrR),
      nested_disks_ball_volume_real hr]
    simp only [smul_eq_mul]
    ring
  · exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  · exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball

/-- The genuine Lebesgue `L²` seminorm, expressed as a finite extended real. -/
theorem nested_disks_eLpNorm_two {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    eLpNorm (nestedDisksFunction r R) 2 volume =
      ENNReal.ofReal (Real.sqrt (Real.pi * (R ^ 2 + 3 * r ^ 2))) := by
  rw [(nested_disks_memLp r R).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  have hTwo : ((2 : ℝ≥0∞).toReal) = (2 : ℕ) := by norm_num
  simp_rw [hTwo, Real.rpow_natCast, Real.norm_of_nonneg (nested_disks_function_nonneg r R _)]
  rw [nested_disks_integral_sq hr hrR, Real.sqrt_eq_rpow]
  norm_num

/-- All nonnegative heights, including the jumps at 1 and 2, have the indicated strict levels. -/
theorem nested_disks_superlevel_eq {r R t : ℝ} (hrR : r ≤ R) (ht : 0 ≤ t) :
    nestedDisksSuperlevel r R t = if t < 1 then disk R else if t < 2 then disk r else ∅ := by
  ext x
  change (t < nestedDisksFunction r R x) ↔ _
  by_cases hsmall : x ∈ disk r
  · have hlarge : x ∈ disk R := ball_subset_ball hrR hsmall
    rw [nestedDisksFunction, indicator_of_mem hsmall, indicator_of_mem hlarge]
    split_ifs with h₁ h₂ <;> simp [hsmall, hlarge] <;> linarith
  · by_cases hlarge : x ∈ disk R
    · rw [nestedDisksFunction, indicator_of_notMem hsmall, indicator_of_mem hlarge]
      split_ifs with h₁ h₂ <;> simp [hsmall, hlarge, h₁]
    · rw [nestedDisksFunction, indicator_of_notMem hsmall, indicator_of_notMem hlarge]
      split_ifs <;> simp [hsmall, hlarge, not_lt.mpr ht]

/-- The actual positive-height integral of the square root of the layer areas. -/
theorem nested_disks_layer_area_integral {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    (∫ t in Ioi (0 : ℝ), Real.sqrt ((volume : Measure Plane).real (nestedDisksSuperlevel r R t))) =
      Real.sqrt Real.pi * (R + r) := by
  let P := Ioo (0 : ℝ) 1
  let Q := Ico (1 : ℝ) 2
  have hP : MeasurableSet P := measurableSet_Ioo
  have hQ : MeasurableSet Q := measurableSet_Ico
  have hPs : P ∩ Ioi 0 = P := inter_eq_left.mpr fun _ h => h.1
  have hQs : Q ∩ Ioi 0 = Q := inter_eq_left.mpr fun _ h => lt_of_lt_of_le zero_lt_one h.1
  have hsqrt {x : ℝ} (hx : 0 ≤ x) : Real.sqrt (Real.pi * x ^ 2) = Real.sqrt Real.pi * x := by
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hx]
  have hForm : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      Real.sqrt ((volume : Measure Plane).real (nestedDisksSuperlevel r R t)) =
        P.indicator (fun _ => Real.sqrt Real.pi * R) t +
        Q.indicator (fun _ => Real.sqrt Real.pi * r) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [nested_disks_superlevel_eq hrR (le_of_lt ht)]
    change 0 < t at ht
    by_cases h₁ : t < 1
    · have hPt : t ∈ P := ⟨ht, h₁⟩
      have hQt : t ∉ Q := fun h => (not_lt_of_ge h.1) h₁
      rw [if_pos h₁, indicator_of_mem hPt, indicator_of_notMem hQt, add_zero,
        nested_disks_ball_volume_real (hr.trans hrR), hsqrt (hr.trans hrR)]
    · have hPt : t ∉ P := fun h => h₁ h.2
      by_cases h₂ : t < 2
      · have hQt : t ∈ Q := ⟨le_of_not_gt h₁, h₂⟩
        rw [if_neg h₁, if_pos h₂, indicator_of_notMem hPt, indicator_of_mem hQt, zero_add,
          nested_disks_ball_volume_real hr, hsqrt hr]
      · have hQt : t ∉ Q := fun h => h₂ h.2
        rw [if_neg h₁, if_neg h₂, indicator_of_notMem hPt, indicator_of_notMem hQt]
        simp
  rw [integral_congr_ae hForm, integral_add]
  · rw [integral_indicator_const _ hP, integral_indicator_const _ hQ]
    simp only [measureReal_def, Measure.restrict_apply hP, Measure.restrict_apply hQ, hPs, hQs,
      smul_eq_mul]
    norm_num [P, Q, Real.volume_Ioo, Real.volume_Ico]
    ring
  · refine (integrableOn_const ?_).integrable_indicator hP
    rw [Measure.restrict_apply hP, hPs]
    simp [P]
  · refine (integrableOn_const ?_).integrable_indicator hQ
    rw [Measure.restrict_apply hQ, hQs]
    simp [Q]

/-- The two genuine disk indicators fail to be proportional even as Lebesgue
almost-everywhere classes. The annulus has positive area. -/
theorem nested_disks_indicators_not_ae_proportional {r R : ℝ} (hr : 0 < r) (hrR : r < R) (c : ℝ) :
    ¬ (disk R).indicator (fun _ => (1 : ℝ)) =ᵐ[volume]
      (fun x => c * (disk r).indicator (fun _ => (1 : ℝ)) x) := by
  have hR := hr.trans hrR
  have hMass : (volume : Measure Plane) (disk r) < volume (disk R) := by
    by_contra! h
    have hReal := ENNReal.toReal_mono measure_ball_lt_top.ne h
    change (volume : Measure Plane).real (disk R) ≤ (volume : Measure Plane).real (disk r) at hReal
    rw [nested_disks_ball_volume_real hR.le, nested_disks_ball_volume_real hr.le] at hReal
    have hs : r ^ 2 < R ^ 2 := (sq_lt_sq₀ hr.le hR.le).2 hrR
    exact (not_le_of_gt (mul_lt_mul_of_pos_left hs Real.pi_pos)) hReal
  have hAnnulus : 0 < (volume : Measure Plane) ((disk R) \ (disk r)) := by
    rw [measure_diff (ball_subset_ball hrR.le) measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne]
    exact tsub_pos_iff_lt.mpr hMass
  intro h
  have hSubset : ((disk R) \ (disk r)) ⊆ {x | ¬(disk R).indicator (fun _ => (1 : ℝ)) x =
      c * (disk r).indicator (fun _ => (1 : ℝ)) x} := by
    intro x hx
    simp [indicator_of_mem hx.1, indicator_of_notMem hx.2]
  exact hAnnulus.ne' (measure_mono_null hSubset (ae_iff.mp h))

/-- The sharp loss in the squared triangle inequality between different disk layers. -/
theorem nested_disks_layer_gap {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    let A := ∫ t in Ioi (0 : ℝ), Real.sqrt ((volume : Measure Plane).real (nestedDisksSuperlevel r R t))
    let B := (eLpNorm (nestedDisksFunction r R) 2 volume).toReal
    A ^ 2 - B ^ 2 = 2 * Real.pi * r * (R - r) ∧ B < A := by
  dsimp only
  rw [nested_disks_layer_area_integral hr.le hrR.le, nested_disks_eLpNorm_two hr.le hrR.le,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hPi := Real.pi_pos
  have hR := hr.trans hrR
  have hπ := Real.sq_sqrt hPi.le
  have hL : 0 ≤ Real.pi * (R ^ 2 + 3 * r ^ 2) := by positivity
  have h₂ := Real.sq_sqrt hL
  have hDiff : (Real.sqrt Real.pi * (R + r)) ^ 2 -
      (Real.sqrt (Real.pi * (R ^ 2 + 3 * r ^ 2))) ^ 2 = 2 * Real.pi * r * (R - r) := by
    rw [mul_pow, hπ, h₂]
    ring
  refine ⟨hDiff, ?_⟩
  have hPos : 0 < 2 * Real.pi * r * (R - r) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hPi) hr) (sub_pos.mpr hrR)
  have hA : 0 ≤ Real.sqrt Real.pi * (R + r) := by positivity
  have hB := Real.sqrt_nonneg (Real.pi * (R ^ 2 + 3 * r ^ 2))
  exact (sq_lt_sq₀ hB hA).mp (sub_pos.mp (hDiff.symm ▸ hPos))

end MathLibrary.GeometricMeasureTheory
