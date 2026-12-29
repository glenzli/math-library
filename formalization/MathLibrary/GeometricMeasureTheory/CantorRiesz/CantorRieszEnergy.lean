import MathLibrary.GeometricMeasureTheory.CantorRiesz.CantorSameCylinderProbability
import MathLibrary.GeometricMeasureTheory.CantorSharpMass.CantorSharpMass
import MathLibrary.GeometricMeasureTheory.RieszBallCounting.RieszBallEnergyBound

open Filter MeasureTheory Metric Set
open scoped ENNReal Function

namespace MathLibrary.GeometricMeasureTheory

/-- The true dyadic Cantor probability satisfies a closed-ball mass bound at the critical exponent.

Math Workspace anchor: h-af081fba3c2e6f38
-/
theorem dyadicCantorProbability_closedBall_le_critical (x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    dyadicCantorProbability (closedBall x r) ≤
      ENNReal.ofReal ((2 : ℝ)^cantorCriticalExponent * r^cantorCriticalExponent) := by
  rw [Real.closedBall_eq_Icc]
  have h := dyadicCantorProbability_Icc_le_rpow (a := x-r) (b := x+r) (by linarith only [hr])
  rwa [show x+r-(x-r) = 2*r by ring, Real.mul_rpow zero_le_two hr] at h

/-- The energy of the true Cantor probability is finite strictly below the critical exponent.

Math Workspace anchor: h-af081fba3c2e6f38
-/
theorem dyadicCantorProbability_rieszEnergy_lt_top_of_lt {t : ℝ} (ht : 0 < t)
    (hts : t < cantorCriticalExponent) : rieszEnergy dyadicCantorProbability t < ∞ := by
  have h := rieszEnergy_le_of_closedBall_growth dyadicCantorProbability
    (A := (2 : ℝ)^cantorCriticalExponent) ht hts fun x _ hr _ =>
      dyadicCantorProbability_closedBall_le_critical x hr.le
  simp only [measure_univ, mul_one, one_pow] at h
  exact h.trans_lt (ENNReal.add_lt_top.2 ⟨ENNReal.div_lt_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hts)).ne', ENNReal.one_lt_top⟩)

private theorem cantor_energy_integrand_ge_half_inv {t r : ℝ} (ht : cantorCriticalExponent ≤ t)
    (hr : 0 < r) (hr₁ : r < 1) :
    (1/2 : ℝ≥0∞) * (ENNReal.ofReal r)⁻¹ ≤ rieszRadialWeight t r * rieszClosedBallCount dyadicCantorProbability r := by
  let u := ENNReal.ofReal r
  have huZero : u ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have huTop : u ≠ ∞ := ENNReal.ofReal_ne_top
  have huOne : u ≤ 1 := by simpa only [u, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr₁.le
  calc
    _ = (1/2 : ℝ≥0∞) * u ^ (-1 : ℝ) := by rw [ENNReal.rpow_neg_one]
    _ ≤ (1/2 : ℝ≥0∞) * u ^ (cantorCriticalExponent-t-1) :=
      mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow_of_exponent_ge huOne (by linarith only [ht])) (zero_le _)
    _ = u ^ (-t-1) * (u ^ cantorCriticalExponent / 2) := by
      rw [show cantorCriticalExponent-t-1 = (-t-1)+cantorCriticalExponent by ring,
        ENNReal.rpow_add _ _ huZero huTop]
      simp only [div_eq_mul_inv, one_mul]
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (dyadicCantorProbability_closedBallCount_ge_half_rpow hr hr₁) (zero_le _)

private theorem cantorTriadicRadius_pos (n : ℕ) : 0 < cantorTriadicRadius n := by
  unfold cantorTriadicRadius
  positivity

private theorem cantorTriadicRadius_antitone : Antitone cantorTriadicRadius := by
  exact (pow_right_strictAnti₀ (by norm_num : 0 < (3⁻¹ : ℝ)) (by norm_num : (3⁻¹ : ℝ) < 1)).antitone

/-- A disjoint triadic radius band with the endpoint convention of the exercise. -/
noncomputable def cantorTriadicRadiusBand (n : ℕ) : Set ℝ :=
  Ico (cantorTriadicRadius (n+1)) (cantorTriadicRadius n)

private theorem cantorTriadicRadiusBand_pairwise_disjoint : Pairwise (Disjoint on cantorTriadicRadiusBand) := by
  have hDisj {i j : ℕ} (hij : i < j) : Disjoint (cantorTriadicRadiusBand i) (cantorTriadicRadiusBand j) := by
    refine disjoint_left.2 fun _ hi hj => ?_
    exact hj.2.not_ge ((cantorTriadicRadius_antitone (Nat.succ_le_of_lt hij)).trans hi.1)
  intro i j hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hDisj h
  · exact (hDisj h).symm

/-- Every actual disjoint triadic band contributes at least a third to the radial integral at or above the critical exponent.

Math Workspace anchor: h-af081fba3c2e6f38
-/
theorem cantor_riesz_radial_integral_ge_on_band {t : ℝ} (ht : cantorCriticalExponent ≤ t) (n : ℕ) :
    ENNReal.ofReal (1/3) ≤ ∫⁻ r in cantorTriadicRadiusBand n,
      rieszRadialWeight t r * rieszClosedBallCount dyadicCantorProbability r := by
  let a := cantorTriadicRadius n
  let u := ENNReal.ofReal a
  have ha : 0 < a := cantorTriadicRadius_pos n
  have huZero : u ≠ 0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have huTop : u ≠ ∞ := ENNReal.ofReal_ne_top
  have hVol : volume (cantorTriadicRadiusBand n) = u * ENNReal.ofReal (2/3) := by
    rw [cantorTriadicRadiusBand, Real.volume_Ico]
    have hStep : cantorTriadicRadius (n+1) = a * (3 : ℝ)⁻¹ := pow_succ _ _
    rw [hStep, show cantorTriadicRadius n - a * (3 : ℝ)⁻¹ = a * (2/3) by change a - a * _ = _; ring,
      ENNReal.ofReal_mul ha.le]
  have hHalf : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2 : ℝ) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  calc
    ENNReal.ofReal (1/3) = ((1/2 : ℝ≥0∞) * u⁻¹) * volume (cantorTriadicRadiusBand n) := by
      rw [hVol, mul_assoc, ENNReal.inv_mul_cancel_left huZero huTop, hHalf,
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2 : ℝ))]
      congr 1
      norm_num
    _ = ∫⁻ _ in cantorTriadicRadiusBand n, ((1/2 : ℝ≥0∞) * u⁻¹) := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Ico
      intro r hr
      have hr₀ : 0 < r := (cantorTriadicRadius_pos (n+1)).trans_le hr.1
      have haOne : a ≤ 1 := by
        simpa only [cantorTriadicRadius, pow_zero] using cantorTriadicRadius_antitone (Nat.zero_le n)
      have hr₁ : r < 1 := hr.2.trans_le haOne
      have hInv : u⁻¹ ≤ (ENNReal.ofReal r)⁻¹ := ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hr.2.le)
      exact (mul_le_mul_of_nonneg_left hInv (zero_le _)).trans (cantor_energy_integrand_ge_half_inv ht hr₀ hr₁)

/-- The actual Cantor energy is infinite at and above the critical exponent, by the contribution of disjoint radius bands.

Math Workspace anchor: h-af081fba3c2e6f38
-/
theorem dyadicCantorProbability_rieszEnergy_eq_top_of_critical_le {t : ℝ} (ht : cantorCriticalExponent ≤ t) :
    rieszEnergy dyadicCantorProbability t = ∞ := by
  have ht₀ := cantor_critical_exponent_pos.trans_le ht
  let f (r : ℝ) := rieszRadialWeight t r * rieszClosedBallCount dyadicCantorProbability r
  have hCover : (⋃ n : ℕ, cantorTriadicRadiusBand n) ⊆ Ioi (0 : ℝ) := by
    apply iUnion_subset
    intro n r hr
    exact (cantorTriadicRadius_pos (n+1)).trans_le hr.1
  have hIntegral : (∫⁻ r in Ioi (0 : ℝ), f r) = ∞ := by
    apply top_unique
    calc
      ∞ = ∑' _ : ℕ, ENNReal.ofReal (1/3) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1/3)).ne').symm
      _ ≤ ∑' n, ∫⁻ r in cantorTriadicRadiusBand n, f r := ENNReal.tsum_le_tsum (cantor_riesz_radial_integral_ge_on_band ht)
      _ = ∫⁻ r in ⋃ n, cantorTriadicRadiusBand n, f r :=
        (lintegral_iUnion (fun _ => measurableSet_Ico) cantorTriadicRadiusBand_pairwise_disjoint f).symm
      _ ≤ _ := lintegral_mono_set hCover
  rw [rieszEnergy_eq_closedBall_lintegral dyadicCantorProbability ht₀]
  change ENNReal.ofReal t * (∫⁻ r in Ioi (0 : ℝ), f r) = ∞
  rw [hIntegral, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht₀).ne']

/-- At a positive exponent, the actual fair Cantor probability has finite Riesz energy exactly below the critical exponent.

Math Workspace anchor: h-af081fba3c2e6f38
-/
theorem dyadicCantorProbability_rieszEnergy_lt_top_iff {t : ℝ} (ht : 0 < t) :
    rieszEnergy dyadicCantorProbability t < ∞ ↔ t < cantorCriticalExponent := by
  constructor
  · intro h
    exact lt_of_not_ge fun hge => h.ne (dyadicCantorProbability_rieszEnergy_eq_top_of_critical_le hge)
  · exact dyadicCantorProbability_rieszEnergy_lt_top_of_lt ht

end MathLibrary.GeometricMeasureTheory
