import MathLibrary.ComplexAnalysis.Chapter7Uniqueness

/-! # Laurent expansions of the chapter's rational functions -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Real Set
open scoped ENNReal NNReal Topology

/-- The rational function with poles at 1 and 2 in Example 7.6. -/
noncomputable def laurentRationalExample (z : ℂ) : ℂ := 1 / (z - 1) + 1 / (2 - z)

/-- Its Laurent coefficients in the annulus between the two poles. -/
noncomputable def laurentRationalOuterCoefficients : ℤ → ℂ
  | Int.ofNat k => ((2 : ℂ) ^ (k + 1))⁻¹
  | Int.negSucc _ => 1

/-- Its Laurent coefficients inside the unit circle. -/
noncomputable def laurentRationalInnerCoefficients : ℤ → ℂ
  | Int.ofNat k => ((2 : ℂ) ^ (k + 1))⁻¹ - 1
  | Int.negSucc _ => 0

private theorem laurentRational_geometric_two {z : ℂ} (hz : ‖z‖ < 2) :
    HasSum (fun k : ℕ => ((2 : ℂ) ^ (k + 1))⁻¹ * z ^ k) (1 / (2 - z)) := by
  have hq : ‖z / 2‖ < 1 := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact (div_lt_one (by norm_num)).2 hz
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left (2 : ℂ)⁻¹
  convert h using 1
  · funext k
    rw [div_pow, pow_succ, mul_inv, div_eq_mul_inv]
    ring
  · rw [← mul_inv, mul_sub, mul_one, ← mul_div_assoc (2 : ℂ), mul_div_cancel_left₀ z (by norm_num : (2 : ℂ) ≠ 0), one_div]

private theorem laurentRational_geometric_inv {z : ℂ} (hz : 1 < ‖z‖) :
    HasSum (fun k : ℕ => z ^ (Int.negSucc k)) (1 / (z - 1)) := by
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
  have hq : ‖z⁻¹‖ < 1 := by rw [norm_inv, inv_lt_one₀ (zero_lt_one.trans hz)]; exact hz
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left z⁻¹
  convert h using 1
  · funext k
    rw [show Int.negSucc k = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, pow_succ, mul_inv, inv_pow]
    exact mul_comm _ _
  · rw [← mul_inv, mul_sub, mul_one, mul_inv_cancel₀ hz₀, one_div]

/-- Math Workspace anchor: h-a6fb9c8294fb6f36
Both actual rational expansions in Example 7.6. -/
theorem laurentRationalExample_hasSum (z : ℂ) :
    (1 < ‖z‖ → ‖z‖ < 2 →
      HasSum (laurentTerm 0 laurentRationalOuterCoefficients z) (laurentRationalExample z)) ∧
    (0 < ‖z‖ → ‖z‖ < 1 →
      HasSum (laurentTerm 0 laurentRationalInnerCoefficients z) (laurentRationalExample z)) := by
  constructor
  · intro hz₁ hz₂
    have hp : HasSum (fun k : ℕ => laurentTerm 0 laurentRationalOuterCoefficients z k) (1 / (2 - z)) := by
      simpa [laurentTerm, laurentRationalOuterCoefficients, Int.ofNat_eq_natCast] using laurentRational_geometric_two hz₂
    have hn : HasSum (fun k : ℕ => laurentTerm 0 laurentRationalOuterCoefficients z (Int.negSucc k)) (1 / (z - 1)) := by
      simpa [laurentTerm, laurentRationalOuterCoefficients] using laurentRational_geometric_inv hz₁
    simpa only [laurentRationalExample, add_comm] using hp.of_nat_of_neg_add_one hn
  · intro _ hz
    have hp := (laurentRational_geometric_two (hz.trans (by norm_num))).sub (hasSum_geometric_of_norm_lt_one hz)
    have hneg : 1 / (2 - z) - (1 - z)⁻¹ = laurentRationalExample z := by
      rw [laurentRationalExample, show z - 1 = -(1 - z) by ring, inv_eq_one_div, div_neg, sub_eq_add_neg, add_comm]
    rw [hneg] at hp
    have hp' : HasSum (fun k : ℕ => laurentTerm 0 laurentRationalInnerCoefficients z k) (laurentRationalExample z) := by
      simpa [laurentTerm, laurentRationalInnerCoefficients, Int.ofNat_eq_natCast, sub_mul] using hp
    have hn : HasSum (fun k : ℕ => laurentTerm 0 laurentRationalInnerCoefficients z (Int.negSucc k)) 0 := by
      simp [laurentTerm, laurentRationalInnerCoefficients]
    simpa only [add_zero] using hp'.of_nat_of_neg_add_one hn

/-- Math Workspace anchor: h-a6fb9c8294fb6f36
Away from the center, the outer Laurent series converges precisely between radii 1 and 2. -/
theorem laurentRationalOuter_converges_iff {z : ℂ} (hz : z ≠ 0) :
    (∃ w, LaurentSumsAt 0 laurentRationalOuterCoefficients z w) ↔ 1 < ‖z‖ ∧ ‖z‖ < 2 := by
  constructor
  · rintro ⟨_, _, _, hPlus, hMinus, _⟩
    constructor
    · by_contra! h
      have ht : Tendsto (fun k : ℕ => ‖laurentTerm 0 laurentRationalOuterCoefficients z (Int.negSucc k)‖)
          atTop (𝓝 0) := by simpa using (laurentTerms_tendsto_zero hMinus).norm
      have hb (k : ℕ) : (1 : ℝ) ≤ ‖laurentTerm 0 laurentRationalOuterCoefficients z (Int.negSucc k)‖ := by
        rw [laurentTerm, laurentRationalOuterCoefficients, one_mul, sub_zero, norm_zpow, show Int.negSucc k = -((k + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
        exact one_le_pow₀ ((one_le_inv₀ (norm_pos_iff.mpr hz)).2 h)
      exact one_ne_zero ((le_of_tendsto_of_tendsto' tendsto_const_nhds ht hb).antisymm zero_le_one)
    · by_contra! h
      have ht : Tendsto (fun k : ℕ => ‖laurentTerm 0 laurentRationalOuterCoefficients z k‖)
          atTop (𝓝 0) := by simpa using (laurentTerms_tendsto_zero hPlus).norm
      have hb (k : ℕ) : (1 / 2 : ℝ) ≤ ‖laurentTerm 0 laurentRationalOuterCoefficients z k‖ := by
        rw [laurentTerm, show laurentRationalOuterCoefficients (k : ℤ) = ((2 : ℂ) ^ (k + 1))⁻¹ from rfl,
          sub_zero, zpow_natCast, norm_mul, norm_inv, norm_pow, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num, pow_succ, mul_inv]
        have hk : (2 : ℝ) ^ k ≤ ‖z‖ ^ k := pow_le_pow_left₀ (by norm_num) h k
        have hq : (1 : ℝ) ≤ ‖z‖ ^ k / (2 : ℝ) ^ k := (one_le_div (by positivity)).mpr hk
        calc
          (1 / 2 : ℝ) = 1 * 2⁻¹ := by norm_num
          _ ≤ (‖z‖ ^ k / (2 : ℝ) ^ k) * 2⁻¹ := mul_le_mul_of_nonneg_right hq (by norm_num)
          _ = _ := by rw [div_eq_mul_inv]; ring
      exact (by norm_num : ¬ (1 / 2 : ℝ) ≤ 0) (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hb)
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, LaurentSumsAt.of_hasSum ((laurentRationalExample_hasSum z).1 h₁ h₂)⟩

/-- The source's boundary points are regular points of the rational expression, though the
specified Laurent expansion diverges there. -/
theorem laurentRationalExample_boundary_points :
    AnalyticAt ℂ laurentRationalExample (-1) ∧ AnalyticAt ℂ laurentRationalExample (-2) ∧
    ¬ (∃ w, LaurentSumsAt 0 laurentRationalOuterCoefficients (-1) w) ∧
    ¬ (∃ w, LaurentSumsAt 0 laurentRationalOuterCoefficients (-2) w) ∧
    laurentRationalOuterCoefficients (-1) = 1 ∧ laurentRationalInnerCoefficients (-1) = 0 ∧
    AnalyticAt ℂ laurentRationalExample 0 := by
  have han (z : ℂ) (h₁ : z - 1 ≠ 0) (h₂ : 2 - z ≠ 0) : AnalyticAt ℂ laurentRationalExample z :=
    (analyticAt_const.div (analyticAt_id.sub analyticAt_const) h₁).add
      (analyticAt_const.div (analyticAt_const.sub analyticAt_id) h₂)
  refine ⟨han (-1) (by norm_num) (by norm_num), han (-2) (by norm_num) (by norm_num), ?_, ?_,
    rfl, rfl, han 0 (by norm_num) (by norm_num)⟩
  · rw [laurentRationalOuter_converges_iff (by norm_num)]
    simp
  · rw [laurentRationalOuter_converges_iff (by norm_num)]
    simp

/-- The actual rational function in Exercise 7.1. -/
noncomputable def laurentRationalExercise (z : ℂ) : ℂ := 1 / ((z - 1)^2 * (z - 3))

/-- Math Workspace anchor: h-7ff72369f8a77ceb
The two expansions in the form stated in the paired solution. -/
theorem laurentRationalExercise_hasSum {z : ℂ} :
    (0 < ‖z - 1‖ → ‖z - 1‖ < 2 →
      HasSum (fun k : ℕ => -((z - 1) ^ ((k : ℤ) - 2) / (2 : ℂ) ^ (k + 1)))
        (laurentRationalExercise z)) ∧
    (2 < ‖z - 1‖ →
      HasSum (fun k : ℕ => (2 : ℂ) ^ k * (z - 1) ^ (-(k : ℤ) - 3))
        (laurentRationalExercise z)) := by
  let w := z - 1
  have he : laurentRationalExercise z = 1 / (w ^ 2 * (w - 2)) := by
    unfold laurentRationalExercise
    rw [show z - 3 = w - 2 by dsimp [w]; ring]
  constructor
  · intro hz₀ hz
    have hw : w ≠ 0 := norm_pos_iff.mp hz₀
    have hq : ‖w / 2‖ < 1 := by
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact (div_lt_one (by norm_num)).2 hz
    have hvalue : -(2 * w ^ 2)⁻¹ * (1 - w / 2)⁻¹ = laurentRationalExercise z := by
      rw [he, neg_mul, ← mul_inv, neg_inv, one_div]
      congr 1
      ring
    have h := (hasSum_geometric_of_norm_lt_one hq).mul_left (-(2 * w ^ 2)⁻¹)
    rw [hvalue] at h
    refine h.congr_fun fun k => ?_
    change -(w ^ ((k : ℤ) - 2) / (2 : ℂ) ^ (k + 1)) = -(2 * w ^ 2)⁻¹ * (w / 2) ^ k
    rw [zpow_sub₀ hw, zpow_natCast, zpow_ofNat, div_pow, pow_succ]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · intro hz
    have hw : w ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 2).trans hz)
    have hq : ‖(2 : ℂ) / w‖ < 1 := by
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact (div_lt_one ((by norm_num : (0 : ℝ) < 2).trans hz)).2 hz
    have hvalue : (w ^ 3)⁻¹ * (1 - 2 / w)⁻¹ = laurentRationalExercise z := by
      rw [he, ← mul_inv, one_div]
      congr 1
      field_simp
    have h := (hasSum_geometric_of_norm_lt_one hq).mul_left (w ^ 3)⁻¹
    rw [hvalue] at h
    refine h.congr_fun fun k => ?_
    change (2 : ℂ) ^ k * w ^ (-(k : ℤ) - 3) = (w ^ 3)⁻¹ * ((2 : ℂ) / w) ^ k
    rw [show -(k : ℤ) - 3 = -((k + 3 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, pow_add, div_pow, mul_inv, div_eq_mul_inv]
    ring

/-- The inner Laurent coefficients of the rational exercise have two negative powers. -/
noncomputable def laurentRationalExerciseInnerCoefficients : ℤ → ℂ
  | Int.ofNat k => -((2 : ℂ) ^ (k + 3))⁻¹
  | Int.negSucc 0 => -(1 / 4)
  | Int.negSucc 1 => -(1 / 2)
  | Int.negSucc (_ + 2) => 0

/-- The outer Laurent coefficients of the rational exercise start at exponent -3. -/
noncomputable def laurentRationalExerciseOuterCoefficients : ℤ → ℂ
  | Int.ofNat _ => 0
  | Int.negSucc 0 => 0
  | Int.negSucc 1 => 0
  | Int.negSucc (k + 2) => (2 : ℂ) ^ k

private theorem laurentRationalExercise_inner_represents :
    LaurentRepresents laurentRationalExercise 1 (centeredAnnulus 1 0 2) laurentRationalExerciseInnerCoefficients := by
  intro z hz
  have hz₀ : 0 < ‖z - 1‖ := (mem_centeredAnnulus.mp hz).1
  have hz₂ : ‖z - 1‖ < 2 := (NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp (mem_centeredAnnulus.mp hz).2) :)
  let w := z - 1
  let u : ℕ → ℂ := fun k => -(w ^ ((k : ℤ) - 2) / (2 : ℂ) ^ (k + 1))
  let v : ℕ → ℂ := fun k => laurentTerm 1 laurentRationalExerciseInnerCoefficients z (Int.negSucc k)
  have hs : HasSum u (laurentRationalExercise z) := laurentRationalExercise_hasSum.1 hz₀ hz₂
  have hp : HasSum (fun k : ℕ => u (k + 2)) (∑' k, u (k + 2)) :=
    ((summable_nat_add_iff (f := u) 2).2 hs.summable).hasSum
  have hp' : HasSum (fun k : ℕ => laurentTerm 1 laurentRationalExerciseInnerCoefficients z k) (∑' k, u (k + 2)) := by
    refine hp.congr_fun fun k => ?_
    change -((2 : ℂ) ^ (k + 3))⁻¹ * w ^ (k : ℤ) = -(w ^ (((k + 2 : ℕ) : ℤ) - 2) / (2 : ℂ) ^ (k + 2 + 1))
    rw [show ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) by omega, show k + 2 + 1 = k + 3 by omega, div_eq_mul_inv]
    ring
  have htail : HasSum (fun k : ℕ => v (k + 2)) 0 := by
    refine hasSum_zero.congr_fun fun k => ?_
    change (0 : ℂ) * w ^ (Int.negSucc (k + 2)) = 0
    exact zero_mul _
  have hfinite : (∑ k ∈ Finset.range 2, v k) = u 0 + u 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    change -(1 / 4 : ℂ) * w ^ (-1 : ℤ) + -(1 / 2 : ℂ) * w ^ (-2 : ℤ) =
      -(w ^ (-2 : ℤ) / 2 ^ (1 : ℕ)) + -(w ^ (-1 : ℤ) / 2 ^ (2 : ℕ))
    ring
  have hn : HasSum v (u 0 + u 1) := by simpa only [hfinite, add_zero] using htail.sum_range_add
  have hsum : HasSum (laurentTerm 1 laurentRationalExerciseInnerCoefficients z)
      ((∑' k, u (k + 2)) + (u 0 + u 1)) := hp'.of_nat_of_neg_add_one hn
  have hv := (hp.sum_range_add).unique hs
  rw [Finset.sum_range_succ, Finset.sum_range_one, add_comm (u 0 + u 1)] at hv
  rw [hv] at hsum
  exact LaurentSumsAt.of_hasSum hsum

private theorem laurentRationalExercise_outer_represents :
    LaurentRepresents laurentRationalExercise 1 (centeredAnnulus 1 2 ∞) laurentRationalExerciseOuterCoefficients := by
  intro z hz
  have hz₂ : 2 < ‖z - 1‖ := (mem_centeredAnnulus.mp hz).1
  let v : ℕ → ℂ := fun k => laurentTerm 1 laurentRationalExerciseOuterCoefficients z (Int.negSucc k)
  have hp : HasSum (fun k : ℕ => laurentTerm 1 laurentRationalExerciseOuterCoefficients z k) 0 := by
    simp [laurentTerm, laurentRationalExerciseOuterCoefficients, ← Int.ofNat_eq_natCast]
  have htail : HasSum (fun k : ℕ => v (k + 2)) (laurentRationalExercise z) := by
    refine (laurentRationalExercise_hasSum.2 hz₂).congr_fun fun k => ?_
    change (2 : ℂ) ^ k * (z - 1) ^ (Int.negSucc (k + 2)) = (2 : ℂ) ^ k * (z - 1) ^ (-(k : ℤ) - 3)
    rw [show Int.negSucc (k + 2) = -(k : ℤ) - 3 by omega]
  have hfinite : (∑ k ∈ Finset.range 2, v k) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [v, laurentTerm, laurentRationalExerciseOuterCoefficients]
  have hv : HasSum v (laurentRationalExercise z) := by simpa only [hfinite, zero_add] using htail.sum_range_add
  have h : HasSum (laurentTerm 1 laurentRationalExerciseOuterCoefficients z)
      (0 + laurentRationalExercise z) := hp.of_nat_of_neg_add_one hv
  rw [zero_add] at h
  exact LaurentSumsAt.of_hasSum h

/-- Math Workspace anchor: h-7ff72369f8a77ceb
The coefficient of exponent -1 gives the two actual contour integrals in Exercise 7.1. -/
theorem laurentRationalExercise_circleIntegral {ρ : ℝ≥0} (hρ : 0 < ρ) :
    (ρ < 2 → (∮ ζ in C(1, (ρ : ℝ)), laurentRationalExercise ζ) = -(π : ℂ) * I / 2) ∧
    (2 < ρ → (∮ ζ in C(1, (ρ : ℝ)), laurentRationalExercise ζ) = 0) := by
  have hnorm : laurentCircleCoefficient laurentRationalExercise 1 ρ (-1) =
      (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(1, (ρ : ℝ)), laurentRationalExercise ζ := by
    simp [laurentCircleCoefficient, smul_eq_mul]
  constructor
  · intro ht
    have h := laurentCircleCoefficient_eq_of_represents laurentRationalExercise_inner_represents
      hρ (ENNReal.coe_lt_coe.mpr ht) (-1)
    rw [hnorm, show laurentRationalExerciseInnerCoefficients (-1) = -(1 / 4) from rfl] at h
    apply (mul_left_cancel₀ (inv_ne_zero Complex.two_pi_I_ne_zero))
    rw [h, ← div_eq_inv_mul]
    field_simp [Complex.two_pi_I_ne_zero]
    ring
  · intro ht
    have h := laurentCircleCoefficient_eq_of_represents laurentRationalExercise_outer_represents
      ht ENNReal.coe_lt_top (-1)
    rw [hnorm, show laurentRationalExerciseOuterCoefficients (-1) = 0 from rfl] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero Complex.two_pi_I_ne_zero)

end MathLibrary.ComplexAnalysis
