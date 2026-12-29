import MathLibrary.MathematicalRelativity.NullWaveBoost

/-! # Opposite longitudinal null rays and frequency-ratio reconstruction -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def boostedWave (c ω b : ℝ) (e n : E) : ℝ × E :=
  pureSpatialBoost (b • e) (lightWaveVector c ω n)

private theorem longitudinal_exp_factors {b : ℝ} (hb₀ : 0 ≤ b) (hb : b < 1) :
    Real.artanh b = 1 / 2 * Real.log ((1 + b) / (1 - b)) ∧
    Real.exp (Real.artanh b) = velocityFactor b * (1 + b) ∧
    Real.exp (-Real.artanh b) = velocityFactor b * (1 - b) := by
  have hab : |b| < 1 := by simpa only [abs_of_nonneg hb₀]
  have hp : 0 < 1 - b ^ 2 := by
    have hs : b ^ 2 < (1 : ℝ) ^ 2 := (sq_lt_sq₀ hb₀ zero_le_one).2 hb
    linarith
  have hγ : 0 < velocityFactor b := inv_pos.mpr (Real.sqrt_pos.mpr hp)
  have hScale : velocityFactor b ^ 2 * (1 - b ^ 2) = 1 := by
    rw [velocityFactor, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  have hPlus : Real.exp (Real.artanh b) = velocityFactor b * (1 + b) := by
    rw [artanh_eq_log_velocity_multiplier hab, Real.exp_log (mul_pos hγ (by linarith))]
  have hMinus : Real.exp (-Real.artanh b) = velocityFactor b * (1 - b) := by
    rw [Real.exp_neg, hPlus]
    apply inv_eq_of_mul_eq_one_right
    calc
      _ = velocityFactor b ^ 2 * (1 - b ^ 2) := by ring
      _ = 1 := hScale
  exact ⟨Real.artanh_eq_half_log ⟨by linarith, hb.le⟩, hPlus, hMinus⟩

/-- The two opposite rays retain their directions, their factors are the two reciprocal
rapidity exponentials, and strictly positive boost speed separates their frequencies.
Math Workspace anchor: h-cd63d7744bf6eee8 -/
theorem longitudinal_lightWave_factors {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω)
    {e : E} (he : ‖e‖ = 1) {b : ℝ} (hb₀ : 0 ≤ b) (hb : b < 1) :
    let η := Real.artanh b
    let Kplus := boostedWave c ω b e e
    let Kminus := boostedWave c ω b e (-e)
    let P := lightWaveFrequency c Kplus
    let Q := lightWaveFrequency c Kminus
    η = 1 / 2 * Real.log ((1 + b) / (1 - b)) ∧
      P = ω * (velocityFactor b * (1 - b)) ∧ Q = ω * (velocityFactor b * (1 + b)) ∧
      P = ω * Real.exp (-η) ∧ Q = ω * Real.exp η ∧
      lightWaveDirection Kplus = e ∧ lightWaveDirection Kminus = -e ∧ P * Q = ω ^ 2 ∧
      (0 < b → P < ω ∧ ω < Q) := by
  intro η Kplus Kminus P Q
  have hab : |b| < 1 := by simpa only [abs_of_nonneg hb₀]
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have heNeg : inner ℝ e (-e) = -1 := by rw [inner_neg_right, hee]
  have hn : ‖-e‖ = 1 := by simpa only [norm_neg]
  obtain ⟨_, _, hUnitP, hRatioP, hAxP, _, _, _⟩ := lightWave_doppler_aberration hc hω he he hab
  obtain ⟨_, _, hUnitQ, hRatioQ, hAxQ, _, _, _⟩ := lightWave_doppler_aberration hc hω he hn hab
  change P / ω = velocityFactor b * (1 - b * inner ℝ e e) at hRatioP
  change Q / ω = velocityFactor b * (1 - b * inner ℝ e (-e)) at hRatioQ
  have hP : P = ω * (velocityFactor b * (1 - b)) := by
    rw [hee, mul_one] at hRatioP
    exact ((div_eq_iff hω.ne').1 hRatioP).trans (mul_comm _ _)
  have hQ : Q = ω * (velocityFactor b * (1 + b)) := by
    rw [heNeg, mul_neg, mul_one, sub_neg_eq_add] at hRatioQ
    exact ((div_eq_iff hω.ne').1 hRatioQ).trans (mul_comm _ _)
  have hDirP : lightWaveDirection Kplus = e := by
    change inner ℝ e (lightWaveDirection Kplus) = (inner ℝ e e - b) / (1 - b * inner ℝ e e) at hAxP
    rw [hee, mul_one, div_self (sub_pos.mpr hb).ne'] at hAxP
    exact ((inner_eq_one_iff_of_norm_eq_one he hUnitP).1 hAxP).symm
  have hDirQ : lightWaveDirection Kminus = -e := by
    change inner ℝ e (lightWaveDirection Kminus) = (inner ℝ e (-e) - b) / (1 - b * inner ℝ e (-e)) at hAxQ
    rw [heNeg, mul_neg, mul_one, sub_neg_eq_add] at hAxQ
    have hAx : inner ℝ (-e) (lightWaveDirection Kminus) = 1 := by
      rw [inner_neg_left, hAxQ]
      field_simp [show (1 + b) ≠ 0 from by linarith]
      ring
    exact ((inner_eq_one_iff_of_norm_eq_one hn hUnitQ).1 hAx).symm
  obtain ⟨hη, hExpQ, hExpP⟩ := longitudinal_exp_factors hb₀ hb
  have hP' : P = ω * Real.exp (-η) := hP.trans (congrArg (ω * ·) hExpP.symm)
  have hQ' : Q = ω * Real.exp η := hQ.trans (congrArg (ω * ·) hExpQ.symm)
  refine ⟨hη, hP, hQ, hP', hQ', hDirP, hDirQ, ?_, ?_⟩
  · rw [hP', hQ']
    calc
      _ = ω ^ 2 * Real.exp (-η + η) := by rw [Real.exp_add]; ring
      _ = _ := by rw [neg_add_cancel, Real.exp_zero, mul_one]
  · intro hpos
    have hR : 1 < (1 + b) / (1 - b) := (lt_div_iff₀ (sub_pos.mpr hb)).2 (by linarith)
    have hηPos : 0 < η := by
      change 0 < Real.artanh b
      rw [hη]
      exact mul_pos (by norm_num) (Real.log_pos hR)
    have hPstrict : Real.exp (-η) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hηPos)
    have hQstrict : 1 < Real.exp η := Real.one_lt_exp_iff.mpr hηPos
    rw [hP', hQ']
    exact ⟨by simpa only [mul_one] using mul_lt_mul_of_pos_left hPstrict hω,
      by simpa only [mul_one] using mul_lt_mul_of_pos_left hQstrict hω⟩

/-- Recover the velocity and rapidity from the frequency ratio and recover the original
frequency from an absolute readout. Scaling the true original frequency preserves the ratio.
Math Workspace anchor: h-2d9d7706f83d280d -/
theorem longitudinal_ratio_recovers_speed_and_scale {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω)
    {e : E} (he : ‖e‖ = 1) {b : ℝ} (hb₀ : 0 ≤ b) (hb : b < 1) :
    let P := lightWaveFrequency c (boostedWave c ω b e e)
    let Q := lightWaveFrequency c (boostedWave c ω b e (-e))
    let R := Q / P
    R = (1 + b) / (1 - b) ∧ R = Real.exp (2 * Real.artanh b) ∧
    b = (R - 1) / (R + 1) ∧ Real.artanh b = 1 / 2 * Real.log R ∧
    ω = P * Real.sqrt R ∧ ω = Q / Real.sqrt R ∧ ω = Real.sqrt (P * Q) ∧
    ∀ s : ℝ, 0 < s →
      lightWaveFrequency c (boostedWave c (s * ω) b e (-e)) /
        lightWaveFrequency c (boostedWave c (s * ω) b e e) = R ∧ (s ≠ 1 → s * ω ≠ ω) := by
  intro P Q R
  let η := Real.artanh b
  obtain ⟨_, hPγ, hQγ, hP, hQ, _, _, hProd, _⟩ := longitudinal_lightWave_factors hc hω he hb₀ hb
  change P = ω * (velocityFactor b * (1 - b)) at hPγ
  change Q = ω * (velocityFactor b * (1 + b)) at hQγ
  change P = ω * Real.exp (-η) at hP
  change Q = ω * Real.exp η at hQ
  change P * Q = ω ^ 2 at hProd
  have hbpos : 0 < 1 - b := sub_pos.mpr hb
  have hG : velocityFactor b ≠ 0 := by
    have hphi : Real.exp η = velocityFactor b * (1 + b) := (longitudinal_exp_factors hb₀ hb).2.1
    intro hzero
    rw [hzero, zero_mul] at hphi
    exact (Real.exp_pos η).ne' hphi
  have hRat : R = (1 + b) / (1 - b) := by
    change Q / P = _
    rw [hQγ, hPγ]
    field_simp
  have hExp : R = Real.exp (2 * η) := by
    change Q / P = _
    rw [hQ, hP, Real.exp_neg, two_mul, Real.exp_add]
    field_simp
  have hRp : 0 < R := hExp.symm ▸ Real.exp_pos _
  have hRoot : Real.sqrt R = Real.exp η := by
    apply (Real.sqrt_eq_iff_eq_sq hRp.le (Real.exp_pos η).le).2
    rw [hExp, two_mul, Real.exp_add, pow_two]
  refine ⟨hRat, hExp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hD : R + 1 ≠ 0 := (by linarith : (0 : ℝ) < R + 1).ne'
    apply (eq_div_iff hD).2
    rw [hRat]
    field_simp
    ring
  · rw [hExp, Real.log_exp]
    change η = 1 / 2 * (2 * η)
    ring
  · rw [hP, hRoot, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · rw [hQ, hRoot, mul_div_cancel_right₀ _ (Real.exp_pos η).ne']
  · rw [hProd, Real.sqrt_sq hω.le]
  · intro s hs
    obtain ⟨_, _, _, hPs, hQs, _, _, _, _⟩ :=
      longitudinal_lightWave_factors hc (mul_pos hs hω) he hb₀ hb
    constructor
    · change _ = Q / P
      rw [hPs, hQs, hQ, hP]
      field_simp
      dsimp only [η]
      ring
    · intro hne heq
      exact hne (mul_right_cancel₀ hω.ne' (heq.trans (one_mul ω).symm))

end

end MathLibrary.MathematicalRelativity
