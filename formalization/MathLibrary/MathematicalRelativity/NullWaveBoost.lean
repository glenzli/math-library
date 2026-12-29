import MathLibrary.MathematicalRelativity.LightWavePhase

/-! # Time and directional coordinates of a null vector under a signed boost -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The angular frequency encoded by the time component of a future null vector.
Math Workspace anchor: h-ae91be072fbb77c5 -/
def lightWaveFrequency (c : ℝ) (K : ℝ × E) : ℝ := c * K.1

/-- The spatial propagation direction read off from a future null vector.
Math Workspace anchor: h-ae91be072fbb77c5 -/
def lightWaveDirection (K : ℝ × E) : E := K.1⁻¹ • K.2

private theorem scalar_velocity_norm {e : E} (he : ‖e‖ = 1) (b : ℝ) : ‖b • e‖ = |b| := by
  rw [norm_smul, he, mul_one, Real.norm_eq_abs]

private theorem velocityFactor_abs_eq (b : ℝ) : velocityFactor |b| = velocityFactor b := by
  simp only [velocityFactor, sq_abs]

/-- With a fixed unit spatial axis, negative and positive signed parameters give one
coordinate law, and the perpendicular component has its original orientation.
Math Workspace anchor: h-ae91be072fbb77c5 -/
theorem pureSpatialBoost_signed_axis_readouts {e : E} (he : ‖e‖ = 1) (b : ℝ) (w : ℝ × E) :
    let W := pureSpatialBoost (b • e) w
    let x := inner ℝ e w.2
    W.1 = velocityFactor b * (w.1 - b * x) ∧
      inner ℝ e W.2 = velocityFactor b * (x - b * w.1) ∧
      W.2 - inner ℝ e W.2 • e = w.2 - x • e := by
  intro W x
  have ht : W.1 = velocityFactor b * (w.1 - b * x) := by
    change (pureSpatialBoost (b • e) w).1 = _
    rw [pureSpatialBoost_time_readout, scalar_velocity_norm he, velocityFactor_abs_eq, real_inner_smul_left]
  refine ⟨ht, ?_⟩
  by_cases hZero : b = 0
  · subst b
    simp [W, x, pureSpatialBoost_zero, velocityFactor]
  · have hβ : b • e ≠ 0 := by
      rw [← norm_pos_iff, scalar_velocity_norm he]
      exact abs_pos.mpr hZero
    obtain ⟨_, hx, hp⟩ := pureSpatialBoost_components hβ w
    change inner ℝ (‖b • e‖⁻¹ • (b • e)) W.2 =
      velocityFactor ‖b • e‖ * (inner ℝ (‖b • e‖⁻¹ • (b • e)) w.2 - ‖b • e‖ * w.1) at hx
    change W.2 - inner ℝ (‖b • e‖⁻¹ • (b • e)) W.2 • (‖b • e‖⁻¹ • (b • e)) =
      w.2 - inner ℝ (‖b • e‖⁻¹ • (b • e)) w.2 • (‖b • e‖⁻¹ • (b • e)) at hp
    rcases lt_or_gt_of_ne hZero with hb | hb
    · have hnorm : ‖b • e‖ = -b := (scalar_velocity_norm he b).trans (abs_of_neg hb)
      have haxis : ‖b • e‖⁻¹ • (b • e) = -e := by
        rw [hnorm, smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hZero, neg_one_smul]
      have hγ : velocityFactor (-b) = velocityFactor b := by simp only [velocityFactor, neg_sq]
      rw [haxis, inner_neg_left, inner_neg_left, hnorm, hγ] at hx
      simp only [haxis, inner_neg_left, neg_smul, smul_neg, neg_neg] at hp
      change inner ℝ e W.2 = velocityFactor b * (inner ℝ e w.2 - b * w.1) ∧ _
      exact ⟨by linarith only [hx], hp⟩
    · have hnorm : ‖b • e‖ = b := (scalar_velocity_norm he b).trans (abs_of_pos hb)
      have haxis : ‖b • e‖⁻¹ • (b • e) = e := by
        rw [hnorm, smul_smul, inv_mul_cancel₀ hZero, one_smul]
      rw [haxis, hnorm] at hx
      rw [haxis] at hp
      exact ⟨hx, hp⟩

private theorem signed_velocityFactor_pos {b : ℝ} (hb : |b| < 1) : 0 < velocityFactor b := by
  unfold velocityFactor
  have hs : b ^ 2 < (1 : ℝ) ^ 2 := by rwa [sq_lt_sq, abs_one]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))

/-- For the actual wave vector transformed by the boost, the positive frequency ratio and the
normalized axial and perpendicular spatial components are the formulas in (7.3).
Math Workspace anchor: h-ae91be072fbb77c5 -/
theorem lightWave_doppler_aberration {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω)
    {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) {b : ℝ} (hb : |b| < 1) :
    let μ := inner ℝ e n
    let D := velocityFactor b * (1 - b * μ)
    let K := lightWaveVector c ω n
    let K' := pureSpatialBoost (b • e) K
    let ω' := lightWaveFrequency c K'
    let n' := lightWaveDirection K'
    let μ' := inner ℝ e n'
    0 < D ∧ 0 < ω' ∧ ‖n'‖ = 1 ∧ ω' / ω = D ∧ μ' = (μ - b) / (1 - b * μ) ∧
    n' - μ' • e = D⁻¹ • (n - μ • e) ∧ lightWaveVector c ω' n' = K' ∧ spacetimeSquare K' = 0 := by
  intro μ D K K' ω' n' μ'
  have hβ : ‖b • e‖ < 1 := (scalar_velocity_norm he b).trans_lt hb
  obtain ⟨_, hCone, hK, hQ⟩ := lightWaveVector_future_null hc hω hn
  have hQ' : spacetimeSquare K' = 0 := (pureSpatialBoost_preserves_square hβ K).trans hQ
  have hCone' : K' ∈ futureCausalCone E := by
    rw [← pureSpatialBoost_future_cone hβ]
    exact ⟨K, hCone, rfl⟩
  have hK' : K' ≠ 0 := by
    intro hzero
    have h := pureSpatialBoost_inverse hβ K
    change pureSpatialBoost (-(b • e)) K' = K at h
    rw [hzero, map_zero] at h
    exact hK h.symm
  have hkT : 0 < K'.1 := (futureCausal_nonzero_and_null hCone' hK').1
  have hωc : 0 < ω / c := div_pos hω hc
  obtain ⟨ht, hx, hp⟩ := pureSpatialBoost_signed_axis_readouts he b K
  have hT : K'.1 = (ω / c) * D := by
    change K'.1 = velocityFactor b * (ω / c - b * inner ℝ e ((ω / c) • n)) at ht
    rw [real_inner_smul_right] at ht
    rw [ht]
    dsimp only [D, μ]
    ring
  have hX : inner ℝ e K'.2 = (ω / c) * velocityFactor b * (μ - b) := by
    change inner ℝ e K'.2 = velocityFactor b * (inner ℝ e ((ω / c) • n) - b * (ω / c)) at hx
    rw [real_inner_smul_right] at hx
    rw [hx]
    dsimp only [μ]
    ring
  have hPerp : K'.2 - inner ℝ e K'.2 • e = (ω / c) • (n - μ • e) := by
    change K'.2 - inner ℝ e K'.2 • e = (ω / c) • n - inner ℝ e ((ω / c) • n) • e at hp
    rw [real_inner_smul_right] at hp
    rw [hp, smul_sub, smul_smul]
  have hDpos : 0 < D := by
    rw [hT] at hkT
    exact pos_of_mul_pos_right hkT hωc.le
  have hg : 0 < velocityFactor b := signed_velocityFactor_pos hb
  have hDen : 0 < 1 - b * μ := by
    change 0 < velocityFactor b * (1 - b * μ) at hDpos
    exact pos_of_mul_pos_right hDpos hg.le
  obtain ⟨hω', hn', hWave⟩ := future_null_wave_coordinates hc hCone' hK' hQ'
  refine ⟨hDpos, hω', hn', ?_, ?_, ?_, hWave, hQ'⟩
  · change (c * K'.1) / ω = D
    rw [hT]
    field_simp
  · change inner ℝ e (K'.1⁻¹ • K'.2) = _
    rw [real_inner_smul_right, hX, hT]
    dsimp only [D]
    field_simp [hωc.ne', hg.ne', hDen.ne']
  · change K'.1⁻¹ • K'.2 - inner ℝ e (K'.1⁻¹ • K'.2) • e = _
    rw [real_inner_smul_right, ← smul_smul, ← smul_sub, hPerp, smul_smul, hT]
    congr 1
    field_simp

/-- The worked two-dimensional example has ratio `13/20`, direction `(5/13, 12/13)`,
and a unit transformed propagation vector.
Math Workspace anchor: h-5e25153aa6c59a57 -/
theorem lightWave_planar_aberration_readout {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω) :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let n := (planarEvent 0 (4 / 5) (3 / 5)).2
    let K := lightWaveVector c ω n
    let K' := pureSpatialBoost (((3 * c / 5) / c) • e) K
    lightWaveFrequency c K' / ω = 13 / 20 ∧
      lightWaveDirection K' = (planarEvent 0 (5 / 13) (12 / 13)).2 ∧ ‖lightWaveDirection K'‖ = 1 := by
  intro e n K K'
  have hbval : (3 * c / 5) / c = 3 / 5 := by field_simp
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  have hn : ‖n‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change ((4 : ℝ) / 5) ^ 2 + (3 / 5) ^ 2 = 1 ^ 2
    norm_num
  have hμ : inner ℝ e n = 4 / 5 := EuclideanSpace.basisFun_inner (Fin 2) ℝ n 0
  have hRoot : Real.sqrt (1 - ((3 : ℝ) / 5) ^ 2) = 4 / 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  have hγ : velocityFactor (3 / 5) = 5 / 4 := by
    rw [velocityFactor, hRoot]
    norm_num
  let W := pureSpatialBoost ((3 / 5 : ℝ) • e) K
  have hW : K' = W := by
    change pureSpatialBoost (((3 * c / 5) / c) • e) K = _
    rw [hbval]
  obtain ⟨_, _, hN, hFreq, hAx, hPerp, _, _⟩ :=
    lightWave_doppler_aberration hc hω he hn (b := 3 / 5) (by norm_num)
  change ‖lightWaveDirection W‖ = 1 at hN
  change lightWaveFrequency c W / ω = velocityFactor (3 / 5) * (1 - (3 / 5) * inner ℝ e n) at hFreq
  rw [hγ, hμ] at hFreq
  change inner ℝ e (lightWaveDirection W) = (inner ℝ e n - 3 / 5) / (1 - (3 / 5) * inner ℝ e n) at hAx
  rw [hμ] at hAx
  have hAxValue : (lightWaveDirection W) 0 = 5 / 13 := by
    rw [← EuclideanSpace.basisFun_inner (Fin 2) ℝ]
    exact hAx.trans (by norm_num)
  change lightWaveDirection W - inner ℝ e (lightWaveDirection W) • e =
    (velocityFactor (3 / 5) * (1 - (3 / 5) * inner ℝ e n))⁻¹ • (n - inner ℝ e n • e) at hPerp
  rw [hμ, hγ] at hPerp
  have hy := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hPerp
  have heY : e 1 = 0 := by simp [e, EuclideanSpace.basisFun_apply]
  have hnY : n 1 = 3 / 5 := rfl
  change (lightWaveDirection W) 1 - inner ℝ e (lightWaveDirection W) * e 1 =
    ((5 / 4 : ℝ) * (1 - (3 / 5) * (4 / 5)))⁻¹ * (n 1 - (4 / 5) * e 1) at hy
  norm_num [heY, hnY] at hy
  rw [hW]
  refine ⟨hFreq.trans (by norm_num), ?_, hN⟩
  ext i
  fin_cases i
  · exact hAxValue
  · exact hy

end

end MathLibrary.MathematicalRelativity
