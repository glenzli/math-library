import MathLibrary.MathematicalRelativity.NullWaveBoost
import MathLibrary.MathematicalRelativity.VelocityComposition

/-! # The frequency factor for consecutive boosts on one signed axis -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem collinear_factor_identity {b₁ b₂ : ℝ} (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) :
    velocityFactor ((b₁ + b₂) / (1 + b₁ * b₂)) = velocityFactor b₁ * velocityFactor b₂ * (1 + b₁ * b₂) := by
  let b := (b₁ + b₂) / (1 + b₁ * b₂)
  have hm : velocityMatrix b₂ * velocityMatrix b₁ = velocityMatrix b := (collinear_velocity_composition hb₁ hb₂).2.2.1
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) hm
  norm_num [velocityMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00
  change velocityFactor b = _
  linarith only [h00]

/-- After the first boost, the second factor uses the transformed direction and frequency.
Their product is the ratio for the composed speed. Reversing the speed in the second frame
recovers the whole wave vector, including its frequency and normalized spatial direction.
Math Workspace anchor: h-184d167cb83f421f -/
theorem lightWave_consecutive_collinear_boosts {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω)
    {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) {b₁ b₂ : ℝ} (hb₁ : |b₁| < 1) (hb₂ : |b₂| < 1) :
    let b := (b₁ + b₂) / (1 + b₁ * b₂)
    let μ := inner ℝ e n
    let K := lightWaveVector c ω n
    let K₁ := pureSpatialBoost (b₁ • e) K
    let K₂ := pureSpatialBoost (b₂ • e) K₁
    let ω₁ := lightWaveFrequency c K₁
    let ω₂ := lightWaveFrequency c K₂
    let μ₁ := inner ℝ e (lightWaveDirection K₁)
    let D₁ := ω₁ / ω
    let D₂ := ω₂ / ω₁
    0 < 1 + b₁ * b₂ ∧ |b| < 1 ∧ μ₁ = (μ - b₁) / (1 - b₁ * μ) ∧
      D₁ = velocityFactor b₁ * (1 - b₁ * μ) ∧ D₂ = velocityFactor b₂ * (1 - b₂ * μ₁) ∧
      D₁ * D₂ = velocityFactor b₁ * velocityFactor b₂ * (1 + b₁ * b₂ - (b₁ + b₂) * μ) ∧
      velocityFactor b = velocityFactor b₁ * velocityFactor b₂ * (1 + b₁ * b₂) ∧
      D₁ * D₂ = velocityFactor b * (1 - b * μ) ∧
      D₁ * D₂ = lightWaveFrequency c (pureSpatialBoost (b • e) K) / ω ∧
      (b₂ = -b₁ → b = 0 ∧ D₁ * D₂ = 1 ∧ K₂ = K ∧ ω₂ = ω ∧ lightWaveDirection K₂ = n) := by
  intro b μ K K₁ K₂ ω₁ ω₂ μ₁ D₁ D₂
  obtain ⟨hDen, hB, _, _⟩ := collinear_velocity_composition hb₁ hb₂
  obtain ⟨_, hω₁, hDir₁, hD₁, hAx, _, hRec, _⟩ := lightWave_doppler_aberration hc hω he hn hb₁
  have hNewFreq : 0 < ω₁ := hω₁
  have hNewDir : ‖lightWaveDirection K₁‖ = 1 := hDir₁
  have hmu : μ₁ = (μ - b₁) / (1 - b₁ * μ) := hAx
  have hDoppler₁ : D₁ = velocityFactor b₁ * (1 - b₁ * μ) := hD₁
  have hWave₁ : lightWaveVector c ω₁ (lightWaveDirection K₁) = K₁ := hRec
  obtain ⟨_, _, _, hD₂, _, _, _, _⟩ := lightWave_doppler_aberration hc hNewFreq he hNewDir hb₂
  change lightWaveFrequency c (pureSpatialBoost (b₂ • e) (lightWaveVector c ω₁ (lightWaveDirection K₁))) /
    ω₁ = velocityFactor b₂ * (1 - b₂ * μ₁) at hD₂
  rw [hWave₁] at hD₂
  have hDoppler₂ : D₂ = velocityFactor b₂ * (1 - b₂ * μ₁) := hD₂
  have hCauchy : |μ| ≤ 1 := by simpa only [μ, he, hn, one_mul] using abs_real_inner_le_norm e n
  have hDen₁ : 0 < 1 - b₁ * μ := by
    apply sub_pos.mpr
    calc
      _ ≤ |b₁ * μ| := le_abs_self _
      _ = |b₁| * |μ| := abs_mul _ _
      _ ≤ |b₁| := mul_le_of_le_one_right (abs_nonneg _) hCauchy
      _ < 1 := hb₁
  have hExpanded : D₁ * D₂ = velocityFactor b₁ * velocityFactor b₂ *
      (1 + b₁ * b₂ - (b₁ + b₂) * μ) := by
    rw [hDoppler₁, hDoppler₂, hmu]
    field_simp
    ring
  have hGamma : velocityFactor b = velocityFactor b₁ * velocityFactor b₂ * (1 + b₁ * b₂) :=
    collinear_factor_identity hb₁ hb₂
  have hCombined : D₁ * D₂ = velocityFactor b * (1 - b * μ) := by
    rw [hExpanded, hGamma]
    change _ = velocityFactor b₁ * velocityFactor b₂ * (1 + b₁ * b₂) *
      (1 - (b₁ + b₂) / (1 + b₁ * b₂) * μ)
    field_simp
  obtain ⟨_, _, _, hDirect, _, _, _, _⟩ := lightWave_doppler_aberration hc hω he hn hB
  refine ⟨hDen, hB, hmu, hDoppler₁, hDoppler₂, hExpanded, hGamma, hCombined,
    hCombined.trans hDirect.symm, ?_⟩
  intro hReverse
  have hzero : b = 0 := by dsimp [b]; rw [hReverse, add_neg_cancel, zero_div]
  have hUnit : D₁ * D₂ = 1 := by rw [hCombined, hzero, velocityFactor]; norm_num
  have hVequiv : b₂ • e = -(b₁ • e) := by rw [hReverse, neg_smul]
  have hFirst : ‖b₁ • e‖ < 1 := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]; exact hb₁
  have hK₂ : K₂ = K := by
    change pureSpatialBoost (b₂ • e) K₁ = K
    rw [hVequiv]
    exact pureSpatialBoost_inverse hFirst K
  refine ⟨hzero, hUnit, hK₂, ?_, ?_⟩
  · change lightWaveFrequency c K₂ = ω
    rw [hK₂]
    change c * (ω / c) = ω
    rw [mul_comm, div_mul_cancel₀ _ hc.ne']
  · rw [hK₂]
    change (ω / c)⁻¹ • ((ω / c) • n) = n
    rw [smul_smul, inv_mul_cancel₀ (div_pos hω hc).ne', one_smul]

end

end MathLibrary.MathematicalRelativity
