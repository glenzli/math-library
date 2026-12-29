import MathLibrary.MathematicalRelativity.FourMomentumMassShell
import MathLibrary.MathematicalRelativity.TransverseNullAngles

/-! # Massive rest-frame, reverse motion, and planar massless readouts -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

private theorem real_inner_one (x : ℝ) : inner ℝ (1 : ℝ) x = x := by
  calc
    _ = inner ℝ (1 : ℝ) (x • (1 : ℝ)) := congrArg (inner ℝ (1 : ℝ)) (by simp [smul_eq_mul])
    _ = x := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      norm_num [Real.norm_eq_abs]

private theorem line_boost_coordinates (b : ℝ) (P : ℝ × ℝ) :
    pureSpatialBoost b P = (velocityFactor b * (P.1 - b * P.2), velocityFactor b * (P.2 - b * P.1)) := by
  have he : ‖(1 : ℝ)‖ = 1 := by norm_num [Real.norm_eq_abs]
  obtain ⟨ht, hx, _⟩ := pureSpatialBoost_signed_axis_readouts he b P
  simp only [smul_eq_mul, mul_one, real_inner_one] at ht hx
  exact Prod.ext ht hx

private theorem factor_three_fifths : velocityFactor (3 / 5) = 5 / 4 := by
  have h : Real.sqrt (1 - ((3 : ℝ) / 5) ^ 2) = 4 / 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  rw [velocityFactor, h]
  norm_num

private theorem factor_four_fifths : velocityFactor (4 / 5) = 5 / 3 := by
  have h : Real.sqrt (1 - ((4 : ℝ) / 5) ^ 2) = 3 / 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  rw [velocityFactor, h]
  norm_num

private theorem momentum_three_fifths (c m : ℝ) :
    fourMomentumOfTangent c m (inertialUnitTangent (3 / 5 : ℝ)) = ((5 / 4) * m * c, (3 / 4) * m * c) := by
  have hn : ‖(3 / 5 : ℝ)‖ = 3 / 5 := by norm_num [Real.norm_eq_abs]
  have hγ : velocityFactor ‖(3 / 5 : ℝ)‖ = 5 / 4 := by rw [hn, factor_three_fifths]
  refine Prod.ext ?_ ?_
  · change (m * c) * velocityFactor ‖(3 / 5 : ℝ)‖ = (5 / 4) * m * c
    rw [hγ]
    ring
  · change (m * c) * (velocityFactor ‖(3 / 5 : ℝ)‖ * (3 / 5)) = (3 / 4) * m * c
    rw [hγ]
    ring

/-- The `3c/5` particle has the listed energy and momentum and becomes at rest in the
frame moving at the same velocity.
Math Workspace anchor: h-b0e8f0468cbca45a -/
theorem momentum_three_fifths_rest_frame {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    let β := ((3 * c / 5) / c : ℝ)
    let P := fourMomentumOfTangent c m (inertialUnitTangent β)
    let W := pureSpatialBoost β P
    velocityFactor β = 5 / 4 ∧ fourMomentumEnergy c P = (5 / 4) * m * c ^ 2 ∧
    P.2 = (3 / 4) * m * c ∧ fourMomentumEnergy c P - m * c ^ 2 = (1 / 4) * m * c ^ 2 ∧
    fourMomentumEnergy c P ^ 2 - c ^ 2 * ‖P.2‖ ^ 2 = m ^ 2 * c ^ 4 ∧
    fourMomentumEnergy c W = m * c ^ 2 ∧ W.2 = 0 ∧ IsFourMomentum c m P := by
  intro β P W
  have hβ : β = 3 / 5 := by dsimp [β]; field_simp
  have hP0 : P = ((5 / 4) * m * c, (3 / 4) * m * c) := by
    change fourMomentumOfTangent c m (inertialUnitTangent β) = _
    rw [hβ, momentum_three_fifths]
  have hE : fourMomentumEnergy c P = (5 / 4) * m * c ^ 2 := by
    rw [fourMomentumEnergy, hP0]
    change c * ((5 / 4) * m * c) = _
    ring
  have hp : P.2 = (3 / 4) * m * c := congrArg Prod.snd hP0
  have hW : W = (m * c, 0) := by
    change pureSpatialBoost β P = _
    rw [hβ, hP0, line_boost_coordinates, factor_three_fifths]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  have hbn : ‖β‖ < 1 := by rw [hβ]; norm_num [Real.norm_eq_abs]
  have hType : IsFourMomentum c m P := (massiveFourMomentum_components hc hm hbn).1
  refine ⟨hβ.symm ▸ factor_three_fifths, hE, hp, ?_, ?_, ?_, congrArg Prod.snd hW, hType⟩
  · rw [hE]
    ring
  · rw [hE, hp, Real.norm_eq_abs, sq_abs]
    ring
  · rw [fourMomentumEnergy, hW]
    change c * (m * c) = _
    ring

/-- Changing to the faster `4c/5` frame reverses an originally forward `3c/5` particle's
momentum, while retaining positive energy and its mass.
Math Workspace anchor: h-158e75c70ef57e5f -/
theorem momentum_overtaking_example {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    let β := ((3 * c / 5) / c : ℝ)
    let b := ((4 * c / 5) / c : ℝ)
    let P := fourMomentumOfTangent c m (inertialUnitTangent β)
    let W := pureSpatialBoost b P
    fourMomentumEnergy c P = (5 / 4) * m * c ^ 2 ∧ P.2 = (3 / 4) * m * c ∧
    fourMomentumEnergy c W = (13 / 12) * m * c ^ 2 ∧ W.2 = -(5 / 12) * m * c ∧
    c ^ 2 * W.2 / fourMomentumEnergy c W = -(5 / 13) * c ∧
    0 < P.2 ∧ W.2 < 0 ∧ 0 < fourMomentumEnergy c W ∧
    fourMomentumEnergy c W ^ 2 - c ^ 2 * ‖W.2‖ ^ 2 = m ^ 2 * c ^ 4 := by
  intro β b P W
  have hβ : β = 3 / 5 := by dsimp [β]; field_simp
  have hb : b = 4 / 5 := by dsimp [b]; field_simp
  have hP : P = ((5 / 4) * m * c, (3 / 4) * m * c) := by
    change fourMomentumOfTangent c m (inertialUnitTangent β) = _
    rw [hβ, momentum_three_fifths]
  have hW : W = ((13 / 12) * m * c, -(5 / 12) * m * c) := by
    change pureSpatialBoost b P = _
    rw [hb, hP, line_boost_coordinates, factor_four_fifths]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  have hE₀ : fourMomentumEnergy c P = (5 / 4) * m * c ^ 2 := by rw [fourMomentumEnergy, hP]; dsimp; ring
  have hE : fourMomentumEnergy c W = (13 / 12) * m * c ^ 2 := by rw [fourMomentumEnergy, hW]; dsimp; ring
  have hp := congrArg Prod.snd hP
  have hw := congrArg Prod.snd hW
  refine ⟨hE₀, hp, hE, hw, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hE, hw]
    field_simp
  · rw [hp]
    positivity
  · rw [hw]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hm) hc
  · rw [hE]
    positivity
  · rw [hE, hw, Real.norm_eq_abs, sq_abs]
    ring

/-- The prescribed positive energy and negative direction determine the initial momentum.
The actual forward boost gives the listed new momentum and the increased backward speed.
Math Workspace anchor: h-8ff5cce6d8594fd6 -/
theorem momentum_backward_readout {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {P : ℝ × ℝ} (hP : IsFourMomentum c m P) (hE : fourMomentumEnergy c P = (5 / 3) * m * c ^ 2)
    (hp : P.2 < 0) :
    let b := ((3 * c / 5) / c : ℝ)
    let W := pureSpatialBoost b P
    P.2 = -(4 / 3) * m * c ∧ c ^ 2 * P.2 / fourMomentumEnergy c P = -(4 / 5) * c ∧
    fourMomentumEnergy c W = (37 / 12) * m * c ^ 2 ∧ W.2 = -(35 / 12) * m * c ∧
    c ^ 2 * W.2 / fourMomentumEnergy c W = -(35 / 37) * c ∧
    |c ^ 2 * P.2 / fourMomentumEnergy c P| < |c ^ 2 * W.2 / fourMomentumEnergy c W| ∧
    |c ^ 2 * W.2 / fourMomentumEnergy c W| < c ∧
    fourMomentumEnergy c W ^ 2 - c ^ 2 * ‖W.2‖ ^ 2 = m ^ 2 * c ^ 4 := by
  intro b W
  have hb : b = 3 / 5 := by dsimp [b]; field_simp
  have hT : P.1 = (5 / 3) * m * c := by
    apply mul_left_cancel₀ hc.ne'
    exact hE.trans (by ring)
  obtain ⟨_, hShell⟩ := (fourMomentum_iff_positive_mass_shell hc hm.le P).1 hP
  rw [fourMomentumEnergy, Real.norm_eq_abs, mul_pow, sq_abs] at hShell
  have hSquare : P.1 ^ 2 - P.2 ^ 2 = (m * c) ^ 2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hc.ne')
    calc
      _ = c ^ 2 * P.1 ^ 2 - c ^ 2 * P.2 ^ 2 := by ring
      _ = _ := hShell.trans (by ring)
  have hTargetNeg : -(4 / 3 : ℝ) * m * c < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hm) hc
  have hSquareP : P.2 ^ 2 = (-(4 / 3 : ℝ) * m * c) ^ 2 := by
    rw [hT] at hSquare
    nlinarith only [hSquare]
  have hNegSq : (-P.2) ^ 2 = (-(-(4 / 3 : ℝ) * m * c)) ^ 2 := by simpa only [neg_sq] using hSquareP
  have hNeg := (sq_eq_sq₀ (neg_nonneg.mpr hp.le) (neg_nonneg.mpr hTargetNeg.le)).1 hNegSq
  have hp' : P.2 = -(4 / 3 : ℝ) * m * c := neg_inj.mp hNeg
  have hW : W = ((37 / 12) * m * c, -(35 / 12) * m * c) := by
    change pureSpatialBoost b P = _
    rw [hb, line_boost_coordinates, hT, hp', factor_three_fifths]
    exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  have hE' : fourMomentumEnergy c W = (37 / 12) * m * c ^ 2 := by rw [fourMomentumEnergy, hW]; dsimp; ring
  have hpW := congrArg Prod.snd hW
  have hV₁ : c ^ 2 * P.2 / fourMomentumEnergy c P = -(4 / 5) * c := by
    rw [hE, hp']
    field_simp
  have hV₂ : c ^ 2 * W.2 / fourMomentumEnergy c W = -(35 / 37) * c := by
    rw [hE', hpW]
    field_simp
  refine ⟨hp', hV₁, hE', hpW, hV₂, ?_, ?_, ?_⟩
  · rw [hV₁, hV₂, abs_mul, abs_mul, abs_of_pos hc]
    norm_num [abs_neg]
    exact mul_lt_mul_of_pos_right (by norm_num) hc
  · rw [hV₂, abs_mul, abs_of_pos hc]
    norm_num [abs_neg]
    exact mul_lt_of_lt_one_left hc (by norm_num)
  · rw [hE', hpW, Real.norm_eq_abs, sq_abs]
    ring

/-- The transverse massless momentum transforms to the specified actual spatial components,
energy, and unit direction while remaining on the zero mass shell.
Math Workspace anchor: h-dadb3dce9891f2de -/
theorem momentum_transverse_photon_readout {c E₀ : ℝ} (hc : 0 < c) (hE : 0 < E₀) :
    let e := EuclideanSpace.basisFun (Fin 2) ℝ 0
    let n := (planarEvent 0 0 1).2
    let P := lightWaveVector c E₀ n
    let b := (3 * c / 5) / c
    let W := pureSpatialBoost (b • e) P
    fourMomentumEnergy c P = E₀ ∧ P.2 = (planarEvent 0 0 (E₀ / c)).2 ∧
    fourMomentumEnergy c W = (5 / 4) * E₀ ∧
    W.2 = (planarEvent 0 (-(3 / 4) * (E₀ / c)) (E₀ / c)).2 ∧ ‖W.2‖ = ((5 / 4) * E₀) / c ∧
    (‖W.2‖⁻¹ • W.2) = (planarEvent 0 (-(3 / 5)) (4 / 5)).2 ∧
    fourMomentumEnergy c W ^ 2 - c ^ 2 * ‖W.2‖ ^ 2 = 0 := by
  intro e n P b W
  have hb : b = 3 / 5 := by dsimp [b]; field_simp
  have he : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  have hB : ‖b • e‖ < 1 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, hb]
    norm_num
  have hn : ‖n‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (0 : ℝ) ^ 2 + 1 ^ 2 = 1 ^ 2
    norm_num
  obtain ⟨_, hC, hNe, hSq⟩ := lightWaveVector_future_null hc hE hn
  have hPhys : IsFourMomentum c 0 P := Or.inr ⟨rfl, hNe, hC, hSq⟩
  have hPhysW : IsFourMomentum c 0 W := fourMomentum_lorentz_covariance hc le_rfl
    (pureSpatialBoost_preserves_pairing hB) (pureSpatialBoost_future_cone hB) hPhys
  obtain ⟨hPositive, hENorm, _⟩ := massless_fourMomentum_readout hc hPhysW
  obtain ⟨hEnergy, _, hDir, _, _, _, _⟩ := lightWave_opposite_transverse_planar hc hE hE
  have hW : W = pureSpatialBoost ((3 / 5 : ℝ) • e) P := by
    change pureSpatialBoost (b • e) P = _
    rw [hb]
  have hRatio : fourMomentumEnergy c W / E₀ = 5 / 4 := by
    rw [hW]
    exact hEnergy
  have hDirection : lightWaveDirection W = (planarEvent 0 (-(3 / 5)) (4 / 5)).2 := by
    rw [hW]
    exact hDir
  have hE' : fourMomentumEnergy c W = (5 / 4) * E₀ := (div_eq_iff hE.ne').1 hRatio
  have hT : W.1 = ((5 / 4) * E₀) / c := by
    rw [← hE', fourMomentumEnergy, mul_comm, mul_div_cancel_right₀ _ hc.ne']
  have hPos : 0 < W.1 := pos_of_mul_pos_right hPositive hc.le
  have hNorm : ‖W.2‖ = ((5 / 4) * E₀) / c := by
    rw [← hE', hENorm, mul_comm, mul_div_cancel_right₀ _ hc.ne']
  have hTimeNorm : W.1 = ‖W.2‖ := hT.trans hNorm.symm
  have hInitial : fourMomentumEnergy c P = E₀ := by
    change c * (E₀ / c) = E₀
    rw [mul_comm, div_mul_cancel₀ _ hc.ne']
  refine ⟨hInitial, ?_, hE', ?_, hNorm, ?_, ?_⟩
  · ext i
    fin_cases i
    · change (E₀ / c) * 0 = 0
      ring
    · change (E₀ / c) * 1 = E₀ / c
      ring
  · have hRead : W.2 = W.1 • lightWaveDirection W := by
      rw [lightWaveDirection, smul_smul, mul_inv_cancel₀ hPos.ne', one_smul]
    rw [hRead, hDirection, hT]
    ext i
    fin_cases i
    · change ((5 / 4) * E₀ / c) * (-(3 / 5)) = -(3 / 4) * (E₀ / c)
      ring
    · change ((5 / 4) * E₀ / c) * (4 / 5) = E₀ / c
      ring
  · rw [← hTimeNorm]
    exact hDirection
  · have h := (fourMomentum_iff_positive_mass_shell hc le_rfl W).1 hPhysW
    simpa using h.2

end

end MathLibrary.MathematicalRelativity
