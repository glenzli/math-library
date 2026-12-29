import MathLibrary.MathematicalRelativity.SpatialBoost
import MathLibrary.MathematicalRelativity.PlanarCausalLens

/-! # Rest and simultaneous descriptions by arbitrary-direction pure boosts -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem velocityFactor_positive {b : ℝ} (hb : |b| < 1) : 0 < velocityFactor b := by
  unfold velocityFactor
  have hSq : b ^ 2 < (1 : ℝ) ^ 2 := by rwa [sq_lt_sq, abs_one]
  exact inv_pos.mpr (Real.sqrt_pos.2 (by linarith))

/-- The time component has a coordinate-free dot product with the prescribed velocity ratio.
Math Workspace anchor: h-9cc8abdf523ab5c1 -/
theorem pureSpatialBoost_time_readout (β : E) (w : ℝ × E) :
    (pureSpatialBoost β w).1 = velocityFactor ‖β‖ * (w.1 - inner ℝ β w.2) := by
  by_cases h : β = 0
  · simp [h, pureSpatialBoost_zero, velocityFactor]
  · let b := ‖β‖
    let e := b⁻¹ • β
    have hb : b ≠ 0 := (norm_pos_iff.mpr h).ne'
    have heq : b • e = β := by
      change b • (b⁻¹ • β) = β
      rw [smul_smul, mul_inv_cancel₀ hb, one_smul]
    have h := (pureSpatialBoost_components h w).1
    change (pureSpatialBoost β w).1 = velocityFactor b * (w.1 - b * inner ℝ e w.2) at h
    rw [← real_inner_smul_left, heq] at h
    exact h

/-- The spacetime displacement has a rest description at the textbook's velocity `x / T`.
Math Workspace anchor: h-9cc8abdf523ab5c1 -/
theorem timelike_spatialBoost_at_rest {w : ℝ × E} (hw : ‖w.2‖ < |w.1|) :
    let β := w.1⁻¹ • w.2
    ‖β‖ < 1 ∧ (pureSpatialBoost β w).2 = 0 := by
  intro β
  have hTp : 0 < |w.1| := (norm_nonneg _).trans_lt hw
  have hT : w.1 ≠ 0 := abs_pos.mp hTp
  have hβNorm : ‖β‖ = ‖w.2‖ / |w.1| := by
    change ‖w.1⁻¹ • w.2‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_inv, div_eq_inv_mul]
  have hβ : ‖β‖ < 1 := by rwa [hβNorm, div_lt_one hTp]
  refine ⟨hβ, ?_⟩
  have hwβ : w.1 • β = w.2 := by
    change w.1 • (w.1⁻¹ • w.2) = w.2
    rw [smul_smul, mul_inv_cancel₀ hT, one_smul]
  by_cases he : β = 0
  · have hx : w.2 = 0 := by simpa only [he, smul_zero] using hwβ.symm
    simpa only [he, pureSpatialBoost_zero, LinearMap.id_apply] using hx
  let b := ‖β‖
  let e := b⁻¹ • β
  have hpos : 0 < b := norm_pos_iff.mpr he
  have heNorm : ‖e‖ = 1 := by
    change ‖b⁻¹ • β‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact inv_mul_cancel₀ hpos.ne'
  have haxis : b • e = β := by
    change b • (b⁻¹ • β) = β
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  have hX : w.2 = (b * w.1) • e := by
    rw [mul_comm, ← smul_smul, haxis, hwβ]
  have hparallel : inner ℝ e w.2 = b * w.1 := by
    rw [hX, real_inner_smul_right, real_inner_self_eq_norm_sq, heNorm, one_pow, mul_one]
  have hperp : w.2 - inner ℝ e w.2 • e = 0 := by
    rw [hparallel]
    exact sub_eq_zero.mpr hX
  obtain ⟨_, hin, hout⟩ := pureSpatialBoost_components he w
  change inner ℝ e (pureSpatialBoost β w).2 = velocityFactor b * (inner ℝ e w.2 - b * w.1) at hin
  rw [hparallel, sub_self, mul_zero] at hin
  change (pureSpatialBoost β w).2 - inner ℝ e (pureSpatialBoost β w).2 • e = w.2 - inner ℝ e w.2 • e at hout
  simpa only [hin, hperp, zero_smul, sub_zero] using hout

/-- The spacelike displacement has a simultaneous description at the stated velocity ratio.
Math Workspace anchor: h-9cc8abdf523ab5c1 -/
theorem spacelike_spatialBoost_simultaneous {w : ℝ × E} (hw : |w.1| < ‖w.2‖) :
    let β := (w.1 / ‖w.2‖ ^ 2) • w.2
    ‖β‖ < 1 ∧ (pureSpatialBoost β w).1 = 0 := by
  intro β
  have hp := (abs_nonneg w.1).trans_lt hw
  have hβnorm : ‖β‖ = |w.1| / ‖w.2‖ := by
    change ‖(w.1 / ‖w.2‖ ^ 2) • w.2‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖w.2‖)]
    field_simp [hp.ne']
  refine ⟨by rwa [hβnorm, div_lt_one hp], ?_⟩
  have hDot : inner ℝ β w.2 = w.1 := by
    change inner ℝ ((w.1 / ‖w.2‖ ^ 2) • w.2) w.2 = _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero _ hp.ne')]
  rw [pureSpatialBoost_time_readout, hDot, sub_self, mul_zero]

/-- Arbitrarily small admissible signed variations on either side of the simultaneous
velocity give strictly opposite descriptions of the same coordinate time difference.
Math Workspace anchor: h-9cc8abdf523ab5c1 -/
theorem spacelike_spatialBoost_nearby_orderings {w : ℝ × E} (hw : |w.1| < ‖w.2‖)
    {ε : ℝ} (hε : 0 < ε) :
    let e := ‖w.2‖⁻¹ • w.2
    let σ := w.1 / ‖w.2‖
    ∃ lo hi : ℝ, |lo| < 1 ∧ |hi| < 1 ∧ lo < σ ∧ σ < hi ∧ |lo - σ| < ε ∧ |hi - σ| < ε ∧
      0 < (pureSpatialBoost (lo • e) w).1 ∧ (pureSpatialBoost (hi • e) w).1 < 0 := by
  intro e σ
  have hp := (abs_nonneg w.1).trans_lt hw
  have hσ : |σ| < 1 := by
    change |w.1 / ‖w.2‖| < 1
    rwa [abs_div, abs_of_pos hp, div_lt_one hp]
  have he : ‖e‖ = 1 := by
    change ‖‖w.2‖⁻¹ • w.2‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have heDot : inner ℝ e w.2 = ‖w.2‖ := by
    change inner ℝ (‖w.2‖⁻¹ • w.2) w.2 = _
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hp.ne', one_mul]
  have hσT : σ * ‖w.2‖ = w.1 := div_mul_cancel₀ _ hp.ne'
  let δ := min ε (1 - |σ|) / 2
  have hδ : 0 < δ := div_pos (lt_min hε (sub_pos.mpr hσ)) (by norm_num)
  have hδε : δ < ε := by dsimp [δ]; linarith [min_le_left ε (1 - |σ|)]
  have hδσ : |σ| + δ < 1 := by dsimp [δ]; linarith [min_le_right ε (1 - |σ|)]
  have hlo : |σ - δ| < 1 := by
    rw [sub_eq_add_neg]
    exact (abs_add_le σ (-δ)).trans_lt (by simpa only [abs_neg, abs_of_pos hδ] using hδσ)
  have hhi : |σ + δ| < 1 := (abs_add_le _ _).trans_lt (by simpa only [abs_of_pos hδ] using hδσ)
  have ht (s : ℝ) : (pureSpatialBoost (s • e) w).1 = velocityFactor |s| * ((σ - s) * ‖w.2‖) := by
    rw [pureSpatialBoost_time_readout, norm_smul, he, mul_one, Real.norm_eq_abs,
      real_inner_smul_left, heDot, ← hσT, sub_mul]
  refine ⟨σ - δ, σ + δ, hlo, hhi, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [show σ - δ - σ = -δ from by ring, abs_neg, abs_of_pos hδ]
    exact hδε
  · rw [show σ + δ - σ = δ from by ring, abs_of_pos hδ]
    exact hδε
  · rw [ht]
    have hs : 0 < σ - (σ - δ) := by linarith
    exact mul_pos (velocityFactor_positive (by simpa only [abs_abs] using hlo)) (mul_pos hs hp)
  · rw [ht]
    have hs : σ - (σ + δ) < 0 := by linarith
    exact mul_neg_of_pos_of_neg (velocityFactor_positive (by simpa only [abs_abs] using hhi))
      (mul_neg_of_neg_of_pos hs hp)

/-- A nonzero null displacement never has zero time difference or zero spatial difference.
Math Workspace anchor: h-9cc8abdf523ab5c1 -/
theorem null_spatialBoost_nonzero_readouts {w : ℝ × E} (hw : w ≠ 0) (hNull : spacetimeSquare w = 0)
    {β : E} (hβ : ‖β‖ < 1) : (pureSpatialBoost β w).1 ≠ 0 ∧ (pureSpatialBoost β w).2 ≠ 0 := by
  let W := pureSpatialBoost β w
  have hW : W ≠ 0 := by
    intro he
    have hInv : pureSpatialBoost (-β) W = w := pureSpatialBoost_inverse hβ w
    rw [he, map_zero] at hInv
    exact hw hInv.symm
  have hSq : spacetimeSquare W = 0 := (pureSpatialBoost_preserves_square hβ w).trans hNull
  rw [spacetimeSquare_eq, sub_eq_zero] at hSq
  constructor
  · intro hT
    change W.1 = 0 at hT
    have hX : ‖W.2‖ ^ 2 = 0 := by simpa only [hT, zero_pow (by decide : 2 ≠ 0)] using hSq.symm
    exact hW (Prod.ext hT (norm_eq_zero.mp (eq_zero_of_pow_eq_zero hX)))
  · intro hX
    change W.2 = 0 at hX
    have hT : W.1 ^ 2 = 0 := by simpa only [hX, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hSq
    exact hW (Prod.ext (eq_zero_of_pow_eq_zero hT) hX)

/-- The prescribed planar displacement becomes `(8, -4, 4)` and both coordinates of time
indicate a future-directed displacement with squared interval `32`.
Math Workspace anchor: h-891f531fde1d86fb -/
theorem planar_three_fifths_boost (c : ℝ) (hc : 0 < c) :
    let e := (planarEvent 0 1 0).2
    let β := ((3 * c / 5) / c) • e
    let w := planarEvent 7 1 4
    let W := pureSpatialBoost β w
    velocityFactor ‖β‖ = 5 / 4 ∧ W = planarEvent 8 (-4) 4 ∧
      spacetimeSquare w = 32 ∧ spacetimeSquare W = 32 ∧ 0 < w.1 ∧ 0 < W.1 := by
  intro e β w W
  have hscale : (3 * c / 5) / c = 3 / 5 := by field_simp [hc.ne']
  have he : ‖e‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg e) (by norm_num : (0 : ℝ) ≤ 1)).1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (1 : ℝ) ^ 2 + 0 ^ 2 = 1 ^ 2
    norm_num
  have hbn : ‖β‖ = 3 / 5 := by
    change ‖((3 * c / 5) / c) • e‖ = _
    rw [hscale, norm_smul, he, mul_one]
    norm_num [Real.norm_eq_abs]
  have hβ : β ≠ 0 := norm_pos_iff.mp (by norm_num [hbn])
  have haxis : ‖β‖⁻¹ • β = e := by
    change ‖β‖⁻¹ • (((3 * c / 5) / c) • e) = e
    rw [hbn, hscale, smul_smul]
    norm_num
  have hroot : Real.sqrt (1 - ((3 : ℝ) / 5) ^ 2) = 4 / 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  have hγ : velocityFactor ‖β‖ = 5 / 4 := by
    rw [hbn, velocityFactor, hroot]
    norm_num
  have hX : inner ℝ e w.2 = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    change inner ℝ (1 : ℝ) 1 + inner ℝ (0 : ℝ) 4 = 1
    rw [inner_zero_left, add_zero, real_inner_self_eq_norm_sq]
    norm_num [Real.norm_eq_abs]
  obtain ⟨ht, hx, hp⟩ := pureSpatialBoost_components hβ w
  change W.1 = velocityFactor ‖β‖ * (7 - ‖β‖ * inner ℝ (‖β‖⁻¹ • β) w.2) at ht
  change inner ℝ (‖β‖⁻¹ • β) W.2 =
    velocityFactor ‖β‖ * (inner ℝ (‖β‖⁻¹ • β) w.2 - ‖β‖ * 7) at hx
  change W.2 - inner ℝ (‖β‖⁻¹ • β) W.2 • (‖β‖⁻¹ • β) =
    w.2 - inner ℝ (‖β‖⁻¹ • β) w.2 • (‖β‖⁻¹ • β) at hp
  rw [haxis, hX, hγ, hbn] at ht hx
  have hT : W.1 = 8 := by norm_num at ht; exact ht
  have hP : inner ℝ e W.2 = -4 := by norm_num at hx; exact hx
  rw [haxis, hP, hX, one_smul] at hp
  have hSpace : W.2 = (-4 : ℝ) • e + (w.2 - e) := by
    rw [← hp, add_sub_cancel]
  have hW : W = planarEvent 8 (-4) 4 := by
    apply Prod.ext hT
    rw [hSpace]
    ext i
    fin_cases i
    · change (-4 : ℝ) * 1 + (1 - 1) = -4
      norm_num
    · change (-4 : ℝ) * 0 + (4 - 0) = 4
      norm_num
  have hq : spacetimeSquare w = 32 := by
    rw [spacetimeSquare_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (7 : ℝ) ^ 2 - (1 ^ 2 + 4 ^ 2) = 32
    norm_num
  have hq' : spacetimeSquare W = 32 := (pureSpatialBoost_preserves_square (by norm_num [hbn]) w).trans hq
  exact ⟨hγ, hW, hq, hq', by norm_num [w, planarEvent], by norm_num [hT]⟩

end

end MathLibrary.MathematicalRelativity
