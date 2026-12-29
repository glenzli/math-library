import MathLibrary.MathematicalRelativity.NullWaveBoost
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-! # The invariant pairing of null waves and transverse planar examples -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The null pairing is the product of frequencies times the angular factor, with the
stated conversion by the squared speed of light.
Math Workspace anchor: h-e8a8d3f9139fbef9 -/
theorem lightWave_pairing_angle {c : ℝ} (hc : 0 < c) (ω₁ ω₂ : ℝ)
    {n₁ n₂ : E} (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) :
    c ^ 2 * spacetimePairing (lightWaveVector c ω₁ n₁) (lightWaveVector c ω₂ n₂) =
      ω₁ * ω₂ * (1 - Real.cos (angle n₁ n₂)) := by
  rw [← inner_eq_cos_angle_of_norm_eq_one hn₁ hn₂]
  dsimp only [spacetimePairing, lightWaveVector]
  rw [real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- Any common future Lorentz frame preserves the angular-frequency product. When the
original directions differ, larger measured frequency product means a smaller angle.
Math Workspace anchor: h-e8a8d3f9139fbef9 -/
theorem lightWave_pairing_angle_frame_invariance [FiniteDimensional ℝ E]
    {c ω₁ ω₂ : ℝ} (hc : 0 < c) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {n₁ n₂ : E}
    (hn₁ : ‖n₁‖ = 1) (hn₂ : ‖n₂‖ = 1) {L : (ℝ × E) →ₗ[ℝ] (ℝ × E)}
    (hL : PreservesSpacetimePairing L) (hFuture : L '' futureCausalCone E = futureCausalCone E) :
    let K₁ := L (lightWaveVector c ω₁ n₁)
    let K₂ := L (lightWaveVector c ω₂ n₂)
    let f₁ := lightWaveFrequency c K₁
    let f₂ := lightWaveFrequency c K₂
    let u₁ := lightWaveDirection K₁
    let u₂ := lightWaveDirection K₂
    f₁ * f₂ * (1 - Real.cos (angle u₁ u₂)) = ω₁ * ω₂ * (1 - Real.cos (angle n₁ n₂)) ∧
    (n₁ ≠ n₂ → ω₁ * ω₂ < f₁ * f₂ → angle u₁ u₂ < angle n₁ n₂) := by
  intro K₁ K₂ f₁ f₂ u₁ u₂
  have readWave {ω : ℝ} (hω : 0 < ω) {n : E} (hn : ‖n‖ = 1) :
      let W := L (lightWaveVector c ω n)
      0 < lightWaveFrequency c W ∧ ‖lightWaveDirection W‖ = 1 ∧
        lightWaveVector c (lightWaveFrequency c W) (lightWaveDirection W) = W := by
    intro W
    obtain ⟨_, hCone, hNonzero, hNull⟩ := lightWaveVector_future_null hc hω hn
    have hCone' : W ∈ futureCausalCone E := by
      rw [← hFuture]
      exact ⟨lightWaveVector c ω n, hCone, rfl⟩
    have hn' : W ≠ 0 := by
      intro hzero
      have hInj := (spacetime_pairing_preserver_bijective hL).1
      exact hNonzero (hInj (hzero.trans (map_zero L).symm))
    have hq : spacetimeSquare W = 0 := (hL _ _).trans hNull
    exact future_null_wave_coordinates hc hCone' hn' hq
  obtain ⟨_, hU₁, hK₁⟩ := readWave hω₁ hn₁
  obtain ⟨_, hU₂, hK₂⟩ := readWave hω₂ hn₂
  have hNew := lightWave_pairing_angle hc f₁ f₂ hU₁ hU₂
  change lightWaveVector c f₁ u₁ = K₁ at hK₁
  change lightWaveVector c f₂ u₂ = K₂ at hK₂
  rw [hK₁, hK₂] at hNew
  dsimp only [K₁, K₂] at hNew
  rw [hL] at hNew
  have hEq := hNew.symm.trans (lightWave_pairing_angle hc ω₁ ω₂ hn₁ hn₂)
  refine ⟨hEq, ?_⟩
  intro hne hMul
  have hCos : Real.cos (angle n₁ n₂) < 1 := by
    rw [← inner_eq_cos_angle_of_norm_eq_one hn₁ hn₂]
    exact lt_of_le_of_ne (real_inner_le_one_of_norm_eq_one hn₁ hn₂)
      (fun h => hne ((inner_eq_one_iff_of_norm_eq_one hn₁ hn₂).1 h))
  have hFactor : 1 - Real.cos (angle u₁ u₂) < 1 - Real.cos (angle n₁ n₂) := by
    by_contra! h
    have hpositive : 0 < f₁ * f₂ := (mul_pos hω₁ hω₂).trans hMul
    have hLt := mul_lt_mul_of_pos_right hMul (sub_pos.mpr hCos)
    have hLe := mul_le_mul_of_nonneg_left h hpositive.le
    rw [hEq] at hLe
    exact hLt.not_ge hLe
  by_contra! hAngle
  have hanti := Real.strictAntiOn_cos.antitoneOn
    (show angle n₁ n₂ ∈ Icc 0 Real.pi from ⟨angle_nonneg _ _, angle_le_pi _ _⟩)
    (show angle u₁ u₂ ∈ Icc 0 Real.pi from ⟨angle_nonneg _ _, angle_le_pi _ _⟩) hAngle
  linarith only [hanti, hFactor]

private theorem factor_four_fifths : velocityFactor (4 / 5) = 5 / 3 := by
  have hroot : Real.sqrt (1 - ((4 : ℝ) / 5) ^ 2) = 3 / 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  rw [velocityFactor, hroot]
  norm_num

/-- Old-frame and new-frame transverse propagation give the two different stated ratios.
Math Workspace anchor: h-26df054e841dfeae -/
theorem lightWave_two_transverse_conditions {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω)
    {e n : E} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) :
    let W := pureSpatialBoost ((4 / 5 : ℝ) • e) (lightWaveVector c ω n)
    let μ := inner ℝ e n
    let ν := inner ℝ e (lightWaveDirection W)
    let D := lightWaveFrequency c W / ω
    (μ = 0 → D = 5 / 3 ∧ ν = -(4 / 5)) ∧
    (ν = 0 ↔ μ = 4 / 5) ∧ (ν = 0 → D = 3 / 5) := by
  intro W μ ν D
  obtain ⟨_, _, _, hD, hAx, _, _, _⟩ :=
    lightWave_doppler_aberration hc hω he hn (b := 4 / 5) (by norm_num)
  change D = velocityFactor (4 / 5) * (1 - (4 / 5) * μ) at hD
  change ν = (μ - 4 / 5) / (1 - (4 / 5) * μ) at hAx
  rw [factor_four_fifths] at hD
  have hμ : μ ≤ 1 := real_inner_le_one_of_norm_eq_one he hn
  have hDen : 0 < 1 - (4 / 5) * μ := by linarith only [hμ]
  have hZero : ν = 0 ↔ μ = 4 / 5 := by
    rw [hAx, div_eq_zero_iff, or_iff_left hDen.ne', sub_eq_zero]
  refine ⟨?_, hZero, ?_⟩
  · intro h
    rw [h] at hD hAx
    norm_num at hD hAx
    exact ⟨hD, hAx⟩
  · intro hν
    rw [hZero.mp hν] at hD
    norm_num at hD
    exact hD

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev e₁ := EuclideanSpace.basisFun (Fin 2) ℝ 0

private theorem planar_transverse_unit {y : ℝ} (hy : y ^ 2 = 1) : ‖(planarEvent 0 0 y).2‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (0 : ℝ) ^ 2 + y ^ 2 = 1 ^ 2
  norm_num [hy]

private theorem planar_spatial_inner (a b : Plane) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 := by
  have hScalar (x y : ℝ) : inner ℝ x y = x * y := by
    calc
      _ = inner ℝ (x • (1 : ℝ)) (y • (1 : ℝ)) := by simp [smul_eq_mul]
      _ = _ := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        norm_num [Real.norm_eq_abs]
  rw [PiLp.inner_apply, Fin.sum_univ_two, hScalar, hScalar]

private theorem planar_transverse_boost {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω) {y : ℝ} (hy : y ^ 2 = 1) :
    let n := (planarEvent 0 0 y).2
    let W := pureSpatialBoost ((3 / 5 : ℝ) • e₁) (lightWaveVector c ω n)
    lightWaveFrequency c W / ω = 5 / 4 ∧ ‖lightWaveDirection W‖ = 1 ∧
    lightWaveDirection W = (planarEvent 0 (-(3 / 5)) ((4 / 5) * y)).2 := by
  intro n W
  have he : ‖e₁‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_eq_one 0
  have hx : inner ℝ e₁ n = 0 := EuclideanSpace.basisFun_inner (Fin 2) ℝ n 0
  have hroot : Real.sqrt (1 - ((3 : ℝ) / 5) ^ 2) = 4 / 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  have hγ : velocityFactor (3 / 5) = 5 / 4 := by rw [velocityFactor, hroot]; norm_num
  obtain ⟨_, _, hUnit, hD, hAx, hPerp, _, _⟩ :=
    lightWave_doppler_aberration hc hω he (planar_transverse_unit hy) (b := 3 / 5) (by norm_num)
  change lightWaveFrequency c W / ω = velocityFactor (3 / 5) * (1 - (3 / 5) * inner ℝ e₁ n) at hD
  change inner ℝ e₁ (lightWaveDirection W) = (inner ℝ e₁ n - 3 / 5) / (1 - (3 / 5) * inner ℝ e₁ n) at hAx
  change lightWaveDirection W - inner ℝ e₁ (lightWaveDirection W) • e₁ =
    (velocityFactor (3 / 5) * (1 - (3 / 5) * inner ℝ e₁ n))⁻¹ • (n - inner ℝ e₁ n • e₁) at hPerp
  simp only [hx, mul_zero, sub_zero, hγ, mul_one, zero_sub, div_one, zero_smul] at hD hAx hPerp
  refine ⟨hD, hUnit, ?_⟩
  ext i
  fin_cases i
  · exact (EuclideanSpace.basisFun_inner (Fin 2) ℝ (lightWaveDirection W) 0).symm.trans hAx
  · have hPerpY := congrArg (fun x : Plane => x 1) hPerp
    have heY : e₁ 1 = 0 := by simp [EuclideanSpace.basisFun_apply]
    change (lightWaveDirection W) 1 - inner ℝ e₁ (lightWaveDirection W) * e₁ 1 = ((5 : ℝ) / 4)⁻¹ * y at hPerpY
    norm_num [heY] at hPerpY
    exact hPerpY

/-- The two originally opposite transverse rays have the stated non-opposite directions,
frequency factors, cosine, and invariant angular-frequency comparison after the boost.
Math Workspace anchor: h-130ab4ecf8788c73 -/
theorem lightWave_opposite_transverse_planar {c ω₁ ω₂ : ℝ} (hc : 0 < c) (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) :
    let n₁ := (planarEvent 0 0 1).2
    let n₂ := (planarEvent 0 0 (-1)).2
    let W₁ := pureSpatialBoost ((3 / 5 : ℝ) • e₁) (lightWaveVector c ω₁ n₁)
    let W₂ := pureSpatialBoost ((3 / 5 : ℝ) • e₁) (lightWaveVector c ω₂ n₂)
    let f₁ := lightWaveFrequency c W₁
    let f₂ := lightWaveFrequency c W₂
    let u₁ := lightWaveDirection W₁
    let u₂ := lightWaveDirection W₂
    f₁ / ω₁ = 5 / 4 ∧ f₂ / ω₂ = 5 / 4 ∧
      u₁ = (planarEvent 0 (-(3 / 5)) (4 / 5)).2 ∧ u₂ = (planarEvent 0 (-(3 / 5)) (-(4 / 5))).2 ∧
      Real.cos (angle n₁ n₂) = -1 ∧ Real.cos (angle u₁ u₂) = -(7 / 25) ∧
      f₁ * f₂ / (ω₁ * ω₂) * (1 - Real.cos (angle u₁ u₂)) = 2 := by
  intro n₁ n₂ W₁ W₂ f₁ f₂ u₁ u₂
  obtain ⟨hF₁, hU₁, hu₁⟩ := planar_transverse_boost hc hω₁ (y := 1) (by norm_num)
  obtain ⟨hF₂, hU₂, hu₂⟩ := planar_transverse_boost hc hω₂ (y := -1) (by norm_num)
  have hUp : u₁ = (planarEvent 0 (-(3 / 5)) (4 / 5)).2 := by
    simpa only [mul_one] using hu₁
  have hDown : u₂ = (planarEvent 0 (-(3 / 5)) (-(4 / 5))).2 := by
    simpa only [mul_neg, mul_one] using hu₂
  have hOld : Real.cos (angle n₁ n₂) = -1 := by
    have hn₁ : ‖n₁‖ = 1 := planar_transverse_unit (y := 1) (by norm_num)
    have hn₂ : ‖n₂‖ = 1 := planar_transverse_unit (y := -1) (by norm_num)
    rw [← inner_eq_cos_angle_of_norm_eq_one hn₁ hn₂, planar_spatial_inner]
    change (0 : ℝ) * 0 + 1 * -1 = -1
    norm_num
  have hNew : Real.cos (angle u₁ u₂) = -(7 / 25) := by
    have h₁ : ‖u₁‖ = 1 := hU₁
    have h₂ : ‖u₂‖ = 1 := hU₂
    rw [← inner_eq_cos_angle_of_norm_eq_one h₁ h₂, hUp, hDown, planar_spatial_inner]
    change (-((3 : ℝ) / 5)) * (-((3 : ℝ) / 5)) + (4 / 5) * (-((4 : ℝ) / 5)) = -(7 / 25)
    norm_num
  have hRatio : f₁ * f₂ / (ω₁ * ω₂) = 25 / 16 := by
    calc
      _ = (f₁ / ω₁) * (f₂ / ω₂) := by field_simp
      _ = _ := by
        have h₁ : f₁ / ω₁ = 5 / 4 := hF₁
        have h₂ : f₂ / ω₂ = 5 / 4 := hF₂
        rw [h₁, h₂]
        norm_num
  refine ⟨hF₁, hF₂, hUp, hDown, hOld, hNew, ?_⟩
  rw [hRatio, hNew]
  norm_num

end

end MathLibrary.MathematicalRelativity
