import MathLibrary.MathematicalRelativity.SchwarzschildCriticalDeflectionModel
import MathLibrary.MathematicalRelativity.SchwarzschildWeakDeflectionExpansion

/-! # Exact scaling of the physical impact parameter near the photon sphere -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set Filter
open scoped Topology

/-- The polynomial amount by which the squared inverse impact ratio falls
short of one at a positive turning-point gap.
Math Workspace anchor: h-a03de0ba2c87d110 -/
def schwarzschildCriticalImpactLoss (δ : ℝ) : ℝ := 3 * δ ^ 2 / 4 - δ ^ 3 / 4

/-- The actual fractional impact excess as a function of the turning gap.
Math Workspace anchor: h-a03de0ba2c87d110 -/
def schwarzschildCriticalImpactExcess (δ : ℝ) : ℝ :=
  (Real.sqrt (1 - schwarzschildCriticalImpactLoss δ))⁻¹ - 1

/-- The ratio and the squared inverse ratio are exact identities for the
physical Schwarzschild turning radius and its conserved impact parameter.
Math Workspace anchor: h-a03de0ba2c87d110 -/
theorem schwarzschild_critical_impact_ratio {M r : ℝ} (hM : 0 < M) (hr : 3 * M < r) :
    let δ := schwarzschildCriticalGap (2 * M / r)
    let b := schwarzschildScatteringImpact M r
    let bc := 3 * Real.sqrt 3 * M
    δ ∈ Ioo (0 : ℝ) 2 ∧ (bc / b) ^ 2 = 1 - 3 * δ ^ 2 / 4 + δ ^ 3 / 4 ∧
      b / bc = ((1 - δ / 2) * Real.sqrt (1 + δ))⁻¹ ∧
        b / bc - 1 = schwarzschildCriticalImpactExcess δ := by
  intro δ b bc
  let F := schwarzschildF (2 * M) r
  have hR : 0 < r := (show 0 < 3 * M by positivity).trans hr
  have hδ0 : 0 < δ := by
    have hH : 2 * M / r < 2 / 3 := (div_lt_iff₀ hR).2 (by linarith)
    dsimp only [δ,schwarzschildCriticalGap]
    linarith only [hH]
  have hδ2 : δ < 2 := by
    have hH : 0 < 2 * M / r := by positivity
    dsimp only [δ,schwarzschildCriticalGap]
    linarith only [hH]
  have hF : 0 < F := schwarzschild_equatorial_F_pos hM (by linarith)
  have hSF : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF
  have hB : 0 < b := div_pos hR hSF
  have hBC : 0 < bc := by dsimp only [bc]; positivity
  have hVal : F = (1 + δ) / 3 := by
    dsimp only [δ,F,schwarzschildCriticalGap,schwarzschildF]
    ring
  have hVal' : 3 * M / r = 1 - δ / 2 := by dsimp only [δ,schwarzschildCriticalGap]; ring
  have hSqrt : Real.sqrt 3 * Real.sqrt F = Real.sqrt (1 + δ) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),hVal]
    congr 1
    ring
  have hRatio : bc / b = (1 - δ / 2) * Real.sqrt (1 + δ) := by
    rw [← hVal',← hSqrt]
    change (3 * Real.sqrt 3 * M) / (r / Real.sqrt F) = _
    field_simp [hR.ne',hSF.ne']
  have hSq : (bc / b) ^ 2 = 1 - 3 * δ ^ 2 / 4 + δ ^ 3 / 4 := by
    rw [hRatio,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 1 + δ)]
    ring
  have hRad : 0 < 1 - schwarzschildCriticalImpactLoss δ := by
    have hExact : 1 - schwarzschildCriticalImpactLoss δ = (bc / b) ^ 2 := by
      rw [hSq]; dsimp only [schwarzschildCriticalImpactLoss]; ring
    rw [hExact]
    exact sq_pos_of_pos (div_pos hBC hB)
  have hS : Real.sqrt (1 - schwarzschildCriticalImpactLoss δ) = bc / b := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg hBC.le hB.le)).1
    rw [Real.sq_sqrt hRad.le,hSq]
    dsimp only [schwarzschildCriticalImpactLoss]
    ring
  exact ⟨⟨hδ0,hδ2⟩,hSq,by rw [← hRatio,inv_div],
    by rw [schwarzschildCriticalImpactExcess,hS,inv_div]⟩

private theorem critical_gap_loss_le {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (1 / 2)) :
    let q := schwarzschildCriticalImpactLoss δ
    0 ≤ q ∧ q ≤ δ ^ 2 ∧ q ≤ δ := by
  intro q
  have hδ1 : δ ≤ 1 := hδ.2.trans (by norm_num)
  have hSq : δ ^ 2 ≤ δ := by nlinarith only [mul_le_of_le_one_right hδ.1 hδ1]
  have hFact : q = δ ^ 2 * (3 / 4 - δ / 4) := by unfold q schwarzschildCriticalImpactLoss; ring
  have hLower : 0 ≤ 3 / 4 - δ / 4 := by linarith [hδ.2]
  have hUpper : 3 / 4 - δ / 4 ≤ 1 := by linarith [hδ.1]
  have hBound : q ≤ δ ^ 2 := by rw [hFact]; exact mul_le_of_le_one_right (sq_nonneg _) hUpper
  exact ⟨by rw [hFact]; exact mul_nonneg (sq_nonneg _) hLower,hBound,hBound.trans hSq⟩

/-- Exact rationalization of the positive square root in the physical
impact parameter.
Math Workspace anchor: h-a03de0ba2c87d110 -/
theorem schwarzschild_critical_impact_excess_rational {δ : ℝ}
    (h : 0 < 1 - schwarzschildCriticalImpactLoss δ) :
    let q := schwarzschildCriticalImpactLoss δ
    let S := Real.sqrt (1 - q)
    schwarzschildCriticalImpactExcess δ = q / (S * (1 + S)) := by
  intro q S
  have hS : 0 < S := Real.sqrt_pos.mpr h
  have hS2 : S ^ 2 = 1 - q := Real.sq_sqrt h.le
  have hD : 0 < 1 + S := by positivity
  have hDen : S * (1 + S) ≠ 0 := mul_ne_zero hS.ne' hD.ne'
  change S⁻¹ - 1 = q / (S * (1 + S))
  field_simp [hDen,hS.ne',hD.ne']
  nlinarith only [hS2]

/-- Rationalizing the inverse square root gives the source's formula and
an explicit cubic error after the first nonzero quadratic term.
Math Workspace anchor: h-a03de0ba2c87d110 -/
theorem schwarzschild_critical_impact_excess_bound {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (1 / 2)) :
    let q := schwarzschildCriticalImpactLoss δ
    let S := Real.sqrt (1 - q)
    schwarzschildCriticalImpactExcess δ = q / (S * (1 + S)) ∧
      |schwarzschildCriticalImpactExcess δ - 3 * δ ^ 2 / 8| ≤ 6 * δ ^ 3 := by
  intro q S
  obtain ⟨hq0,hqδ2,hqδ⟩ := critical_gap_loss_le hδ
  have hq : q ∈ Icc 0 (1 / 2) := ⟨hq0,hqδ.trans hδ.2⟩
  have hPos : 0 < 1 - schwarzschildCriticalImpactLoss δ := by
    change 0 < 1 - q
    linarith only [hq.2]
  refine ⟨schwarzschild_critical_impact_excess_rational hPos,?_⟩
  · have hTaylor := schwarzschild_inverse_sqrt_cubic_remainder hq
    have hCubic : q ^ 3 ≤ δ ^ 3 := pow_le_pow_left₀ hq0 hqδ 3
    have hQsq : q ^ 2 ≤ δ ^ 3 := by
      have hδ4 : (δ ^ 2) ^ 2 ≤ δ ^ 3 := by
        nlinarith only [mul_le_of_le_one_right (pow_nonneg hδ.1 3) (hδ.2.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))]
      exact (pow_le_pow_left₀ hq0 hqδ2 2).trans hδ4
    have hId : schwarzschildCriticalImpactExcess δ - 3 * δ ^ 2 / 8 =
        (S⁻¹ - (1 + q / 2 + 3 * q ^ 2 / 8)) + (3 * q ^ 2 / 8 - δ ^ 3 / 8) := by
      change (S⁻¹ - 1) - _ = _
      dsimp only [q,schwarzschildCriticalImpactLoss]
      ring
    rw [hId]
    calc
      _ ≤ |S⁻¹ - (1 + q / 2 + 3 * q ^ 2 / 8)| + |3 * q ^ 2 / 8 - δ ^ 3 / 8| := abs_add_le _ _
      _ ≤ 5 * q ^ 3 + (3 * q ^ 2 / 8 + δ ^ 3 / 8) := by
        apply add_le_add hTaylor
        have hB := abs_sub (3 * q ^ 2 / 8) (δ ^ 3 / 8)
        exact hB.trans_eq (by rw [abs_of_nonneg (by positivity : 0 ≤ 3 * q ^ 2 / 8),
          abs_of_nonneg (div_nonneg (pow_nonneg hδ.1 3) (by norm_num) : 0 ≤ δ ^ 3 / 8)])
      _ ≤ _ := by linarith only [hCubic,hQsq,pow_nonneg hδ.1 3]

/-- The normalization by the square of the turning-radius gap tends to the
strictly positive coefficient used to change logarithmic variables.
Math Workspace anchor: h-a03de0ba2c87d110 -/
theorem schwarzschild_critical_impact_normalized_limit :
    Tendsto (fun δ => schwarzschildCriticalImpactExcess δ / δ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (3 / 8)) := by
  let S := fun δ => Real.sqrt (1 - schwarzschildCriticalImpactLoss δ)
  let f := fun δ : ℝ => (3 / 4 - δ / 4) / (S δ * (1 + S δ))
  have hS : Continuous S := by
    unfold S schwarzschildCriticalImpactLoss
    fun_prop
  have hS0 : S 0 = 1 := by norm_num [S,schwarzschildCriticalImpactLoss]
  have hf0 : f 0 = 3 / 8 := by norm_num [f,hS0]
  have hC : ContinuousAt f 0 := by
    have hTop : Continuous (fun δ : ℝ => 3 / 4 - δ / 4) := by fun_prop
    exact hTop.continuousAt.div (hS.continuousAt.mul (continuousAt_const.add hS.continuousAt))
      (by norm_num [hS0])
  have hLim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (3 / 8)) := by
    rw [← hf0]
    exact hC.tendsto.mono_left nhdsWithin_le_nhds
  apply hLim.congr'
  have hNearby : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hNearby] with δ hδ hδ'
  have hPos : 0 < δ := hδ
  rw [(schwarzschild_critical_impact_excess_bound ⟨hPos.le,hδ'.le⟩).1]
  change f δ = _
  have hSPos : 0 < S δ := Real.sqrt_pos.mpr (by
    have hq := (critical_gap_loss_le ⟨hPos.le,hδ'.le⟩).2.2
    linarith only [hq,hδ'])
  change (3 / 4 - δ / 4) / (S δ * (1 + S δ)) =
    (schwarzschildCriticalImpactLoss δ / (S δ * (1 + S δ))) / δ ^ 2
  field_simp [hPos.ne',hSPos.ne',show 1 + S δ ≠ 0 by positivity]
  unfold schwarzschildCriticalImpactLoss
  ring

end

end MathLibrary.MathematicalRelativity
