import MathLibrary.Analysis.SharpC11.EndpointSlopeEnvelopeIntegrals
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.MetricSpace.Lipschitz

namespace MathLibrary.Analysis

open Filter MeasureTheory Set intervalIntegral
open scoped NNReal Topology

private theorem lipschitzWith_affine_real {M : ℝ≥0} {c k : ℝ} (hk : |k| ≤ (M : ℝ)) :
    LipschitzWith M (fun t : ℝ => c + k * t) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  calc
    dist (c + k * s) (c + k * t) = |k| * dist s t := by
      rw [Real.dist_eq, Real.dist_eq s t, show c + k * s - (c + k * t) = k * (s - t) by ring,
        abs_mul]
    _ ≤ (M : ℝ) * dist s t := mul_le_mul_of_nonneg_right hk dist_nonneg

/-- Both endpoint envelopes have the same global Lipschitz constant as their affine pieces. -/
theorem endpointSlopeEnvelope_lipschitz (M : ℝ≥0) (ℓ u v : ℝ) :
    LipschitzWith M (endpointSlopeLower (M : ℝ) ℓ u v) ∧
      LipschitzWith M (endpointSlopeUpper (M : ℝ) ℓ u v) := by
  have hPlus (a : ℝ) : LipschitzWith M (fun t : ℝ => a + (M : ℝ) * t) :=
    lipschitzWith_affine_real (abs_of_nonneg M.coe_nonneg).le
  have hMinus (a : ℝ) : LipschitzWith M (fun t : ℝ => a + (-(M : ℝ)) * t) :=
    lipschitzWith_affine_real (by rw [abs_neg, abs_of_nonneg M.coe_nonneg])
  have hLower : endpointSlopeLower (M : ℝ) ℓ u v =
      fun t => max (u + (-(M : ℝ)) * t) ((v - (M : ℝ) * ℓ) + (M : ℝ) * t) := by
    funext t
    rw [endpointSlopeLower]
    congr 1 <;> ring
  have hUpper : endpointSlopeUpper (M : ℝ) ℓ u v =
      fun t => min (u + (M : ℝ) * t) ((v + (M : ℝ) * ℓ) + (-(M : ℝ)) * t) := by
    funext t
    rw [endpointSlopeUpper]
    congr 1
    ring
  rw [hLower, hUpper]
  exact ⟨by simpa only [max_self] using (hMinus u).max (hPlus (v - (M : ℝ) * ℓ)),
    by simpa only [max_self] using (hPlus u).min (hMinus (v + (M : ℝ) * ℓ))⟩

/-- The lower and upper envelopes both take the prescribed endpoint slopes. -/
theorem endpointSlopeEnvelope_endpoints {M ℓ u v : ℝ} (hSlope : |v - u| ≤ M * ℓ) :
    endpointSlopeLower M ℓ u v 0 = u ∧ endpointSlopeLower M ℓ u v ℓ = v ∧
      endpointSlopeUpper M ℓ u v 0 = u ∧ endpointSlopeUpper M ℓ u v ℓ = v := by
  obtain ⟨hLeft, hRight⟩ := abs_le.mp hSlope
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [endpointSlopeLower, mul_zero, sub_zero]
    exact max_eq_left (by linarith only [hRight])
  · simp only [endpointSlopeLower, sub_self, mul_zero, sub_zero]
    exact max_eq_right (by linarith only [hLeft])
  · simp only [endpointSlopeUpper, mul_zero, add_zero, sub_zero]
    exact min_eq_left (by linarith only [hLeft])
  · simp only [endpointSlopeUpper, sub_self, mul_zero, add_zero]
    exact min_eq_right (by linarith only [hRight])

/-- On the interval the two feasible slope envelopes are pointwise ordered. -/
theorem endpointSlopeLower_le_upper {M : ℝ≥0} {ℓ u v t : ℝ}
    (hSlope : |v - u| ≤ (M : ℝ) * ℓ) (ht : t ∈ Icc 0 ℓ) :
    endpointSlopeLower (M : ℝ) ℓ u v t ≤ endpointSlopeUpper (M : ℝ) ℓ u v t := by
  obtain ⟨hLeft, hRight⟩ := abs_le.mp hSlope
  have hFirst := mul_nonneg M.coe_nonneg ht.1
  have hSecond := mul_nonneg M.coe_nonneg (sub_nonneg.mpr ht.2)
  rw [endpointSlopeLower, endpointSlopeUpper]
  exact max_le
    (le_min (by linarith only [hFirst]) (by linarith only [hLeft]))
    (le_min (by linarith only [hRight]) (by linarith only [hSecond]))

/-- Any Lipschitz slope matching both endpoints lies within the two envelopes. -/
theorem endpointSlope_bounds_of_lipschitzOn {M : ℝ≥0} {ℓ u v : ℝ} {g : ℝ → ℝ}
    (hg : LipschitzOnWith M g (Icc 0 ℓ)) (h0 : g 0 = u) (hℓ : g ℓ = v)
    {t : ℝ} (ht : t ∈ Icc 0 ℓ) :
    endpointSlopeLower (M : ℝ) ℓ u v t ≤ g t ∧
      g t ≤ endpointSlopeUpper (M : ℝ) ℓ u v t := by
  have hLength : 0 ≤ ℓ := ht.1.trans ht.2
  have hLeft : |g t - u| ≤ (M : ℝ) * t := by
    simpa only [Real.dist_eq, h0, sub_zero, abs_of_nonneg ht.1] using
      hg.dist_le_mul t ht 0 ⟨le_rfl, hLength⟩
  have hRight : |g t - v| ≤ (M : ℝ) * (ℓ - t) := by
    simpa only [Real.dist_eq, hℓ, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] using
      hg.dist_le_mul t ht ℓ ⟨hLength, le_rfl⟩
  obtain ⟨hll, hlu⟩ := abs_le.mp hLeft
  obtain ⟨hrl, hru⟩ := abs_le.mp hRight
  exact ⟨max_le (by linarith only [hll]) (by linarith only [hrl]),
    le_min (by linarith only [hlu]) (by linarith only [hru])⟩

private theorem exists_endpointSlope_of_integral_bounds {M : ℝ≥0} {ℓ u v D : ℝ}
    (hSlope : |v - u| ≤ (M : ℝ) * ℓ)
    (hLow : (∫ t in 0..ℓ, endpointSlopeLower (M : ℝ) ℓ u v t) ≤ D)
    (hUp : D ≤ ∫ t in 0..ℓ, endpointSlopeUpper (M : ℝ) ℓ u v t) :
    ∃ g : ℝ → ℝ, LipschitzWith M g ∧ g 0 = u ∧ g ℓ = v ∧ (∫ t in 0..ℓ, g t) = D := by
  let L := endpointSlopeLower (M : ℝ) ℓ u v
  let U := endpointSlopeUpper (M : ℝ) ℓ u v
  let A := ∫ t in 0..ℓ, L t
  let B := ∫ t in 0..ℓ, U t
  have hLow' : A ≤ D := hLow
  have hUp' : D ≤ B := hUp
  have hMix : ∃ θ ∈ Icc (0 : ℝ) 1, (1 - θ) * A + θ * B = D := by
    by_cases hSame : A = B
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      have hSameD : A = D := le_antisymm hLow' (hUp'.trans_eq hSame.symm)
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using hSameD
    · have hDen : 0 < B - A := sub_pos.mpr (lt_of_le_of_ne (hLow'.trans hUp') hSame)
      let θ := (D - A) / (B - A)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hLow') hDen.le
      have hθ1 : θ ≤ 1 := (div_le_one hDen).mpr (sub_le_sub_right hUp' A)
      have hMul : θ * (B - A) = D - A := div_mul_cancel₀ _ hDen.ne'
      exact ⟨θ, ⟨hθ0, hθ1⟩, by linarith only [hMul]⟩
  obtain ⟨θ, hθ, hArea⟩ := hMix
  obtain ⟨hLipL, hLipU⟩ := endpointSlopeEnvelope_lipschitz M ℓ u v
  obtain ⟨hL0, hLℓ, hU0, hUℓ⟩ := endpointSlopeEnvelope_endpoints hSlope
  let g (t : ℝ) := (1 - θ) * L t + θ * U t
  have hLip : LipschitzWith M g := by
    apply LipschitzWith.of_le_add_mul M
    intro x y
    calc
      g x ≤ (1 - θ) * (L y + (M : ℝ) * dist x y) + θ * (U y + (M : ℝ) * dist x y) :=
        add_le_add (mul_le_mul_of_nonneg_left (hLipL.le_add_mul x y) (sub_nonneg.mpr hθ.2))
          (mul_le_mul_of_nonneg_left (hLipU.le_add_mul x y) hθ.1)
      _ = g y + (M : ℝ) * dist x y := by dsimp only [g]; ring
  refine ⟨g, hLip, ?_, ?_, ?_⟩
  · change (1 - θ) * endpointSlopeLower (M : ℝ) ℓ u v 0 +
      θ * endpointSlopeUpper (M : ℝ) ℓ u v 0 = u
    rw [hL0, hU0]
    ring
  · change (1 - θ) * endpointSlopeLower (M : ℝ) ℓ u v ℓ +
      θ * endpointSlopeUpper (M : ℝ) ℓ u v ℓ = v
    rw [hLℓ, hUℓ]
    ring
  · change (∫ t in 0..ℓ, (1 - θ) * L t + θ * U t) = D
    have hIntL : IntervalIntegrable (fun t : ℝ => (1 - θ) * L t) volume 0 ℓ :=
      (continuous_const.mul hLipL.continuous).intervalIntegrable _ _
    have hIntU : IntervalIntegrable (fun t : ℝ => θ * U t) volume 0 ℓ :=
      (continuous_const.mul hLipU.continuous).intervalIntegrable _ _
    rw [integral_add hIntL hIntU, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    exact hArea

/-- The two endpoint inequalities produce a globally continuously differentiable
function whose actual derivative is globally Lipschitz with the prescribed bound. -/
theorem exists_endpoint_c11_of_bounds_global {M : ℝ≥0} {ℓ a b u v : ℝ} (hM : 0 < M)
    (hSlope : |v - u| ≤ (M : ℝ) * ℓ)
    (hResidual : |b - a - ℓ * (u + v) / 2| ≤
      (M : ℝ) * ℓ ^ 2 / 4 - (v - u) ^ 2 / (4 * (M : ℝ))) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ LipschitzWith M (deriv F) ∧
      F 0 = a ∧ F ℓ = b ∧ deriv F 0 = u ∧ deriv F ℓ = v := by
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  obtain ⟨hLow, hUp⟩ := endpointSlopeEnvelope_integrals hMR hSlope
  obtain ⟨hR0, hR1⟩ := abs_le.mp hResidual
  have hLeft : (∫ t in 0..ℓ, endpointSlopeLower (M : ℝ) ℓ u v t) ≤ b - a := by
    rw [hLow]
    linarith only [hR0]
  have hRight : b - a ≤ ∫ t in 0..ℓ, endpointSlopeUpper (M : ℝ) ℓ u v t := by
    rw [hUp]
    linarith only [hR1]
  obtain ⟨g, hLip, h0, hℓ, hArea⟩ := exists_endpointSlope_of_integral_bounds hSlope hLeft hRight
  let F (t : ℝ) := a + ∫ x in 0..t, g x
  have hDeriv (t : ℝ) : HasDerivAt F (g t) t :=
    (integral_hasDerivAt_right (hLip.continuous.intervalIntegrable 0 t)
      (hLip.continuous.stronglyMeasurableAtFilter volume (𝓝 t)) hLip.continuous.continuousAt).const_add a
  have hDerivative : deriv F = g := deriv_eq hDeriv
  have hSmooth : ContDiff ℝ 1 F :=
    contDiff_one_iff_deriv.mpr ⟨fun t => (hDeriv t).differentiableAt, hDerivative.symm ▸ hLip.continuous⟩
  refine ⟨F, hSmooth, hDerivative.symm ▸ hLip, by simp [F], ?_, ?_, ?_⟩
  · change a + (∫ t in 0..ℓ, g t) = b
    rw [hArea]
    ring
  · rw [hDerivative, h0]
  · rw [hDerivative, hℓ]

/-- The exact feasibility criterion for the two prescribed values and slopes
on a closed interval of positive length. -/
theorem endpoint_c11_iff {M : ℝ≥0} {ℓ a b u v : ℝ} (hℓ : 0 < ℓ) (hM : 0 < M) :
    (∃ F : ℝ → ℝ,
      ContDiffOn ℝ 1 F (Icc 0 ℓ) ∧ LipschitzOnWith M (derivWithin F (Icc 0 ℓ)) (Icc 0 ℓ) ∧
      F 0 = a ∧ F ℓ = b ∧ derivWithin F (Icc 0 ℓ) 0 = u ∧ derivWithin F (Icc 0 ℓ) ℓ = v) ↔
    |v - u| ≤ (M : ℝ) * ℓ ∧
      |b - a - ℓ * (u + v) / 2| ≤ (M : ℝ) * ℓ ^ 2 / 4 - (v - u) ^ 2 / (4 * (M : ℝ)) := by
  have hBegin : (0 : ℝ) ∈ Icc 0 ℓ := ⟨le_rfl, hℓ.le⟩
  have hEnd : ℓ ∈ Icc 0 ℓ := ⟨hℓ.le, le_rfl⟩
  constructor
  · rintro ⟨F, hSmooth, hLip, hF0, hFℓ, hD0, hDℓ⟩
    let g := derivWithin F (Icc 0 ℓ)
    have hSlope : |v - u| ≤ (M : ℝ) * ℓ := by
      simpa only [Real.dist_eq, hD0, hDℓ, sub_zero, abs_of_nonneg hℓ.le] using
        hLip.dist_le_mul ℓ hEnd 0 hBegin
    have hInt : IntervalIntegrable g volume 0 ℓ :=
      hLip.continuousOn.intervalIntegrable_of_Icc hℓ.le
    have hAt (t : ℝ) (ht : t ∈ Ioo 0 ℓ) : HasDerivAt F (g t) t :=
      ((hSmooth.differentiableOn_one t (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have hFTC := integral_eq_sub_of_hasDerivAt_of_le hℓ.le hSmooth.continuousOn hAt hInt
    obtain ⟨hLipL, hLipU⟩ := endpointSlopeEnvelope_lipschitz M ℓ u v
    have hLow := integral_mono_on hℓ.le (hLipL.continuous.intervalIntegrable _ _) hInt
      (fun t ht => (endpointSlope_bounds_of_lipschitzOn hLip hD0 hDℓ ht).1)
    have hUp := integral_mono_on hℓ.le hInt (hLipU.continuous.intervalIntegrable _ _)
      (fun t ht => (endpointSlope_bounds_of_lipschitzOn hLip hD0 hDℓ ht).2)
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    obtain ⟨hFormulaL, hFormulaU⟩ := endpointSlopeEnvelope_integrals hMR hSlope
    rw [hFormulaL, hFTC, hFℓ, hF0] at hLow
    rw [hFormulaU, hFTC, hFℓ, hF0] at hUp
    exact ⟨hSlope, abs_le.mpr ⟨by linarith only [hLow], by linarith only [hUp]⟩⟩
  · rintro ⟨hSlope, hResidual⟩
    obtain ⟨F, hSmooth, hLip, hF0, hFℓ, hD0, hDℓ⟩ :=
      exists_endpoint_c11_of_bounds_global hM hSlope hResidual
    have hWithin {t : ℝ} (ht : t ∈ Icc 0 ℓ) : derivWithin F (Icc 0 ℓ) t = deriv F t :=
      ((hSmooth.differentiable_one t).hasDerivAt.hasDerivWithinAt).derivWithin
        (uniqueDiffOn_Icc hℓ t ht)
    refine ⟨F, hSmooth.contDiffOn, LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_),
      hF0, hFℓ, (hWithin hBegin).trans hD0, (hWithin hEnd).trans hDℓ⟩
    rw [hWithin hx, hWithin hy]
    exact hLip.dist_le_mul x y

end MathLibrary.Analysis
