import MathLibrary.GeometricMeasureTheory.RectifiablePieceBlowup.RectifiablePieceTestTransport
import Mathlib.Analysis.Normed.Group.Bounded

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

private theorem weighted_test_error_ball {h F L : ℝ → ℝ} (hh : Integrable h)
    (hF : Measurable F) (hL : Measurable L) {t r q M η : ℝ} (hr : 0 < r) (hq : 0 ≤ q)
    (hFB : ∀ s ∈ ball t r, ‖F s‖ ≤ M) (hLB : ∀ s ∈ ball t r, ‖L s‖ ≤ M)
    (hClose : ∀ s ∈ ball t r, ‖F s - L s‖ ≤ η) :
    ‖(∫ s in ball t r, h s * F s) - ∫ s in ball t r, q * L s‖ ≤
      M * (∫ s in ball t r, ‖h s - q‖) + q * η * (2 * r) := by
  have hFinite : (volume : Measure ℝ) (ball t r) ≠ ∞ := by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
  have hFC : IntegrableOn (fun s => M * ‖h s‖) (ball t r) := (hh.norm.const_mul M).integrableOn
  have hFInt : IntegrableOn (fun s => h s * F s) (ball t r) := by
    refine Integrable.mono' hFC (hh.aestronglyMeasurable.restrict.mul hF.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with s hs
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hFB s hs) (norm_nonneg _)
  have hLC : IntegrableOn (fun _ : ℝ => q * M) (ball t r) := integrableOn_const hFinite
  have hLInt : IntegrableOn (fun s => q * L s) (ball t r) := by
    refine Integrable.mono' hLC (measurable_const.mul hL).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with s hs
    rw [norm_mul, Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (hLB s hs) hq
  have hQ : IntegrableOn (fun _ : ℝ => q) (ball t r) := integrableOn_const hFinite
  have hAbs : IntegrableOn (fun s => ‖h s - q‖) (ball t r) := (hh.integrableOn.sub hQ).norm
  have hScaled : IntegrableOn (fun s => M * ‖h s - q‖) (ball t r) := hAbs.const_mul M
  have hEta : IntegrableOn (fun _ : ℝ => q * η) (ball t r) := integrableOn_const hFinite
  have hEst := norm_integral_le_of_norm_le (hScaled.add hEta)
    (f := fun s => h s * F s - q * L s) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with s hs
      calc
        _ = ‖(h s - q) * F s + q * (F s - L s)‖ := by congr 1; ring
        _ ≤ ‖(h s - q) * F s‖ + ‖q * (F s - L s)‖ := norm_add_le _ _
        _ ≤ M * ‖h s - q‖ + q * η := by
          rw [norm_mul, norm_mul, Real.norm_of_nonneg hq, mul_comm M]
          exact add_le_add (mul_le_mul_of_nonneg_left (hFB s hs) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hClose s hs) hq))
  rw [integral_sub hFInt hLInt] at hEst
  simp only [Pi.add_apply] at hEst
  rw [integral_add hScaled hEta, setIntegral_const,
    measureReal_def, Real.volume_ball, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hr.le),
    smul_eq_mul, mul_comm (2 * r) (q * η)] at hEst
  simpa only [integral_const_mul] using hEst

namespace BilipschitzCurvePiece

variable {n : ℕ} {γ : ℝ → 𝔼[n]} {a b : ℝ} {A : Set ℝ}

/-- The original scaled continuous test converges to its integral on the actual tangent line.

Math Workspace anchor: h-6391119fd96900c0
-/
theorem tendsto_test_integral_of_speed_oscillation (P : BilipschitzCurvePiece γ a b A) {t : ℝ}
    (ht : t ∈ A) (htI : t ∈ Ioo a b)
    (hOsc : Tendsto (curveBallAverage (fun s => ‖curvePieceSpeedDensity γ A s - curvePieceSpeedDensity γ A t‖) t)
      (𝓝[>] 0) (𝓝 0)) {φ : 𝔼[n] → ℝ} (hφ : Continuous φ) (hComp : HasCompactSupport φ) :
    Tendsto (fun r : ℝ => (∫ y in γ '' A, φ (r⁻¹ • (y - γ t)) ∂(μH[1] : Measure 𝔼[n])) / r)
      (𝓝[>] 0) (𝓝 (∫ z in (curveTangentLine (deriv γ t) : Set 𝔼[n]), φ z ∂(μH[1] : Measure 𝔼[n]))) := by
  let v := deriv γ t
  let q := ‖v‖
  let h := curvePieceSpeedDensity γ A
  have hq : 0 < q := norm_pos_iff.mpr (P.speed_ne_zero ht htI)
  have hAt : h t = q := indicator_of_mem ht _
  have hOsc' : Tendsto (curveBallAverage (fun s => ‖h s - q‖) t) (𝓝[>] 0) (𝓝 0) := by
    rwa [← hAt]
  have hK : IsCompact (tsupport φ) := hComp
  obtain ⟨R, hR, hSupport⟩ := hK.isBounded.subset_ball_lt 0 (0 : 𝔼[n])
  have hZero (z : 𝔼[n]) (hz : R ≤ ‖z‖) : φ z = 0 := by
    by_contra hn
    exact (not_lt_of_ge hz) (by simpa only [mem_ball, dist_zero_right] using hSupport (subset_closure hn))
  obtain ⟨M₀, hM₀⟩ := hφ.bounded_above_of_compact_support hComp
  let M := max M₀ 1
  have hMpos : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hM (z : 𝔼[n]) : ‖φ z‖ ≤ M := (hM₀ z).trans (le_max_left _ _)
  have hUniform := Metric.uniformContinuous_iff.mp (hComp.uniformContinuous_of_continuous hφ)
  let C := max (R / P.lower) (R / q) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos ((div_nonneg hR.le P.lower_pos.le).trans (le_max_left _ _)) zero_lt_one
  have hmC : R < P.lower * C := (div_lt_iff₀' P.lower_pos).mp ((le_max_left _ _).trans_lt (lt_add_one _))
  have hqC : R < q * C := (div_lt_iff₀' hq).mp ((le_max_right _ _).trans_lt (lt_add_one _))
  let F (r s : ℝ) := φ (r⁻¹ • (P.clippedCurve s - γ t))
  let L (r s : ℝ) := φ (r⁻¹ • ((s - t) • v))
  have hRadius : Tendsto (fun r : ℝ => C * r) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [div_eq_mul_inv, inv_inv, mul_comm] using tendsto_positiveRadius_div (inv_pos.mpr hC)
  have hScaledAverage : Tendsto (fun r => curveBallAverage (fun s => ‖h s - q‖) t (C * r))
      (𝓝[>] 0) (𝓝 0) := hOsc'.comp hRadius
  have hDeriv : HasDerivAt P.clippedCurve v t :=
    (P.differentiable ht htI).hasDerivAt.congr_of_eventuallyEq (P.clippedCurve_eventuallyEq htI)
  have hDifference : Tendsto (fun r : ℝ => ((∫ s : ℝ, h s * F r s) - ∫ s : ℝ, q * L r s) / r)
      (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    let η := ε / (4 * C * q)
    have hη : 0 < η := div_pos hε (by positivity)
    obtain ⟨d, hd, hUniformD⟩ := hUniform η hη
    obtain ⟨δ, hδ, hNear⟩ := Metric.eventually_nhds_iff.mp (hDeriv.isLittleO.bound (div_pos hd (by positivity : 0 < 2 * C)))
    have hSmallR : ∀ᶠ r : ℝ in 𝓝[>] 0, C * r < δ :=
      (tendsto_order.mp (tendsto_nhds_of_tendsto_nhdsWithin hRadius)).2 δ hδ
    have hSmallAverage : ∀ᶠ r : ℝ in 𝓝[>] 0,
        curveBallAverage (fun s => ‖h s - q‖) t (C * r) < ε / (4 * C * M) :=
      (tendsto_order.mp hScaledAverage).2 _ (div_pos hε (by positivity))
    filter_upwards [self_mem_nhdsWithin, hSmallR, hSmallAverage] with r hr hSmall hAverage
    have hr' : 0 < r := hr
    have hCr : 0 < C * r := mul_pos hC hr'
    have hFEx (s : ℝ) (hs : s ∉ ball t (C * r)) : h s * F r s = 0 := by
      by_cases hsA : s ∈ A
      · have hsDist : C * r ≤ dist s t := le_of_not_gt hs
        have hScale : R * r ≤ ‖γ s - γ t‖ := by
          rw [← dist_eq_norm]
          calc
            _ ≤ (P.lower * C) * r := mul_le_mul_of_nonneg_right hmC.le hr'.le
            _ = P.lower * (C * r) := mul_assoc _ _ _
            _ ≤ P.lower * dist s t := mul_le_mul_of_nonneg_left hsDist P.lower_pos.le
            _ ≤ dist (γ s) (γ t) := P.lower_bound hsA ht
        have hOut : R ≤ ‖r⁻¹ • (P.clippedCurve s - γ t)‖ := by
          rw [P.clippedCurve_eq (P.subset_interval hsA), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr')]
          have hMul := mul_le_mul_of_nonneg_left hScale (inv_nonneg.mpr hr'.le)
          have hCancel : r⁻¹ * (R * r) = R := by field_simp
          rwa [hCancel] at hMul
        change h s * φ (r⁻¹ • (P.clippedCurve s - γ t)) = 0
        rw [hZero _ hOut, mul_zero]
      · simp only [h, curvePieceSpeedDensity, indicator_of_notMem hsA, zero_mul]
    have hLEx (s : ℝ) (hs : s ∉ ball t (C * r)) : q * L r s = 0 := by
      have hsDist : C * r ≤ dist s t := le_of_not_gt hs
      have hScale : R * r ≤ q * dist s t :=
        (mul_le_mul_of_nonneg_right hqC.le hr'.le).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsDist hq.le)
      have hOut : R ≤ ‖r⁻¹ • ((s - t) • v)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs r⁻¹, abs_of_pos (inv_pos.mpr hr'), ← dist_eq_norm s t,
          mul_comm (dist s t) q]
        have hMul := mul_le_mul_of_nonneg_left hScale (inv_nonneg.mpr hr'.le)
        have hCancel : r⁻¹ * (R * r) = R := by field_simp
        rwa [hCancel] at hMul
      change q * φ (r⁻¹ • ((s - t) • v)) = 0
      rw [hZero _ hOut, mul_zero]
    have hLocal (s : ℝ) (hs : s ∈ ball t (C * r)) : ‖F r s - L r s‖ ≤ η := by
      have hApprox : ‖P.clippedCurve s - γ t - (s - t) • v‖ ≤ (d / (2 * C)) * dist s t := by
        simpa only [v, P.clippedCurve_eq (P.subset_interval ht), dist_eq_norm] using
          hNear ((mem_ball.mp hs).trans hSmall)
      have hDist : dist (r⁻¹ • (P.clippedCurve s - γ t)) (r⁻¹ • ((s - t) • v)) < d := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr')]
        calc
          _ ≤ r⁻¹ * ((d / (2 * C)) * (C * r)) :=
            mul_le_mul_of_nonneg_left (hApprox.trans <|
              mul_le_mul_of_nonneg_left (mem_ball.mp hs).le (by positivity)) (inv_nonneg.mpr hr'.le)
          _ = d / 2 := by field_simp
          _ < d := by linarith
      exact (by simpa only [F, L, dist_eq_norm] using (hUniformD hDist).le)
    have hClipMeas := P.lipschitz_clippedCurve.continuous.measurable
    have hFB : Measurable (F r) := hφ.measurable.comp (by fun_prop : Measurable (fun s : ℝ => r⁻¹ • (P.clippedCurve s - γ t)))
    have hLB : Measurable (L r) := hφ.measurable.comp (by fun_prop : Measurable (fun s : ℝ => r⁻¹ • ((s - t) • v)))
    have hCmp := weighted_test_error_ball P.integrable_speedDensity hFB hLB hCr hq.le
      (fun s _ => hM _) (fun s _ => hM _) hLocal
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hFEx,
      setIntegral_eq_integral_of_forall_compl_eq_zero hLEx] at hCmp
    rw [dist_zero_right, norm_div, Real.norm_of_nonneg hr'.le]
    have hCancelAverage : M * (∫ s in ball t (C * r), ‖h s - q‖) + q * η * (2 * (C * r)) =
        (M * (2 * C) * curveBallAverage (fun s => ‖h s - q‖) t (C * r) + (2 * C * q) * η) * r := by
      unfold curveBallAverage
      field_simp
    have hError : ‖(∫ s, h s * F r s) - ∫ s, q * L r s‖ / r ≤
        M * (2 * C) * curveBallAverage (fun s => ‖h s - q‖) t (C * r) + (2 * C * q) * η :=
      (div_le_iff₀ hr').mpr (hCmp.trans_eq hCancelAverage)
    have hAverage' := (lt_div_iff₀ (show 0 < 4 * C * M by positivity)).mp hAverage
    have hηExact : (2 * C * q) * η = ε / 2 := by dsimp only [η]; field_simp; ring
    refine hError.trans_lt ?_
    rw [hηExact]
    linarith only [hAverage']
  have hLinear : Tendsto (fun r : ℝ => (∫ s : ℝ, q * L r s) / r) (𝓝[>] 0)
      (𝓝 (∫ z in (curveTangentLine (deriv γ t) : Set 𝔼[n]), φ z ∂(μH[1] : Measure 𝔼[n]))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (curveTangentLine_integral_eq_linearized (P.speed_ne_zero ht htI) hφ t hr).symm
  have hEq : ((fun r : ℝ => ((∫ s : ℝ, h s * F r s) - ∫ s : ℝ, q * L r s) / r) +
        fun r : ℝ => (∫ s : ℝ, q * L r s) / r) =ᶠ[𝓝[>] 0]
      (fun r : ℝ => (∫ y in γ '' A, φ (r⁻¹ • (y - γ t)) ∂(μH[1] : Measure 𝔼[n])) / r) := by
    refine Eventually.of_forall fun r => ?_
    change ((∫ s, h s * F r s) - ∫ s, q * L r s) / r + (∫ s, q * L r s) / r =
      (∫ y in γ '' A, φ (r⁻¹ • (y - γ t)) ∂(μH[1] : Measure 𝔼[n])) / r
    have hTest : Continuous (fun y : 𝔼[n] => φ (r⁻¹ • (y - γ t))) :=
      hφ.comp (by fun_prop : Continuous (fun y : 𝔼[n] => r⁻¹ • (y - γ t)))
    rw [P.integral_image_eq_speedDensity hTest]
    change ((∫ s, h s * F r s) - ∫ s, q * L r s) / r + (∫ s, q * L r s) / r = (∫ s, h s * F r s) / r
    rw [sub_div, sub_add_cancel]
  simpa only [zero_add] using (hDifference.add hLinear).congr' hEq

end BilipschitzCurvePiece

end MathLibrary.GeometricMeasureTheory
