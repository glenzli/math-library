import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarRadialGraphPolarIntegral
import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarPolarFrame
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

open Function MathLibrary.Analysis MeasureTheory Metric Set
open scoped InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Circle" => sphere (0 : Plane) 1
local notation "γ" => unit_circle_parametrization
local notation "τ" => fun t => planarQuarterTurn (γ t)

set_option maxHeartbeats 750000 in
/-- Gauss--Green for a positive smooth planar radial graph. In fixed polar coordinates,
the angular contribution cancels on one full turn. -/
theorem planar_radial_graph_integral_divergence {ρ : Plane → ℝ} (hρ : Continuous ρ)
    (hpos : ∀ θ : Circle, 0 < ρ θ.val) {M : ℝ} (hM : ∀ θ : Circle, ρ θ.val ≤ M)
    {b b' : ℝ → ℝ} (hRadius : ∀ t, b t = ρ (γ t)) (hb : ∀ t, HasDerivAt b (b' t) t)
    (hb' : Continuous b') (hbEnd : b (2 * Real.pi) = b 0)
    {F : Plane → Plane} (hF : ContDiff ℝ 1 F) :
    (∫ x in radial_graph_domain (fun θ : Circle => ρ θ.val), bvEuclideanDivergence F x) =
      ∫ t in 0..(2 * Real.pi), ⟪F (b t • γ t), planarRadialFluxVector (γ t) (b t) (b' t)⟫_ℝ := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  have hbC : Continuous b := continuous_iff_continuousAt.mpr fun t => (hb t).continuousAt
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (planar_polar_gamma_deriv t).continuousAt
  have hτ : Continuous τ := continuous_iff_continuousAt.mpr fun t => (planar_polar_tangent_deriv t).continuousAt
  let x (u t : ℝ) : Plane := (u * b t) • γ t
  let A (u t : ℝ) := fderiv ℝ F (x u t)
  let n (u t : ℝ) := ⟪F (x u t), γ t⟫_ℝ
  let w (u t : ℝ) := ⟪F (x u t), τ t⟫_ℝ
  let P (u t : ℝ) := u * (b t * n u t - b' t * w u t)
  let Q (u t : ℝ) := b t * w u t
  let L (_ t : ℝ) : Plane := b t • γ t
  let U (u t : ℝ) : Plane := (u * b t) • τ t + (u * b' t) • γ t
  let dp (u t : ℝ) := (b t * n u t - b' t * w u t) +
    u * (b t * ⟪A u t (L u t), γ t⟫_ℝ - b' t * ⟪A u t (L u t), τ t⟫_ℝ)
  let dq (u t : ℝ) := b' t * w u t + b t * (-n u t + ⟪A u t (U u t), τ t⟫_ℝ)
  have hxC : Continuous (uncurry x) := by
    change Continuous (fun p : ℝ × ℝ => (p.1 * b p.2) • γ p.2)
    exact (continuous_fst.mul (hbC.comp continuous_snd)).smul (hγ.comp continuous_snd)
  have hAC : Continuous (uncurry A) := (hF.continuous_fderiv one_ne_zero).comp hxC
  have hLC : Continuous (uncurry L) := (hbC.comp continuous_snd).smul (hγ.comp continuous_snd)
  have hUC : Continuous (uncurry U) :=
    ((continuous_fst.mul (hbC.comp continuous_snd)).smul (hτ.comp continuous_snd)).add
      ((continuous_fst.mul (hb'.comp continuous_snd)).smul (hγ.comp continuous_snd))
  have hnC : Continuous (uncurry n) := (hF.continuous.comp hxC).inner (hγ.comp continuous_snd)
  have hwC : Continuous (uncurry w) := (hF.continuous.comp hxC).inner (hτ.comp continuous_snd)
  have hdpC : Continuous (uncurry dp) :=
    (((hbC.comp continuous_snd).mul hnC).sub ((hb'.comp continuous_snd).mul hwC)).add
      (continuous_fst.mul (((hbC.comp continuous_snd).mul ((hAC.clm_apply hLC).inner (hγ.comp continuous_snd))).sub
        ((hb'.comp continuous_snd).mul ((hAC.clm_apply hLC).inner (hτ.comp continuous_snd)))))
  have hdqC : Continuous (uncurry dq) :=
    ((hb'.comp continuous_snd).mul hwC).add ((hbC.comp continuous_snd).mul
      (hnC.neg.add ((hAC.clm_apply hUC).inner (hτ.comp continuous_snd))))
  have hPD (u t : ℝ) : HasDerivAt (fun v => P v t) (dp u t) u := by
    have hline : HasDerivAt (fun v => x v t) (L u t) u := by
      simpa [x, L] using ((hasDerivAt_id u).mul_const (b t)).smul_const (γ t)
    have hv := (hF.differentiable_one (x u t)).hasFDerivAt.comp_hasDerivAt u hline
    have hnD := hv.inner ℝ (hasDerivAt_const u (γ t))
    have hwD := hv.inner ℝ (hasDerivAt_const u (τ t))
    simpa [P, dp, n, w, A] using
      (hasDerivAt_id u).mul ((hnD.const_mul (b t)).sub (hwD.const_mul (b' t)))
  have hQD (u t : ℝ) : HasDerivAt (Q u) (dq u t) t := by
    have hline : HasDerivAt (x u) (U u t) t := by
      simpa [x, U, Pi.smul_apply] using ((hb t).const_mul u).smul (planar_polar_gamma_deriv t)
    have hv := (hF.differentiable_one (x u t)).hasFDerivAt.comp_hasDerivAt t hline
    have hwD := hv.inner ℝ (planar_polar_tangent_deriv t)
    simpa [Q, dq, n, w, A] using (hb t).mul hwD
  have hPiola (u t : ℝ) : u * b t ^ 2 * bvEuclideanDivergence F (x u t) = dp u t + dq u t := by
    have hn : ‖γ t‖ = 1 := norm_planeUnitDirection t
    change u * b t ^ 2 * LinearMap.trace ℝ Plane (A u t).toLinearMap = _
    rw [← planar_quarter_turn_trace hn]
    simp only [dp, dq, L, U, map_add, map_smul, real_inner_smul_left, inner_add_left]
    ring
  have huFTC (t : ℝ) : (∫ u in 0..1, dp u t) = b t * n 1 t - b' t * w 1 t := by
    have hLine : Continuous (fun u : ℝ => (u, t)) := continuous_id.prodMk continuous_const
    have hDP : Continuous (fun u => dp u t) := by
      simpa only [Function.comp_def, Function.uncurry] using hdpC.comp hLine
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => P u t)
      (f' := fun u => dp u t) (fun u _ => hPD u t) (hDP.intervalIntegrable 0 1)
    simpa [P] using h
  have htFTC (u : ℝ) : (∫ t in 0..T, dq u t) = 0 := by
    have hLine : Continuous (fun t : ℝ => (u, t)) := continuous_const.prodMk continuous_id
    have hDQ : Continuous (dq u) := by
      simpa only [Function.comp_def, Function.uncurry] using hdqC.comp hLine
    have hγEnd : γ T = γ 0 := by simpa [T] using unitCircle_add_two_pi 0
    have hEnd : Q u T = Q u 0 := by
      simp only [Q, w, x, T, hbEnd, show (γ (2 * Real.pi)) = γ 0 from hγEnd]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Q u) (f' := dq u)
      (fun t _ => hQD u t) (hDQ.intervalIntegrable 0 T), hEnd, sub_self]
  have hDiv : Continuous (bvEuclideanDivergence F) := by
    simp only [funext (bv_euclidean_divergence_eq_sum F)]
    exact continuous_finset_sum _ fun i _ => continuous_const.inner
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hChange (t : ℝ) : (∫ s in 0..(ρ (γ t)), s * bvEuclideanDivergence F (s • γ t)) =
      ∫ u in 0..1, dp u t + dq u t := by
    rw [← hRadius t]
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun s : ℝ => s * bvEuclideanDivergence F (s • γ t)) (b t)
    simp only [smul_eq_mul, mul_zero, mul_one] at h
    rw [← h, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    change b t * (b t * u * bvEuclideanDivergence F ((b t * u) • γ t)) = dp u t + dq u t
    rw [← hPiola u t]
    dsimp only [x]
    rw [mul_comm (b t) u]
    ring
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have integrable_strip {g : ℝ → ℝ → ℝ} (hg : Continuous (uncurry g)) :
      Integrable (fun p : ℝ × ℝ => g p.2 p.1) (μ.prod ν) := by
    change Integrable _ ((volume : Measure ℝ).restrict (Ioc 0 T) |>.prod (volume.restrict (Ioc 0 1)))
    rw [Measure.prod_restrict]
    exact ((hg.comp continuous_swap).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hpInt := integrable_strip hdpC
  have hqInt := integrable_strip hdqC
  have hPU (t : ℝ) : (∫ u, dp u t ∂ν) = ⟪F (b t • γ t), planarRadialFluxVector (γ t) (b t) (b' t)⟫_ℝ := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), huFTC]
    simp [planarRadialFluxVector, n, w, x, inner_sub_right, real_inner_smul_right]
  have hQT (u : ℝ) : (∫ t, dq u t ∂μ) = 0 := by
    rw [← intervalIntegral.integral_of_le hT.le, htFTC]
  rw [planar_radial_graph_polar_integral hρ hDiv hpos hM]
  change (∫ t in 0..T, ∫ s in 0..(ρ (γ t)), s * bvEuclideanDivergence F (s • γ t)) =
    ∫ t in 0..T, ⟪F (b t • γ t), planarRadialFluxVector (γ t) (b t) (b' t)⟫_ℝ
  simp_rw [hChange, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  change (∫ t, ∫ u, dp u t + dq u t ∂ν ∂μ) = _
  calc
    _ = ∫ p : ℝ × ℝ, (dp p.2 p.1 + dq p.2 p.1) ∂μ.prod ν := (integral_prod _ (hpInt.add hqInt)).symm
    _ = (∫ t, ∫ u, dp u t ∂ν ∂μ) + ∫ u, ∫ t, dq u t ∂μ ∂ν := by
      rw [integral_add hpInt hqInt, integral_prod _ hpInt, integral_prod_symm _ hqInt]
    _ = _ := by simp_rw [hPU, hQT, integral_zero, add_zero]; rfl

end MathLibrary.GeometricMeasureTheory
