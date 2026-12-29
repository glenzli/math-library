import MathLibrary.GeometricMeasureTheory.NestedDisksVariation.PlanarDiskPolarIntegral
import MathLibrary.GeometricMeasureTheory.FractionalEuclideanPerimeter.BVVectorTestPerimeter
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

open Function MathLibrary.Analysis MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "γ" => unit_circle_parametrization

private def circleTangent (t : ℝ) : Plane := WithLp.toLp 2 ![-Real.sin t, Real.cos t]

private theorem circle_tangent_derivative (t : ℝ) :
    HasDerivAt circleTangent (-γ t) t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap
  have h : HasDerivAt (fun s => (![ -Real.sin s, Real.cos s] : Fin 2 → ℝ))
      ![-Real.cos t, -Real.sin t] t := by
    apply hasDerivAt_pi.2
    intro i
    fin_cases i
    · exact (Real.hasDerivAt_sin t).neg
    · exact Real.hasDerivAt_cos t
  convert e.hasFDerivAt.comp_hasDerivAt t h using 1
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private theorem circle_gamma_continuous : Continuous γ :=
  continuous_iff_continuousAt.mpr fun t => (threeHalfCircle_hasDerivAt t).continuousAt

private theorem circle_tangent_continuous : Continuous circleTangent :=
  continuous_iff_continuousAt.mpr fun t => (circle_tangent_derivative t).continuousAt

private theorem inner_coordinates (u v : Plane) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  change dotProduct v.ofLp (star u.ofLp) = _
  rw [dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- Both unit vectors in the rotating frame must contribute to the same trace. -/
private theorem circle_rotating_trace (A : Plane →L[ℝ] Plane) (t : ℝ) :
    ⟪A (γ t), γ t⟫_ℝ + ⟪A (circleTangent t), circleTangent t⟫_ℝ =
      ∑ i : Fin 2, ⟪EuclideanSpace.basisFun (Fin 2) ℝ i,
        A (EuclideanSpace.basisFun (Fin 2) ℝ i)⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hγ : γ t = Real.cos t • e 0 + Real.sin t • e 1 := by
    apply PiLp.ext
    intro i
    fin_cases i <;>
      change (γ t) _ = _ <;>
      simp [e, EuclideanSpace.basisFun_apply, show (γ t) 0 = Real.cos t from rfl,
        show (γ t) 1 = Real.sin t from rfl]
  have hτ : circleTangent t = -Real.sin t • e 0 + Real.cos t • e 1 := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [circleTangent, e, EuclideanSpace.basisFun_apply]
  have hγ0 : γ t 0 = Real.cos t := rfl
  have hγ1 : γ t 1 = Real.sin t := rfl
  have hτ0 : circleTangent t 0 = -Real.sin t := rfl
  have hτ1 : circleTangent t 1 = Real.cos t := rfl
  rw [Fin.sum_univ_two]
  change _ = ⟪e 0, A (e 0)⟫_ℝ + ⟪e 1, A (e 1)⟫_ℝ
  rw [inner_coordinates, inner_coordinates, inner_coordinates, inner_coordinates]
  change (A (γ t)) 0 * γ t 0 + (A (γ t)) 1 * γ t 1 +
    ((A (circleTangent t)) 0 * circleTangent t 0 + (A (circleTangent t)) 1 * circleTangent t 1) = _
  rw [hγ0, hγ1, hτ0, hτ1, hγ, hτ]
  have h00 : e 0 0 = 1 := by simp [e, EuclideanSpace.basisFun_apply]
  have h01 : e 0 1 = 0 := by simp [e, EuclideanSpace.basisFun_apply]
  have h10 : e 1 0 = 0 := by simp [e, EuclideanSpace.basisFun_apply]
  have h11 : e 1 1 = 1 := by simp [e, EuclideanSpace.basisFun_apply]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h00, h01, h10, h11,
    zero_mul, one_mul, zero_add, add_zero]
  linear_combination
    ((A (e 0)) 0 + (A (e 1)) 1) * Real.sin_sq_add_cos_sq t

set_option maxHeartbeats 650000 in
/-- Planar Gauss--Green on the actual open disk, with the signed normal flux
integrated over the full turn of the genuine parametrized boundary. -/
theorem planar_disk_integral_divergence {R : ℝ} (hR : 0 < R)
    {F : Plane → Plane} (hF : ContDiff ℝ 1 F) :
    (∫ x in ball (0 : Plane) R, bvEuclideanDivergence F x) =
      R * ∫ t in 0..(2 * Real.pi), ⟪F (R • γ t), γ t⟫_ℝ := by
  let T : ℝ := 2 * Real.pi
  have hT : 0 < T := by dsimp [T]; positivity
  let normal (s t : ℝ) := ⟪F (s • γ t), γ t⟫_ℝ
  let normalPrimitive (s t : ℝ) := s * normal s t
  let tangentPrimitive (s t : ℝ) := ⟪F (s • γ t), circleTangent t⟫_ℝ
  let A (s t : ℝ) := fderiv ℝ F (s • γ t)
  let D₁ (s t : ℝ) := normal s t + s * ⟪A s t (γ t), γ t⟫_ℝ
  let D₂ (s t : ℝ) := -normal s t + s * ⟪A s t (circleTangent t), circleTangent t⟫_ℝ
  have hA : Continuous (uncurry A) := by
    change Continuous (fun p : ℝ × ℝ => fderiv ℝ F (p.1 • γ p.2))
    exact (hF.continuous_fderiv one_ne_zero).comp (continuous_fst.smul (circle_gamma_continuous.comp continuous_snd))
  have hNormal : Continuous (uncurry normal) := by
    change Continuous (fun p : ℝ × ℝ => ⟪F (p.1 • γ p.2), γ p.2⟫_ℝ)
    exact (hF.continuous.comp (continuous_fst.smul (circle_gamma_continuous.comp continuous_snd))).inner
      (circle_gamma_continuous.comp continuous_snd)
  have hD₁ : Continuous (uncurry D₁) := by
    change Continuous (fun p : ℝ × ℝ => normal p.1 p.2 + p.1 * ⟪A p.1 p.2 (γ p.2), γ p.2⟫_ℝ)
    exact hNormal.add (continuous_fst.mul ((hA.clm_apply (circle_gamma_continuous.comp continuous_snd)).inner
      (circle_gamma_continuous.comp continuous_snd)))
  have hD₂ : Continuous (uncurry D₂) := by
    change Continuous (fun p : ℝ × ℝ => -normal p.1 p.2 + p.1 *
      ⟪A p.1 p.2 (circleTangent p.2), circleTangent p.2⟫_ℝ)
    exact hNormal.neg.add (continuous_fst.mul ((hA.clm_apply
      (circle_tangent_continuous.comp continuous_snd)).inner (circle_tangent_continuous.comp continuous_snd)))
  have hDer₁ (s t : ℝ) : HasDerivAt (fun z => normalPrimitive z t) (D₁ s t) s := by
    have hray : HasDerivAt (fun z : ℝ => z • γ t) (γ t) s := by
      simpa using (hasDerivAt_id s).smul_const (γ t)
    have hComp := (hF.differentiable_one (s • γ t)).hasFDerivAt.comp_hasDerivAt s hray
    have hPair := hComp.inner ℝ (hasDerivAt_const s (γ t))
    simpa [normalPrimitive, normal, D₁, A] using (hasDerivAt_id s).mul hPair
  have hDer₂ (s t : ℝ) : HasDerivAt (fun z => tangentPrimitive s z) (D₂ s t) t := by
    have hray : HasDerivAt (fun z => s • γ z) (s • circleTangent t) t :=
      (threeHalfCircle_hasDerivAt t).const_smul s
    have hComp := (hF.differentiable_one (s • γ t)).hasFDerivAt.comp_hasDerivAt t hray
    have hPair := hComp.inner ℝ (circle_tangent_derivative t)
    simpa [tangentPrimitive, normal, D₂, A, real_inner_smul_left] using hPair
  have hSum (s t : ℝ) : s * bvEuclideanDivergence F (s • γ t) = D₁ s t + D₂ s t := by
    rw [bv_euclidean_divergence_eq_sum, ← circle_rotating_trace]
    dsimp [D₁, D₂, A]
    ring
  have hFTC₁ (t : ℝ) : (∫ s in 0..R, D₁ s t) = R * normal R t := by
    have hPath : Continuous (fun s : ℝ => (s, t)) := continuous_id.prodMk continuous_const
    have hC : Continuous (fun s => D₁ s t) := by
      simpa only [Function.comp_def, Function.uncurry] using hD₁.comp hPath
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => normalPrimitive s t)
      (f' := fun s => D₁ s t) (fun s _ => hDer₁ s t) (hC.intervalIntegrable 0 R)
    simpa [normalPrimitive] using h
  have hFTC₂ (s : ℝ) : (∫ t in 0..T, D₂ s t) = 0 := by
    have hPath : Continuous (fun t : ℝ => (s, t)) := continuous_const.prodMk continuous_id
    have hC : Continuous (D₂ s) := by
      simpa only [Function.comp_def, Function.uncurry] using hD₂.comp hPath
    have hEnd : tangentPrimitive s T = tangentPrimitive s 0 := by
      have hγ : γ T = γ 0 := by simpa [T] using unitCircle_add_two_pi 0
      have hτ : circleTangent T = circleTangent 0 := by
        apply PiLp.ext
        intro i
        fin_cases i <;> simp [T, circleTangent, Real.sin_two_pi, Real.cos_two_pi]
      simp only [tangentPrimitive, hγ, hτ]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := tangentPrimitive s) (f' := D₂ s)
      (fun t _ => hDer₂ s t) (hC.intervalIntegrable 0 T), hEnd, sub_self]
  have hDiv : Continuous (bvEuclideanDivergence F) := by
    simp only [funext (bv_euclidean_divergence_eq_sum F)]
    exact continuous_finset_sum _ fun i _ => continuous_const.inner
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 T)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 R)
  have integrable_on_strip {g : ℝ → ℝ → ℝ} (hg : Continuous (uncurry g)) :
      Integrable (fun p : ℝ × ℝ => g p.2 p.1) (μ.prod ν) := by
    change Integrable _ ((volume : Measure ℝ).restrict (Ioc 0 T) |>.prod
      (volume.restrict (Ioc 0 R)))
    rw [Measure.prod_restrict]
    exact ((hg.comp continuous_swap).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hi₁ := integrable_on_strip hD₁
  have hi₂ := integrable_on_strip hD₂
  have hInner₁ (t : ℝ) : (∫ s, D₁ s t ∂ν) = R * normal R t := by
    rw [← hFTC₁ t, intervalIntegral.integral_of_le hR.le]
  have hInner₂ (s : ℝ) : (∫ t, D₂ s t ∂μ) = 0 := by
    rw [← hFTC₂ s, intervalIntegral.integral_of_le hT.le]
  rw [planar_disk_polar_integral hR hDiv]
  change (∫ t in 0..T, ∫ s in 0..R, s * bvEuclideanDivergence F (s • γ t)) =
    R * ∫ t in 0..T, normal R t
  simp_rw [hSum, intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hR.le]
  change (∫ t, ∫ s, D₁ s t + D₂ s t ∂ν ∂μ) = R * ∫ t, normal R t ∂μ
  calc
    _ = ∫ p : ℝ × ℝ, (D₁ p.2 p.1 + D₂ p.2 p.1) ∂μ.prod ν := (integral_prod _ (hi₁.add hi₂)).symm
    _ = (∫ t, ∫ s, D₁ s t ∂ν ∂μ) + ∫ s, ∫ t, D₂ s t ∂μ ∂ν := by
      rw [integral_add hi₁ hi₂, integral_prod _ hi₁, integral_prod_symm _ hi₂]
    _ = _ := by simp_rw [hInner₁, hInner₂, integral_zero, add_zero, integral_const_mul]

end MathLibrary.GeometricMeasureTheory
