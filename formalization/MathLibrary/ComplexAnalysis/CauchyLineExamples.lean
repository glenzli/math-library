import MathLibrary.ComplexAnalysis.DiskCauchyFormula

/-! # Evaluations and limits illustrating the hypotheses of the disk formula -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Real Set intervalIntegral
open scoped Topology

/-- The polynomial from the two contour evaluations centered at `1`. -/
noncomputable def cauchyTextbookPolynomial (z : ℂ) : ℂ := 2 - (z - 1) + 3 * (z - 1) ^ 2

/-- Math Workspace anchor: h-c8122fe0f519c955 -/
theorem cauchyTextbookPolynomial_integrals :
    complexLineIntegral (fun z => cauchyTextbookPolynomial z / (z - 1) ^ 3) (circleMap 1 2) 0 (2 * π) =
      6 * (π : ℂ) * I ∧
    complexLineIntegral (fun z => cauchyTextbookPolynomial z / (z - 2)) (circleMap 1 2) 0 (2 * π) =
      8 * (π : ℂ) * I := by
  let c (k : ℕ) : ℂ := if k = 0 then 2 else if k = 1 then -1 else 3
  have he : cauchyTextbookPolynomial = centeredFinitePolynomial 1 2 c := by
    funext z
    simp [cauchyTextbookPolynomial, centeredFinitePolynomial, Finset.sum_range_succ, c]
    ring
  constructor
  · rw [he]
    have h := complexLineIntegral_centered_polynomial_quotient 1 (r := 2) (by norm_num) 2 2 c
    norm_num [c] at h
    convert h using 1
    ring
  · have hmem : (2 : ℂ) ∈ ball 1 2 := by
      apply mem_ball_iff_norm.mpr
      norm_num [show (2 : ℂ) - 1 = 1 by norm_num]
    have hd : Differentiable ℂ cauchyTextbookPolynomial := he ▸ differentiable_centeredFinitePolynomial 1 2 c
    rw [complexLineIntegral_disk_cauchy_numerator hmem (subset_univ _) hd.differentiableOn]
    norm_num [cauchyTextbookPolynomial]
    ring

theorem inverse_punctured_disk_cauchy_integral :
    complexLineIntegral (fun z => z⁻¹ / (z - (1 / 2 : ℂ))) (circleMap 0 1) 0 (2 * π) = 0 := by
  let w : ℂ := 1 / 2
  have hw : w ∈ ball 0 1 := by
    apply mem_ball_iff_norm.mpr
    norm_num [w, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num [Complex.norm_def, Complex.normSq_apply]]
  have hw' : w ≠ 0 := by norm_num [w]
  have hcenter : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have he : EqOn (fun z : ℂ => z⁻¹ / (z - w)) (fun z => w⁻¹ * ((z - w)⁻¹ - (z - 0)⁻¹)) (sphere 0 1) := by
    intro z hz
    have hz₀ := sphere_disjoint_ball.ne_of_mem hz hcenter
    have hzw := sphere_disjoint_ball.ne_of_mem hz hw
    change z⁻¹ / (z - w) = w⁻¹ * ((z - w)⁻¹ - (z - 0)⁻¹)
    simp only [sub_zero]
    field_simp [hz₀, hw', sub_ne_zero.mpr hzw]
    ring
  have hi (v : ℂ) (hv : v ∈ ball 0 1) : CircleIntegrable (fun z : ℂ => (z - v)⁻¹) 0 1 :=
    circleIntegrable_sub_inv_iff.mpr (Or.inr (by simpa only [abs_one] using sphere_disjoint_ball.notMem_of_mem_right hv))
  rw [complexLineIntegral_circleMap_eq, circleIntegral.integral_congr zero_le_one he, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub (hi w hw) (hi 0 hcenter), circleIntegral.integral_sub_inv_of_mem_ball hw,
    circleIntegral.integral_sub_inv_of_mem_ball hcenter, sub_self, mul_zero]

/-- Math Workspace anchor: h-4cdf9bf00b3e2070 -/
theorem inverse_punctured_disk_cauchy_counterexample :
    (1 / 2 : ℂ)⁻¹ ≠ (2 * (π : ℂ) * I)⁻¹ *
      complexLineIntegral (fun z => z⁻¹ / (z - (1 / 2 : ℂ))) (circleMap 0 1) 0 (2 * π) := by
  rw [inverse_punctured_disk_cauchy_integral, mul_zero]
  norm_num

/-- Math Workspace anchor: h-4cdf9bf00b3e2070 -/
theorem inverse_punctured_disk_cauchy_geometry :
    MapsTo (circleMap 0 1) (Icc 0 (2 * π)) ({0}ᶜ : Set ℂ) ∧
      (1 / 2 : ℂ) ∈ ({0}ᶜ ∩ ball 0 1 : Set ℂ) ∧ ¬ closedBall (0 : ℂ) 1 ⊆ ({0}ᶜ : Set ℂ) := by
  refine ⟨fun t _ => circleMap_ne_center (θ := t) one_ne_zero, ⟨by simp, ?_⟩, ?_⟩
  · apply mem_ball_iff_norm.mpr
    norm_num [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num [Complex.norm_def, Complex.normSq_apply]]
  · intro h
    exact (show (0 : ℂ) ≠ 0 from h (mem_closedBall_self zero_le_one)) rfl

/-- Math Workspace anchor: h-672762e33cf274bb -/
theorem differentiableOn_inverse_one_sub_unitDisk :
    DifferentiableOn ℂ (fun z : ℂ => (1 - z)⁻¹) (ball 0 1) := by
  have hd : Differentiable ℂ (fun z : ℂ => 1 - z) := differentiable_id.const_sub 1
  refine hd.differentiableOn.inv fun z hz => ?_
  have hne : (1 : ℂ) ∉ ball 0 1 := by simp
  exact sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hne).symm

private theorem eventual_unitCircle_ne_one :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), circleMap 0 1 t ≠ 1 := by
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 2 * π :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds Real.two_pi_pos)
  filter_upwards [hpos, hlt] with t ht₁ ht₂
  intro he
  have he' : circleMap 0 1 t = circleMap 0 1 0 := by simpa [circleMap_zero] using he
  exact ht₁.ne' (eq_of_circleMap_eq one_ne_zero (by simpa only [sub_zero, abs_of_pos ht₁] using ht₂) he')

/-- Math Workspace anchor: h-672762e33cf274bb -/
theorem inverse_one_sub_norm_tendsto_atTop_on_circle :
    Tendsto (fun t : ℝ => ‖(1 - circleMap 0 1 t)⁻¹‖) (𝓝[>] 0) atTop := by
  have hc : Continuous (fun t : ℝ => ‖1 - circleMap 0 1 t‖) :=
    (continuous_const.sub (continuous_circleMap 0 1)).norm
  have hzero : Tendsto (fun t : ℝ => ‖1 - circleMap 0 1 t‖) (𝓝[>] 0) (𝓝 0) := by
    have ht := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [circleMap_zero] using ht
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖1 - circleMap 0 1 t‖ ∈ Ioi (0 : ℝ) :=
    eventual_unitCircle_ne_one.mono fun _ ht => norm_pos_iff.mpr (sub_ne_zero.mpr ht.symm)
  have H := tendsto_nhdsWithin_iff.mpr ⟨hzero, hpos⟩
  simpa only [Function.comp_apply, norm_inv] using tendsto_inv_nhdsGT_zero.comp H

/-- Math Workspace anchor: h-672762e33cf274bb -/
theorem no_continuous_circle_extension_inverse_one_sub :
    ¬ ∃ g : ℂ → ℂ, ContinuousOn g (sphere 0 1) ∧
      EqOn g (fun z => (1 - z)⁻¹) (sphere 0 1 \ {1}) := by
  rintro ⟨g, hg, heq⟩
  have hc : Continuous (fun t : ℝ => g (circleMap 0 1 t)) :=
    continuousOn_univ.mp (hg.comp (continuous_circleMap 0 1).continuousOn
      (fun t _ => circleMap_mem_sphere 0 zero_le_one t))
  have hfinite := ((hc.norm.continuousAt (x := 0)).tendsto).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hinf : Tendsto (fun t : ℝ => ‖g (circleMap 0 1 t)‖) (𝓝[>] 0) atTop := by
    refine inverse_one_sub_norm_tendsto_atTop_on_circle.congr' ?_
    filter_upwards [eventual_unitCircle_ne_one] with t ht
    rw [heq ⟨circleMap_mem_sphere 0 zero_le_one t, ht⟩]
  exact not_tendsto_nhds_of_tendsto_atTop hinf _ hfinite

/-- Math Workspace anchor: h-10d484dc4c51bb99 -/
theorem complexLineIntegral_kernel_outside {f : ℂ → ℂ} {a w : ℂ} {r : ℝ} {U : Set ℂ}
    (hr : 0 < r) (hU : IsOpen U) (hsub : closedBall a r ⊆ U) (hf : DifferentiableOn ℂ f U)
    (hw : r < ‖w - a‖) :
    complexLineIntegral (fun z => f z / (z - w)) (circleMap a r) 0 (2 * π) = 0 := by
  obtain ⟨R, hR, hsub'⟩ := complexClosedBall_exists_larger_ball hU hr.le hsub
  obtain ⟨ρ, ⟨hrρ, hρ⟩⟩ := exists_between (lt_min hR hw)
  have hdom : ball a ρ ⊆ U := (ball_subset_ball (hρ.le.trans (min_le_left _ _))).trans hsub'
  have hw' : w ∉ ball a ρ := by
    rw [mem_ball_iff_norm]
    exact (hρ.le.trans (min_le_right _ _)).not_gt
  have hlin : Differentiable ℂ (fun z : ℂ => z - w) := differentiable_id.sub_const w
  have hd : DifferentiableOn ℂ (fun z => f z / (z - w)) (ball a ρ) :=
    (hf.mono hdom).div hlin.differentiableOn fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw')
  have hγ := isPiecewiseC1CurveOn_of_contDiffOn Real.two_pi_pos (contDiff_circleMap a r).contDiffOn
  have hmap : MapsTo (circleMap a r) (Icc 0 (2 * π)) (ball a ρ) := fun t _ =>
    (closedBall_subset_ball hrρ) (circleMap_mem_closedBall a hr.le t)
  rw [complexLineIntegral_eq_segment_of_convex isOpen_ball (convex_ball _ _) hd hγ hmap,
    show circleMap a r (2 * π) = circleMap a r 0 by simpa only [zero_add] using periodic_circleMap a r 0,
    complexSegmentIntegral_same]

theorem not_circleIntegrable_kernel_at_one : ¬ CircleIntegrable (fun z : ℂ => (z - 1)⁻¹) 0 1 := by
  rw [circleIntegrable_sub_inv_iff]
  simp [mem_sphere_iff_norm]

end MathLibrary.ComplexAnalysis
