import MathLibrary.ComplexAnalysis.CauchyLineExamples
import MathLibrary.ComplexAnalysis.Chapter4CauchyRemainder
import MathLibrary.ComplexAnalysis.Chapter4Cubic
import MathLibrary.ComplexAnalysis.Chapter4Examples
import Mathlib.Analysis.Complex.Liouville

/-! # Change of radius and two consequences for entire functions -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Real Set
open scoped ENNReal Polynomial Topology

/-- Math Workspace anchor: h-adfd0dfd80f1cc3a
The normalized circle integral from Exercise 4.2. -/
noncomputable def inverseOneSubCoefficientIntegral (r : ℝ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, r), 1 / (z * (1 - z))

private theorem inverseOneSubCoefficientIntegral_eq (r : ℝ) :
    inverseOneSubCoefficientIntegral r = cauchyCircleCoefficient (fun z => (1 - z)⁻¹) 0 r 0 := by
  simp [inverseOneSubCoefficientIntegral, cauchyCircleCoefficient, div_eq_inv_mul, mul_comm]

/-- Math Workspace anchor: h-adfd0dfd80f1cc3a -/
theorem inverseOneSubCoefficientIntegral_inside {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    inverseOneSubCoefficientIntegral r = 1 := by
  rw [inverseOneSubCoefficientIntegral_eq, cauchyCircleCoefficient_eq_centeredTaylorCoefficient
    (differentiableOn_inverse_one_sub_unitDisk.mono (closedBall_subset_ball hr₁)) hr]
  simp [centeredTaylorCoefficient]

private theorem inverseOneSubKernel_partialFractions {z : ℂ} (hz : z ≠ 0) (hz₁ : z ≠ 1) :
    1 / (z * (1 - z)) = z⁻¹ - (z - 1)⁻¹ := by
  have h₁ := sub_ne_zero.mpr hz₁.symm
  have h₂ := sub_ne_zero.mpr hz₁
  field_simp
  ring

private theorem circleIntegrable_inverse_zero {r : ℝ} (hr : 0 < r) :
    CircleIntegrable (fun z : ℂ => z⁻¹) 0 r := by
  simpa only [sub_zero] using (circleIntegrable_sub_inv_iff (c := (0 : ℂ)) (w := 0) (R := r)).mpr
    (Or.inr (by simp [mem_sphere_iff_norm, abs_of_pos hr, hr.ne]))

/-- Math Workspace anchor: h-adfd0dfd80f1cc3a -/
theorem inverseOneSubCoefficientIntegral_outside {r : ℝ} (hr : 1 < r) :
    inverseOneSubCoefficientIntegral r = 0 := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hmem : (1 : ℂ) ∈ ball 0 r := by simpa [mem_ball_zero_iff] using hr
  have h₁ : (1 : ℂ) ∉ sphere 0 r := by simpa [mem_sphere_zero_iff_norm] using hr.ne
  have h₀ : (0 : ℂ) ∉ sphere 0 r := by simp [hr₀.ne]
  have he : (∮ z in C(0, r), 1 / (z * (1 - z))) =
      ∮ z in C(0, r), z⁻¹ - (z - 1)⁻¹ := circleIntegral.integral_congr hr₀.le fun z hz =>
    inverseOneSubKernel_partialFractions (ne_of_mem_of_not_mem hz h₀) (ne_of_mem_of_not_mem hz h₁)
  have hi : CircleIntegrable (fun z : ℂ => (z - 1)⁻¹) 0 r :=
    circleIntegrable_sub_inv_iff.mpr (Or.inr (by simpa only [abs_of_pos hr₀] using h₁))
  rw [inverseOneSubCoefficientIntegral, he, circleIntegral.integral_sub (circleIntegrable_inverse_zero hr₀) hi,
    circleIntegral.integral_sub_inv_of_mem_ball hmem]
  have hz : (∮ z in C(0, r), z⁻¹) = 2 * (π : ℂ) * I := by
    simpa only [sub_zero] using circleIntegral.integral_sub_center_inv 0 hr₀.ne'
  rw [hz, sub_self, smul_zero]

private theorem exteriorInverseOneSub_ratio {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : z ∈ sphere 0 r) :
    ‖z⁻¹‖ = r⁻¹ ∧ ‖z⁻¹‖ < 1 ∧ 1 / (z * (1 - z)) = -((z⁻¹) ^ 2) * (1 - z⁻¹)⁻¹ := by
  have hzr := mem_sphere_zero_iff_norm.mp hz
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hnorm : ‖z⁻¹‖ = r⁻¹ := by rw [norm_inv, hzr]
  have hq : ‖z⁻¹‖ < 1 := by rwa [hnorm, inv_lt_one₀ hr₀]
  refine ⟨hnorm, hq, ?_⟩
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (hzr ▸ hr₀)
  have hprod : z * (1 - z⁻¹) = z - 1 := by rw [mul_sub, mul_one, mul_inv_cancel₀ hz₀]
  rw [show 1 - z = -(z - 1) by ring, one_div, mul_inv, inv_neg, ← hprod, mul_inv, pow_two]
  ring

/-- Math Workspace anchor: h-adfd0dfd80f1cc3a
The negative powers in the paired solution form the geometric expansion on a circle of radius
greater than one. -/
theorem exteriorInverseOneSub_hasSum {r : ℝ} (hr : 1 < r) {z : ℂ} (hz : z ∈ sphere 0 r) :
    HasSum (fun k : ℕ => -(z ^ (-((k : ℤ) + 2)))) (1 / (z * (1 - z))) := by
  have ⟨_, hq, he⟩ := exteriorInverseOneSub_ratio hr hz
  rw [he]
  apply ((hasSum_geometric_of_norm_lt_one hq).mul_left (-((z⁻¹) ^ 2))).congr_fun
  intro k
  rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by norm_cast, zpow_neg, zpow_natCast, ← inv_pow, pow_add]
  ring

/-- Math Workspace anchor: h-adfd0dfd80f1cc3a
The error after the first `N+1` negative powers has the same bound everywhere on the circle. -/
theorem exteriorInverseOneSub_remainder_bound {r : ℝ} (hr : 1 < r) {z : ℂ}
    (hz : z ∈ sphere 0 r) (N : ℕ) :
    ‖1 / (z * (1 - z)) - ∑ k ∈ Finset.range (N + 1), -(z ^ (-((k : ℤ) + 2)))‖ ≤
      r⁻¹ ^ 2 * r⁻¹ ^ (N + 1) / (1 - r⁻¹) := by
  let q := z⁻¹
  have ⟨hnorm, hq, he⟩ := exteriorInverseOneSub_ratio hr hz
  change ‖q‖ = r⁻¹ at hnorm
  change ‖q‖ < 1 at hq
  have hq₁ : (1 : ℂ) - q ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hq
    exact (lt_irrefl 1) hq
  have hgeom : (1 - q)⁻¹ - (∑ k ∈ Finset.range (N + 1), q ^ k) = q ^ (N + 1) / (1 - q) := by
    apply (mul_left_inj' hq₁).mp
    rw [sub_mul, inv_mul_cancel₀ hq₁, geom_sum_mul_neg, div_mul_cancel₀ _ hq₁, sub_sub_cancel]
  have hsum : (∑ k ∈ Finset.range (N + 1), -(z ^ (-((k : ℤ) + 2)))) =
      -(q ^ 2) * ∑ k ∈ Finset.range (N + 1), q ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by norm_cast, zpow_neg, zpow_natCast, ← inv_pow, pow_add]
    change -(q ^ k * q ^ 2) = -(q ^ 2) * q ^ k
    ring
  have hdist : 1 - r⁻¹ ≤ ‖1 - q‖ := by simpa only [norm_one, hnorm] using norm_sub_norm_le (1 : ℂ) q
  rw [he, hsum]
  change ‖-(q ^ 2) * (1 - q)⁻¹ - -(q ^ 2) * (∑ k ∈ Finset.range (N + 1), q ^ k)‖ ≤ _
  rw [← mul_sub, hgeom, norm_mul, norm_neg, norm_pow, norm_div, norm_pow, hnorm, mul_div_assoc]
  rw [← hnorm] at hdist ⊢
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hq) hdist)
    (by positivity)

/-- Math Workspace anchor: h-adfd0dfd80f1cc3a
The larger disk really contains the pole of the function whose coefficient would be read. -/
theorem inverseOneSub_not_holomorphic_on_largerDisk {r : ℝ} (hr : 1 < r) :
    (1 : ℂ) ∈ ball 0 r ∧ ¬ DifferentiableOn ℂ (fun z : ℂ => (1 - z)⁻¹) (ball 0 r) := by
  have hm : (1 : ℂ) ∈ ball 0 r := by simpa [mem_ball_zero_iff] using hr
  refine ⟨hm, fun hd => ?_⟩
  have hcont := (hd.differentiableAt (isOpen_ball.mem_nhds hm)).continuousAt.norm
  have hparam : Tendsto (circleMap 0 1) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa [circleMap_zero] using ((continuous_circleMap 0 1).continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact not_tendsto_nhds_of_tendsto_atTop inverse_one_sub_norm_tendsto_atTop_on_circle _
    (hcont.tendsto.comp hparam)

/-- Math Workspace anchor: h-adfd0dfd80f1cc3a
At the excluded radius the integrand has a pole on the circle and is not circle integrable. -/
theorem inverseOneSubKernel_not_circleIntegrable_at_one :
    ¬ CircleIntegrable (fun z : ℂ => 1 / (z * (1 - z))) 0 1 := by
  intro h
  let S := sphere (0 : ℂ) |(1 : ℝ)|
  have hs : ({1} : Set ℂ)ᶜ ∈ codiscreteWithin S := by
    rw [codiscreteWithin_iff_locallyFiniteComplementWithin]
    intro _ _
    exact ⟨univ, univ_mem, (finite_singleton (1 : ℂ)).subset fun _ hz => by simpa using hz.2.2⟩
  have he : (fun z : ℂ => 1 / (z * (1 - z))) =ᶠ[codiscreteWithin S]
      (fun z : ℂ => z⁻¹ - (z - 1)⁻¹) := by
    filter_upwards [self_mem_codiscreteWithin S, hs] with z hz hz₁
    apply inverseOneSubKernel_partialFractions (ne_of_mem_of_not_mem hz ?_) hz₁
    simp [S]
  have h' := CircleIntegrable.congr_codiscreteWithin he h
  have h'' : CircleIntegrable (fun z : ℂ => z⁻¹ - (z⁻¹ - (z - 1)⁻¹)) 0 1 :=
    (circleIntegrable_inverse_zero zero_lt_one).sub h'
  apply not_circleIntegrable_kernel_at_one
  simpa only [sub_sub_cancel] using h''

/-- Math Workspace anchor: h-6458bd39f558f135
Polynomial growth forces all Taylor coefficients above the growth exponent to vanish. -/
theorem entire_polynomialGrowth_coefficient_eq_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {A : ℝ} (hA : 0 ≤ A) {m : ℕ} (h : ∀ z, ‖f z‖ ≤ A * (1 + ‖z‖) ^ m)
    {n : ℕ} (hn : m < n) : centeredTaylorCoefficient f 0 n = 0 := by
  have hlim : Tendsto (fun r : ℝ => A * 2 ^ m / r ^ (n - m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hn))
  apply norm_eq_zero.mp
  refine le_antisymm (ge_of_tendsto hlim ?_) (norm_nonneg _)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hcoeff := cauchyCoefficient_bound_on_circle hf.differentiableOn hr₀
    (n := n) (a := 0) (M := A * (1 + r) ^ m) fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      simpa only [hz] using h z
  calc
    _ ≤ A * (1 + r) ^ m / r ^ n := hcoeff
    _ ≤ A * (2 * r) ^ m / r ^ n := by
      have hh : 1 + r ≤ 2 * r := by linarith
      gcongr
    _ = A * 2 ^ m / r ^ (n - m) := by
      rw [mul_pow, show r ^ n = r ^ m * r ^ (n - m) by rw [← pow_add, Nat.add_sub_of_le hn.le]]
      field_simp

/-- Math Workspace anchor: h-6458bd39f558f135 -/
theorem entire_polynomialGrowth_finite_sum {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {A : ℝ} (hA : 0 ≤ A) {m : ℕ} (h : ∀ z, ‖f z‖ ≤ A * (1 + ‖z‖) ^ m) (z : ℂ) :
    f z = ∑ n ∈ Finset.range (m + 1), centeredTaylorCoefficient f 0 n * z ^ n := by
  have hs₀ := centeredTaylor_hasFPowerSeriesOnBall (a := 0) (R := ∞) hf.differentiableOn (by simp)
  have hz : z ∈ eball (0 : ℂ) ∞ := by simp
  have hs : HasSum (fun n => centeredTaylorCoefficient f 0 n * z ^ n) (f z) := by
    simpa [smul_eq_mul, mul_comm] using hs₀.hasSum_sub hz
  rw [← hs.tsum_eq, tsum_eq_sum (s := Finset.range (m + 1))]
  intro n hn
  rw [entire_polynomialGrowth_coefficient_eq_zero hf hA h (by simpa using hn), zero_mul]

/-- Math Workspace anchor: h-6458bd39f558f135 -/
theorem entire_polynomialGrowth_sharp (m : ℕ) :
    (Polynomial.X ^ m : ℂ[X]).natDegree = m ∧
      Differentiable ℂ (fun z : ℂ => z ^ m) ∧
      ∀ z : ℂ, (Polynomial.X ^ m : ℂ[X]).eval z = z ^ m ∧ ‖z ^ m‖ ≤ (1 + ‖z‖) ^ m := by
  refine ⟨Polynomial.natDegree_X_pow _, differentiable_id.pow m, fun z => ⟨by simp, ?_⟩⟩
  rw [norm_pow]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

private theorem norm_one_add_ge_one_of_re_nonneg {z : ℂ} (h : 0 ≤ z.re) : 1 ≤ ‖1 + z‖ := by
  have h₁ := Complex.re_le_norm (1 + z)
  rw [Complex.add_re, Complex.one_re] at h₁
  linarith

/-- Math Workspace anchor: h-f926d29ccd389560 -/
theorem entire_nonnegativeReal_constant {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hre : ∀ z, 0 ≤ (f z).re) :
    (∀ z, 1 ≤ ‖1 + f z‖) ∧ Differentiable ℂ (fun z => (1 + f z)⁻¹) ∧
      (∀ z, ‖(1 + f z)⁻¹‖ ≤ 1) ∧ ∃ c, ∀ z, f z = c := by
  have hn := fun z => norm_one_add_ge_one_of_re_nonneg (hre z)
  have hp : ∀ z, 0 < ‖1 + f z‖ := fun z => zero_lt_one.trans_le (hn z)
  have hg : Differentiable ℂ (fun z => (1 + f z)⁻¹) :=
    (hf.const_add 1).inv fun z => norm_pos_iff.mp (hp z)
  have hb (z : ℂ) : ‖(1 + f z)⁻¹‖ ≤ 1 := by
    rw [norm_inv, inv_eq_one_div, div_le_one (hp z)]
    exact hn z
  refine ⟨hn, hg, hb, f 0, fun z => ?_⟩
  have he := hg.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr
    ⟨1, by rintro _ ⟨w, rfl⟩; exact hb w⟩) z 0
  exact add_left_cancel (inv_injective he)

end MathLibrary.ComplexAnalysis
