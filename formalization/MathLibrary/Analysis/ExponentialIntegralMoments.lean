import MathLibrary.Analysis.CalculusExamples
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Differentiating the exponential improper integral twice

The majorants are the actual positive first and second moments at a fixed
positive lower bound for the parameter. The values of the Bochner integrals
also satisfy the Darboux cutoff definition on the half-line.
-/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace MathLibrary.Analysis

private noncomputable def exponentialKernel (n : ℕ) (t x : ℝ) : ℝ :=
  (-x) ^ n * Real.exp (-(t * x))

private noncomputable def exponentialMoment (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 0, exponentialKernel n t x

private theorem exponentialKernel_continuous (n : ℕ) (t : ℝ) :
    Continuous (exponentialKernel n t) := by
  unfold exponentialKernel
  fun_prop

/-- A continuous integrand that is Lebesgue integrable on an open half-line
has the same limit of Darboux integrals over closed finite cutoffs. -/
theorem hasTailImproperIntegral_of_continuous_of_integrableOn {f : ℝ → ℝ} {a : ℝ}
    (hf : Continuous f) (hI : IntegrableOn f (Ioi a)) :
    HasTailImproperIntegral f a (∫ x in Ioi a, f x) := by
  refine ⟨fun R hR => Darboux.integrableOn_of_continuousOn hR.le hf.continuousOn, ?_⟩
  exact (intervalIntegral_tendsto_integral_Ioi a hI tendsto_id).congr'
    (Eventually.of_forall fun R =>
      (Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn
        (a := a) (b := R) hf.continuousOn).symm)

private theorem exponentialPositiveMoment_integrable (n : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-(t * x))) (Ioi 0) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hn le_rfl ht)

private theorem exponentialKernel_integrable (n : ℕ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (exponentialKernel n t) (Ioi 0) := by
  have h := (exponentialPositiveMoment_integrable n ht).const_mul ((-1 : ℝ) ^ n)
  have he : exponentialKernel n t = fun x => (-1 : ℝ) ^ n * (x ^ n * Real.exp (-(t * x))) := by
    funext x
    rw [exponentialKernel, neg_pow x n, mul_assoc]
  exact he.symm ▸ h

private theorem exponentialKernel_bound (n : ℕ) {t η x : ℝ} (ht : η ≤ t) (hx : 0 ≤ x) :
    ‖exponentialKernel n t x‖ ≤ x ^ n * Real.exp (-(η * x)) := by
  rw [exponentialKernel, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hx,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right ht hx))) (pow_nonneg hx _)

private theorem hasDerivAt_exponentialKernel (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun s => exponentialKernel n s x) (exponentialKernel (n + 1) t x) t := by
  have h : HasDerivAt (fun s : ℝ => -(s * x)) (-x) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const x).neg
  simpa only [exponentialKernel, pow_succ, mul_assoc, mul_comm (Real.exp (-(t * x))) (-x)] using
    h.exp.const_mul ((-x) ^ n)

private theorem hasDerivAt_exponentialMoment (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (exponentialMoment n) (exponentialMoment (n + 1) t) t := by
  let η := t / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have htη : η < t := by dsimp [η]; linarith
  have hpos : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 < x :=
    self_mem_ae_restrict measurableSet_Ioi
  have hB : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), ∀ s ∈ Ioi η,
      ‖exponentialKernel (n + 1) s x‖ ≤ x ^ (n + 1) * Real.exp (-(η * x)) :=
    hpos.mono fun _ hx _ hs => exponentialKernel_bound (n + 1) (le_of_lt hs) hx.le
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds htη)
    (Eventually.of_forall fun s => (exponentialKernel_continuous n s).aestronglyMeasurable)
    (exponentialKernel_integrable n ht)
    (exponentialKernel_continuous (n + 1) t).aestronglyMeasurable
    hB (exponentialPositiveMoment_integrable (n + 1) hη)
    (Eventually.of_forall fun x s _ => hasDerivAt_exponentialKernel n s x)).2

private theorem exponentialMoment_zero {t : ℝ} (ht : 0 < t) :
    exponentialMoment 0 t = 1 / t := by
  simpa only [exponentialMoment, exponentialKernel, pow_zero, one_mul, neg_mul, mul_zero,
    neg_zero, Real.exp_zero, div_neg, neg_div, neg_neg] using
    integral_exp_mul_Ioi (neg_lt_zero.mpr ht) 0

private theorem exponentialMoment_one {t : ℝ} (ht : 0 < t) :
    exponentialMoment 1 t = -(t ^ 2)⁻¹ := by
  have he : exponentialMoment 0 =ᶠ[𝓝 t] fun s => s⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simpa only [one_div] using exponentialMoment_zero hs
  exact ((hasDerivAt_exponentialMoment 0 ht).congr_of_eventuallyEq he.symm).unique
    (hasDerivAt_inv ht.ne')

private theorem exponentialMoment_two {t : ℝ} (ht : 0 < t) :
    exponentialMoment 2 t = 2 / t ^ 3 := by
  have he : exponentialMoment 1 =ᶠ[𝓝 t] fun s => -(s ^ 2)⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact exponentialMoment_one hs
  have hd : HasDerivAt (fun s : ℝ => -(s ^ 2)⁻¹) (2 / t ^ 3) t := by
    convert ((hasDerivAt_pow 2 t).inv (pow_ne_zero _ ht.ne')).neg using 1
    field_simp [ht.ne']
    ring
  exact ((hasDerivAt_exponentialMoment 1 ht).congr_of_eventuallyEq he.symm).unique hd

/-- For every fixed positive lower parameter bound, the first and second
differentiation use these two common nonnegative integrable functions. -/
theorem exponential_moment_uniform_majorants {η : ℝ} (hη : 0 < η) :
    let m₁ (x : ℝ) := x * Real.exp (-(η * x))
    let m₂ (x : ℝ) := x ^ 2 * Real.exp (-(η * x))
    IntegrableOn m₁ (Ioi 0) ∧ IntegrableOn m₂ (Ioi 0) ∧
      HasTailImproperIntegral m₁ 0 (1 / η ^ 2) ∧
      HasTailImproperIntegral m₂ 0 (2 / η ^ 3) ∧
      ∀ t ≥ η, ∀ x ≥ (0 : ℝ),
        |-x * Real.exp (-(t * x))| ≤ m₁ x ∧ |x ^ 2 * Real.exp (-(t * x))| ≤ m₂ x := by
  intro m₁ m₂
  have hm₁ : IntegrableOn m₁ (Ioi 0) := by
    simpa only [m₁, pow_one] using exponentialPositiveMoment_integrable 1 hη
  have hm₂ : IntegrableOn m₂ (Ioi 0) := exponentialPositiveMoment_integrable 2 hη
  have h₁ : (∫ x : ℝ in Ioi 0, m₁ x) = 1 / η ^ 2 := by
    have he : exponentialMoment 1 η = -(∫ x : ℝ in Ioi 0, m₁ x) := by
      simp only [exponentialMoment, exponentialKernel, pow_one, neg_mul, m₁, integral_neg]
    have his := (exponentialMoment_one hη)
    rw [he, ← one_div, neg_inj] at his
    exact his
  have h₂ : (∫ x : ℝ in Ioi 0, m₂ x) = 2 / η ^ 3 := by
    simpa only [exponentialMoment, exponentialKernel, neg_sq, m₂] using exponentialMoment_two hη
  refine ⟨hm₁, hm₂, h₁ ▸ hasTailImproperIntegral_of_continuous_of_integrableOn
    (by dsimp [m₁]; fun_prop) hm₁, h₂ ▸ hasTailImproperIntegral_of_continuous_of_integrableOn
    (by dsimp [m₂]; fun_prop) hm₂, ?_⟩
  intro t ht x hx
  exact ⟨by simpa only [Real.norm_eq_abs, exponentialKernel, pow_one, m₁] using exponentialKernel_bound 1 ht hx,
    by simpa only [Real.norm_eq_abs, exponentialKernel, neg_sq, m₂] using exponentialKernel_bound 2 ht hx⟩

/-- The integral of the exponential kernel can be differentiated twice under
the integral sign at every positive parameter. The integral representatives
and their derivatives refer to genuine Darboux cutoff limits. -/
theorem exponential_improper_integral_second_moment {t : ℝ} (ht : 0 < t) :
    let u₀ (s x : ℝ) := Real.exp (-(s * x))
    let u₁ (s x : ℝ) := -x * Real.exp (-(s * x))
    let u₂ (s x : ℝ) := x ^ 2 * Real.exp (-(s * x))
    let F₀ (s : ℝ) := ∫ x : ℝ in Ioi 0, u₀ s x
    let F₁ (s : ℝ) := ∫ x : ℝ in Ioi 0, u₁ s x
    let F₂ (s : ℝ) := ∫ x : ℝ in Ioi 0, u₂ s x
    HasTailImproperIntegral (u₀ t) 0 (F₀ t) ∧
      HasTailImproperIntegral (u₁ t) 0 (F₁ t) ∧
      HasTailImproperIntegral (u₂ t) 0 (F₂ t) ∧
      (∀ x, HasDerivAt (fun s => u₀ s x) (u₁ t x) t ∧
        HasDerivAt (fun s => u₁ s x) (u₂ t x) t) ∧
      HasDerivAt F₀ (F₁ t) t ∧ HasDerivAt F₁ (F₂ t) t ∧
      HasDerivAt (deriv F₀) (F₂ t) t ∧
      F₀ t = 1 / t ∧ F₁ t = -(t ^ 2)⁻¹ ∧ F₂ t = 2 / t ^ 3 := by
  intro u₀ u₁ u₂ F₀ F₁ F₂
  have h0 (s : ℝ) : exponentialKernel 0 s = u₀ s := by
    funext x
    simp only [exponentialKernel, pow_zero, one_mul, u₀]
  have h1 (s : ℝ) : exponentialKernel 1 s = u₁ s := by
    funext x
    simp only [exponentialKernel, pow_one, u₁]
  have h2 (s : ℝ) : exponentialKernel 2 s = u₂ s := by
    funext x
    simp only [exponentialKernel, neg_sq, u₂]
  have hF0 : exponentialMoment 0 = F₀ := funext fun s => by dsimp only [F₀, exponentialMoment]; rw [h0]
  have hF1 : exponentialMoment 1 = F₁ := funext fun s => by dsimp only [F₁, exponentialMoment]; rw [h1]
  have hF2 : exponentialMoment 2 = F₂ := funext fun s => by dsimp only [F₂, exponentialMoment]; rw [h2]
  have hcut (n : ℕ) :
      HasTailImproperIntegral (exponentialKernel n t) 0 (exponentialMoment n t) :=
    hasTailImproperIntegral_of_continuous_of_integrableOn (exponentialKernel_continuous n t)
      (exponentialKernel_integrable n ht)
  have hd₀ (s : ℝ) (hs : 0 < s) : HasDerivAt F₀ (F₁ s) s := by
    simpa only [hF0, hF1] using hasDerivAt_exponentialMoment 0 hs
  have hd₁ : HasDerivAt F₁ (F₂ t) t := by
    simpa only [hF1, hF2] using hasDerivAt_exponentialMoment 1 ht
  have hDerivative : deriv F₀ =ᶠ[𝓝 t] F₁ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hd₀ s hs).deriv
  refine ⟨by simpa only [h0, hF0] using hcut 0, by simpa only [h1, hF1] using hcut 1,
    by simpa only [h2, hF2] using hcut 2, ?_, hd₀ t ht, hd₁,
    hd₁.congr_of_eventuallyEq hDerivative,
    hF0 ▸ exponentialMoment_zero ht, hF1 ▸ exponentialMoment_one ht,
    hF2 ▸ exponentialMoment_two ht⟩
  intro x
  refine ⟨?_, ?_⟩
  · simpa only [h0, h1] using hasDerivAt_exponentialKernel 0 t x
  · simpa only [h1, h2] using hasDerivAt_exponentialKernel 1 t x

end MathLibrary.Analysis
