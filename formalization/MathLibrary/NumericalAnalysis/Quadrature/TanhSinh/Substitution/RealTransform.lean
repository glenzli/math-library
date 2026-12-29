import MathLibrary.NumericalAnalysis.Quadrature.Endpoint.Bisection.HalfIntervals
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The real tanh–sinh change of variables -/

open Filter MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Endpoint
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.TanhSinh

noncomputable section

private abbrev scale : ℝ := Real.pi / 2

private theorem scale_pos : 0 < scale := by dsimp [scale]; positivity

/-- The inner hyperbolic coordinate. -/
def height (t : ℝ) : ℝ := scale * Real.sinh t

/-- The tanh–sinh abscissa before discretization. -/
def abscissa (t : ℝ) : ℝ := Real.tanh (height t)

/-- The actual Jacobian on the real axis. -/
def jacobian (t : ℝ) : ℝ := scale * Real.cosh t / Real.cosh (height t) ^ 2

private theorem tanh_derivative (y : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh y ^ 2) y := by
  rw [show Real.tanh = fun x => Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  have h := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
  have numerator : Real.cosh y * Real.cosh y - Real.sinh y * Real.sinh y = 1 := by
    simpa only [pow_two] using Real.cosh_sq_sub_sinh_sq y
  rwa [numerator] at h

/-- Math Workspace anchor: h-d778dac68f93140a
The derivative is positive on the whole real line. -/
theorem abscissa_derivative (t : ℝ) : HasDerivAt abscissa (jacobian t) t := by
  have h := (tanh_derivative (height t)).comp t ((Real.hasDerivAt_sinh t).const_mul scale)
  convert h using 1
  unfold jacobian
  ring

private theorem jacobian_pos (t : ℝ) : 0 < jacobian t :=
  div_pos (mul_pos scale_pos (Real.cosh_pos t)) (pow_pos (Real.cosh_pos _) _)

/-- Math Workspace anchor: h-d778dac68f93140a
The map covers the open reference interval bijectively and is strictly increasing. -/
theorem abscissa_range : Set.range abscissa = Ioo (-1 : ℝ) 1 ∧ StrictMono abscissa := by
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  · intro x hx
    refine ⟨Real.arsinh (Real.artanh x / scale), ?_⟩
    rw [abscissa, height, Real.sinh_arsinh, mul_div_cancel₀ _ scale_pos.ne', Real.tanh_artanh hx]
  · apply strictMono_of_deriv_pos
    intro t
    rw [(abscissa_derivative t).deriv]
    exact jacobian_pos t

/-- The original real-power weight with a vector-valued factor, including a complex trace. -/
def originalIntegrand {E : Type*} [SMul ℝ E] (α β : ℝ) (w : ℝ → E) (x : ℝ) : E :=
  ((1 - x) ^ α * (1 + x) ^ β) • w x

/-- The transformed integrand with the singular factors and Jacobian already combined. -/
def transformedIntegrand {E : Type*} [SMul ℝ E] (α β : ℝ) (w : ℝ → E) (t : ℝ) : E :=
  (scale * Real.cosh t * Real.exp ((β - α) * height t) *
    Real.cosh (height t) ^ (-(α + β + 2))) • w (abscissa t)

private theorem one_sub_tanh (y : ℝ) : 1 - Real.tanh y = Real.exp (-y) / Real.cosh y := by
  rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh, sub_div]
  rw [div_self (Real.cosh_pos y).ne']

private theorem one_add_tanh (y : ℝ) : 1 + Real.tanh y = Real.exp y / Real.cosh y := by
  rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh, add_div]
  rw [div_self (Real.cosh_pos y).ne']

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Math Workspace anchor: h-d778dac68f93140a
The original point value times its Jacobian equals the combined formula pointwise. -/
theorem transformed_eq_jacobian (α β : ℝ) (w : ℝ → E) (t : ℝ) :
    jacobian t • originalIntegrand α β w (abscissa t) = transformedIntegrand α β w t := by
  simp only [originalIntegrand, transformedIntegrand, jacobian, smul_smul]
  apply congrArg (fun q : ℝ => q • w (abscissa t))
  let y := height t
  let c := Real.cosh y
  change scale * Real.cosh t / c ^ 2 * ((1 - Real.tanh y) ^ α * (1 + Real.tanh y) ^ β) =
    scale * Real.cosh t * Real.exp ((β - α) * y) * c ^ (-(α + β + 2))
  have cpos : 0 < c := Real.cosh_pos y
  have h₁ : 1 - Real.tanh y = Real.exp (-y) / c := one_sub_tanh y
  have h₂ : 1 + Real.tanh y = Real.exp y / c := one_add_tanh y
  have exponent : Real.exp (-y) ^ α * Real.exp y ^ β = Real.exp ((β - α) * y) := by
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have power : c ^ (-(α + β + 2)) = (c ^ α * c ^ β * c ^ (2 : ℕ))⁻¹ := by
    rw [Real.rpow_neg cpos.le, Real.rpow_add cpos, Real.rpow_add cpos]
    norm_num only [Real.rpow_ofNat]
  rw [h₁, h₂, Real.div_rpow (Real.exp_pos _).le cpos.le, Real.div_rpow (Real.exp_pos _).le cpos.le,
    div_mul_div_comm, exponent, power]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem originalWeight_integrable {v : ℝ → ℝ} {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (continuous : ContinuousOn v (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (originalIntegrand α β v) volume (-1) 1 := by
  let ψ := fun s : ℝ => 2 * s - 1
  have maps : MapsTo ψ Endpoint.unitInterval (Icc (-1 : ℝ) 1) := by
    intro s hs
    exact ⟨by dsimp [ψ]; linarith [hs.1], by dsimp [ψ]; linarith [hs.2]⟩
  have comp_cont : ContinuousOn (v ∘ ψ) Endpoint.unitInterval := continuous.comp (by fun_prop) maps
  let K : ℝ := (2 : ℝ) ^ (α + β) * 2
  have normalized := (twoEndpoint_intervalIntegrable hβ hα comp_cont).const_mul K
  have pullback : IntervalIntegrable (fun s => (originalIntegrand α β v ∘ ψ) s * 2) volume 0 1 := by
    apply normalized.congr_ae
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have inside : s ∈ Ioc (0 : ℝ) 1 := hs
    simp only [twoEndpointIntegrand, Function.comp_apply, originalIntegrand, smul_eq_mul, ψ, K]
    have left : 1 - (2 * s - 1) = 2 * (1 - s) := by ring
    have right : 1 + (2 * s - 1) = 2 * s := by ring
    rw [left, right, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sub_nonneg.mpr inside.2),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) inside.1.le, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    ring
  have derivative (t : ℝ) : HasDerivAt ψ 2 t := by
    simpa only [ψ, id_eq, mul_one] using ((hasDerivAt_id t).const_mul 2).sub_const 1
  have result := (integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (show ContinuousOn ψ (uIcc 0 1) by fun_prop) (fun t _ => derivative t)
    (fun _ _ => by norm_num)).mp pullback
  norm_num [ψ] at result
  exact result

private theorem original_integrableOn {w : ℝ → E} {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (continuous : ContinuousOn w (Icc (-1 : ℝ) 1)) :
    IntegrableOn (originalIntegrand α β w) (Ioo (-1 : ℝ) 1) := by
  have norm_int := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
    (originalWeight_integrable hα hβ continuous.norm)
  have hcont : ContinuousOn (originalIntegrand α β w) (Ioo (-1 : ℝ) 1) := by
    apply ContinuousOn.smul _ (continuous.mono Ioo_subset_Icc_self)
    exact ((continuousOn_const.sub continuousOn_id).rpow_const (fun x hx => Or.inl (by
      have bound := (mem_Ioo.mp hx).2
      simpa only [id_eq] using (sub_pos.mpr bound).ne'))).mul
      ((continuousOn_const.add continuousOn_id).rpow_const (fun x hx => Or.inl (by
        have bound := (mem_Ioo.mp hx).1
        exact (by linarith : 0 < 1 + x).ne')))
  apply norm_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hweight : 0 ≤ (1 - x) ^ α * (1 + x) ^ β :=
    mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (mem_Ioo.mp hx).2.le) _)
      (Real.rpow_nonneg (by linarith [(mem_Ioo.mp hx).1]) _)
  rw [originalIntegrand, norm_smul, Real.norm_of_nonneg hweight]
  rfl

/-- Math Workspace anchor: h-d778dac68f93140a
The full real-line integral is the original endpoint integral, with both integrabilities verified. -/
theorem tanhSinh_change_of_variables [CompleteSpace E] {w : ℝ → E} {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (continuous : ContinuousOn w (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable (originalIntegrand α β w) volume (-1) 1 ∧
    Integrable (transformedIntegrand α β w) ∧
    (∫ x in (-1 : ℝ)..1, originalIntegrand α β w x) = ∫ t : ℝ, transformedIntegrand α β w t := by
  have interval : (-1 : ℝ) ≤ 1 := by norm_num
  have hs := original_integrableOn hα hβ continuous
  have axis : abscissa '' (Set.univ : Set ℝ) = Ioo (-1 : ℝ) 1 := by rw [Set.image_univ, abscissa_range.1]
  have derivative (x : ℝ) (_ : x ∈ (Set.univ : Set ℝ)) : HasDerivWithinAt abscissa (jacobian x) univ x :=
    (abscissa_derivative x).hasDerivWithinAt
  have rearrange := integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ derivative
    (abscissa_range.2.monotone.monotoneOn Set.univ) (originalIntegrand α β w)
  have integrable := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn MeasurableSet.univ derivative
    (abscissa_range.2.monotone.monotoneOn Set.univ) (originalIntegrand α β w)
  rw [axis, integrableOn_univ] at integrable
  simp_rw [transformed_eq_jacobian] at integrable
  rw [axis, setIntegral_univ] at rearrange
  simp_rw [transformed_eq_jacobian] at rearrange
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le interval).mpr hs, integrable.mp hs, ?_⟩
  rw [intervalIntegral.integral_of_le interval, integral_Ioc_eq_integral_Ioo]
  exact rearrange

/-- The combined elementary expression for the inverse square-root test case. -/
def arcsineProfile (t : ℝ) : ℝ := scale * Real.cosh t / Real.cosh (height t)

/-- Math Workspace anchor: h-6a609cf293d838a8
Equal endpoint exponents `−1/2` reduce the transformed integrand to the stated quotient. -/
theorem arcsineProfile_eq (t : ℝ) : transformedIntegrand (-1 / 2) (-1 / 2) (fun _ => (1 : ℝ)) t =
    arcsineProfile t := by
  unfold transformedIntegrand arcsineProfile
  simp only [sub_self, zero_mul, Real.exp_zero, mul_one, smul_eq_mul]
  rw [show (-(-1 / 2 + -1 / 2 + 2) : ℝ) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv]

private theorem inverse_sqrt_weight {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    originalIntegrand (-1 / 2) (-1 / 2) (fun _ => (1 : ℝ)) x = (Real.sqrt (1 - x ^ 2))⁻¹ := by
  have subpos : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  have addpos : 0 ≤ 1 + x := by linarith [hx.1]
  have nonnegative : 0 ≤ 1 - x ^ 2 := by
    nlinarith [mul_nonneg subpos addpos]
  simp only [originalIntegrand, smul_eq_mul, mul_one]
  rw [← Real.mul_rpow subpos addpos,
    show (1 - x) * (1 + x) = 1 - x ^ 2 by ring,
    show (-1 / 2 : ℝ) = -(1 / 2) by ring,
    Real.rpow_neg nonnegative,
    Real.sqrt_eq_rpow]

private theorem arc_sin_integral : (∫ x in (-1 : ℝ)..1, (Real.sqrt (1 - x ^ 2))⁻¹) = Real.pi := by
  let a := -Real.pi / 2
  let b := Real.pi / 2
  have h : a ≤ b := by dsimp [a,b]; linarith [Real.pi_pos]
  have range_left : Real.sin a = -1 := by
    change Real.sin (-Real.pi / 2) = -1
    rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  have range_right : Real.sin b = 1 := Real.sin_pi_div_two
  have derivative (t : ℝ) (_ : t ∈ Ioo (min a b) (max a b)) : HasDerivAt Real.sin (Real.cos t) t :=
    Real.hasDerivAt_sin t
  have nonnegative (t : ℝ) (ht : t ∈ Ioo (min a b) (max a b)) : 0 ≤ Real.cos t := by
    rw [min_eq_left h, max_eq_right h] at ht
    exact (Real.cos_pos_of_mem_Ioo (by simpa only [a,b,neg_div] using ht)).le
  have changed := integral_comp_mul_deriv_of_deriv_nonneg
    (g := fun x : ℝ => (Real.sqrt (1 - x ^ 2))⁻¹) Real.continuous_sin.continuousOn derivative nonnegative
  rw [range_left, range_right] at changed
  refine changed.symm.trans ?_
  have eval : (∫ t in a..b, ((fun x : ℝ => (Real.sqrt (1 - x ^ 2))⁻¹) ∘ Real.sin) t * Real.cos t) =
      ∫ _ in a..b, (1 : ℝ) := by
    rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have cpos := Real.cos_pos_of_mem_Ioo (show t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) by
      simpa only [a,b,neg_div] using ht)
    have square : 1 - Real.sin t ^ 2 = Real.cos t ^ 2 := by linarith [Real.sin_sq_add_cos_sq t]
    simp only [Function.comp_apply, square, Real.sqrt_sq cpos.le, inv_mul_cancel₀ cpos.ne']
  rw [eval, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  dsimp [a,b]
  ring

/-- Math Workspace anchor: h-2155f2b92d37af39
The sine substitution gives the exact value of both integrals in this exercise. -/
theorem arcsine_integrals : (∫ x in (-1 : ℝ)..1, (Real.sqrt (1 - x ^ 2))⁻¹) = Real.pi ∧
    (∫ t : ℝ, arcsineProfile t) = Real.pi := by
  have equality := (tanhSinh_change_of_variables (w := fun _ => (1 : ℝ))
    (by norm_num : (-1 : ℝ) < -1 / 2) (by norm_num : (-1 : ℝ) < -1 / 2) continuousOn_const).2.2
  simp only [arcsineProfile_eq] at equality
  have equal_original : (∫ x in (-1 : ℝ)..1, originalIntegrand (-1 / 2) (-1 / 2) (fun _ => (1 : ℝ)) x) =
      ∫ x in (-1 : ℝ)..1, (Real.sqrt (1 - x ^ 2))⁻¹ := by
    have h : (-1 : ℝ) ≤ 1 := by norm_num
    rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo (fun _ hx => inverse_sqrt_weight hx)
  rw [equal_original, arc_sin_integral] at equality
  exact ⟨arc_sin_integral, equality.symm⟩

private theorem lower_cosh_exp (y : ℝ) : Real.exp |y| / 2 ≤ Real.cosh y := by
  rw [← Real.cosh_abs y, Real.cosh_eq]
  linarith [Real.exp_pos (-|y|)]

private theorem upper_cosh_exp (y : ℝ) : Real.cosh y ≤ Real.exp |y| := by
  rw [← Real.cosh_abs y, Real.cosh_eq]
  have ordered := Real.exp_le_exp.mpr (show -|y| ≤ |y| by linarith [abs_nonneg y])
  linarith

private theorem lower_abs_sinh_exp {t : ℝ} (ht : 1 ≤ |t|) : Real.exp |t| / 4 ≤ |Real.sinh t| := by
  have abs_sinh : |Real.sinh t| = Real.sinh |t| := by
    rcases le_total 0 t with ht' | ht'
    · simp [abs_of_nonneg ht', Real.sinh_nonneg_iff.mpr ht']
    · rw [abs_of_nonpos ht', Real.sinh_neg, abs_of_nonpos (Real.sinh_nonpos_iff.mpr ht')]
  rw [abs_sinh, Real.sinh_eq]
  have twice : (2 : ℝ) ≤ Real.exp (|t| + |t|) := (by linarith : (2 : ℝ) ≤ |t| + |t| + 1).trans
    (Real.add_one_le_exp _)
  rw [Real.exp_add] at twice
  have decay : Real.exp (-|t|) ≤ Real.exp |t| / 2 := by
    rw [Real.exp_neg]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr twice
  linarith

/-- Math Workspace anchor: h-2155f2b92d37af39
The real arcsine profile admits a uniform double-exponential estimate on both tails. -/
theorem arcsine_profile_double_exponential : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ t : ℝ, |arcsineProfile t| ≤ A * Real.exp (-B * Real.exp |t|) := by
  let B := scale / 8
  let A := 16 + scale * Real.exp 1 * Real.exp (B * Real.exp 1)
  have bp : 0 < B := by dsimp [B]; positivity [scale_pos]
  have boundA : (16 : ℝ) ≤ A := le_add_of_nonneg_right (by positivity [scale_pos])
  refine ⟨A, B, by linarith, bp, fun t => ?_⟩
  have nonnegative : 0 ≤ arcsineProfile t := by unfold arcsineProfile; positivity [scale_pos, Real.cosh_pos t]
  rw [abs_of_nonneg nonnegative]
  by_cases far : 1 ≤ |t|
  · have height_lb : scale / 4 * Real.exp |t| ≤ |height t| := by
      rw [height, abs_mul, abs_of_pos scale_pos]
      linarith [mul_le_mul_of_nonneg_left (lower_abs_sinh_exp far) scale_pos.le]
    have h := Real.exp_le_exp.mpr (neg_le_neg height_lb)
    have c := lower_cosh_exp (height t)
    have tops : arcsineProfile t ≤ (2 * scale) * Real.exp |t| * Real.exp (-|height t|) := by
      unfold arcsineProfile
      calc
        _ ≤ scale * Real.exp |t| / Real.cosh (height t) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (upper_cosh_exp t) scale_pos.le) (Real.cosh_pos _).le
        _ ≤ scale * Real.exp |t| / (Real.exp |height t| / 2) :=
          div_le_div_of_nonneg_left (by positivity [scale_pos]) (by positivity) c
        _ = _ := by rw [Real.exp_neg]; ring
    have rate : -(scale / 4 * Real.exp |t|) = -B * Real.exp |t| + -B * Real.exp |t| := by
      dsimp [B]
      ring
    have absorb : Real.exp |t| * Real.exp (-B * Real.exp |t|) ≤ B⁻¹ := by
      have epos := Real.exp_pos (B * Real.exp |t|)
      have elower : B * Real.exp |t| ≤ Real.exp (B * Real.exp |t|) := by
        linarith [Real.add_one_le_exp (B * Real.exp |t|)]
      have quotient : Real.exp |t| / Real.exp (B * Real.exp |t|) ≤ B⁻¹ := by
        apply (div_le_iff₀ epos).mpr
        rw [inv_mul_eq_div]
        exact (le_div_iff₀ bp).mpr (by simpa only [mul_comm] using elower)
      simpa only [neg_mul, Real.exp_neg, div_eq_mul_inv] using quotient
    calc
      _ ≤ (2 * scale) * Real.exp |t| * Real.exp (-(scale / 4 * Real.exp |t|)) :=
        tops.trans (mul_le_mul_of_nonneg_left h (by positivity [scale_pos]))
      _ = (2 * scale) * (Real.exp |t| * Real.exp (-B * Real.exp |t|)) * Real.exp (-B * Real.exp |t|) := by
        rw [rate, Real.exp_add]
        ring
      _ ≤ (2 * scale) * B⁻¹ * Real.exp (-B * Real.exp |t|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left absorb (by positivity [scale_pos])) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [show 2 * scale * B⁻¹ = 16 by dsimp [B]; field_simp [scale_pos.ne']; ring]
        exact boundA
  · have inside : |t| ≤ 1 := (lt_of_not_ge far).le
    have upper := (upper_cosh_exp t).trans (Real.exp_le_exp.mpr inside)
    have mass : arcsineProfile t ≤ scale * Real.exp 1 := by
      unfold arcsineProfile
      exact (div_le_self (by positivity [scale_pos, Real.cosh_pos t]) (Real.one_le_cosh _)).trans
        (mul_le_mul_of_nonneg_left upper scale_pos.le)
    have factor : Real.exp (-(B * Real.exp 1)) ≤ Real.exp (-B * Real.exp |t|) := by
      apply Real.exp_le_exp.mpr
      linarith [mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr inside) bp.le]
    calc
      _ ≤ scale * Real.exp 1 := mass
      _ = (scale * Real.exp 1 * Real.exp (B * Real.exp 1)) * Real.exp (-(B * Real.exp 1)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by norm_num) : _ ≤ A) factor
        (Real.exp_pos _).le (by positivity [scale_pos])

/-- The stable formula uses an exponential with a nonpositive argument. -/
def stableLogCosh (y : ℝ) : ℝ := |y| + Real.log (1 + Real.exp (-2 * |y|)) - Real.log 2

/-- Math Workspace anchor: h-a34be1b35900c9ee
This is the exact logarithm of cosh, with the cancellation already performed. -/
theorem stableLogCosh_eq (y : ℝ) : stableLogCosh y = Real.log (Real.cosh y) := by
  have expon : Real.exp |y| * Real.exp (-2 * |y|) = Real.exp (-|y|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have factored : Real.cosh y = Real.exp |y| * (1 + Real.exp (-2 * |y|)) / 2 := by
    rw [← Real.cosh_abs y, Real.cosh_eq, mul_add, mul_one, expon]
  rw [stableLogCosh, factored, Real.log_div (by positivity) (by norm_num),
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]

/-- Math Workspace anchor: h-0376670818f9082e
The original positive profile is recovered by exponentiating the stable log-domain expression. -/
theorem arcsine_stable_log (t : ℝ) :
    Real.log (arcsineProfile t) = Real.log scale + stableLogCosh t - stableLogCosh (height t) ∧
    Real.exp (Real.log scale + stableLogCosh t - stableLogCosh (height t)) = arcsineProfile t ∧
    -2 * |t| ≤ 0 ∧ -2 * |height t| ≤ 0 := by
  have profile_pos : 0 < arcsineProfile t := by unfold arcsineProfile; positivity [scale_pos, Real.cosh_pos t]
  have logeq : Real.log (arcsineProfile t) = Real.log scale + stableLogCosh t - stableLogCosh (height t) := by
    rw [stableLogCosh_eq, stableLogCosh_eq, arcsineProfile, Real.log_div (by positivity [scale_pos, Real.cosh_pos t])
      (Real.cosh_pos _).ne', Real.log_mul scale_pos.ne' (Real.cosh_pos t).ne']
  exact ⟨logeq, by rw [← logeq, Real.exp_log profile_pos], by linarith [abs_nonneg t],
    by linarith [abs_nonneg (height t)]⟩

end
end MathLibrary.NumericalAnalysis.Quadrature.TanhSinh
