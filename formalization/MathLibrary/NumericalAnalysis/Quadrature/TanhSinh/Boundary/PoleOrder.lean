import MathLibrary.NumericalAnalysis.Quadrature.TanhSinh.Substitution.RealTransform
import Mathlib.Analysis.Meromorphic.Order

/-! # The first boundary poles of the arcsine tanh–sinh profile -/

open Complex

namespace MathLibrary.NumericalAnalysis.Quadrature.TanhSinh

noncomputable section

/-- The half-width determined by the first boundary zeros of the denominator. -/
abbrev halfWidth : ℝ := Real.pi / 2

theorem halfWidth_pos : 0 < halfWidth := by dsimp [halfWidth]; positivity

/-- The inner tanh–sinh coordinate at a complex input. -/
def complexHeight (z : ℂ) : ℂ := (halfWidth : ℂ) * Complex.sinh z

/-- The denominator in the complex form of the textbook profile. -/
def complexDenominator (z : ℂ) : ℂ := Complex.cosh (complexHeight z)

theorem complexHeight_real (x : ℝ) : complexHeight (x : ℂ) = (height x : ℂ) := by
  simp only [complexHeight, height, Complex.ofReal_mul, Complex.ofReal_sinh]

theorem complexHeight_hasDerivAt (z : ℂ) :
    HasDerivAt complexHeight ((halfWidth : ℂ) * Complex.cosh z) z :=
  (Complex.hasDerivAt_sinh z).const_mul _

/-- The imaginary point on the upper boundary of the strip. -/
def upperPole : ℂ := (halfWidth : ℂ) * I

/-- The meromorphic continuation of the real arcsine profile. -/
def arcsineComplexProfile (z : ℂ) : ℂ := (halfWidth : ℂ) * Complex.cosh z / complexDenominator z

theorem arcsineComplexProfile_real (x : ℝ) : arcsineComplexProfile (x : ℂ) = (arcsineProfile x : ℂ) := by
  rw [arcsineComplexProfile, complexDenominator, complexHeight_real, arcsineProfile]
  simp only [← Complex.ofReal_cosh, ← Complex.ofReal_mul, ← Complex.ofReal_div]

private theorem upperCosh : Complex.cosh upperPole = 0 := by
  rw [upperPole, Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]

private theorem upperSinh : Complex.sinh upperPole = I := by
  rw [upperPole, Complex.sinh_mul_I, ← Complex.ofReal_sin, Real.sin_pi_div_two,
    Complex.ofReal_one, one_mul]

private theorem boundaryValues {z : ℂ} (hz : z = upperPole ∨ z = -upperPole) :
    Complex.cosh z = 0 ∧ Complex.sinh z ≠ 0 ∧ complexHeight z = z := by
  rcases hz with rfl | rfl
  · exact ⟨upperCosh, by rw [upperSinh]; exact I_ne_zero, by rw [complexHeight, upperSinh]; rfl⟩
  · refine ⟨by rw [Complex.cosh_neg, upperCosh], ?_, ?_⟩
    · rw [Complex.sinh_neg, upperSinh, neg_ne_zero]; exact I_ne_zero
    · rw [complexHeight, Complex.sinh_neg, upperSinh, mul_neg]; rfl

/-- Math Workspace anchor: h-b35d9281d189d292
At either boundary point the numerator and denominator both vanish.
The inner coordinate has zero first derivative and nonzero second derivative. -/
theorem boundary_values {z : ℂ} (hz : z = upperPole ∨ z = -upperPole) :
    Complex.cosh z = 0 ∧ complexDenominator z = 0 ∧ deriv complexHeight z = 0 ∧
      deriv (deriv complexHeight) z ≠ 0 := by
  obtain ⟨hcos, hsin, hheight⟩ := boundaryValues hz
  have const_ne : (halfWidth : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr halfWidth_pos.ne'
  have first_deriv : deriv complexHeight = fun t => (halfWidth : ℂ) * Complex.cosh t :=
    funext fun t => (complexHeight_hasDerivAt t).deriv
  refine ⟨hcos, by rw [complexDenominator, hheight, hcos], by simp only [first_deriv, hcos, mul_zero], ?_⟩
  rw [first_deriv, ((Complex.hasDerivAt_cosh z).const_mul (halfWidth : ℂ)).deriv]
  exact mul_ne_zero const_ne hsin

private theorem cosh_order_one {z : ℂ} (hc : Complex.cosh z = 0) (hs : Complex.sinh z ≠ 0) :
    analyticOrderAt Complex.cosh z = 1 :=
  (Complex.analyticAt_cosh (x := z)).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hc
    (by rwa [(Complex.hasDerivAt_cosh z).deriv])

private theorem height_difference_order {z : ℂ} (hc : Complex.cosh z = 0) (hs : Complex.sinh z ≠ 0) :
    analyticOrderAt (fun t => complexHeight t - complexHeight z) z = 2 := by
  let q := fun t : ℂ => Complex.sinh ((t - z) / 2)
  let c := (halfWidth : ℂ) * 2 * Complex.sinh z
  have q_analytic : AnalyticAt ℂ q z := by unfold q; fun_prop
  have q_deriv : HasDerivAt q (1 / 2) z := by
    have linear := ((hasDerivAt_id z).sub_const z).div_const 2
    simpa [q, Function.comp_def] using (Complex.hasDerivAt_sinh ((z - z) / 2)).comp z linear
  have q_order : analyticOrderAt q z = 1 :=
    q_analytic.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [q]) (by rw [q_deriv.deriv]; norm_num)
  have c_ne : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr halfWidth_pos.ne') (by norm_num)) hs
  have c_analytic : AnalyticAt ℂ (fun _ : ℂ => c) z := analyticAt_const
  have c_order : analyticOrderAt (fun _ : ℂ => c) z = 0 :=
    c_analytic.analyticOrderAt_eq_zero.mpr c_ne
  have factor : (fun t => complexHeight t - complexHeight z) = (fun _ : ℂ => c) * q ^ 2 := by
    funext t
    change complexHeight t - complexHeight z = c * q t ^ 2
    have shifted : Complex.sinh t = Complex.sinh z * (2 * q t ^ 2 + 1) := by
      conv_lhs => rw [show t = z + 2 * ((t - z) / 2) by ring, Complex.sinh_add, hc, zero_mul, add_zero,
        Complex.cosh_two_mul, Complex.cosh_sq]
      unfold q
      ring
    rw [complexHeight, shifted]
    unfold complexHeight c
    ring
  rw [factor, analyticOrderAt_mul c_analytic (q_analytic.pow 2), c_order, analyticOrderAt_pow q_analytic, q_order]
  norm_num

/-- Math Workspace anchor: h-73c2aef16677b464
The numerator has a simple zero and the composite denominator has a double zero. -/
theorem boundary_orders {z : ℂ} (hz : z = upperPole ∨ z = -upperPole) :
    analyticOrderAt Complex.cosh z = 1 ∧ analyticOrderAt complexDenominator z = 2 := by
  obtain ⟨hc, hs, height_eq⟩ := boundaryValues hz
  have h_analytic : AnalyticAt ℂ complexHeight z := by unfold complexHeight; fun_prop
  have outer := (Complex.analyticAt_cosh (x := complexHeight z)).analyticOrderAt_comp h_analytic
  refine ⟨cosh_order_one hc hs, ?_⟩
  change analyticOrderAt complexDenominator z =
    analyticOrderAt Complex.cosh (complexHeight z) * analyticOrderAt (fun t => complexHeight t - complexHeight z) z at outer
  rw [outer, height_difference_order hc hs, height_eq, cosh_order_one hc hs, one_mul]

/-- Math Workspace anchor: h-73c2aef16677b464
The actual arcsine profile has a simple pole at either boundary point. -/
theorem arcsine_boundary_pole {z : ℂ} (hz : z = upperPole ∨ z = -upperPole) :
    meromorphicOrderAt arcsineComplexProfile z = -1 ∧ ¬ AnalyticAt ℂ arcsineComplexProfile z := by
  let numerator := fun t => (halfWidth : ℂ) * Complex.cosh t
  have hn : AnalyticAt ℂ numerator z := by unfold numerator; fun_prop
  have hd : AnalyticAt ℂ complexDenominator z := by unfold complexDenominator complexHeight; fun_prop
  have hc : analyticOrderAt (fun _ : ℂ => (halfWidth : ℂ)) z = 0 :=
    analyticAt_const.analyticOrderAt_eq_zero.mpr (Complex.ofReal_ne_zero.mpr halfWidth_pos.ne')
  obtain ⟨hcos, hden⟩ := boundary_orders hz
  have hnum : analyticOrderAt numerator z = 1 := by
    change analyticOrderAt ((fun _ => (halfWidth : ℂ)) * Complex.cosh) z = 1
    rw [analyticOrderAt_mul analyticAt_const (Complex.analyticAt_cosh (x := z)), hc, hcos, zero_add]
  have order : meromorphicOrderAt arcsineComplexProfile z = -1 := by
    change meromorphicOrderAt (numerator / complexDenominator) z = -1
    rw [meromorphicOrderAt_div hn.meromorphicAt hd.meromorphicAt, hn.meromorphicOrderAt_eq,
      hd.meromorphicOrderAt_eq, hnum, hden]
    change ((1 : ℤ) : WithTop ℤ) - ((2 : ℤ) : WithTop ℤ) = ((-1 : ℤ) : WithTop ℤ)
    exact congrArg (fun n : ℤ => (n : WithTop ℤ)) (show (1 : ℤ) - 2 = -1 by norm_num)
  refine ⟨order, fun analytic => ?_⟩
  have nonneg := analytic.meromorphicOrderAt_nonneg
  rw [order] at nonneg
  change ((0 : ℤ) : WithTop ℤ) ≤ ((-1 : ℤ) : WithTop ℤ) at nonneg
  rw [WithTop.coe_le_coe] at nonneg
  omega

/-- The uniform positive cosine used in the lower bound vanishes at the endpoint width. -/
theorem boundary_width_cosine : Real.cos halfWidth = 0 := Real.cos_pi_div_two

end
end MathLibrary.NumericalAnalysis.Quadrature.TanhSinh
