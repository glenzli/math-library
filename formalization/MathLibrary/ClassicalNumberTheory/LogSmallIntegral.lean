import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace MathLibrary.ClassicalNumberTheory

open Set MeasureTheory

/-- Actual integrand and integral from Section 18.2.
Math Workspace anchor: h-4056a2665149255d -/
noncomputable def logSmallIntegrand (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (((x-a)*(b-x))/x)^n / x

/-- Actual integral I_n.
Math Workspace anchor: h-4056a2665149255d -/
noncomputable def logSmallIntegral (a b : ℝ) (n : ℕ) : ℝ :=
  ∫ x in a..b, logSmallIntegrand a b n x

/-- Continuity on the actual closed interval and integrability.
Math Workspace anchor: h-4056a2665149255d -/
theorem logSmallIntegrand_integrable (a b : ℝ) (n : ℕ) (ha : 0<a) (hab : a≤b) :
    IntervalIntegrable (logSmallIntegrand a b n) volume a b := by
  have hcont : ContinuousOn (logSmallIntegrand a b n) (Icc a b) := by
    unfold logSmallIntegrand
    have hx : ∀ x ∈ Icc a b, x ≠ 0 := fun x hx => (ha.trans_le hx.1).ne'
    exact (((((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_const.sub continuousOn_id)).div continuousOn_id hx).pow n).div continuousOn_id hx)
  exact hcont.intervalIntegrable_of_Icc hab

/-- Strict positivity comes from the actual integrand, not a known bound on log 2.
Math Workspace anchor: h-4056a2665149255d -/
theorem logSmallIntegral_pos (a b : ℝ) (n : ℕ) (ha : 0<a) (hab : a<b) :
    0 < logSmallIntegral a b n := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (logSmallIntegrand_integrable a b n ha hab.le) _ hab
  intro x hx
  have hx0 := ha.trans hx.1
  have ha' : 0<x-a := sub_pos.mpr hx.1
  have hb' : 0<b-x := sub_pos.mpr hx.2
  unfold logSmallIntegrand
  positivity

/-- The two direct expansion identities with all powers and signs.
Math Workspace anchor: h-4056a2665149255d -/
theorem logSmallIntegrand_one_two (x : ℝ) (hx : x≠0) :
    logSmallIntegrand 1 2 1 x = -1+3/x-2/x^2 ∧
    logSmallIntegrand 1 2 2 x = x-6+13/x-12/x^2+4/x^3 := by
  unfold logSmallIntegrand
  constructor <;> field_simp <;> ring

/-- Exact actual first integral, evaluated via its explicit primitive.
Math Workspace anchor: h-4056a2665149255d -/
theorem logSmallIntegral_one : logSmallIntegral 1 2 1 = 3*Real.log 2-2 := by
  let F (x : ℝ) := -x + 3*Real.log x + 2*x⁻¹
  have hderiv : ∀ x ∈ uIcc (1:ℝ) 2, HasDerivAt F (logSmallIntegrand 1 2 1 x) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hx
    have hx0 : x≠0 := by linarith [hx.1]
    have h := (((hasDerivAt_id x).neg).add ((Real.hasDerivAt_log hx0).const_mul 3)).add
      ((hasDerivAt_inv hx0).const_mul 2)
    convert h using 1
    rw [(logSmallIntegrand_one_two x hx0).1]
    field_simp
    ring
  unfold logSmallIntegral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (logSmallIntegrand_integrable 1 2 1 (by norm_num) (by norm_num))]
  norm_num [F,Real.log_one]
  ring

/-- Exact second integral, evaluated by the actual expanded primitive.
Math Workspace anchor: h-4056a2665149255d -/
theorem logSmallIntegral_two : logSmallIntegral 1 2 2 = 13*Real.log 2-9 := by
  let F (x : ℝ) := (1/2:ℝ)*x^2 - 6*x + 13*Real.log x + 12*x⁻¹ - 2*(x⁻¹)^2
  have hderiv : ∀ x ∈ uIcc (1:ℝ) 2, HasDerivAt F (logSmallIntegrand 1 2 2 x) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (1:ℝ)≤2)] at hx
    have hx0 : x≠0 := by linarith [hx.1]
    have hid := hasDerivAt_id x
    have hinv := hasDerivAt_inv hx0
    have h := (((((hid.pow 2).const_mul (1/2:ℝ)).sub (hid.const_mul 6)).add
      ((Real.hasDerivAt_log hx0).const_mul 13)).add (hinv.const_mul 12)).sub ((hinv.pow 2).const_mul 2)
    convert h using 1
    rw [(logSmallIntegrand_one_two x hx0).2]
    norm_num [id_eq]
    field_simp
    ring
  unfold logSmallIntegral
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (logSmallIntegrand_integrable 1 2 2 (by norm_num) (by norm_num))]
  norm_num [F,Real.log_one]
  ring

/-- The two actual integrals imply the two rational lower bounds, with the
second strictly stronger (27>26).
Math Workspace anchor: h-4056a2665149255d -/
theorem logSmallIntegral_lower_bounds :
    (2:ℝ)/3 < Real.log 2 ∧ (9:ℝ)/13 < Real.log 2 ∧ (2:ℝ)/3 < (9:ℝ)/13 := by
  have h1 := logSmallIntegral_pos 1 2 1 (by norm_num) (by norm_num)
  have h2 := logSmallIntegral_pos 1 2 2 (by norm_num) (by norm_num)
  rw [logSmallIntegral_one] at h1
  rw [logSmallIntegral_two] at h2
  exact ⟨by linarith,by linarith,by norm_num⟩

end MathLibrary.ClassicalNumberTheory
