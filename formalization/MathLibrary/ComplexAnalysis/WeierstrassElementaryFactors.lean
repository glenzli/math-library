import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral

namespace MathLibrary.ComplexAnalysis
open Complex Set Filter
open scoped Topology BigOperators

noncomputable section

/-- Math Workspace anchor: h-079523356716ba83 -/
def logarithmUnitSeries (w : ℂ) : ℂ :=
  ∑' n : ℕ, (-1:ℂ)^(n+1) * w^n / (n:ℂ)

/-- Math Workspace anchor: h-079523356716ba83 -/
theorem logarithmUnitSeries_eq_log {w : ℂ} (hw : ‖w‖<1) :
    HasSum (fun n : ℕ => (-1:ℂ)^(n+1) * w^n / (n:ℂ)) (logarithmUnitSeries w) ∧
    logarithmUnitSeries w = Complex.log (1+w) := by
  have hs := Complex.hasSum_taylorSeries_log hw
  exact ⟨hs.summable.hasSum, hs.tsum_eq⟩

/-- Math Workspace anchor: h-079523356716ba83 -/
theorem logarithmUnitSeries_positive_index {w : ℂ} (hw : ‖w‖<1) :
    HasSum (fun n : ℕ => (-1:ℂ)^(n+2) * w^(n+1) / ((n+1:ℕ):ℂ))
      (logarithmUnitSeries w) := by
  have hs := (logarithmUnitSeries_eq_log hw).1
  have h := (hasSum_nat_add_iff' 1).mpr hs
  simpa using h

/-- Math Workspace anchor: h-079523356716ba83 -/
theorem logarithmUnitSeries_exp {w : ℂ} (hw : ‖w‖<1) :
    Complex.exp (logarithmUnitSeries w) = 1+w := by
  rw [(logarithmUnitSeries_eq_log hw).2]
  exact Complex.exp_log (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hw))

/-- Math Workspace anchor: h-079523356716ba83 -/
theorem logarithmUnitSeries_half_bound {w : ℂ} (hw : ‖w‖≤1/2) :
    ‖logarithmUnitSeries w‖ ≤ 2*‖w‖ := by
  rw [(logarithmUnitSeries_eq_log (hw.trans_lt (by norm_num))).2]
  exact (Complex.norm_log_one_add_half_le_self hw).trans (by linarith [norm_nonneg w])

/-- Math Workspace anchor: h-e0412202fb5dc323 -/
def weierstrassElementaryExponent (p : ℕ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range p, w^(k+1) / (k+1 : ℂ)

/-- Math Workspace anchor: h-e0412202fb5dc323 -/
def weierstrassElementaryFactor (p : ℕ) (w : ℂ) : ℂ :=
  (1-w)*Complex.exp (weierstrassElementaryExponent p w)

/-- Math Workspace anchor: h-e0412202fb5dc323 -/
theorem weierstrassElementaryFactor_zero_parameter (w : ℂ) :
    weierstrassElementaryFactor 0 w = 1-w := by
  simp [weierstrassElementaryFactor,weierstrassElementaryExponent]

/-- Math Workspace anchor: h-e0412202fb5dc323 -/
theorem weierstrassElementaryFactor_entire (p : ℕ) :
    Differentiable ℂ (weierstrassElementaryFactor p) := by
  unfold weierstrassElementaryFactor weierstrassElementaryExponent
  fun_prop

/-- Math Workspace anchor: h-e0412202fb5dc323 -/
theorem weierstrassElementaryFactor_zero_iff (p : ℕ) (w : ℂ) :
    weierstrassElementaryFactor p w = 0 ↔ w=1 := by
  rw [weierstrassElementaryFactor,mul_eq_zero]
  simp only [Complex.exp_ne_zero,or_false,sub_eq_zero]
  exact eq_comm

/-- Math Workspace anchor: h-e0412202fb5dc323 -/
theorem weierstrassElementaryFactor_derivative_at_one (p : ℕ) :
    deriv (weierstrassElementaryFactor p) 1 = -Complex.exp (weierstrassElementaryExponent p 1) := by
  have hE : DifferentiableAt ℂ (fun w => Complex.exp (weierstrassElementaryExponent p w)) 1 := by
    unfold weierstrassElementaryExponent
    fun_prop
  have h := ((hasDerivAt_id (1:ℂ)).const_sub 1).mul hE.hasDerivAt
  simpa [weierstrassElementaryFactor] using h.deriv

/-- Math Workspace anchor: h-e0412202fb5dc323 -/
theorem weierstrassElementaryFactor_simple_zero (p : ℕ) :
    analyticOrderAt (weierstrassElementaryFactor p) 1 = 1 := by
  have ha : AnalyticAt ℂ (weierstrassElementaryFactor p) 1 :=
    ((weierstrassElementaryFactor_entire p).differentiableOn.analyticOnNhd isOpen_univ) 1 (mem_univ 1)
  apply ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · exact (weierstrassElementaryFactor_zero_iff p 1).2 rfl
  · rw [weierstrassElementaryFactor_derivative_at_one]
    exact neg_ne_zero.mpr (Complex.exp_ne_zero _)

end
end MathLibrary.ComplexAnalysis
