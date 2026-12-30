import MathLibrary.ComplexAnalysis.Chapter9Winding
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Order

namespace MathLibrary.ComplexAnalysis

open Complex Metric Real Set Filter MeasureTheory intervalIntegral
open scoped Topology ENat

noncomputable section

def twoRootPolynomial (z : ℂ) : ℂ := (z - 1)^2 * (z + 2)^3
def twoRootLogDerivative (z : ℂ) : ℂ := deriv twoRootPolynomial z / twoRootPolynomial z
def twoRootCircle (r : ℝ) : ℝ → ℂ := twoRootPolynomial ∘ circleMap 0 r
def twoRootNormalizedIntegral (r : ℝ) : ℂ :=
  (∮ z in C(0,r), twoRootLogDerivative z) / (2 * π * I)

/-- Math Workspace anchor: h-c96a75da544a85fd -/
theorem twoRootPolynomial_analytic (z : ℂ) : AnalyticAt ℂ twoRootPolynomial z := by
  unfold twoRootPolynomial
  fun_prop

/-- Math Workspace anchor: h-c96a75da544a85fd -/
theorem twoRootPolynomial_zero_iff (z : ℂ) :
    twoRootPolynomial z = 0 ↔ z = 1 ∨ z = -2 := by
  simp only [twoRootPolynomial, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
    pow_eq_zero_iff (by decide : 3 ≠ 0), sub_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      linear_combination h
  · rintro (rfl | rfl) <;> norm_num

/-- Math Workspace anchor: h-c96a75da544a85fd -/
theorem twoRootPolynomial_orders :
    analyticOrderAt twoRootPolynomial 1 = 2 ∧ analyticOrderAt twoRootPolynomial (-2) = 3 := by
  constructor
  · apply ((twoRootPolynomial_analytic 1).analyticOrderAt_eq_natCast (n := 2)).2
    refine ⟨fun z => (z+2)^3, by fun_prop, by norm_num, ?_⟩
    filter_upwards [] with z
    simp [twoRootPolynomial, smul_eq_mul]
  · apply ((twoRootPolynomial_analytic (-2)).analyticOrderAt_eq_natCast (n := 3)).2
    refine ⟨fun z => (z-1)^2, by fun_prop, by norm_num, ?_⟩
    filter_upwards [] with z
    simp [twoRootPolynomial, smul_eq_mul, sub_neg_eq_add, mul_comm]

private theorem twoRootPolynomial_hasDerivAt (z : ℂ) :
    HasDerivAt twoRootPolynomial
      (2*(z-1)*(z+2)^3 + (z-1)^2*3*(z+2)^2) z := by
  have h := (((hasDerivAt_id z).sub_const (1:ℂ)).pow 2).mul
    (((hasDerivAt_id z).add_const (2:ℂ)).pow 3)
  convert h using 1; simp; ring

/-- Math Workspace anchor: h-c96a75da544a85fd -/
theorem twoRootLogDerivative_fractions {z : ℂ} (h1 : z ≠ 1) (h2 : z ≠ -2) :
    twoRootLogDerivative z = 2*(z-1)⁻¹ + 3*(z+2)⁻¹ := by
  have h2' : z + 2 ≠ 0 := fun h => h2 (by linear_combination h)
  rw [twoRootLogDerivative, (twoRootPolynomial_hasDerivAt z).deriv, twoRootPolynomial]
  field_simp [sub_ne_zero.mpr h1, h2']

private theorem twoRootKernel (a : ℂ) (r : ℝ) (hr : 0 ≤ r) (ha : a ∉ sphere 0 r) :
    (∮ z in C(0,r), (z-a)⁻¹) = if ‖a‖ < r then (2 * π * I : ℂ) else 0 := by
  by_cases h : ‖a‖ < r
  · rw [if_pos h, circleIntegral.integral_sub_inv_of_mem_ball (by simpa [mem_ball] using h)]
  · rw [if_neg h]
    have hw : a ∉ closedBall 0 r := fun hmem =>
      ha (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hmem) (not_lt.mp (by simpa using h))))
    have hd : DifferentiableOn ℂ (fun z : ℂ => (z-a)⁻¹) (closedBall 0 r) :=
      (differentiable_id.sub_const a).differentiableOn.inv
        (fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hw))
    exact (hd.diffContOnCl_ball Subset.rfl).circleIntegral_eq_zero hr

private theorem twoRootKernel_integrable (q a : ℂ) (r : ℝ) (hr : 0 ≤ r) (ha : a ∉ sphere 0 r) :
    CircleIntegrable (fun z : ℂ => q*(z-a)⁻¹) 0 r :=
  (continuousOn_const.mul ((continuous_id.sub continuous_const).continuousOn.inv₀
    (fun _ hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz ha)))).circleIntegrable hr

private theorem twoRoot_off_boundary {r : ℝ} (h1 : r ≠ 1) (h2 : r ≠ 2) :
    (1 : ℂ) ∉ sphere 0 r ∧ (-2 : ℂ) ∉ sphere 0 r := by
  constructor <;> intro h
  · exact h1 (by simpa using (mem_sphere.mp h).symm)
  · exact h2 (by simpa using (mem_sphere.mp h).symm)

/-- Math Workspace anchor: h-c96a75da544a85fd -/
theorem twoRootNormalizedIntegral_formula {r : ℝ} (hr : 0 ≤ r) (h1 : r ≠ 1) (h2 : r ≠ 2) :
    twoRootNormalizedIntegral r = (if 1 < r then 2 else 0) + (if 2 < r then 3 else 0) := by
  obtain ⟨ha,hb⟩ := twoRoot_off_boundary h1 h2
  have heq : EqOn twoRootLogDerivative (fun z => 2*(z-1)⁻¹ + 3*(z-(-2))⁻¹) (sphere 0 r) := by
    intro z hz
    simpa only [sub_neg_eq_add] using twoRootLogDerivative_fractions
      (ne_of_mem_of_not_mem hz ha) (ne_of_mem_of_not_mem hz hb)
  rw [twoRootNormalizedIntegral, circleIntegral.integral_congr hr heq,
    circleIntegral.integral_add (twoRootKernel_integrable 2 1 r hr ha) (twoRootKernel_integrable 3 (-2) r hr hb),
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
    twoRootKernel 1 r hr ha, twoRootKernel (-2) r hr hb]
  simp only [norm_one, norm_neg, Complex.norm_two]
  by_cases hlt1 : 1 < r <;> by_cases hlt2 : 2 < r <;> simp [hlt1,hlt2]
  all_goals field_simp [Complex.two_pi_I_ne_zero]

private theorem twoRootCircle_smooth (r : ℝ) : ContDiff ℝ 1 (twoRootCircle r) := by
  change ContDiff ℝ 1 (fun s => (circleMap 0 r s - 1)^2 * (circleMap 0 r s + 2)^3)
  exact (((contDiff_circleMap 0 r).sub contDiff_const).pow 2).mul
    (((contDiff_circleMap 0 r).add contDiff_const).pow 3)

private theorem twoRootCircle_piecewise (r : ℝ) :
    IsPiecewiseC1CurveOn (twoRootCircle r) 0 (2*π) := by
  refine ⟨Real.two_pi_pos, ?_⟩
  refine ⟨{ count := 1
            node := fun n => (n : ℝ) * (2*π)
            start := by simp
            finish := by simp
            increasing := ?_
            continuous := (twoRootCircle_smooth r).continuous.continuousOn
            smooth := fun _ _ => (twoRootCircle_smooth r).contDiffOn }⟩
  intro x hx y hy hxy
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hxy) Real.two_pi_pos

private theorem twoRootCircle_closed (r : ℝ) :
    IsClosedComplexCurveOn (twoRootCircle r) 0 (2*π) := by
  unfold IsClosedComplexCurveOn twoRootCircle
  have h := periodic_circleMap 0 r 0
  simpa using congrArg twoRootPolynomial h.symm

private theorem twoRootCircle_nonzero {r : ℝ} (hr : 0 ≤ r) (h1 : r ≠ 1) (h2 : r ≠ 2)
    (s : ℝ) : twoRootCircle r s ≠ 0 := by
  obtain ⟨ha,hb⟩ := twoRoot_off_boundary h1 h2
  have hs := circleMap_mem_sphere 0 hr s
  intro h
  rcases (twoRootPolynomial_zero_iff _).mp h with h | h
  · exact ha (h ▸ hs)
  · exact hb (h ▸ hs)

private theorem twoRootCircle_deriv (r s : ℝ) :
    deriv (twoRootCircle r) s = deriv twoRootPolynomial (circleMap 0 r s) * deriv (circleMap 0 r) s := by
  let c := circleMap 0 r s
  let v := circleMap 0 r s * I
  have ha := (((hasDerivAt_circleMap 0 r s).sub_const (1:ℂ)).pow 2).mul
    (((hasDerivAt_circleMap 0 r s).add_const (2:ℂ)).pow 3)
  have hb : HasDerivAt (twoRootCircle r)
      ((2*(c-1)*(c+2)^3 + (c-1)^2*3*(c+2)^2)*v) s := by
    convert ha using 1; simp [c,v]; ring
  rw [hb.deriv, (twoRootPolynomial_hasDerivAt (circleMap 0 r s)).deriv, deriv_circleMap]

private theorem twoRootLogIntegral_eq (r : ℝ) :
    curveLogIntegral (twoRootCircle r) 0 (2*π) =
      (∮ z in C(0,r), twoRootLogDerivative z) := by
  unfold curveLogIntegral circleIntegral
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [twoRootCircle_deriv]
  change _ / twoRootPolynomial (circleMap 0 r s) = _
  rw [twoRootLogDerivative, smul_eq_mul]
  simp only [div_eq_mul_inv]
  ring

/-- Math Workspace anchor: h-c96a75da544a85fd -/
theorem twoRootWinding_eq_normalizedIntegral {r : ℝ} (hr : 0 ≤ r) (h1 : r ≠ 1) (h2 : r ≠ 2) :
    (curveWindingNumber (twoRootCircle r) 0 (2*π) : ℂ) = twoRootNormalizedIntegral r := by
  have h := (curveWindingNumber_eq_integral (twoRootCircle_piecewise r)
    (twoRootCircle_closed r) (fun s _ => twoRootCircle_nonzero hr h1 h2 s)).1
  simpa [twoRootLogIntegral_eq, twoRootNormalizedIntegral] using h

/-- Math Workspace anchor: h-c96a75da544a85fd -/
theorem twoRootCircle_counts :
    twoRootNormalizedIntegral (1/2) = 0 ∧
    twoRootNormalizedIntegral (3/2) = 2 ∧
    twoRootNormalizedIntegral 3 = 5 := by
  rw [twoRootNormalizedIntegral_formula (r:=1/2) (by norm_num) (by norm_num) (by norm_num),
    twoRootNormalizedIntegral_formula (r:=3/2) (by norm_num) (by norm_num) (by norm_num),
    twoRootNormalizedIntegral_formula (r:=3) (by norm_num) (by norm_num) (by norm_num)]
  norm_num

private theorem twoRoot_argumentChange_formula {r : ℝ} (hr : 0 ≤ r) (h1 : r ≠ 1) (h2 : r ≠ 2) (n : ℝ)
    (hn : twoRootNormalizedIntegral r = (n : ℂ)) :
    curveArgumentChange (twoRootCircle r) 0 (2*π) = (2*π)*n := by
  have h : curveWindingNumber (twoRootCircle r) 0 (2*π) = n :=
    Complex.ofReal_injective ((twoRootWinding_eq_normalizedIntegral hr h1 h2).trans hn)
  unfold curveWindingNumber at h
  exact ((div_eq_iff Real.two_pi_pos.ne').mp h).trans (mul_comm _ _)

/-- Math Workspace anchor: h-c96a75da544a85fd -/
theorem twoRootCircle_argumentChanges :
    curveArgumentChange (twoRootCircle (1/2)) 0 (2*π) = 0 ∧
    curveArgumentChange (twoRootCircle (3/2)) 0 (2*π) = 4*π ∧
    curveArgumentChange (twoRootCircle 3) 0 (2*π) = 10*π := by
  have h0 := twoRoot_argumentChange_formula (r:=1/2) (by norm_num) (by norm_num) (by norm_num) 0
    (by simpa using twoRootCircle_counts.1)
  have h2 := twoRoot_argumentChange_formula (r:=3/2) (by norm_num) (by norm_num) (by norm_num) 2
    (by simpa using twoRootCircle_counts.2.1)
  have h5 := twoRoot_argumentChange_formula (r:=3) (by norm_num) (by norm_num) (by norm_num) 5
    (by simpa using twoRootCircle_counts.2.2)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Math Workspace anchor: h-c96a75da544a85fd -/
theorem twoRootCircle_boundary_hits :
    (∃ s ∈ Icc (0:ℝ) (2*π), twoRootCircle 1 s = 0) ∧
    (∃ s ∈ Icc (0:ℝ) (2*π), twoRootCircle 2 s = 0) := by
  constructor
  · refine ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, ?_⟩
    simp [twoRootCircle, circleMap, twoRootPolynomial]
  · refine ⟨π, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
    simp [twoRootCircle, circleMap, Complex.exp_pi_mul_I, twoRootPolynomial]

/-- Math Workspace anchor: h-c96a75da544a85fd -/
theorem twoRootCircle_no_argument_on_bad_radii :
    ¬(∃ θ, IsContinuousArgumentOn (twoRootCircle 1) 0 (2*π) θ) ∧
    ¬(∃ θ, IsContinuousArgumentOn (twoRootCircle 2) 0 (2*π) θ) := by
  constructor
  · rintro ⟨θ,hθ⟩
    obtain ⟨s,hs,hzero⟩ := twoRootCircle_boundary_hits.1
    exact hθ.avoids_zero s hs hzero
  · rintro ⟨θ,hθ⟩
    obtain ⟨s,hs,hzero⟩ := twoRootCircle_boundary_hits.2
    exact hθ.avoids_zero s hs hzero

/-- Math Workspace anchor: h-c96a75da544a85fd -/
theorem twoRootLogDerivative_boundary_poles :
    meromorphicOrderAt twoRootLogDerivative 1 = -1 ∧
    meromorphicOrderAt twoRootLogDerivative (-2) = -1 := by
  constructor
  · have hEq : twoRootLogDerivative =ᶠ[𝓝[≠] (1:ℂ)]
        fun z => 2*(z-1)⁻¹ + 3*(z+2)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin (show (1:ℂ) ≠ -2 by norm_num)] with z hz hn
      exact twoRootLogDerivative_fractions hz hn
    rw [meromorphicOrderAt_congr hEq]
    apply (meromorphicOrderAt_eq_int_iff (by fun_prop)).2
    refine ⟨fun z => 2+3*(z-1)/(z+2), by fun_prop (disch := norm_num), by norm_num, ?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin (show (1:ℂ) ≠ -2 by norm_num)] with z hz hn
    rw [zpow_neg_one, smul_eq_mul]
    have h2 : z+2 ≠ 0 := fun h => hn (by linear_combination h)
    field_simp [sub_ne_zero.mpr hz,h2]
  · have hEq : twoRootLogDerivative =ᶠ[𝓝[≠] (-2:ℂ)]
        fun z => 2*(z-1)⁻¹ + 3*(z+2)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin (show (-2:ℂ) ≠ 1 by norm_num)] with z hz hn
      exact twoRootLogDerivative_fractions hn hz
    rw [meromorphicOrderAt_congr hEq]
    apply (meromorphicOrderAt_eq_int_iff (by fun_prop)).2
    refine ⟨fun z => 3+2*(z+2)/(z-1), by fun_prop (disch := norm_num), by norm_num, ?_⟩
    filter_upwards [self_mem_nhdsWithin, eventually_ne_nhdsWithin (show (-2:ℂ) ≠ 1 by norm_num)] with z hz hn
    rw [sub_neg_eq_add, zpow_neg_one, smul_eq_mul]
    have h2 : z+2 ≠ 0 := fun h => hz (Set.mem_singleton_iff.mpr (by linear_combination h))
    field_simp [sub_ne_zero.mpr hn,h2]; ring

end
end MathLibrary.ComplexAnalysis
