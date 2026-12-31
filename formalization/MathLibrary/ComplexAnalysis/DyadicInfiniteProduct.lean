import MathLibrary.ComplexAnalysis.DiskPowerDerivatives
import Mathlib.Analysis.Complex.CauchyIntegral

namespace MathLibrary.ComplexAnalysis
open Complex Metric Set Filter Function
open scoped Topology BigOperators

noncomputable section

/-- Math Workspace anchor: h-d31e2de731e80756 -/
def dyadicProduct (n : ℕ) (z : ℂ) : ℂ :=
  ∏ k ∈ Finset.range n, (1 + z ^ (2^k : ℕ))

/-- Math Workspace anchor: h-d31e2de731e80756 -/
theorem dyadicProduct_mul (n : ℕ) (z : ℂ) :
    (1-z) * dyadicProduct n z = 1-z^(2^n : ℕ) := by
  induction n with
  | zero => simp [dyadicProduct]
  | succ n ih =>
    rw [dyadicProduct, Finset.prod_range_succ, ← mul_assoc]
    change ((1-z)*dyadicProduct n z)*(1+z^(2^n : ℕ))=_
    rw [ih, pow_succ (2:ℕ), pow_mul]
    ring

private theorem dyadic_denominator_ne {z : ℂ} (hz : ‖z‖<1) : 1-z ≠ 0 := by
  intro h
  have he : z=1 := by linear_combination -h
  simp [he] at hz

/-- Math Workspace anchor: h-d31e2de731e80756 -/
theorem dyadicProduct_error_bound (n : ℕ) {r : ℝ} {z : ℂ}
    (hz : ‖z‖≤r) (hr : r<1) :
    ‖dyadicProduct n z - 1/(1-z)‖ ≤ r^(2^n : ℕ)/(1-r) := by
  have hd := dyadic_denominator_ne (hz.trans_lt hr)
  have he : dyadicProduct n z - 1/(1-z) = -(z^(2^n : ℕ))/(1-z) := by
    apply (eq_div_iff hd).2
    have h := dyadicProduct_mul n z
    rw [sub_mul, div_mul_cancel₀ _ hd]
    linear_combination h
  rw [he, norm_div, norm_neg, norm_pow]
  have hlow : 1-r ≤ ‖1-z‖ := by
    have hb := norm_add_le (1-z : ℂ) z
    have ht : (1-z : ℂ) + z = 1 := by ring
    rw [ht,norm_one] at hb
    linarith
  exact (div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) _) (sub_pos.mpr hr) hlow).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz _) (sub_nonneg.mpr hr.le))

private theorem nat_le_dyadic_pow (n : ℕ) : n ≤ 2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hp : 1≤2^n := Nat.one_le_two_pow
    exact (Nat.add_le_add ih hp).trans (by omega)

/-- Math Workspace anchor: h-d31e2de731e80756 -/
theorem dyadicProduct_limit :
    TendstoLocallyUniformlyOn dyadicProduct (fun z : ℂ => 1/(1-z)) atTop
      (ball (0:ℂ) 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hn : K.Nonempty
  · obtain ⟨a,ha,hm⟩ := hK.exists_isMaxOn hn continuous_norm.continuousOn
    let r : ℝ := (‖a‖+1)/2
    have ha1 := mem_ball_zero_iff.mp (hKU ha)
    have hr : 0≤r := by dsimp [r]; positivity
    have hr1 : r<1 := by dsimp [r]; linarith
    have hKbound : ∀ z∈K, ‖z‖≤r := by
      intro z hz
      exact (hm hz).trans (by dsimp [r]; linarith)
    have hl : Tendsto (fun n : ℕ => r^n/(1-r)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).div_const (1-r)
    filter_upwards [hl.eventually (Iio_mem_nhds hε)] with n hn' z hz
    have hn2 := nat_le_dyadic_pow n
    have hp : r^(2^n : ℕ) ≤ r^n := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn2
      rw [hk,pow_add]
      calc
        _ ≤ r^n*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr1.le) (pow_nonneg hr _)
        _ = _ := mul_one _
    rw [dist_eq_norm, norm_sub_rev]
    exact (dyadicProduct_error_bound n (hKbound z hz) hr1).trans_lt
      ((div_le_div_of_nonneg_right hp (sub_nonneg.mpr hr1.le)).trans_lt hn')
  · exact Filter.Eventually.of_forall fun _ z hz => (hn ⟨z,hz⟩).elim

/-- Math Workspace anchor: h-d31e2de731e80756 -/
theorem dyadicProduct_holomorphic_extension :
    DifferentiableOn ℂ (fun z : ℂ => 1/(1-z)) ({1}ᶜ : Set ℂ) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hz))
  have hnum : DifferentiableAt ℂ (fun _ : ℂ => (1:ℂ)) z := by fun_prop
  have hden : DifferentiableAt ℂ (fun w : ℂ => 1-w) z := by fun_prop
  exact hnum.div hden hn

/-- Math Workspace anchor: h-d31e2de731e80756 -/
theorem dyadicProduct_no_entire_extension :
    ¬ ∃ F : ℂ→ℂ, Differentiable ℂ F ∧ EqOn F (fun z : ℂ => 1/(1-z)) (ball (0:ℂ) 1) := by
  rintro ⟨F,hF,hEq⟩
  let G := fun z : ℂ => (1-z)*F z
  have hG : Differentiable ℂ G := by dsimp [G]; fun_prop
  have he : G =ᶠ[𝓝 (0:ℂ)] (fun _ => (1:ℂ)) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    dsimp [G]
    rw [hEq hz, mul_one_div_cancel (dyadic_denominator_ne (mem_ball_zero_iff.mp hz))]
  have hGa : AnalyticOnNhd ℂ G univ := hG.differentiableOn.analyticOnNhd isOpen_univ
  have hc : AnalyticOnNhd ℂ (fun _ : ℂ => (1:ℂ)) univ := analyticOnNhd_const
  have hg := hGa.eq_of_eventuallyEq hc he
  have h := congrFun hg (1:ℂ)
  simp [G] at h

/-- Math Workspace anchor: h-d31e2de731e80756 -/
theorem dyadicProduct_simple_pole :
    Set.EqOn (fun z : ℂ => (z-1)*(1/(1-z))) (fun _ => (-1:ℂ)) ({1}ᶜ : Set ℂ) := by
  intro z hz
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hz))
  change (z-1)*(1/(1-z)) = -1
  rw [mul_one_div, div_eq_iff hn]
  ring

end
end MathLibrary.ComplexAnalysis
