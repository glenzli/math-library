import MathLibrary.ComplexAnalysis.ConvexLinePrimitives
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Cauchy's disk formula in the textbook line-integral notation -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Metric Real Set intervalIntegral
open scoped BigOperators Topology

/-- Bridge to Mathlib's circle integral, with the same centered circle and direction. -/
theorem complexLineIntegral_circleMap_eq (f : ℂ → ℂ) (a : ℂ) (r : ℝ) :
    complexLineIntegral f (circleMap a r) 0 (2 * π) = circleIntegral f a r := by
  unfold complexLineIntegral circleIntegral
  apply integral_congr
  intro t _
  exact mul_comm _ _

theorem complexClosedBall_exists_larger_ball {U : Set ℂ} (hU : IsOpen U)
    {a : ℂ} {r : ℝ} (hr : 0 ≤ r) (hsub : closedBall a r ⊆ U) : ∃ R > r, ball a R ⊆ U := by
  obtain ⟨ε, he, hε⟩ := (isCompact_closedBall a r).exists_thickening_subset_open hU hsub
  rw [thickening_closedBall he hr] at hε
  exact ⟨ε + r, by linarith, hε⟩

/-- Math Workspace anchor: h-f4e51793b9cb31a4
A continuous integrand that is holomorphic off one point has zero triangle integral. -/
theorem complexTriangleCCWIntegral_eq_zero_off_point {f : ℂ → ℂ} {U : Set ℂ} {w a b c : ℂ}
    (hU : IsOpen U) (hw : w ∈ U) (hf : ContinuousOn f U) (hd : DifferentiableOn ℂ f (U \ {w}))
    (hT : complexClosedTriangle a b c ⊆ U) : complexTriangleCCWIntegral f a b c = 0 := by
  have hn := hU.mem_nhds hw
  have hg := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hn).mp
    ⟨hd, (hf w hw).continuousAt hn⟩
  exact complexTriangleCCWIntegral_eq_zero hT hg

theorem cauchyDifferenceQuotient_at_center (f : ℂ → ℂ) (w : ℂ) : dslope f w w = deriv f w :=
  dslope_same f w

theorem cauchyDifferenceQuotient_off_center (f : ℂ → ℂ) {w z : ℂ} (hz : z ≠ w) :
    dslope f w z = (f z - f w) / (z - w) := by
  rw [dslope_of_ne f hz, slope_fun_def_field]

theorem cauchyDifferenceQuotient_differentiableOn {f : ℂ → ℂ} {U : Set ℂ} {w : ℂ}
    (hU : IsOpen U) (hw : w ∈ U) (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (dslope f w) U :=
  (Complex.differentiableOn_dslope (hU.mem_nhds hw)).mpr hf

/-- Math Workspace anchor: h-3cdcc469209c0fd0 -/
theorem complexLineIntegral_kernel_inside {a w : ℂ} {r : ℝ} (hw : w ∈ ball a r) :
    complexLineIntegral (fun z => (z - w)⁻¹) (circleMap a r) 0 (2 * π) = 2 * (π : ℂ) * I := by
  rw [complexLineIntegral_circleMap_eq]
  exact circleIntegral.integral_sub_inv_of_mem_ball hw

/-- Math Workspace anchor: h-b337607a71173c1d
The closed-disk continuity form also applies to a function originally defined only on the disk. -/
theorem complexLineIntegral_disk_cauchy_of_continuousOn {f : ℂ → ℂ} {a w : ℂ} {r : ℝ}
    (hr : 0 < r) (hw : w ∈ ball a r) (hf : ContinuousOn f (closedBall a r))
    (hd : DifferentiableOn ℂ f (ball a r)) :
    (2 * (π : ℂ) * I)⁻¹ * complexLineIntegral (fun z => f z / (z - w)) (circleMap a r) 0 (2 * π) = f w := by
  have h : DiffContOnCl ℂ f (ball a r) := ⟨hd, by rwa [closure_ball a hr.ne']⟩
  rw [complexLineIntegral_circleMap_eq]
  simpa only [smul_eq_mul, inv_mul_eq_div] using h.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw

/-- Math Workspace anchor: h-3cdcc469209c0fd0
The Cauchy integral formula for a function holomorphic on a neighborhood of the closed disk. -/
theorem complexLineIntegral_disk_cauchy {f : ℂ → ℂ} {a w : ℂ} {r : ℝ} {U : Set ℂ}
    (hw : w ∈ ball a r) (hsub : closedBall a r ⊆ U) (hf : DifferentiableOn ℂ f U) :
    f w = (1 / (2 * (π : ℂ) * I)) * complexLineIntegral (fun z => f z / (z - w)) (circleMap a r) 0 (2 * π) := by
  simpa only [one_div] using (complexLineIntegral_disk_cauchy_of_continuousOn (pos_of_mem_ball hw) hw
    (hf.continuousOn.mono hsub) (hf.mono (ball_subset_closedBall.trans hsub))).symm

theorem complexLineIntegral_disk_cauchy_numerator {f : ℂ → ℂ} {a w : ℂ} {r : ℝ} {U : Set ℂ}
    (hw : w ∈ ball a r) (hsub : closedBall a r ⊆ U) (hf : DifferentiableOn ℂ f U) :
    complexLineIntegral (fun z => f z / (z - w)) (circleMap a r) 0 (2 * π) = (2 * (π : ℂ) * I) * f w := by
  rw [complexLineIntegral_circleMap_eq]
  simpa only [smul_eq_mul, inv_mul_eq_div] using (hf.diffContOnCl_ball hsub).circleIntegral_sub_inv_smul hw

theorem complexLineIntegral_disk_zero_of_continuousOn {f : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : ContinuousOn f (closedBall a r)) (hd : DifferentiableOn ℂ f (ball a r)) :
    complexLineIntegral f (circleMap a r) 0 (2 * π) = 0 := by
  have h : DiffContOnCl ℂ f (ball a r) := ⟨hd, by rwa [closure_ball a hr.ne']⟩
  rw [complexLineIntegral_circleMap_eq]
  exact h.circleIntegral_eq_zero hr.le

/-- The actual finite polynomial in powers of `z - a`. -/
noncomputable def centeredFinitePolynomial (a : ℂ) (m : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), c k * (z - a) ^ k

theorem differentiable_centeredFinitePolynomial (a : ℂ) (m : ℕ) (c : ℕ → ℂ) :
    Differentiable ℂ (centeredFinitePolynomial a m c) := by
  unfold centeredFinitePolynomial
  have hd : Differentiable ℂ (fun z : ℂ => z - a) := differentiable_id.sub_const a
  exact Differentiable.fun_sum fun k _ => (hd.pow k).const_mul (c k)

private theorem circleIntegral_centered_quotient_term (a : ℂ) {r : ℝ} (hr : 0 < r) (k n : ℕ) :
    circleIntegral (fun z => (z - a) ^ k / (z - a) ^ (n + 1)) a r =
      if k = n then 2 * (π : ℂ) * I else 0 := by
  have heq : EqOn (fun z : ℂ => (z - a) ^ k / (z - a) ^ (n + 1))
      (fun z => (z - a) ^ ((k : ℤ) - (↑(n + 1) : ℤ))) (sphere a r) := by
    intro z hz
    have hza : z ≠ a := sphere_disjoint_ball.ne_of_mem hz (mem_ball_self hr)
    simp only [zpow_sub₀ (sub_ne_zero.mpr hza), zpow_natCast]
  rw [circleIntegral.integral_congr hr.le heq]
  split_ifs with he
  · have hneg : (k : ℤ) - ↑(n + 1) = -1 := by omega
    simpa only [hneg, zpow_neg_one] using circleIntegral.integral_sub_center_inv a hr.ne'
  · exact circleIntegral.integral_sub_zpow_of_ne (by omega : (k : ℤ) - ↑(n + 1) ≠ -1) a a r

theorem complexLineIntegral_centered_polynomial_quotient (a : ℂ) {r : ℝ} (hr : 0 < r)
    (m n : ℕ) (c : ℕ → ℂ) :
    complexLineIntegral (fun z => centeredFinitePolynomial a m c z / (z - a) ^ (n + 1))
      (circleMap a r) 0 (2 * π) = (2 * (π : ℂ) * I) * (if n ≤ m then c n else 0) := by
  have hint (k : ℕ) : CircleIntegrable (fun z : ℂ => c k * ((z - a) ^ k / (z - a) ^ (n + 1))) a r := by
    apply ContinuousOn.circleIntegrable hr.le
    have hc : Continuous (fun z : ℂ => z - a) := continuous_id'.sub continuous_const
    have hne (z : ℂ) (hz : z ∈ sphere a r) : (z - a) ^ (n + 1) ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz (mem_ball_self hr)))
    exact continuousOn_const.mul ((hc.pow k).continuousOn.div (hc.pow (n + 1)).continuousOn hne)
  have heq : (fun z => centeredFinitePolynomial a m c z / (z - a) ^ (n + 1)) =
      fun z => ∑ k ∈ Finset.range (m + 1), c k * ((z - a) ^ k / (z - a) ^ (n + 1)) := by
    funext z
    simp only [centeredFinitePolynomial, Finset.sum_div, mul_div_assoc]
  rw [complexLineIntegral_circleMap_eq, heq, circleIntegral.integral_fun_sum (fun k _ => hint k)]
  simp only [circleIntegral.integral_const_mul, circleIntegral_centered_quotient_term a hr, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
  split_ifs
  · exact mul_comm _ _
  · rfl

/-- Math Workspace anchor: h-7e081479295feaa6
Circle integration extracts a coefficient, with zero for coefficients above the degree bound. -/
theorem complexLineIntegral_centered_polynomial_coefficient (a : ℂ) {r : ℝ} (hr : 0 < r)
    (m n : ℕ) (c : ℕ → ℂ) :
    (2 * (π : ℂ) * I)⁻¹ * complexLineIntegral
      (fun z => centeredFinitePolynomial a m c z / (z - a) ^ (n + 1)) (circleMap a r) 0 (2 * π) =
      if n ≤ m then c n else 0 := by
  rw [complexLineIntegral_centered_polynomial_quotient a hr, ← mul_assoc,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

end MathLibrary.ComplexAnalysis
