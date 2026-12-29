import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.BernsteinApproximation.Approximation
import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Resolvent.RationalError
import MathLibrary.NumericalAnalysis.Quadrature.Gaussian.Stability.Error
import Mathlib.Analysis.Meromorphic.Order

/-! # The analytic convergence bound for the actual Gaussian rules -/

open Complex Finset MeasureTheory Set intervalIntegral
open scoped ComplexConjugate

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

private theorem trace_continuousOn {f : ℂ → ℂ} {ρ : ℝ} {U : Set ℂ}
    (inside : bernsteinEllipse ρ ⊆ U) (holomorphic : DifferentiableOn ℂ f U) :
    ContinuousOn (fun x : ℝ => f (x : ℂ)) (Icc (-1 : ℝ) 1) := by
  apply holomorphic.continuousOn.comp Complex.continuous_ofReal.continuousOn
  intro x hx
  apply inside
  exact real_mem_bernsteinEllipse_iff.mpr ((abs_le.mpr hx).trans (Real.one_le_cosh _))

/-- Math Workspace anchor: h-cd5fd911bf1e03c2
For a positive weight the constant is twice the mass times the Chebyshev approximation bound. -/
theorem gaussian_bernstein_real {w : ℝ → ℝ} (weight : PositiveWeight w (-1) 1)
    {f : ℂ → ℂ} {ρ M : ℝ} {U : Set ℂ} {n : ℕ}
    (positive : 0 < n) (hρ : 1 < ρ) (open_U : IsOpen U) (inside : bernsteinEllipse ρ ⊆ U)
    (holomorphic : DifferentiableOn ℂ f U)
    (boundary_bound : ∀ z ∈ bernsteinBoundary ρ, ‖f z‖ ≤ M) :
    |weightedIntegral w (-1) 1 (fun x => (f (x : ℂ)).re) -
      (gaussianRule weight n).eval (fun x => (f (x : ℂ)).re)| ≤
      2 * weightedIntegral w (-1) 1 (fun _ => 1) * (2 * M * (ρ⁻¹) ^ (2 * n) / (1 - ρ⁻¹)) := by
  let g := fun x : ℝ => (f (x : ℂ)).re
  obtain ⟨p, degree, bound⟩ := bernstein_chebyshev_approximation_real
    hρ open_U inside holomorphic boundary_bound (2 * n - 1)
  have exponent : 2 * n - 1 + 1 = 2 * n := by omega
  rw [exponent] at bound
  have continuous : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn (trace_continuousOn inside holomorphic)
  let restriction : C(Icc (-1 : ℝ) 1, ℝ) :=
    ⟨fun x => g x, continuousOn_iff_continuous_restrict.mp continuous⟩
  have epsilon_nonneg := (abs_nonneg _).trans (bound 0 (by norm_num))
  have uniform : ‖p.toContinuousMapOn (Icc (-1 : ℝ) 1) - restriction‖ ≤
      2 * M * (ρ⁻¹) ^ (2 * n) / (1 - ρ⁻¹) := by
    apply (ContinuousMap.norm_le _ epsilon_nonneg).mpr
    intro x
    rw [Real.norm_eq_abs]
    exact (abs_sub_comm (p.eval (x : ℝ)) (g x)).trans_le (bound _ x.property)
  exact (gaussian_approximation_le weight positive continuous p degree).trans
    (mul_le_mul_of_nonneg_left uniform (by positivity [weightedMass_pos weight]))

private theorem real_legendreMass : weightedIntegral (fun _ => 1) (-1) 1 (fun _ => 1) = 2 := by
  norm_num [weightedIntegral, intervalIntegral.integral_const]

/-- Math Workspace anchor: h-cd5fd911bf1e03c2
The constant for the actual real Gauss–Legendre sum is the source constant `8*M`. -/
theorem legendre_bernstein_real {f : ℂ → ℂ} {ρ M : ℝ} {U : Set ℂ} {n : ℕ}
    (positive : 0 < n) (hρ : 1 < ρ) (open_U : IsOpen U) (inside : bernsteinEllipse ρ ⊆ U)
    (holomorphic : DifferentiableOn ℂ f U)
    (boundary_bound : ∀ z ∈ bernsteinBoundary ρ, ‖f z‖ ≤ M) :
    |(∫ x in (-1 : ℝ)..1, (f (x : ℂ)).re) - (gaussianRule legendreWeight n).eval
      (fun x => (f (x : ℂ)).re)| ≤ 8 * M * (ρ⁻¹) ^ (2 * n) / (1 - ρ⁻¹) := by
  have bound := gaussian_bernstein_real legendreWeight positive hρ open_U inside holomorphic boundary_bound
  rw [real_legendreMass] at bound
  convert bound using 1
  · simp only [weightedIntegral, one_mul]
  · ring

private theorem phase_of_error (e : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ (c * e).re = ‖e‖ := by
  by_cases he : e = 0
  · subst e
    exact ⟨1, by simp, by simp⟩
  let c := conj e / (‖e‖ : ℂ)
  have norm_pos := norm_pos_iff.mpr he
  refine ⟨c, ?_, ?_⟩
  · dsimp only [c]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos norm_pos,
      div_self norm_pos.ne']
  · have h : c * e = (‖e‖ : ℂ) := by
      have rearrange : c * e = e * conj e / (‖e‖ : ℂ) := by
        dsimp [c]
        rw [div_mul_eq_mul_div, mul_comm (conj e) e]
      rw [rearrange,
        Complex.mul_conj', pow_two, mul_div_cancel_right₀ _ (by exact_mod_cast norm_pos.ne')]
    rw [h, Complex.ofReal_re]

/-- Math Workspace anchor: h-cd5fd911bf1e03c2
The same bound applies to complex values sampled at the actual Legendre nodes. -/
theorem legendre_bernstein_complex {f : ℂ → ℂ} {ρ M : ℝ} {U : Set ℂ} {n : ℕ}
    (positive : 0 < n) (hρ : 1 < ρ) (open_U : IsOpen U) (inside : bernsteinEllipse ρ ⊆ U)
    (holomorphic : DifferentiableOn ℂ f U)
    (boundary_bound : ∀ z ∈ bernsteinBoundary ρ, ‖f z‖ ≤ M) :
    ‖(∫ x in (-1 : ℝ)..1, f (x : ℂ)) - ∑ i, ((gaussianRule legendreWeight n).weights i : ℂ) *
      f ((gaussianRule legendreWeight n).nodes i : ℂ)‖ ≤ 8 * M * (ρ⁻¹) ^ (2 * n) / (1 - ρ⁻¹) := by
  let rule := gaussianRule legendreWeight n
  let g := fun x : ℝ => f (x : ℂ)
  let e := (∫ x in (-1 : ℝ)..1, g x) - ∑ i, (rule.weights i : ℂ) * g (rule.nodes i)
  obtain ⟨c, unit, phase⟩ := phase_of_error e
  have weighted_bound (z : ℂ) (hz : z ∈ bernsteinBoundary ρ) : ‖c * f z‖ ≤ M := by
    rw [norm_mul, unit, one_mul]
    exact boundary_bound z hz
  have real_bound := legendre_bernstein_real positive hρ open_U inside
    (holomorphic.const_mul c) weighted_bound
  have integrable : IntervalIntegrable (fun x => c * g x) volume (-1) 1 :=
    (continuousOn_const.mul (trace_continuousOn inside holomorphic)).intervalIntegrable_of_Icc (by norm_num)
  have real_integral : (∫ x in (-1 : ℝ)..1, (c * g x).re) = (c * (∫ x in (-1 : ℝ)..1, g x)).re := by
    calc
      _ = (∫ x in (-1 : ℝ)..1, c * g x).re := Complex.reCLM.intervalIntegral_comp_comm integrable
      _ = _ := congrArg Complex.re (intervalIntegral.integral_const_mul
        (a := (-1 : ℝ)) (b := 1) c g)
  have real_sum : (∑ i, (rule.weights i : ℂ) * (c * g (rule.nodes i))).re =
      rule.eval (fun x => (c * g x).re) := by
    simp only [Complex.re_sum, Rule.eval, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have real_error : (c * e).re = (∫ x in (-1 : ℝ)..1, (c * g x).re) -
      rule.eval (fun x => (c * g x).re) := by
    dsimp only [e]
    rw [mul_sub, Complex.sub_re, ← real_integral, ← real_sum, mul_sum]
    congr 1
    apply congrArg Complex.re
    apply sum_congr rfl
    intro i _
    ring
  change ‖e‖ ≤ _
  rw [← phase, real_error]
  exact (le_abs_self _).trans real_bound

/-- The complex reciprocal with a simple real pole. -/
def reciprocalPole (a : ℝ) (z : ℂ) : ℂ := ((a : ℂ) - z)⁻¹

private theorem denominator_order (a : ℝ) :
    meromorphicOrderAt (fun z : ℂ => (a : ℂ) - z) (a : ℂ) = 1 := by
  have h : (fun z : ℂ => (a : ℂ) - z) =
      (fun _ : ℂ => -(1 : ℂ)) * (fun z : ℂ => z - (a : ℂ)) := by
    ext z
    simp only [Pi.mul_apply]
    ring
  rw [h, meromorphicOrderAt_mul_of_ne_zero analyticAt_const (by norm_num)]
  exact meromorphicOrderAt_id_sub_const

/-- A positive real pole must lie strictly to the right of the filled ellipse. -/
theorem bernstein_reciprocal_neighborhood_iff {a ρ : ℝ} (outside : 1 < a) (hρ : 1 < ρ) :
    (∃ U : Set ℂ, IsOpen U ∧ bernsteinEllipse ρ ⊆ U ∧ DifferentiableOn ℂ (reciprocalPole a) U) ↔
      ρ < a + Real.sqrt (a ^ 2 - 1) := by
  rw [← ellipse_parameter_below_pole outside hρ, ← bernsteinMajor_eq (zero_lt_one.trans hρ)]
  constructor
  · rintro ⟨U, open_U, inside, holomorphic⟩
    by_contra! at_right
    have pole_inside : (a : ℂ) ∈ U := inside (real_mem_bernsteinEllipse_iff.mpr
      (by simpa [abs_of_pos (zero_lt_one.trans outside)] using at_right))
    have analytic := holomorphic.analyticAt (open_U.mem_nhds pole_inside)
    have order := analytic.meromorphicOrderAt_nonneg
    have actual : meromorphicOrderAt (reciprocalPole a) (a : ℂ) = (-1 : WithTop ℤ) := by
      rw [show reciprocalPole a = (fun z : ℂ => (a : ℂ) - z)⁻¹ from rfl,
        meromorphicOrderAt_inv, denominator_order]
    rw [actual] at order
    change (↑(0 : ℤ) : WithTop ℤ) ≤ ↑(-1 : ℤ) at order
    exact (by decide : ¬ (0 : ℤ) ≤ -1) (WithTop.coe_le_coe.mp order)
  · intro left
    let U : Set ℂ := {z : ℂ | z.re < a}
    refine ⟨U, isOpen_lt Complex.continuous_re continuous_const,
      fun z hz => (bernstein_re_le hz).trans_lt left, ?_⟩
    have nonzero : ∀ z ∈ U, ((a : ℂ) - z) ≠ 0 := by
      intro z hz h
      have re := congrArg Complex.re (sub_eq_zero.mp h)
      exact (ne_of_lt hz) re.symm
    exact ((differentiableOn_const (a : ℂ)).sub differentiableOn_id).inv nonzero

private theorem radius_for_five_quarters : (5 / 4 : ℝ) + Real.sqrt ((5 / 4 : ℝ) ^ 2 - 1) = 2 := by
  rw [show (5 / 4 : ℝ) ^ 2 - 1 = (3 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Math Workspace anchor: h-684a058cb7cbcc36
Exactly `1 < ρ < 2` is admissible, including exclusion of the boundary pole at `ρ = 2`. -/
theorem five_quarters_admissible_radius {ρ : ℝ} (hρ : 1 < ρ) :
    (∃ U : Set ℂ, IsOpen U ∧ bernsteinEllipse ρ ⊆ U ∧ DifferentiableOn ℂ (reciprocalPole (5 / 4)) U) ↔
      ρ < 2 := by
  rw [bernstein_reciprocal_neighborhood_iff (by norm_num : (1 : ℝ) < 5 / 4) hρ,
    radius_for_five_quarters]

/-- Math Workspace anchor: h-44ea72da6840aa3e
At the specified ellipse the distance to the pole is at least `1/6`. -/
theorem five_quarters_boundary_bound {z : ℂ} (hz : z ∈ bernsteinBoundary (3 / 2)) :
    ‖reciprocalPole (5 / 4) z‖ ≤ 6 := by
  have right := bernstein_re_le (bernsteinBoundary_subset (by norm_num : (1 : ℝ) < 3 / 2) hz)
  rw [bernsteinMajor_eq (by norm_num : (0 : ℝ) < 3 / 2)] at right
  have lower : (1 / 6 : ℝ) ≤ ‖((5 / 4 : ℝ) : ℂ) - z‖ := by
    have bound := Complex.abs_re_le_norm (((5 / 4 : ℝ) : ℂ) - z)
    rw [Complex.sub_re, Complex.ofReal_re] at bound
    exact (show (1 / 6 : ℝ) ≤ 5 / 4 - z.re by norm_num at right; linarith).trans
      ((le_abs_self _).trans bound)
  rw [reciprocalPole, norm_inv, ← inv_inv (6 : ℝ)]
  exact inv_anti₀ (by norm_num) (by simpa using lower)

/-- Math Workspace anchor: h-44ea72da6840aa3e
The actual real Gauss–Legendre error satisfies the stated numerical bound. -/
theorem five_quarters_gauss_error {n : ℕ} (positive : 0 < n) :
    |legendrePoleError n (5 / 4)| ≤ 144 * (2 / 3 : ℝ) ^ (2 * n) := by
  obtain ⟨U, open_U, inside, holomorphic⟩ := (five_quarters_admissible_radius
    (ρ := 3 / 2) (by norm_num)).mpr (by norm_num)
  have estimate := legendre_bernstein_real positive (by norm_num : (1 : ℝ) < 3 / 2)
    open_U inside holomorphic (fun _ => five_quarters_boundary_bound)
  have trace (x : ℝ) : (reciprocalPole (5 / 4) (x : ℂ)).re = poleIntegrand (5 / 4) x := by
    rw [reciprocalPole, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re, poleIntegrand]
  simp only [trace] at estimate
  change |legendrePoleError n (5 / 4)| ≤ _ at estimate
  convert estimate using 1
  norm_num
  ring

end
end MathLibrary.NumericalAnalysis.Quadrature.Gaussian
