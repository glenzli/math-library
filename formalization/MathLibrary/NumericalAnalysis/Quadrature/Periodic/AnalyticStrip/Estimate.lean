import MathLibrary.NumericalAnalysis.Quadrature.Periodic.Fourier.Aliasing
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Analytic-strip bounds for the actual shifted periodic trapezoidal rule -/

open Complex Filter Set
open scoped Topology

namespace MathLibrary.NumericalAnalysis.Quadrature.Periodic

noncomputable section

private abbrev period : ℝ := 2 * Real.pi

private theorem period_positive : 0 < period := by
  change 0 < 2 * Real.pi
  positivity

/-- The open horizontal strip in which the complex extension is holomorphic. -/
def analyticStrip (width : ℝ) : Set ℂ :=
  {z | |z.im| < width}

private theorem strip_open (width : ℝ) : IsOpen (analyticStrip width) :=
  isOpen_lt continuous_im.abs continuous_const

private theorem strip_convex (width : ℝ) : Convex ℝ (analyticStrip width) := by
  have eq : analyticStrip width = imLm ⁻¹' Ioo (-width) width := by
    ext z
    change |z.im| < width ↔ -width < z.im ∧ z.im < width
    exact abs_lt
  rw [eq]
  exact (convex_Ioo (𝕜 := ℝ) (-width) width).linear_preimage imLm

private theorem strip_periodic {f : ℂ → ℂ} {width : ℝ} (wide : 0 < width)
    (holomorphic : DifferentiableOn ℂ f (analyticStrip width))
    (periodic_real : Function.Periodic (fun x : ℝ => f (x : ℂ)) period) :
    ∀ z ∈ analyticStrip width, f (z + (period : ℂ)) = f z := by
  have shift_preserves : MapsTo (fun z : ℂ => z + (period : ℂ))
      (analyticStrip width) (analyticStrip width) := by
    intro z hz
    simpa [analyticStrip] using hz
  have shifted : DifferentiableOn ℂ (fun z : ℂ => f (z + (period : ℂ)))
      (analyticStrip width) :=
    holomorphic.comp (differentiableOn_id.add_const _) shift_preserves
  have repeated : ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), f (z + (period : ℂ)) = f z := by
    have from_real : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
      simpa only [Complex.ofReal_zero] using
        (continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
          (s := ({(0 : ℝ)} : Set ℝ)ᶜ) (t := ({((0 : ℝ) : ℂ)} : Set ℂ)ᶜ)
          (x := (0 : ℝ)) (fun _ hx => by simpa using hx))
    exact from_real.frequently (Eventually.of_forall (fun x : ℝ => by
      simpa only [Complex.ofReal_add] using periodic_real x)).frequently
  exact (shifted.analyticOnNhd (strip_open width)).eqOn_of_preconnected_of_frequently_eq
    (holomorphic.analyticOnNhd (strip_open width)) (strip_convex width).isPreconnected
    (by simpa [analyticStrip] using wide) repeated

/-- The two horizontal boundary segments over a single real period. -/
def stripBoundary (a : ℝ) : Set ℂ :=
  Icc (0 : ℝ) period ×ℂ {(-a : ℝ), a}

/-- The maximum of the norm on the two horizontal segments. -/
def stripBoundaryMax (f : ℂ → ℂ) (a : ℝ) : ℝ :=
  sSup ((fun z => ‖f z‖) '' stripBoundary a)

private theorem boundary_in_strip {a width : ℝ} (ha : 0 < a) (aw : a < width) :
    stripBoundary a ⊆ analyticStrip width := by
  intro z hz
  have side : z.im = -a ∨ z.im = a := by simpa using
    (mem_reProdIm.mp hz).2
  rcases side with edge | edge <;> simp [analyticStrip, edge, abs_of_pos ha, aw]

private theorem boundary_maximum {f : ℂ → ℂ} {width a : ℝ}
    (holomorphic : DifferentiableOn ℂ f (analyticStrip width)) (ha : 0 < a) (aw : a < width) :
    IsGreatest ((fun z => ‖f z‖) '' stripBoundary a) (stripBoundaryMax f a) := by
  have compact : IsCompact (stripBoundary a) :=
    isCompact_Icc.reProdIm (isCompact_singleton.insert _)
  have hpoint : (a : ℂ) * I ∈ stripBoundary a := by
    rw [stripBoundary, mem_reProdIm]
    simpa [mul_I_re, mul_I_im] using period_positive.le
  have continuous : ContinuousOn (fun z => ‖f z‖) (stripBoundary a) :=
    (holomorphic.continuousOn.mono (boundary_in_strip ha aw)).norm
  obtain ⟨z, hz, maximal⟩ := compact.exists_isMaxOn ⟨_, hpoint⟩ continuous
  have greatest : IsGreatest ((fun z => ‖f z‖) '' stripBoundary a) ‖f z‖ :=
    ⟨⟨z, hz, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact maximal hw⟩
  rw [stripBoundaryMax, greatest.csSup_eq]
  exact greatest

private theorem norm_le_boundary_max {f : ℂ → ℂ} {width a : ℝ}
    (holomorphic : DifferentiableOn ℂ f (analyticStrip width)) (ha : 0 < a) (aw : a < width)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) period) (hy : y = -a ∨ y = a) :
    ‖f ((x : ℂ) + (y : ℂ) * I)‖ ≤ stripBoundaryMax f a := by
  apply (boundary_maximum holomorphic ha aw).2
  refine ⟨_, ?_, rfl⟩
  simpa [stripBoundary, mem_reProdIm, mul_I_re, mul_I_im] using And.intro hx hy

private theorem abs_le_height {y t : ℝ} (ht : t ∈ uIcc (0 : ℝ) y) :
    |t| ≤ |y| := by
  have incl : uIcc (0 : ℝ) y ⊆ Icc (-|y|) |y| :=
    uIcc_subset_Icc
      ⟨neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩
      ⟨by simpa using neg_le_neg (neg_le_abs y), le_abs_self _⟩
  exact abs_le.mpr (incl ht)

private def integrand (f : ℂ → ℂ) (k : ℤ) (z : ℂ) : ℂ :=
  f z * Complex.exp (-(k : ℂ) * z * I)

private theorem mode_at_height (k : ℤ) (x y : ℝ) :
    Complex.exp (-(k : ℂ) * ((x : ℂ) + (y : ℂ) * I) * I) =
      fourierMode (-k) x * (Real.exp ((k : ℝ) * y) : ℂ) := by
  rw [fourierMode, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination -(k : ℂ) * (y : ℂ) * Complex.I_mul_I

/-- Math Workspace anchor: h-574730ef166a7f0c
The actual normalized coefficient equals the integral on any horizontal line inside the strip. -/
theorem strip_fourier_coefficient_shift {f : ℂ → ℂ} {width : ℝ}
    (holomorphic : DifferentiableOn ℂ f (analyticStrip width))
    (periodic_real : Function.Periodic (fun x : ℝ => f (x : ℂ)) period)
    {y : ℝ} (inside : |y| < width) (k : ℤ) :
    fourierCoefficient (fun x : ℝ => f (x : ℂ)) k =
      (∫ x in (0 : ℝ)..period, f ((x : ℂ) + (y : ℂ) * I) *
        fourierMode (-k) x * (Real.exp ((k : ℝ) * y) : ℂ)) / (period : ℂ) := by
  let G := integrand f k
  have period_G (z : ℂ) (hz : z ∈ analyticStrip width) : G (z + (period : ℂ)) = G z := by
    change f (z + (period : ℂ)) * Complex.exp (-(k : ℂ) * (z + (period : ℂ)) * I) =
      f z * Complex.exp (-(k : ℂ) * z * I)
    have exponent : -(k : ℂ) * (z + (period : ℂ)) * I =
        -(k : ℂ) * z * I + ((-k : ℤ) : ℂ) * (2 * Real.pi * I) := by
      unfold period
      push_cast
      ring
    rw [strip_periodic ((abs_nonneg y).trans_lt inside) holomorphic periodic_real z hz,
      exponent, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have vertical :
      (∫ t in (0 : ℝ)..y, G ((period : ℂ) + (t : ℂ) * I)) =
        ∫ t in (0 : ℝ)..y, G ((t : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro t ht
    change G ((period : ℂ) + (t : ℂ) * I) = G ((t : ℂ) * I)
    rw [add_comm]
    apply period_G
    simpa [analyticStrip, mul_I_im] using (abs_le_height ht).trans_lt inside
  let corner : ℂ := ⟨period, y⟩
  have on_rect : DifferentiableOn ℂ G (uIcc (0 : ℂ).re corner.re ×ℂ uIcc (0 : ℂ).im corner.im) := by
    have hexp : Differentiable ℂ (fun z : ℂ => Complex.exp (-(k : ℂ) * z * I)) := by
      fun_prop
    apply (holomorphic.mul hexp.differentiableOn).mono
    intro z hz
    exact (abs_le_height (mem_reProdIm.mp hz).2).trans_lt inside
  have contour := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G 0 corner on_rect
  simp only [zero_re, zero_im, corner, ofReal_zero, zero_mul, add_zero, zero_add, vertical,
    add_sub_cancel_right] at contour
  have horizontal := sub_eq_zero.mp contour
  unfold fourierCoefficient complexPeriodMean
  congr 1
  calc
    (∫ x in (0 : ℝ)..period, f (x : ℂ) * fourierMode (-k) x) =
        ∫ x in (0 : ℝ)..period, G (x : ℂ) := by
      apply intervalIntegral.integral_congr
      intro x _
      simpa [G, integrand] using congrArg (f (x : ℂ) * ·) (mode_at_height k x 0).symm
    _ = (∫ x in (0 : ℝ)..period, G ((x : ℂ) + (y : ℂ) * I)) := horizontal
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x _
      change f ((x : ℂ) + (y : ℂ) * I) * Complex.exp (-(k : ℂ) *
        ((x : ℂ) + (y : ℂ) * I) * I) =
        f ((x : ℂ) + (y : ℂ) * I) * fourierMode (-k) x * (Real.exp ((k : ℝ) * y) : ℂ)
      rw [mode_at_height, mul_assoc]

/-- Math Workspace anchor: h-574730ef166a7f0c
Each coefficient is bounded by the attained strip maximum times `exp (-a * |k|)`. -/
theorem strip_fourier_coefficient_bound {f : ℂ → ℂ} {width a : ℝ}
    (holomorphic : DifferentiableOn ℂ f (analyticStrip width))
    (periodic_real : Function.Periodic (fun x : ℝ => f (x : ℂ)) period)
    (ha : 0 < a) (aw : a < width) (k : ℤ) :
    ‖fourierCoefficient (fun x : ℝ => f (x : ℂ)) k‖ ≤
      stripBoundaryMax f a * Real.exp (-a * (k.natAbs : ℝ)) := by
  let y := if 0 < k then -a else a
  have side : y = -a ∨ y = a := by dsimp [y]; split <;> simp
  have height : |y| = a := side.elim (fun h => by simp [h, abs_of_pos ha])
    (fun h => by simp [h, abs_of_pos ha])
  have exponent : (k : ℝ) * y = -a * (k.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    by_cases h : 0 < k
    · simp only [y, if_pos h, abs_of_pos (Int.cast_pos.mpr h)]
      ring
    · simp only [y, if_neg h, abs_of_nonpos (Int.cast_nonpos.mpr (le_of_not_gt h))]
      ring
  rw [strip_fourier_coefficient_shift holomorphic periodic_real (height.trans_lt aw) k, norm_div,
    Complex.norm_real, Real.norm_of_nonneg period_positive.le]
  apply (div_le_iff₀ period_positive).mpr
  have bound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := period) (C := stripBoundaryMax f a * Real.exp (-a * (k.natAbs : ℝ)))
    (f := fun x : ℝ => f ((x : ℂ) + (y : ℂ) * I) *
      fourierMode (-k) x * (Real.exp ((k : ℝ) * y) : ℂ)) (by
    intro x hx
    have on_period := uIoc_subset_uIcc hx
    rw [uIcc_of_le period_positive.le] at on_period
    simp only [norm_mul, norm_fourierMode, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, exponent]
    exact mul_le_mul_of_nonneg_right
      (norm_le_boundary_max holomorphic ha aw on_period side) (Real.exp_pos _).le)
  simpa only [sub_zero, abs_of_pos period_positive] using bound

private theorem summable_geometric_int {q : ℝ} (nonnegative : 0 ≤ q) (small : q < 1) :
    Summable (fun k : ℤ => q ^ k.natAbs) := by
  have s := summable_geometric_of_lt_one nonnegative small
  exact Summable.of_nat_of_neg (by simpa using s) (by simpa using s)

private theorem exp_natAbs_eq (a : ℝ) (k : ℤ) :
    Real.exp (-a * (k.natAbs : ℝ)) = Real.exp (-a) ^ k.natAbs := by
  rw [mul_comm, Real.exp_nat_mul]

private theorem strip_coefficients_summable {f : ℂ → ℂ} {width a : ℝ}
    (holomorphic : DifferentiableOn ℂ f (analyticStrip width))
    (periodic_real : Function.Periodic (fun x : ℝ => f (x : ℂ)) period)
    (ha : 0 < a) (aw : a < width) :
    Summable (fun k => ‖fourierCoefficient (fun x : ℝ => f (x : ℂ)) k‖) := by
  have summable_majorant := (summable_geometric_int (Real.exp_pos (-a)).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))).mul_left (stripBoundaryMax f a)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) summable_majorant
  rw [← exp_natAbs_eq]
  exact strip_fourier_coefficient_bound holomorphic periodic_real ha aw k

private theorem mode_on_circle (k : ℤ) (x : ℝ) :
    @fourier period k (x : AddCircle period) = fourierMode k x := by
  rw [fourier_coe_apply, fourierMode]
  congr 1
  unfold period
  push_cast
  field_simp [Real.pi_ne_zero]

private def circleRestriction {f : ℂ → ℂ} (continuous_real : Continuous (fun x : ℝ => f (x : ℂ)))
    (periodic_real : Function.Periodic (fun x : ℝ => f (x : ℂ)) period) :
    C(AddCircle period, ℂ) :=
  ⟨periodic_real.lift, by
    unfold Function.Periodic.lift
    exact continuous_real.quotient_lift _⟩

private theorem restrict_coefficient {f : ℂ → ℂ}
    (continuous_real : Continuous (fun x : ℝ => f (x : ℂ)))
    (periodic_real : Function.Periodic (fun x : ℝ => f (x : ℂ)) period) (k : ℤ) :
    letI : Fact (0 < period) := ⟨period_positive⟩
    fourierCoeff (circleRestriction continuous_real periodic_real) k =
      fourierCoefficient (fun x : ℝ => f (x : ℂ)) k := by
  letI : Fact (0 < period) := ⟨period_positive⟩
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, fourierCoefficient, complexPeriodMean]
  change ((1 / period : ℝ) : ℂ) * (∫ x in (0 : ℝ)..period,
    fourier (-k) (x : AddCircle period) • circleRestriction continuous_real periodic_real
      (x : AddCircle period)) = _
  rw [Complex.ofReal_div, Complex.ofReal_one, one_div, ← div_eq_inv_mul]
  simp_rw [mode_on_circle, circleRestriction, ContinuousMap.coe_mk, Function.Periodic.lift_coe,
    smul_eq_mul, mul_comm (fourierMode (-k) _)]

private theorem strip_fourier_represents {f : ℂ → ℂ} {width : ℝ}
    (positive : 0 < width) (holomorphic : DifferentiableOn ℂ f (analyticStrip width))
    (periodic_real : Function.Periodic (fun x : ℝ => f (x : ℂ)) period)
    (absolute : Summable (fun k => ‖fourierCoefficient (fun x : ℝ => f (x : ℂ)) k‖)) (x : ℝ) :
    f (x : ℂ) = ∑' k : ℤ, fourierCoefficient (fun t : ℝ => f (t : ℂ)) k * fourierMode k x := by
  letI : Fact (0 < period) := ⟨period_positive⟩
  have continuous_real : Continuous (fun t : ℝ => f (t : ℂ)) :=
    continuousOn_univ.mp (holomorphic.continuousOn.comp continuous_ofReal.continuousOn (by
      intro t _
      simpa [analyticStrip] using positive))
  let F := circleRestriction continuous_real periodic_real
  have summed : Summable (fourierCoeff F) := by
    exact absolute.of_norm.congr fun k => (restrict_coefficient continuous_real periodic_real k).symm
  have result := (has_pointwise_sum_fourier_series_of_summable summed (x : AddCircle period)).tsum_eq
  have lifted : F (x : AddCircle period) = f (x : ℂ) := periodic_real.lift_coe x
  simpa only [restrict_coefficient continuous_real periodic_real, F, mode_on_circle,
    smul_eq_mul, lifted] using result.symm

private theorem nonzero_int_geometric_sum {q : ℝ} (nonnegative : 0 ≤ q) (small : q < 1) :
    (∑' k : {k : ℤ // k ≠ 0}, q ^ k.val.natAbs) = 2 * (q / (1 - q)) := by
  have even : Function.Even (fun k : ℤ => q ^ k.natAbs) := fun k => by simp
  have split := (summable_geometric_int nonnegative small).sum_add_tsum_subtype_compl
    ({0} : Finset ℤ)
  rw [Finset.sum_singleton, tsum_int_eq_zero_add_two_mul_tsum_pnat even
    (summable_geometric_int nonnegative small)] at split
  have tail := add_left_cancel split
  have one_side :
      (∑' k : ℕ+, q ^ ((k : ℕ) : ℤ).natAbs) = q / (1 - q) := by
    simp only [Int.natAbs_natCast]
    rw [tsum_pnat_eq_tsum_succ]
    simp_rw [pow_succ, tsum_mul_right, tsum_geometric_of_lt_one nonnegative small, div_eq_mul_inv]
    exact mul_comm _ _
  rw [← tsum_congr_subtype (fun k : ℤ => q ^ k.natAbs)
    (fun _ => not_congr Finset.mem_singleton), tail, one_side, two_nsmul]
  ring

private theorem alias_geometric_majorant (a : ℝ) (N : ℕ) (ℓ : ℤ) :
    Real.exp (-a * ((ℓ * (N : ℤ)).natAbs : ℝ)) = Real.exp (-(a * (N : ℝ))) ^ ℓ.natAbs := by
  rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Math Workspace anchor: h-574730ef166a7f0c
The error bound is uniform over every real shift of the original sampling rule. -/
theorem analytic_periodic_trapezoidal_error {f : ℂ → ℂ} {width a : ℝ} {N : ℕ}
    (holomorphic : DifferentiableOn ℂ f (analyticStrip width))
    (periodic_real : Function.Periodic (fun x : ℝ => f (x : ℂ)) period)
    (ha : 0 < a) (aw : a < width) (positive : 0 < N) :
    sSup (Set.range (fun θ : ℝ =>
      ‖complexSampleMean N (fun x : ℝ => f (x : ℂ)) θ -
        complexPeriodMean (fun x : ℝ => f (x : ℂ))‖)) ≤
      2 * stripBoundaryMax f a / (Real.exp (a * N) - 1) := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨θ, rfl⟩
  dsimp only
  let c := fourierCoefficient (fun x : ℝ => f (x : ℂ))
  let q := Real.exp (-(a * (N : ℝ)))
  have hN : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have scale_positive : 0 < a * (N : ℝ) := mul_pos ha (Nat.cast_pos.mpr positive)
  have q0 : 0 ≤ q := (Real.exp_pos _).le
  have q1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos scale_positive)
  have absolute := strip_coefficients_summable holomorphic periodic_real ha aw
  have c_sum : Summable (fun ℓ : {ℓ : ℤ // ℓ ≠ 0} => ‖c (ℓ.val * (N : ℤ))‖) :=
    absolute.comp_injective (fun _ _ eq => Subtype.ext (mul_right_cancel₀ hN eq))
  rw [absolute_fourier_aliasing positive θ absolute
    (strip_fourier_represents (ha.trans aw) holomorphic periodic_real absolute)]
  change ‖∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, c (ℓ.val * (N : ℤ)) * fourierMode (ℓ.val * (N : ℤ)) θ‖ ≤ _
  have norms : ∀ ℓ : {ℓ : ℤ // ℓ ≠ 0},
      ‖c (ℓ.val * (N : ℤ)) * fourierMode (ℓ.val * (N : ℤ)) θ‖ = ‖c (ℓ.val * (N : ℤ))‖ := by
    intro ℓ
    rw [norm_mul, norm_fourierMode, mul_one]
  calc
    _ ≤ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, ‖c (ℓ.val * (N : ℤ))‖ := by
      simpa only [norms] using norm_tsum_le_tsum_norm (c_sum.congr (fun ℓ => (norms ℓ).symm))
    _ ≤ ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, stripBoundaryMax f a * q ^ ℓ.val.natAbs := by
      apply c_sum.tsum_le_tsum _ (((summable_geometric_int q0 q1).comp_injective
        Subtype.val_injective).mul_left _)
      intro ℓ
      change ‖c (ℓ.val * (N : ℤ))‖ ≤ stripBoundaryMax f a * q ^ ℓ.val.natAbs
      rw [show q ^ ℓ.val.natAbs = Real.exp (-a * ((ℓ.val * (N : ℤ)).natAbs : ℝ)) from
        (alias_geometric_majorant a N ℓ.val).symm]
      exact strip_fourier_coefficient_bound holomorphic periodic_real ha aw _
    _ = _ := by
      rw [tsum_mul_left, nonzero_int_geometric_sum q0 q1]
      have exp_nonzero := (Real.exp_pos (a * (N : ℝ))).ne'
      have exp_ne_one : Real.exp (a * (N : ℝ)) ≠ 1 := (Real.one_lt_exp_iff.mpr scale_positive).ne'
      simp only [q, Real.exp_neg]
      field_simp [exp_nonzero, exp_ne_one]

end

end MathLibrary.NumericalAnalysis.Quadrature.Periodic
