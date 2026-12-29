import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-! # The Bernstein ellipse as the cosine image of a horizontal strip -/

open Complex Set

namespace MathLibrary.NumericalAnalysis.Quadrature.Gaussian

noncomputable section

/-- The horizontal semiaxis of the Bernstein ellipse. -/
def bernsteinMajor (ρ : ℝ) : ℝ := Real.cosh (Real.log ρ)

/-- The vertical semiaxis of the Bernstein ellipse. -/
def bernsteinMinor (ρ : ℝ) : ℝ := Real.sinh (Real.log ρ)

/-- The standard quadratic level function for the given semiaxes. -/
def bernsteinLevel (ρ : ℝ) (z : ℂ) : ℝ :=
  (z.re / bernsteinMajor ρ) ^ 2 + (z.im / bernsteinMinor ρ) ^ 2

/-- The closed filled ellipse, with real foci at minus one and one. -/
def bernsteinEllipse (ρ : ℝ) : Set ℂ := {z | bernsteinLevel ρ z ≤ 1}

/-- The actual two-axis parametrization of the boundary. -/
def bernsteinTrace (ρ t : ℝ) : ℂ :=
  ((bernsteinMajor ρ * Real.cos t : ℝ) : ℂ) +
    ((bernsteinMinor ρ * Real.sin t : ℝ) : ℂ) * I

/-- The boundary curve of the Bernstein ellipse. -/
def bernsteinBoundary (ρ : ℝ) : Set ℂ := range (bernsteinTrace ρ)

theorem bernsteinMajor_eq {ρ : ℝ} (positive : 0 < ρ) :
    bernsteinMajor ρ = (ρ + ρ⁻¹) / 2 := Real.cosh_log positive

theorem bernsteinMinor_eq {ρ : ℝ} (positive : 0 < ρ) :
    bernsteinMinor ρ = (ρ - ρ⁻¹) / 2 := Real.sinh_log positive

theorem bernsteinMajor_pos (ρ : ℝ) : 0 < bernsteinMajor ρ := Real.cosh_pos _

theorem bernsteinMinor_pos {ρ : ℝ} (large : 1 < ρ) : 0 < bernsteinMinor ρ :=
  Real.sinh_pos_iff.mpr (Real.log_pos large)

/-- Math Workspace anchor: h-41693ba73eeb67d5
The semiaxes have the stated focal distance one. -/
theorem bernstein_axes_sq_difference (ρ : ℝ) :
    bernsteinMajor ρ ^ 2 - bernsteinMinor ρ ^ 2 = 1 :=
  Real.cosh_sq_sub_sinh_sq _

private theorem cos_re_formula (z : ℂ) : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
  rw [Complex.cos_eq]
  simp [Complex.mul_re, Complex.cos_ofReal_re]

private theorem cos_im_formula (z : ℂ) : (Complex.cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
  rw [Complex.cos_eq]
  simp [Complex.mul_im, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    ← Complex.ofReal_sinh]

theorem cos_at_lower_ellipse (ρ t : ℝ) :
    Complex.cos ((t : ℂ) - (Real.log ρ : ℂ) * I) = bernsteinTrace ρ t := by
  apply Complex.ext
  · simp [cos_re_formula, bernsteinTrace, bernsteinMajor, mul_comm]
  · simp [cos_im_formula, bernsteinTrace, bernsteinMinor, Real.sinh_neg, Complex.sin_ofReal_re, Complex.sinh_ofReal_re, mul_comm]

theorem cos_at_upper_ellipse (ρ t : ℝ) :
    Complex.cos ((t : ℂ) + (Real.log ρ : ℂ) * I) = bernsteinTrace ρ (-t) := by
  apply Complex.ext
  · simp [cos_re_formula, bernsteinTrace, bernsteinMajor, mul_comm]
  · simp [cos_im_formula, bernsteinTrace, bernsteinMinor, mul_neg, Complex.sin_ofReal_re, Complex.sinh_ofReal_re, mul_comm]

/-- Math Workspace anchor: h-41693ba73eeb67d5
The boundary parametrization agrees with the original Joukowsky image. -/
theorem bernstein_trace_joukowsky {ρ : ℝ} (positive : 0 < ρ) (t : ℝ) :
    bernsteinTrace ρ t =
      let w := (ρ : ℂ) * Complex.exp ((t : ℂ) * I)
      (w + w⁻¹) / 2 := by
  let z := (t : ℂ) - (Real.log ρ : ℂ) * I
  have exponent : z * I = (t : ℂ) * I + (Real.log ρ : ℂ) := by
    rw [show z * I = (t : ℂ) * I - (Real.log ρ : ℂ) * (I * I) by dsimp [z]; ring,
      I_mul_I]
    ring
  rw [← cos_at_lower_ellipse, show (t : ℂ) - (Real.log ρ : ℂ) * I = z from rfl,
    Complex.cos, neg_mul, Complex.exp_neg, exponent, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log positive, mul_comm (Complex.exp ((t : ℂ) * I))]

private theorem bernsteinTrace_level {ρ : ℝ} (large : 1 < ρ) (t : ℝ) :
    bernsteinLevel ρ (bernsteinTrace ρ t) = 1 := by
  simp only [bernsteinLevel, bernsteinTrace, add_re, add_im, mul_I_re, mul_I_im, ofReal_re,
    ofReal_im, neg_zero, add_zero, zero_add]
  rw [mul_div_cancel_left₀ _ (bernsteinMajor_pos ρ).ne',
    mul_div_cancel_left₀ _ (bernsteinMinor_pos large).ne']
  exact Real.cos_sq_add_sin_sq t

/-- Math Workspace anchor: h-41693ba73eeb67d5
The Joukowsky curve is the unit level of the standard ellipse equation. -/
theorem bernsteinBoundary_eq_level {ρ : ℝ} (large : 1 < ρ) :
    bernsteinBoundary ρ = {z : ℂ | bernsteinLevel ρ z = 1} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact bernsteinTrace_level large t
  · intro hz
    let w : ℂ := ⟨z.re / bernsteinMajor ρ, z.im / bernsteinMinor ρ⟩
    have ns : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change (z.re / bernsteinMajor ρ) * (z.re / bernsteinMajor ρ) +
        (z.im / bernsteinMinor ρ) * (z.im / bernsteinMinor ρ) = 1
      simpa only [bernsteinLevel, pow_two] using hz
    have hnorm : ‖w‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by simpa using ns)
    have w_ne := norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero)
    refine ⟨w.arg, ?_⟩
    apply Complex.ext
    · simp only [bernsteinTrace, add_re, mul_I_re, ofReal_re, ofReal_im, neg_zero, add_zero]
      rw [Complex.cos_arg w_ne, hnorm, div_one]
      exact mul_div_cancel₀ _ (bernsteinMajor_pos ρ).ne'
    · simp only [bernsteinTrace, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add]
      rw [Complex.sin_arg, hnorm, div_one]
      exact mul_div_cancel₀ _ (bernsteinMinor_pos large).ne'

theorem bernsteinBoundary_subset {ρ : ℝ} (large : 1 < ρ) :
    bernsteinBoundary ρ ⊆ bernsteinEllipse ρ := by
  rw [bernsteinBoundary_eq_level large]
  exact fun _ h => le_of_eq h

theorem bernstein_re_le {ρ : ℝ} {z : ℂ} (hz : z ∈ bernsteinEllipse ρ) :
    z.re ≤ bernsteinMajor ρ := by
  have sq : (z.re / bernsteinMajor ρ) ^ 2 ≤ 1 :=
    (le_add_of_nonneg_right (sq_nonneg (z.im / bernsteinMinor ρ))).trans hz
  have q := (abs_le_one_iff_mul_self_le_one.mpr (by simpa only [pow_two] using sq))
  simpa only [one_mul] using (div_le_iff₀ (bernsteinMajor_pos ρ)).mp ((le_abs_self _).trans q)

theorem real_mem_bernsteinEllipse_iff {ρ x : ℝ} :
    (x : ℂ) ∈ bernsteinEllipse ρ ↔ |x| ≤ bernsteinMajor ρ := by
  have positive := bernsteinMajor_pos ρ
  change bernsteinLevel ρ (x : ℂ) ≤ 1 ↔ _
  simp only [bernsteinLevel, ofReal_re, ofReal_im, zero_div, pow_two, zero_mul, add_zero]
  rw [← abs_le_one_iff_mul_self_le_one, abs_div, abs_of_pos positive, div_le_iff₀ positive, one_mul]

private theorem abs_sinh_eq_sinh_abs (y : ℝ) : |Real.sinh y| = Real.sinh |y| := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h), Real.sinh_neg]

theorem cos_mem_bernsteinEllipse {ρ : ℝ} (large : 1 < ρ) {z : ℂ}
    (height : |z.im| ≤ Real.log ρ) : Complex.cos z ∈ bernsteinEllipse ρ := by
  have a : 0 < Real.log ρ := Real.log_pos large
  have real_bound : Real.cosh z.im ≤ bernsteinMajor ρ :=
    Real.cosh_le_cosh.mpr (by simpa only [abs_of_pos a] using height)
  have imag_bound : |Real.sinh z.im| ≤ bernsteinMinor ρ := by
    rw [abs_sinh_eq_sinh_abs]
    exact Real.sinh_le_sinh.mpr height
  have rabs :
      |(Complex.cos z).re / bernsteinMajor ρ| ≤ |Real.cos z.re| := by
    rw [cos_re_formula, abs_div, abs_mul, abs_of_pos (Real.cosh_pos _),
      abs_of_pos (bernsteinMajor_pos ρ), div_le_iff₀ (bernsteinMajor_pos ρ)]
    exact mul_le_mul_of_nonneg_left real_bound (abs_nonneg _)
  have iabs :
      |(Complex.cos z).im / bernsteinMinor ρ| ≤ |Real.sin z.re| := by
    rw [cos_im_formula, abs_div, abs_neg, abs_mul, abs_of_pos (bernsteinMinor_pos large),
      div_le_iff₀ (bernsteinMinor_pos large)]
    exact mul_le_mul_of_nonneg_left imag_bound (abs_nonneg _)
  exact (add_le_add (sq_le_sq.mpr rabs) (sq_le_sq.mpr iabs)).trans_eq (Real.cos_sq_add_sin_sq _)

theorem cos_boundary_bernstein {ρ : ℝ} {z : ℂ}
    (boundary : z.im = -Real.log ρ ∨ z.im = Real.log ρ) :
    Complex.cos z ∈ bernsteinBoundary ρ := by
  rcases boundary with h | h
  · refine ⟨z.re, (cos_at_lower_ellipse ρ z.re).symm.trans (congrArg Complex.cos ?_)⟩
    calc
      (z.re : ℂ) - (Real.log ρ : ℂ) * I = (z.re : ℂ) + (z.im : ℂ) * I := by
        simp [h, sub_eq_add_neg, ofReal_neg, neg_mul]
      _ = z := Complex.re_add_im z
  · refine ⟨-z.re, (cos_at_upper_ellipse ρ z.re).symm.trans (congrArg Complex.cos ?_)⟩
    rw [← h]
    exact Complex.re_add_im z

/-- A holomorphic neighborhood of the closed ellipse admits a strictly wider cosine strip. -/
theorem cos_wider_strip {ρ : ℝ} (large : 1 < ρ) {U : Set ℂ}
    (open_U : IsOpen U) (inside : bernsteinEllipse ρ ⊆ U) :
    ∃ width > Real.log ρ, ∀ z : ℂ, |z.im| < width → Complex.cos z ∈ U := by
  let a := Real.log ρ
  let P := 2 * Real.pi
  have a_pos : 0 < a := Real.log_pos large
  have period_pos : 0 < P := by dsimp [P]; positivity
  let K : Set ℂ := Icc 0 P ×ℂ Icc (-a) a
  have compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have good : K ⊆ Complex.cos ⁻¹' U := by
    intro z hz
    exact inside (cos_mem_bernsteinEllipse large (abs_le.mpr (mem_reProdIm.mp hz).2))
  obtain ⟨ε, εpos, near⟩ := compact.exists_thickening_subset_open
    (open_U.preimage Complex.continuous_cos) good
  refine ⟨a + ε, lt_add_of_pos_right a εpos, ?_⟩
  intro z hz
  let x := toIcoMod period_pos 0 z.re
  let normZ : ℂ := (x : ℂ) + (z.im : ℂ) * I
  have modes : Complex.cos z = Complex.cos normZ := by
    let n := toIcoDiv period_pos 0 z.re
    have hx : x + (n : ℝ) * P = z.re := by
      change toIcoMod period_pos 0 z.re + (toIcoDiv period_pos 0 z.re : ℝ) * P = z.re
      rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    have eq : z = normZ + (n : ℂ) * (2 * Real.pi) := by
      apply Complex.ext
      · simpa [normZ, P, mul_re, mul_im] using hx.symm
      · simp [normZ, mul_re, mul_im]
    rw [eq, Complex.cos_add_int_mul_two_pi]
  let y := if z.im < -a then -a else if a < z.im then a else z.im
  let z0 : ℂ := (x : ℂ) + (y : ℂ) * I
  have xmem : x ∈ Icc (0 : ℝ) P := Ico_subset_Icc_self (toIcoMod_mem_Ico' period_pos z.re)
  have ymem : y ∈ Icc (-a) a := by
    dsimp [y]
    split_ifs with hlow hhigh
    · exact ⟨le_rfl, by linarith⟩
    · exact ⟨by linarith, le_rfl⟩
    · exact ⟨le_of_not_gt hlow, le_of_not_gt hhigh⟩
  have center : z0 ∈ K := by
    rw [show K = Icc 0 P ×ℂ Icc (-a) a from rfl, mem_reProdIm]
    simpa [z0, mul_re, mul_im] using And.intro xmem ymem
  have difference : |z.im - y| < ε := by
    have bounds : -(a + ε) < z.im ∧ z.im < a + ε := abs_lt.mp hz
    dsimp [y]
    split_ifs with hlow hhigh
    · rw [abs_of_neg (by linarith)]
      linarith [bounds.1]
    · rw [abs_of_pos (by linarith)]
      linarith [bounds.2]
    · simp [εpos]
  have distance : dist normZ z0 < ε := by
    have eq : normZ - z0 = ((↑(z.im - y) : ℂ)) * I := by
      dsimp [normZ, z0]
      push_cast
      ring
    rw [dist_eq_norm, eq, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact difference
  rw [modes]
  exact near (Metric.mem_thickening_iff.mpr ⟨z0, center, distance⟩)

end

end MathLibrary.NumericalAnalysis.Quadrature.Gaussian
