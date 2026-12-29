import MathLibrary.NumericalAnalysis.Interpolation.Remainder.Error
import MathLibrary.NumericalAnalysis.Quadrature.Simpson.Composite.Refinement
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.LinearCombination

/-! # Euler–Maclaurin end corrections for the actual uniform trapezoidal rule -/

open Polynomial Finset intervalIntegral MeasureTheory Filter
open MathLibrary.NumericalAnalysis.Interpolation
open scoped Interval

namespace MathLibrary.NumericalAnalysis.Quadrature.EulerMaclaurin

noncomputable section

/-- Math Workspace anchor: h-5c53d25d17131924
The textbook's normalization uses the standard Bernoulli polynomial divided by `r!`. -/
def normalizedBernoulli (r : ℕ) : ℝ[X] :=
  ((r.factorial : ℝ)⁻¹) • (Polynomial.bernoulli r).map (algebraMap ℚ ℝ)

theorem normalizedBernoulli_eval (r : ℕ) (x : ℝ) :
    (normalizedBernoulli r).eval x = bernoulliFun r x / (r.factorial : ℝ) := by
  simp [normalizedBernoulli, bernoulliFun, div_eq_inv_mul]

/-- Math Workspace anchor: h-5c53d25d17131924 -/
theorem normalizedBernoulli_zero : normalizedBernoulli 0 = 1 := by
  simp [normalizedBernoulli, Polynomial.bernoulli_zero]

private theorem hasDerivAt_normalizedBernoulli (r : ℕ) (x : ℝ) :
    HasDerivAt (normalizedBernoulli (r + 1)).eval ((normalizedBernoulli r).eval x) x := by
  simp only [normalizedBernoulli_eval]
  convert (hasDerivAt_bernoulliFun (r + 1) x).div_const (((r + 1).factorial : ℕ) : ℝ) using 1
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have nonzero : (r.factorial : ℝ) ≠ 0 := by positivity
  have index_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- Math Workspace anchor: h-5c53d25d17131924
The normalization cancels the derivative's multiplicity. -/
theorem normalizedBernoulli_derivative (r : ℕ) :
    (normalizedBernoulli (r + 1)).derivative = normalizedBernoulli r := by
  apply Polynomial.funext
  intro x
  exact ((normalizedBernoulli (r + 1)).hasDerivAt x).deriv.symm.trans
    (hasDerivAt_normalizedBernoulli r x).deriv

/-- Math Workspace anchor: h-5c53d25d17131924 -/
theorem normalizedBernoulli_zero_mean {r : ℕ} (positive : 0 < r) :
    ∫ t in (0 : ℝ)..1, (normalizedBernoulli r).eval t = 0 := by
  simp_rw [normalizedBernoulli_eval, div_eq_inv_mul]
  rw [intervalIntegral.integral_const_mul, integral_bernoulliFun_eq_zero positive.ne', mul_zero]

/-- Math Workspace anchor: h-5c53d25d17131924
The derivative and the zero mean characterize each normalized polynomial. -/
theorem normalizedBernoulli_unique (r : ℕ) (p : ℝ[X])
    (derivative_eq : p.derivative = normalizedBernoulli r)
    (mean : ∫ t in (0 : ℝ)..1, p.eval t = 0) :
    p = normalizedBernoulli (r + 1) := by
  let q := p - normalizedBernoulli (r + 1)
  have derivative_q : q.derivative = 0 := by
    simp [q, derivative_eq, normalizedBernoulli_derivative]
  have constant := eq_C_of_derivative_eq_zero derivative_q
  have mean_q : (∫ t in (0 : ℝ)..1, q.eval t) = 0 := by
    simp only [q, eval_sub]
    rw [integral_sub (p.continuous.intervalIntegrable _ _)
      ((normalizedBernoulli (r + 1)).continuous.intervalIntegrable _ _),
      mean, normalizedBernoulli_zero_mean (by omega), sub_zero]
  rw [constant] at mean_q
  have coeff_q : q.coeff 0 = 0 := by simpa [intervalIntegral.integral_const] using mean_q
  have zero : q = 0 := by rw [constant, coeff_q, C_0]
  exact sub_eq_zero.mp zero

/-- Math Workspace anchor: h-d2a770c43028f9a6
The same normalized kernel agrees at the two ends when the order is at least two. -/
theorem normalizedBernoulli_endpoints {r : ℕ} (order : 2 ≤ r) :
    (normalizedBernoulli r).eval 1 = (normalizedBernoulli r).eval 0 := by
  simp only [normalizedBernoulli_eval, bernoulliFun_endpoints_eq_of_ne_one (by omega : r ≠ 1)]

/-- Math Workspace anchor: h-d2a770c43028f9a6
Transport the exact Bernoulli reflection identity to the normalized polynomials. -/
theorem normalizedBernoulli_reflection (r : ℕ) (x : ℝ) :
    (normalizedBernoulli r).eval (1 - x) = (-1) ^ r * (normalizedBernoulli r).eval x := by
  simp only [normalizedBernoulli_eval, bernoulliFun_eval_one_sub, mul_div_assoc]

/-- Math Workspace anchor: h-d2a770c43028f9a6 -/
theorem normalizedBernoulli_odd_endpoints {r : ℕ} (odd : Odd r) (order : 3 ≤ r) :
    (normalizedBernoulli r).eval 0 = 0 ∧ (normalizedBernoulli r).eval 1 = 0 := by
  have zero : (normalizedBernoulli r).eval 0 = 0 := by
    rw [normalizedBernoulli_eval, bernoulliFun_eval_zero,
      bernoulli_eq_zero_of_odd odd (by omega)]
    simp
  exact ⟨zero, (normalizedBernoulli_endpoints (by omega)).trans zero⟩

private theorem normalizedBernoulli_one (x : ℝ) :
    (normalizedBernoulli 1).eval x = x - 1 / 2 := by
  simp [normalizedBernoulli_eval, bernoulliFun_one]

/-- Math Workspace anchor: h-dd34e483504902a5
The normalized Bernoulli factor on a single panel in its local coordinate. -/
def panelBernoulliIntegral (r : ℕ) (a b h : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, (normalizedBernoulli r).eval ((x - a) / h) * g x

/-- Math Workspace anchor: h-dd34e483504902a5
The Bernoulli kernel is restarted in the local coordinate of each panel. -/
def compositeBernoulliIntegral (r n : ℕ) (a h : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ i ∈ range n, panelBernoulliIntegral r (Simpson.gridPoint a h i) (Simpson.gridPoint a h (i + 1)) h g

private theorem grid_increasing (a : ℝ) {h : ℝ} (positive : 0 < h) :
    StrictMono (Simpson.gridPoint a h) := by
  intro i j hij
  exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) positive) a

private theorem grid_width (a h : ℝ) (i : ℕ) :
    Simpson.gridPoint a h (i + 1) - Simpson.gridPoint a h i = h := by
  simp only [Simpson.gridPoint, Nat.cast_add, Nat.cast_one]
  ring

private theorem grid_end_of_step {a b : ℝ} {n : ℕ} (positive : 0 < n) :
    Simpson.gridPoint a ((b - a) / (n : ℝ)) n = b := by
  have not_zero : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  dsimp [Simpson.gridPoint]
  field_simp
  ring

private theorem grid_bounds {a b h : ℝ} {n i : ℕ} (positive : 0 < h)
    (end_eq : Simpson.gridPoint a h n = b) (inside : i < n) :
    a ≤ Simpson.gridPoint a h i ∧ Simpson.gridPoint a h (i + 1) ≤ b := by
  have mono := (grid_increasing a positive).monotone
  have left := mono (Nat.zero_le i)
  have right := mono (Nat.succ_le_of_lt inside)
  rw [Simpson.gridPoint_zero] at left
  rw [end_eq] at right
  exact ⟨left, right⟩

private theorem panel_moment_parts {a b h : ℝ} {f g : ℝ → ℝ} (positive : 0 < h)
    (width : b - a = h) (r : ℕ) (hf : ContinuousOn f (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b)) (deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x) :
    panelBernoulliIntegral r a b h f + h * panelBernoulliIntegral (r + 1) a b h g =
      h * ((normalizedBernoulli (r + 1)).eval 1 * f b -
        (normalizedBernoulli (r + 1)).eval 0 * f a) := by
  have ordered : a < b := sub_pos.mp (width.symm ▸ positive)
  let s := fun x : ℝ => (x - a) / h
  let u := fun x => h * (normalizedBernoulli (r + 1)).eval (s x)
  let u' := fun x => (normalizedBernoulli r).eval (s x)
  have continuous : Continuous s := by dsimp [s]; fun_prop
  have u_cont : Continuous u := continuous_const.mul ((normalizedBernoulli (r + 1)).continuous.comp continuous)
  have u'_cont : Continuous u' := (normalizedBernoulli r).continuous.comp continuous
  have u_deriv (x : ℝ) : HasDerivAt u (u' x) x := by
    have coord : HasDerivAt s (1 / h) x := ((hasDerivAt_id x).sub_const a).div_const h
    convert (((hasDerivAt_normalizedBernoulli r (s x)).comp x coord).const_mul h) using 1
    dsimp [u']
    field_simp [positive.ne']
  have hf' : ContinuousOn f [[a, b]] := by simpa [Set.uIcc_of_le ordered.le] using hf
  have hg' : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc ordered.le
  have ibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := u) (u' := u') (v := f) (v' := g)
    u_cont.continuousOn hf' (fun x _ => u_deriv x)
    (by simpa [min_eq_left ordered.le, max_eq_right ordered.le] using deriv)
    (u'_cont.intervalIntegrable _ _) hg'
  have sx : s b = 1 := by dsimp [s]; rw [width, div_self positive.ne']
  have sa : s a = 0 := by simp [s]
  simp only [u, mul_assoc, intervalIntegral.integral_const_mul, sx, sa, u'] at ibp
  change h * panelBernoulliIntegral (r + 1) a b h g =
    h * ((normalizedBernoulli (r + 1)).eval 1 * f b) -
      h * ((normalizedBernoulli (r + 1)).eval 0 * f a) - panelBernoulliIntegral r a b h f at ibp
  linarith

private theorem panel_first_moment {a b h : ℝ} {f g : ℝ → ℝ} (positive : 0 < h)
    (width : b - a = h) (hf : ContinuousOn f (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b)) (deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x) :
    trapezoidal_error f 1 a b = h * panelBernoulliIntegral 1 a b h g := by
  have ibp := panel_moment_parts positive width 0 hf hg deriv
  have zeroMoment : panelBernoulliIntegral 0 a b h f = ∫ x in a..b, f x := by
    simp [panelBernoulliIntegral, normalizedBernoulli_zero]
  rw [zeroMoment, normalizedBernoulli_one, normalizedBernoulli_one] at ibp
  rw [trapezoidal_error, trapezoidal_integral_one, width]
  norm_num at ibp
  linarith

private theorem composite_first_moment {a b h : ℝ} {n : ℕ} {f g : ℝ → ℝ}
    (h_pos : 0 < h) (n_pos : 0 < n) (ordered : a < b)
    (end_eq : Simpson.gridPoint a h n = b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x) :
    trapezoidal_error f n a b = h * compositeBernoulliIntegral 1 n a h g := by
  have integral : IntervalIntegrable f volume a (a + (n : ℝ) * h) := by
    rw [show a + (n : ℝ) * h = b from end_eq]
    exact hf.intervalIntegrable_of_Icc ordered.le
  have sums := sum_trapezoidal_error_adjacent_intervals n_pos integral
  rw [show a + (n : ℝ) * h = b from end_eq] at sums
  rw [← sums, compositeBernoulliIntegral, mul_sum]
  apply sum_congr rfl
  intro i hi
  have ends := grid_bounds h_pos end_eq (mem_range.mp hi)
  have subset := Set.Icc_subset_Icc ends.1 ends.2
  have equality := panel_first_moment h_pos (grid_width a h i) (hf.mono subset) (hg.mono subset)
    (fun x hx => deriv x ⟨ends.1.trans_lt hx.1, hx.2.trans_le ends.2⟩)
  simpa only [Simpson.gridPoint, Nat.cast_add, Nat.cast_one] using equality

/-- Math Workspace anchor: h-dd34e483504902a5
The interior boundary terms cancel because the normalized kernel matches at both ends. -/
theorem compositeBernoulli_recurrence {a b h : ℝ} {n r : ℕ} {f g : ℝ → ℝ}
    (h_pos : 0 < h) (r_pos : 0 < r) (end_eq : Simpson.gridPoint a h n = b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (g x) x) :
    compositeBernoulliIntegral r n a h f + h * compositeBernoulliIntegral (r + 1) n a h g =
      h * (normalizedBernoulli (r + 1)).eval 0 * (f b - f a) := by
  let node := Simpson.gridPoint a h
  let β := (normalizedBernoulli (r + 1)).eval 0
  have local_parts (i : ℕ) (hi : i ∈ range n) :
      panelBernoulliIntegral r (node i) (node (i + 1)) h f + h * panelBernoulliIntegral (r + 1) (node i) (node (i + 1)) h g =
        (h * β) * (f (node (i + 1)) - f (node i)) := by
    have ends := grid_bounds h_pos end_eq (mem_range.mp hi)
    have subset := Set.Icc_subset_Icc ends.1 ends.2
    have equality := panel_moment_parts h_pos (grid_width a h i) r (hf.mono subset) (hg.mono subset)
      (fun t ht => deriv t ⟨ends.1.trans_lt ht.1, ht.2.trans_le ends.2⟩)
    rw [normalizedBernoulli_endpoints (by omega)] at equality
    dsimp [β, node]
    rw [equality]
    ring
  have telescoping : (∑ i ∈ range n, (f (node (i + 1)) - f (node i))) = f b - f a := by
    rw [sum_range_sub (fun i => f (node i))]
    rw [show node n = b from end_eq, show node 0 = a from Simpson.gridPoint_zero a h]
  change (∑ i ∈ range n, panelBernoulliIntegral r (node i) (node (i + 1)) h f) +
      h * (∑ i ∈ range n, panelBernoulliIntegral (r + 1) (node i) (node (i + 1)) h g) =
    (h * β) * (f b - f a)
  rw [mul_sum, ← sum_add_distrib, ← telescoping, mul_sum]
  exact sum_congr rfl local_parts

/-- Math Workspace anchor: h-dd34e483504902a5
The signed expansion (9.1) for the actual trapezoidal rule, with a piecewise Bernoulli remainder. -/
theorem eulerMaclaurin_signed_error {a b : ℝ} {n p : ℕ} {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ}
    (ordered : a < b) (n_pos : 0 < n) (p_pos : 0 < p)
    (smooth : ClosedIntervalDerivatives f d (2 * p) a b) :
    let h := (b - a) / (n : ℝ)
    trapezoidal_error f n a b =
      (∑ j ∈ range p, (normalizedBernoulli (2 * j + 2)).eval 0 * h ^ (2 * j + 2) *
        (d (2 * j + 1) b - d (2 * j + 1) a)) -
      h ^ (2 * p) * compositeBernoulliIntegral (2 * p) n a h (d (2 * p)) := by
  intro h
  have h_pos : 0 < h := div_pos (sub_pos.mpr ordered) (Nat.cast_pos.mpr n_pos)
  have end_eq : Simpson.gridPoint a h n = b := grid_end_of_step n_pos
  have hf : ContinuousOn f (Set.Icc a b) := smooth.value ▸ smooth.continuous 0 (by omega)
  have first_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (d 1 x) x := by
    simpa only [smooth.value] using smooth.next 0 (by omega)
  have first := composite_first_moment h_pos n_pos ordered end_eq hf
    (smooth.continuous 1 (by omega)) first_deriv
  let moment := fun r => compositeBernoulliIntegral r n a h (d r)
  let correction := fun j => (normalizedBernoulli (2 * j + 2)).eval 0 * h ^ (2 * j + 2) *
      (d (2 * j + 1) b - d (2 * j + 1) a)
  have step (r : ℕ) (r_pos : 0 < r) (hr : r < 2 * p) :
      moment r + h * moment (r + 1) =
        h * (normalizedBernoulli (r + 1)).eval 0 * (d r b - d r a) :=
    compositeBernoulli_recurrence h_pos r_pos end_eq (smooth.continuous r hr.le)
      (smooth.continuous (r + 1) (by omega)) (smooth.next r hr)
  have expansion (k : ℕ) (hk : 0 < k) (hkp : k ≤ p) :
      trapezoidal_error f n a b = (∑ j ∈ range k, correction j) - h ^ (2 * k) * moment (2 * k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases empty : k = 0
      · subst k
        have lead := step 1 (by decide) (by omega)
        change trapezoidal_error f n a b = (∑ j ∈ range 1, correction j) - h ^ 2 * moment 2
        rw [sum_range_one, first]
        change h * moment 1 = correction 0 - h ^ 2 * moment 2
        change h * moment 1 = (normalizedBernoulli 2).eval 0 * h ^ 2 * (d 1 b - d 1 a) -
          h ^ 2 * moment 2
        linear_combination h * lead
      · have old := ih (Nat.pos_of_ne_zero empty) (by omega)
        have even := step (2 * k) (by omega) (by omega)
        have odd := step (2 * k + 1) (by omega) (by omega)
        have zero : (normalizedBernoulli (2 * k + 1)).eval 0 = 0 :=
          (normalizedBernoulli_odd_endpoints ⟨k, by omega⟩ (by omega)).1
        rw [zero, mul_zero, zero_mul] at even
        rw [sum_range_succ, old, show 2 * (k + 1) = 2 * k + 2 by omega]
        dsimp [correction]
        simp only [pow_add]
        linear_combination -h ^ (2 * k) * even + (h ^ (2 * k) * h) * odd
  exact expansion p p_pos le_rfl

/-- Supremum norm of the normalized Bernoulli polynomial on the reference interval. -/
def bernoulliSupNorm (r : ℕ) : ℝ :=
  ‖(normalizedBernoulli r).toContinuousMapOn (Set.Icc (0 : ℝ) 1)‖

/-- Oscillation over pairs of points in the interval at distance at most `h`. -/
def intervalOscillation (g : ℝ → ℝ) (a b h : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc a b, |x - y| ≤ h ∧ v = |g x - g y|}

private theorem oscillation_bounds {g : ℝ → ℝ} {a b h x y : ℝ}
    (continuous : ContinuousOn g (Set.Icc a b)) (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (distance : |x - y| ≤ h) : |g x - g y| ≤ intervalOscillation g a b h := by
  let restriction : C(Set.Icc a b, ℝ) :=
    ⟨fun t => g t, continuousOn_iff_continuous_restrict.mp continuous⟩
  have bounded : BddAbove
      {v : ℝ | ∃ x ∈ Set.Icc a b, ∃ y ∈ Set.Icc a b, |x - y| ≤ h ∧ v = |g x - g y|} := by
    refine ⟨‖restriction‖ + ‖restriction‖, ?_⟩
    rintro v ⟨t, ht, u, hu, _, rfl⟩
    calc
      _ ≤ |g t| + |g u| := by simpa only [Real.norm_eq_abs] using norm_sub_le (g t) (g u)
      _ ≤ _ := add_le_add (restriction.norm_coe_le_norm ⟨t, ht⟩)
        (restriction.norm_coe_le_norm ⟨u, hu⟩)
  exact le_csSup bounded ⟨x, hx, y, hy, distance, rfl⟩

private theorem panel_kernel_zero {a b h : ℝ} {r : ℕ} (h_pos : 0 < h)
    (width : b - a = h) (r_pos : 0 < r) :
    ∫ x in a..b, (normalizedBernoulli r).eval ((x - a) / h) = 0 := by
  have substitution := smul_integral_comp_add_mul
    (fun x => (normalizedBernoulli r).eval ((x - a) / h)) (a := 0) (b := 1) h a
  have end_eq : a + h = b := by linarith
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one, end_eq] at substitution
  have scale (t : ℝ) : (a + h * t - a) / h = t := by
    rw [add_sub_cancel_left, mul_comm, mul_div_cancel_right₀ _ h_pos.ne']
  simp_rw [scale] at substitution
  rw [normalizedBernoulli_zero_mean r_pos, mul_zero] at substitution
  exact substitution.symm

private theorem panel_moment_sub_const {a b h : ℝ} {g : ℝ → ℝ} {r : ℕ} (h_pos : 0 < h)
    (width : b - a = h) (r_pos : 0 < r) (hg : ContinuousOn g (Set.Icc a b)) (c : ℝ) :
    panelBernoulliIntegral r a b h (fun x => g x - c) = panelBernoulliIntegral r a b h g := by
  have ordered : a ≤ b := sub_nonneg.mp (width.symm ▸ h_pos.le)
  have kernel_cont : Continuous (fun x => (normalizedBernoulli r).eval ((x - a) / h)) :=
    (normalizedBernoulli r).continuous.comp (by fun_prop)
  have left : IntervalIntegrable (fun x => (normalizedBernoulli r).eval ((x - a) / h) * g x) volume a b :=
    (kernel_cont.continuousOn.mul hg).intervalIntegrable_of_Icc ordered
  have right : IntervalIntegrable (fun x => (normalizedBernoulli r).eval ((x - a) / h) * c) volume a b :=
    (kernel_cont.mul continuous_const).intervalIntegrable _ _
  simp only [panelBernoulliIntegral, mul_sub]
  rw [intervalIntegral.integral_sub left right, intervalIntegral.integral_mul_const,
    panel_kernel_zero h_pos width r_pos, zero_mul, sub_zero]

private theorem composite_moment_bound {a b h M : ℝ} {n r : ℕ} {g : ℝ → ℝ}
    (h_pos : 0 < h) (r_pos : 0 < r) (end_eq : Simpson.gridPoint a h n = b)
    (continuous : ContinuousOn g (Set.Icc a b)) (sample : ℕ → ℝ)
    (local_bound : ∀ i < n, ∀ t ∈ Set.Icc (Simpson.gridPoint a h i) (Simpson.gridPoint a h (i + 1)),
      |g t - sample i| ≤ M) :
    |compositeBernoulliIntegral r n a h g| ≤ (b - a) * bernoulliSupNorm r * M := by
  let node := Simpson.gridPoint a h
  have length : (n : ℝ) * h = b - a := by
    change a + (n : ℝ) * h = b at end_eq
    linarith
  have each (i : ℕ) (hi : i ∈ range n) :
      |panelBernoulliIntegral r (node i) (node (i + 1)) h g| ≤ bernoulliSupNorm r * M * h := by
    have ordered := (grid_increasing a h_pos).monotone (Nat.le_succ i)
    have ends := grid_bounds h_pos end_eq (mem_range.mp hi)
    have hg := continuous.mono (Set.Icc_subset_Icc ends.1 ends.2)
    rw [← panel_moment_sub_const h_pos (grid_width a h i) r_pos hg (sample i), panelBernoulliIntegral]
    have integrand (t : ℝ) (ht : t ∈ Set.uIoc (node i) (node (i + 1))) :
        ‖(normalizedBernoulli r).eval ((t - node i) / h) * (g t - sample i)‖ ≤ bernoulliSupNorm r * M := by
      rw [Set.uIoc_of_le ordered] at ht
      have point : t ∈ Set.Icc (node i) (node (i + 1)) := ⟨ht.1.le, ht.2⟩
      have coordinate : (t - node i) / h ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨div_nonneg (sub_nonneg.mpr point.1) h_pos.le, (div_le_iff₀ h_pos).mpr ?_⟩
        rw [one_mul, ← grid_width a h i]
        exact sub_le_sub_right point.2 _
      have kernel := ((normalizedBernoulli r).toContinuousMapOn (Set.Icc (0 : ℝ) 1)).norm_coe_le_norm
        ⟨_, coordinate⟩
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul kernel (local_bound i (mem_range.mp hi) t point) (abs_nonneg _) (norm_nonneg _)
    have integral := norm_integral_le_of_norm_le_const integrand
    rw [Real.norm_eq_abs, grid_width a h i, abs_of_pos h_pos] at integral
    exact integral
  calc
    _ ≤ ∑ i ∈ range n, |panelBernoulliIntegral r (node i) (node (i + 1)) h g| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range n, bernoulliSupNorm r * M * h := sum_le_sum each
    _ = _ := by
      rw [sum_const, card_range, nsmul_eq_mul, ← length]
      ring

/-- Math Workspace anchor: h-dd34e483504902a5
Both bounds in (9.2), with the uniform derivative norm and with its interval oscillation. -/
theorem eulerMaclaurin_remainder_bounds {a b : ℝ} {n p : ℕ} {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ}
    (ordered : a < b) (n_pos : 0 < n) (p_pos : 0 < p)
    (smooth : ClosedIntervalDerivatives f d (2 * p) a b) :
    let h := (b - a) / (n : ℝ)
    let high : C(Set.Icc a b, ℝ) :=
      ⟨fun t => d (2 * p) t, continuousOn_iff_continuous_restrict.mp (smooth.continuous _ le_rfl)⟩
    |-(h ^ (2 * p) * compositeBernoulliIntegral (2 * p) n a h (d (2 * p)))| ≤
      (b - a) * bernoulliSupNorm (2 * p) * h ^ (2 * p) * ‖high‖ ∧
    |-(h ^ (2 * p) * compositeBernoulliIntegral (2 * p) n a h (d (2 * p)))| ≤
      (b - a) * bernoulliSupNorm (2 * p) * h ^ (2 * p) * intervalOscillation (d (2 * p)) a b h := by
  intro h high
  have h_pos : 0 < h := div_pos (sub_pos.mpr ordered) (Nat.cast_pos.mpr n_pos)
  have end_eq : Simpson.gridPoint a h n = b := grid_end_of_step n_pos
  have r_pos : 0 < 2 * p := by omega
  have hg := smooth.continuous (2 * p) le_rfl
  have uniform := composite_moment_bound h_pos r_pos end_eq hg (fun _ => 0)
    (fun i hi t ht => by
      have ends := grid_bounds h_pos end_eq hi
      simpa only [sub_zero] using high.norm_coe_le_norm ⟨t, Set.Icc_subset_Icc ends.1 ends.2 ht⟩)
  have oscillation := composite_moment_bound h_pos r_pos end_eq hg
    (fun i => d (2 * p) (Simpson.gridPoint a h i)) (fun i hi t ht => by
      have ends := grid_bounds h_pos end_eq hi
      have ordered_cell := (grid_increasing a h_pos).monotone (Nat.le_succ i)
      have subset := Set.Icc_subset_Icc ends.1 ends.2
      have distance : |t - Simpson.gridPoint a h i| ≤ h := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact (sub_le_sub_right ht.2 _).trans_eq (grid_width a h i)
      exact oscillation_bounds hg (subset ht) (subset ⟨le_rfl, ordered_cell⟩) distance)
  have hpow : 0 ≤ h ^ (2 * p) := pow_nonneg h_pos.le _
  simp only [abs_neg, abs_mul, abs_of_nonneg hpow]
  exact ⟨(mul_le_mul_of_nonneg_left uniform hpow).trans_eq (by ring),
    (mul_le_mul_of_nonneg_left oscillation hpow).trans_eq (by ring)⟩

private theorem composite_moment_tendsto_zero {a b : ℝ} {r : ℕ} {g : ℝ → ℝ}
    (ordered : a < b) (r_pos : 0 < r) (continuous : ContinuousOn g (Set.Icc a b)) :
    Tendsto (fun n : ℕ => compositeBernoulliIntegral r n a ((b - a) / (n : ℝ)) g) atTop (nhds 0) := by
  let scale := (b - a) * bernoulliSupNorm r
  have scale_nonneg : 0 ≤ scale := mul_nonneg (sub_nonneg.mpr ordered.le) (norm_nonneg _)
  have scale_pos : 0 < scale + 1 := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, uniform⟩ :=
    Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous continuous)
      (ε / (scale + 1)) (div_pos hε scale_pos)
  obtain ⟨N, small⟩ := Metric.tendsto_atTop.mp (tendsto_const_div_atTop_nhds_zero_nat (b - a)) δ hδ
  refine ⟨max N 1, fun n hn => ?_⟩
  have n_pos : 0 < n := (le_max_right N 1).trans hn
  let h := (b - a) / (n : ℝ)
  have h_pos : 0 < h := div_pos (sub_pos.mpr ordered) (Nat.cast_pos.mpr n_pos)
  have h_small : h < δ := by
    have small_abs : |h| < δ := by
      simpa only [Real.dist_eq, sub_zero] using small n ((le_max_left N 1).trans hn)
    rwa [abs_of_pos h_pos] at small_abs
  have end_eq : Simpson.gridPoint a h n = b := grid_end_of_step n_pos
  have bound := composite_moment_bound h_pos r_pos end_eq continuous
    (fun i => g (Simpson.gridPoint a h i)) (M := ε / (scale + 1)) (fun i hi t ht => by
      have ends := grid_bounds h_pos end_eq hi
      have ordered_cell := (grid_increasing a h_pos).monotone (Nat.le_succ i)
      have subset := Set.Icc_subset_Icc ends.1 ends.2
      have distance : dist t (Simpson.gridPoint a h i) < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact (sub_le_sub_right ht.2 _).trans_lt ((grid_width a h i).trans_lt h_small)
      exact le_of_lt (uniform t (subset ht) _ (subset ⟨le_rfl, ordered_cell⟩) distance))
  rw [Real.dist_eq, sub_zero]
  calc
    _ ≤ scale * (ε / (scale + 1)) := bound
    _ < (scale + 1) * (ε / (scale + 1)) :=
      mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε scale_pos)
    _ = ε := mul_div_cancel₀ _ scale_pos.ne'

/-- Math Workspace anchor: h-dd34e483504902a5
Dividing the signed remainder by the mesh size to order `2*p` gives a sequence tending to zero. -/
theorem eulerMaclaurin_remainder_ratio_tendsto_zero {a b : ℝ} {p : ℕ} {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ}
    (ordered : a < b) (p_pos : 0 < p) (smooth : ClosedIntervalDerivatives f d (2 * p) a b) :
    Tendsto (fun n : ℕ =>
      let h := (b - a) / (n : ℝ)
      (-(h ^ (2 * p) * compositeBernoulliIntegral (2 * p) n a h (d (2 * p))) / h ^ (2 * p)))
      atTop (nhds 0) := by
  have converges := (composite_moment_tendsto_zero ordered (r := 2 * p) (by omega)
    (smooth.continuous (2 * p) le_rfl)).neg
  rw [neg_zero] at converges
  refine converges.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n n_pos
  let h := (b - a) / (n : ℝ)
  have nonzero : h ^ (2 * p) ≠ 0 :=
    pow_ne_zero _ (div_pos (sub_pos.mpr ordered) (Nat.cast_pos.mpr n_pos)).ne'
  let J := compositeBernoulliIntegral (2 * p) n a h (d (2 * p))
  change -J = -(h ^ (2 * p) * J) / h ^ (2 * p)
  field_simp

end

end MathLibrary.NumericalAnalysis.Quadrature.EulerMaclaurin
