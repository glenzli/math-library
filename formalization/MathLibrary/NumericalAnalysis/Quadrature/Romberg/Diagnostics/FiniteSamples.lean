import MathLibrary.NumericalAnalysis.Quadrature.Romberg.Expansion.FixedColumn
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Finite samples and the absence of a uniform quadrature certificate -/

open Finset Polynomial Set MeasureTheory intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Gaussian

namespace MathLibrary.NumericalAnalysis.Quadrature.Romberg

noncomputable section

/-- Math Workspace anchor: h-2708b26b97fdf1cb
The squared nodal polynomial for an arbitrary finite set of physical samples. -/
def sampleBump (X : Finset ℝ) : ℝ[X] :=
  Lagrange.nodal X id ^ 2

/-- Math Workspace anchor: h-2708b26b97fdf1cb
The polynomial is the product of the squared distances to the samples. -/
theorem sampleBump_eval (X : Finset ℝ) (t : ℝ) :
    (sampleBump X).eval t = ∏ x ∈ X, (t - x) ^ 2 := by
  rw [sampleBump, eval_pow, Lagrange.eval_nodal, Finset.prod_pow]
  rfl

private theorem sampleBump_monic (X : Finset ℝ) : (sampleBump X).Monic :=
  Lagrange.nodal_monic.pow 2

private theorem sampleBump_degree (X : Finset ℝ) : (sampleBump X).natDegree = 2 * X.card := by
  simp [sampleBump, natDegree_pow]

private theorem polynomial_smooth (P : ℝ[X]) (m : WithTop ℕ∞) : ContDiff ℝ m P.eval := by
  simpa [Polynomial.aeval_def] using (Polynomial.contDiff_aeval (𝕜 := ℝ) P m)

/-- Math Workspace anchor: h-2708b26b97fdf1cb
The positive perturbation leaves every supplied sample unchanged. -/
def samplePerturbation (X : Finset ℝ) (f₀ : ℝ → ℝ) (L : ℝ) (t : ℝ) : ℝ :=
  f₀ t + L * (sampleBump X).eval t

/-- Math Workspace anchor: h-2708b26b97fdf1cb -/
theorem samplePerturbation_agrees (X : Finset ℝ) (f₀ : ℝ → ℝ) (L : ℝ) :
    Set.EqOn (samplePerturbation X f₀ L) f₀ (X : Set ℝ) := by
  intro x hx
  have at_node : (Lagrange.nodal X id).eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hx
  simp [samplePerturbation, sampleBump, at_node]

/-- Math Workspace anchor: h-2708b26b97fdf1cb
The actual bump has positive mass on every nondegenerate closed interval. -/
theorem sampleBump_integral_pos (X : Finset ℝ) {a b : ℝ} (ordered : a < b) :
    0 < ∫ t in a..b, (sampleBump X).eval t := by
  rw [← polynomialIntegral_unit ordered]
  apply polynomialIntegral_pos_of_nonneg (unitWeight ordered) (sampleBump_monic X).ne_zero
  intro x _
  rw [sampleBump, eval_pow]
  exact sq_nonneg _

/-- Math Workspace anchor: h-2708b26b97fdf1cb
Each member of the actual family is smooth and has the stated exact integral increment. -/
theorem samplePerturbation_properties (X : Finset ℝ) {a b : ℝ} (ordered : a < b)
    {f₀ : ℝ → ℝ} (smooth : ContDiffOn ℝ ⊤ f₀ (Set.Icc a b)) (L : ℝ) :
    ContDiffOn ℝ ⊤ (samplePerturbation X f₀ L) (Set.Icc a b) ∧
      (∫ t in a..b, samplePerturbation X f₀ L t) - (∫ t in a..b, f₀ t) =
        L * (∫ t in a..b, (sampleBump X).eval t) := by
  have smooth_bump : ContDiffOn ℝ ⊤ (sampleBump X).eval (Set.Icc a b) :=
    (polynomial_smooth (sampleBump X) ⊤).contDiffOn
  refine ⟨smooth.add (contDiffOn_const.mul smooth_bump), ?_⟩
  have f_integrable : IntervalIntegrable f₀ volume a b :=
    smooth.continuousOn.intervalIntegrable_of_Icc ordered.le
  have bump_integrable : IntervalIntegrable (fun t => L * (sampleBump X).eval t) volume a b :=
    (continuous_const.mul (sampleBump X).continuous).intervalIntegrable a b
  simp only [samplePerturbation]
  rw [intervalIntegral.integral_add f_integrable bump_integrable, intervalIntegral.integral_const_mul,
    add_sub_cancel_left]

/-- Math Workspace anchor: h-deb1b4078e0ef634
Arbitrarily large integrals occur while the same finite sample data and smoothness are retained. -/
theorem finite_samples_integrals_unbounded (X : Finset ℝ) {a b : ℝ} (ordered : a < b)
    {f₀ : ℝ → ℝ} (smooth : ContDiffOn ℝ ⊤ f₀ (Set.Icc a b)) (B : ℝ) :
    ∃ L ≥ 0, ContDiffOn ℝ ⊤ (samplePerturbation X f₀ L) (Set.Icc a b) ∧
      Set.EqOn (samplePerturbation X f₀ L) f₀ (X : Set ℝ) ∧
      B < (∫ t in a..b, samplePerturbation X f₀ L t) - ∫ t in a..b, f₀ t := by
  let mass := ∫ t in a..b, (sampleBump X).eval t
  have mass_pos : 0 < mass := sampleBump_integral_pos X ordered
  let L := (max B 0 + 1) / mass
  have L_nonneg : 0 ≤ L := by
    apply div_nonneg _ mass_pos.le
    linarith [le_max_right B (0 : ℝ)]
  obtain ⟨smooth_L, increment⟩ := samplePerturbation_properties X ordered smooth L
  refine ⟨L, L_nonneg, smooth_L, samplePerturbation_agrees X f₀ L, ?_⟩
  rw [increment]
  change B < L * mass
  rw [div_mul_cancel₀ _ mass_pos.ne']
  linarith [le_max_left B (0 : ℝ)]

private theorem sampleBump_derivative_nonzero (X : Finset ℝ) {m : ℕ} (order : m < 2 * X.card) :
    derivative^[m] (sampleBump X) ≠ 0 := by
  let P := sampleBump X
  let k := P.natDegree - m
  have m_le : m ≤ P.natDegree := by
    change m ≤ (sampleBump X).natDegree
    rw [sampleBump_degree]
    exact order.le
  have index : k + m = P.natDegree := Nat.sub_add_cancel m_le
  have leading : P.leadingCoeff = 1 := (sampleBump_monic X).leadingCoeff
  have positive : 0 < P.natDegree.descFactorial m := Nat.descFactorial_pos.mpr m_le
  intro zero
  have coefficient := congrArg (fun Q : ℝ[X] => Q.coeff k) zero
  change (derivative^[m] P).coeff k = 0 at coefficient
  rw [coeff_iterate_derivative, index, coeff_natDegree, leading, nsmul_eq_mul, mul_one] at coefficient
  exact (Nat.cast_ne_zero.mpr positive.ne' coefficient)

private theorem polynomial_iterated_derivative (P : ℝ[X]) (m : ℕ) :
    iteratedDeriv m P.eval = (derivative^[m] P).eval := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    simpa only [Function.iterate_succ_apply'] using ((derivative^[m] P).hasDerivAt x).deriv

/-- Math Workspace anchor: h-2708b26b97fdf1cb
The unchanged-data family has no common derivative bound below the degree of the bump. -/
theorem finite_samples_derivatives_unbounded (X : Finset ℝ) {a b : ℝ} (ordered : a < b)
    {f₀ : ℝ → ℝ} (smooth : ContDiffOn ℝ ⊤ f₀ (Set.Icc a b)) {m : ℕ}
    (order : m < 2 * X.card) (M : ℝ) :
    ∃ L ≥ 0, ∃ x ∈ Set.Ioo a b,
      M < |iteratedDerivWithin m (samplePerturbation X f₀ L) (Set.Icc a b) x| := by
  let P := sampleBump X
  let Q := derivative^[m] P
  have nonzero : Q ≠ 0 := sampleBump_derivative_nonzero X order
  obtain ⟨x, hx, g_ne⟩ : ∃ x ∈ Set.Ioo a b, Q.eval x ≠ 0 := by
    by_contra! roots
    exact nonzero (Polynomial.eq_zero_of_infinite_isRoot Q
      ((Set.Ioo_infinite ordered).mono (fun y hy => roots y hy)))
  let s := Set.Icc a b
  have hx' : x ∈ s := Set.Ioo_subset_Icc_self hx
  have h_s : UniqueDiffOn ℝ s := uniqueDiffOn_Icc ordered
  have f_smooth : ContDiffWithinAt ℝ m f₀ s x := (smooth x hx').of_le (by simp)
  have p_smooth : ContDiff ℝ m P.eval := polynomial_smooth P m
  have eval_derivative : iteratedDerivWithin m P.eval s x = Q.eval x := by
    rw [iteratedDerivWithin_eq_iteratedDeriv h_s p_smooth.contDiffAt hx',
      polynomial_iterated_derivative]
  let A := iteratedDerivWithin m f₀ s x
  let D := Q.eval x
  have D_pos : 0 < |D| := abs_pos.mpr g_ne
  let L := (|A| + max M 0 + 1) / |D|
  have L_nonneg : 0 ≤ L := by
    apply div_nonneg _ D_pos.le
    linarith [abs_nonneg A, le_max_right M (0 : ℝ)]
  have combines : iteratedDerivWithin m (samplePerturbation X f₀ L) s x = A + L * D := by
    have product_smooth : ContDiffWithinAt ℝ m (fun t => L * P.eval t) s x :=
      contDiffWithinAt_const.mul p_smooth.contDiffAt.contDiffWithinAt
    change iteratedDerivWithin m (fun t => f₀ t + L * P.eval t) s x = _
    rw [iteratedDerivWithin_fun_add hx' h_s f_smooth product_smooth,
      iteratedDerivWithin_const_mul hx' h_s L p_smooth.contDiffAt.contDiffWithinAt,
      eval_derivative]
  refine ⟨L, L_nonneg, x, hx, ?_⟩
  change M < |iteratedDerivWithin m (samplePerturbation X f₀ L) s x|
  rw [combines]
  have reverse : |(A + L * D) - A| ≤ |A + L * D| + |A| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (A + L * D) A
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg L_nonneg] at reverse
  have scaled : L * |D| = |A| + max M 0 + 1 := div_mul_cancel₀ _ D_pos.ne'
  linarith [le_max_left M (0 : ℝ)]

/-- The full sample set of the finest physical row in the Romberg table. -/
def rowSampleNodes (a b : ℝ) (initial r : ℕ) : Finset ℝ :=
  (range (initial * 2 ^ r + 1)).image (Simpson.gridPoint a (dyadicStep a b initial r))

/-- Math Workspace anchor: h-2708b26b97fdf1cb
Covering all finest-row points forces the polynomial degree used in the derivative counterexample. -/
theorem covering_row_has_enough_samples (X : Finset ℝ) {a b : ℝ} (ordered : a < b)
    {initial r j : ℕ} (positive : 0 < initial) (valid : j ≤ r)
    (contains : rowSampleNodes a b initial r ⊆ X) : j + 2 ≤ X.card := by
  have h_pos := dyadicStep_pos ordered positive r
  have mono : StrictMono (Simpson.gridPoint a (dyadicStep a b initial r)) := by
    intro i k less
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr less) h_pos) a
  have count : (rowSampleNodes a b initial r).card = initial * 2 ^ r + 1 := by
    rw [rowSampleNodes, card_image_of_injective _ mono.injective, card_range]
  have panels : (2 : ℕ) ^ r ≤ initial * 2 ^ r := by
    calc
      _ = 1 * 2 ^ r := (Nat.one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ positive
  have enough := Finset.card_le_card contains
  rw [count] at enough
  have lower := r.lt_two_pow_self
  omega

/-- Math Workspace anchor: h-deb1b4078e0ef634
Even on a complete Romberg grid the unchanged-data family cannot share the derivative
constant required by the actual accuracy estimate. -/
theorem no_common_romberg_derivative_bound (X : Finset ℝ) {a b : ℝ} (ordered : a < b)
    {initial r j : ℕ} (positive : 0 < initial) (valid : j ≤ r)
    (contains : rowSampleNodes a b initial r ⊆ X)
    {f₀ : ℝ → ℝ} (smooth : ContDiffOn ℝ ⊤ f₀ (Set.Icc a b)) (M : ℝ) :
    ∃ L ≥ 0, ∃ x ∈ Set.Ioo a b,
      M < |iteratedDerivWithin (2 * j + 2) (samplePerturbation X f₀ L) (Set.Icc a b) x| := by
  have count := covering_row_has_enough_samples X ordered positive valid contains
  exact finite_samples_derivatives_unbounded X ordered smooth (by omega) M

end

end MathLibrary.NumericalAnalysis.Quadrature.Romberg
