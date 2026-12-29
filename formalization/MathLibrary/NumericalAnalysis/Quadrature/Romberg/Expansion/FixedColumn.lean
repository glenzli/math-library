import MathLibrary.NumericalAnalysis.Quadrature.Romberg.Samples.TwoColumns
import MathLibrary.NumericalAnalysis.Quadrature.EulerMaclaurin.Expansion.Formula
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Fixed-column expansion of the actual Romberg table -/

open Finset Filter Polynomial intervalIntegral Asymptotics
open MathLibrary.NumericalAnalysis.Interpolation
open MathLibrary.NumericalAnalysis.Quadrature.EulerMaclaurin
open scoped Asymptotics

namespace MathLibrary.NumericalAnalysis.Quadrature.Romberg

noncomputable section

/-- The mesh size in the actual base column. -/
def dyadicStep (a b : ℝ) (initial r : ℕ) : ℝ :=
  (b - a) / ((initial * 2 ^ r : ℕ) : ℝ)

theorem dyadicStep_pos {a b : ℝ} (ordered : a < b) {initial : ℕ}
    (positive : 0 < initial) (r : ℕ) : 0 < dyadicStep a b initial r :=
  div_pos (sub_pos.mpr ordered) (Nat.cast_pos.mpr (Nat.mul_pos positive (by positivity)))

theorem dyadicStep_succ (a b : ℝ) (initial r : ℕ) :
    dyadicStep a b initial r = 2 * dyadicStep a b initial (r + 1) := by
  simp only [dyadicStep, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  rw [← mul_assoc, div_mul_eq_div_div]
  ring

private theorem dyadicStep_pred (a b : ℝ) (initial : ℕ) {r : ℕ} (positive : 0 < r) :
    dyadicStep a b initial (r - 1) = 2 * dyadicStep a b initial r := by
  have equality := dyadicStep_succ a b initial (r - 1)
  rwa [Nat.sub_add_cancel positive] at equality

private theorem entry_add (f g : ℕ → ℝ) (r j : ℕ) :
    entry (f + g) r j = entry f r j + entry g r j := by
  induction j generalizing r with
  | zero => simp [entry]
  | succ j ih =>
    simp only [entry, ih]
    ring

private theorem entry_smul (c : ℝ) (f : ℕ → ℝ) (r j : ℕ) :
    entry (c • f) r j = c * entry f r j := by
  induction j generalizing r with
  | zero => simp [entry]
  | succ j ih =>
    simp only [entry, ih]
    ring

/-- A Romberg entry is linear in its original row data. -/
def entryLinear (r j : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := entry f r j
  map_add' f g := entry_add f g r j
  map_smul' c f := entry_smul c f r j

@[simp] theorem entryLinear_apply (r j : ℕ) (f : ℕ → ℝ) :
    entryLinear r j f = entry f r j := rfl

/-- Passing to errors subtracts the same exact integral from every base value. -/
theorem trapezoidalEntry_sub_integral (f : ℝ → ℝ) (a b : ℝ) (initial r j : ℕ) :
    trapezoidalEntry f initial a b r j - (∫ x in a..b, f x) =
      entry (fun s => trapezoidal_error f (initial * 2 ^ s) a b) r j := by
  let base := fun s => trapezoidal_integral f (initial * 2 ^ s) a b
  let I := ∫ x in a..b, f x
  change entry base r j - I = entryLinear r j (base - fun _ => I)
  rw [map_sub, entryLinear_apply, entryLinear_apply, entry_const]

/-- Math Workspace anchor: h-096999b83c03e301
The factor from the first `j` extrapolations on the term of order `2*ell`. -/
def columnMultiplier (j ell : ℕ) : ℝ :=
  ∏ k ∈ range j, ((4 : ℝ) ^ (k + 1) - (4 : ℝ) ^ ell) / ((4 : ℝ) ^ (k + 1) - 1)

theorem columnMultiplier_zero {j ell : ℕ} (ell_pos : 0 < ell) (cancelled : ell ≤ j) :
    columnMultiplier j ell = 0 := by
  unfold columnMultiplier
  apply prod_eq_zero (i := ell - 1) (mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ell_pos, sub_self, zero_div]

/-- Math Workspace anchor: h-096999b83c03e301
The exact effect of the recurrence on a single even power of the actual mesh size. -/
theorem entry_dyadic_even_pow (a b : ℝ) (initial r j ell : ℕ) (valid : j ≤ r) :
    entry (fun s => dyadicStep a b initial s ^ (2 * ell)) r j =
      columnMultiplier j ell * dyadicStep a b initial r ^ (2 * ell) := by
  induction j generalizing r with
  | zero => simp [entry, columnMultiplier]
  | succ j ih =>
    have r_pos : 0 < r := by omega
    have previous : dyadicStep a b initial (r - 1) ^ (2 * ell) =
        (4 : ℝ) ^ ell * dyadicStep a b initial r ^ (2 * ell) := by
      rw [dyadicStep_pred a b initial r_pos, mul_pow, pow_mul (2 : ℝ) 2 ell]
      norm_num
    rw [entry, ih r (by omega), ih (r - 1) (by omega), previous]
    rw [show columnMultiplier (j + 1) ell =
        columnMultiplier j ell * (((4 : ℝ) ^ (j + 1) - (4 : ℝ) ^ ell) / ((4 : ℝ) ^ (j + 1) - 1)) by
      exact prod_range_succ _ _]
    ring

/-- Evaluating a finite sum of even powers plus a remaining sequence commutes with extrapolation.
Terms up through the selected column cancel identically. -/
theorem entry_dyadic_expansion (A E : ℕ → ℝ) (a b : ℝ) (initial p r j : ℕ)
    (valid : j ≤ r) :
    entry (fun s => (∑ k ∈ range p, A k * dyadicStep a b initial s ^ (2 * k + 2)) + E s) r j =
      (∑ k ∈ (range p).filter (fun k => j ≤ k),
        A k * columnMultiplier j (k + 1) * dyadicStep a b initial r ^ (2 * k + 2)) + entry E r j := by
  let mesh := dyadicStep a b initial
  let term := fun k : ℕ => A k • (fun s => mesh s ^ (2 * k + 2))
  have expansion : (fun s => (∑ k ∈ range p, A k * mesh s ^ (2 * k + 2)) + E s) =
      (∑ k ∈ range p, term k) + E := by
    funext s
    simp [term, Finset.sum_apply, smul_eq_mul]
  change entryLinear r j (fun s => (∑ k ∈ range p, A k * mesh s ^ (2 * k + 2)) + E s) = _
  rw [expansion, map_add, map_sum, entryLinear_apply, add_left_inj, sum_filter]
  apply sum_congr rfl
  intro k _
  have evaluate : entryLinear r j (term k) =
      A k * columnMultiplier j (k + 1) * mesh r ^ (2 * k + 2) := by
    dsimp only [term]
    rw [map_smul, smul_eq_mul, entryLinear_apply]
    have power := entry_dyadic_even_pow a b initial r j (k + 1) valid
    rw [Nat.mul_succ] at power
    dsimp only [mesh]
    rw [power]
    ring
  rw [evaluate]
  by_cases retained : j ≤ k
  · rw [if_pos retained]
  · rw [if_neg retained, columnMultiplier_zero (by omega) (by omega)]
    simp

/-- The coefficient of order `2*k+2` from the Euler–Maclaurin endpoint correction. -/
def endpointCoefficient (d : ℕ → ℝ → ℝ) (a b : ℝ) (k : ℕ) : ℝ :=
  (normalizedBernoulli (2 * k + 2)).eval 0 * (d (2 * k + 1) b - d (2 * k + 1) a)

/-- Signed Euler–Maclaurin residual on a base grid. -/
def baseRemainder (d : ℕ → ℝ → ℝ) (a b : ℝ) (initial p r : ℕ) : ℝ :=
  let h := dyadicStep a b initial r
  (-(h ^ (2 * p) * compositeBernoulliIntegral (2 * p) (initial * 2 ^ r) a h (d (2 * p))))

/-- Math Workspace anchor: h-096999b83c03e301
The selected column has the surviving endpoint terms and the extrapolated base residual. -/
theorem fixedColumn_error_decomposition {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b : ℝ}
    {initial p r j : ℕ} (ordered : a < b) (positive : 0 < initial) (p_pos : 0 < p)
    (valid : j ≤ r) (smooth : ClosedIntervalDerivatives f d (2 * p) a b) :
    trapezoidalEntry f initial a b r j - (∫ x in a..b, f x) =
      (∑ k ∈ (range p).filter (fun k => j ≤ k), endpointCoefficient d a b k *
        columnMultiplier j (k + 1) * dyadicStep a b initial r ^ (2 * k + 2)) +
      entry (baseRemainder d a b initial p) r j := by
  rw [trapezoidalEntry_sub_integral]
  have base (s : ℕ) : trapezoidal_error f (initial * 2 ^ s) a b =
      (∑ k ∈ range p, endpointCoefficient d a b k *
        dyadicStep a b initial s ^ (2 * k + 2)) + baseRemainder d a b initial p s := by
    rw [eulerMaclaurin_signed_error ordered (Nat.mul_pos positive (by positivity)) p_pos smooth]
    simp only [endpointCoefficient, dyadicStep, baseRemainder, sub_eq_add_neg]
    congr 1
    apply sum_congr rfl
    intro k _
    ring
  rw [funext base]
  exact entry_dyadic_expansion _ _ a b initial p r j valid

private theorem panels_tendsto_atTop {initial : ℕ} (positive : 0 < initial) :
    Tendsto (fun r : ℕ => initial * 2 ^ r) atTop atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  filter_upwards [eventually_ge_atTop N] with r hr
  calc
    N ≤ r := hr
    _ ≤ 2 ^ r := r.lt_two_pow_self.le
    _ = 1 * 2 ^ r := (Nat.one_mul _).symm
    _ ≤ initial * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) positive

private theorem entry_normalized_tendsto_zero {a b : ℝ} {initial : ℕ}
    (m : ℕ) (E : ℕ → ℝ)
    (base : Tendsto (fun r => E r / dyadicStep a b initial r ^ m) atTop (nhds 0))
    (j : ℕ) :
    Tendsto (fun r => entry E r j / dyadicStep a b initial r ^ m) atTop (nhds 0) := by
  induction j with
  | zero => simpa only [entry] using base
  | succ j ih =>
    let h := dyadicStep a b initial
    let c : ℝ := (4 : ℝ) ^ (j + 1)
    have newer : Tendsto (fun r => c * (entry E r j / h r ^ m)) atTop (nhds (c * 0)) :=
      tendsto_const_nhds.mul ih
    have prev : Tendsto (fun r => entry E (r - 1) j / h (r - 1) ^ m) atTop (nhds 0) :=
      ih.comp (tendsto_sub_atTop_nat 1)
    have older : Tendsto (fun r => (2 : ℝ) ^ m * (entry E (r - 1) j / h (r - 1) ^ m))
        atTop (nhds ((2 : ℝ) ^ m * 0)) := tendsto_const_nhds.mul prev
    have combined := (newer.sub older).div_const (c - 1)
    simp only [mul_zero, sub_zero, zero_div] at combined
    refine combined.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
    have step : h (r - 1) = 2 * h r := dyadicStep_pred a b initial hr
    have scale : (2 : ℝ) ^ m * (entry E (r - 1) j / h (r - 1) ^ m) =
        entry E (r - 1) j / h r ^ m := by
      rw [step, mul_pow, mul_comm ((2 : ℝ) ^ m) (h r ^ m), div_mul_eq_div_div, mul_div_cancel₀ _ (by positivity)]
    change (c * (entry E r j / h r ^ m) -
        (2 : ℝ) ^ m * (entry E (r - 1) j / h (r - 1) ^ m)) / (c - 1) =
      entry E r (j + 1) / h r ^ m
    rw [scale, entry]
    change _ = ((c * entry E r j - entry E (r - 1) j) / (c - 1)) / h r ^ m
    ring

/-- Math Workspace anchor: h-096999b83c03e301
Equation (10.3) with a little-o residual for every fixed admissible column. -/
theorem fixedColumn_asymptotic {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b : ℝ}
    {initial p j : ℕ} (ordered : a < b) (positive : 0 < initial) (p_pos : 0 < p)
    (_columnValid : j ≤ p) (smooth : ClosedIntervalDerivatives f d (2 * p) a b) :
    (fun r => trapezoidalEntry f initial a b r j - (∫ x in a..b, f x) -
        ∑ k ∈ (range p).filter (fun k => j ≤ k), endpointCoefficient d a b k *
          columnMultiplier j (k + 1) * dyadicStep a b initial r ^ (2 * k + 2))
      =o[atTop] (fun r => dyadicStep a b initial r ^ (2 * p)) := by
  have base : Tendsto (fun r => baseRemainder d a b initial p r / dyadicStep a b initial r ^ (2 * p))
      atTop (nhds 0) :=
    (eulerMaclaurin_remainder_ratio_tendsto_zero ordered p_pos smooth).comp
      (panels_tendsto_atTop positive)
  have convergence := entry_normalized_tendsto_zero (a := a) (b := b) (initial := initial) (2 * p)
    (baseRemainder d a b initial p) base j
  have small : (fun r => entry (baseRemainder d a b initial p) r j)
      =o[atTop] (fun r => dyadicStep a b initial r ^ (2 * p)) :=
    (isLittleO_iff_tendsto (fun r zero =>
      (pow_ne_zero _ (dyadicStep_pos ordered positive r).ne' zero).elim)).mpr convergence
  refine small.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop j] with r hr
  rw [fixedColumn_error_decomposition ordered positive p_pos hr smooth, add_sub_cancel_left]

private theorem remaining_one_term (j : ℕ) :
    (range (j + 1)).filter (fun k => j ≤ k) = {j} := by
  ext k
  simp only [mem_filter, mem_range, mem_singleton]
  omega

/-- Math Workspace anchor: h-096999b83c03e301
With `2*j+2` continuous derivatives the error has the stated fixed-column rate. -/
theorem fixedColumn_error_bigO {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b : ℝ}
    {initial j : ℕ} (ordered : a < b) (positive : 0 < initial)
    (smooth : ClosedIntervalDerivatives f d (2 * (j + 1)) a b) :
    (fun r => trapezoidalEntry f initial a b r j - (∫ x in a..b, f x))
      =O[atTop] (fun r => dyadicStep a b initial r ^ (2 * (j + 1))) := by
  have small := fixedColumn_asymptotic ordered positive (Nat.succ_pos j) (Nat.le_succ j) smooth
  simp only [remaining_one_term, sum_singleton] at small
  let rate := fun r => dyadicStep a b initial r ^ (2 * (j + 1))
  have leading := (isBigO_refl rate atTop).const_mul_left
    (endpointCoefficient d a b j * columnMultiplier j (j + 1))
  exact (small.isBigO.add leading).congr_left (fun _ => sub_add_cancel _ _)

/-- The successive formal derivatives of a polynomial give its derivative chain on any interval. -/
theorem polynomial_derivative_chain (P : ℝ[X]) (k : ℕ) (a b : ℝ) :
    ClosedIntervalDerivatives P.eval (fun i => (derivative^[i] P).eval) k a b := by
  refine ⟨rfl, fun i _ => (derivative^[i] P).continuousOn, ?_⟩
  intro i _ t _
  simpa only [Function.iterate_succ_apply'] using (derivative^[i] P).hasDerivAt t

/-- Math Workspace anchor: h-096999b83c03e301
Every valid row in column `j` integrates polynomials through degree `2*j+1` exactly. -/
theorem fixedColumn_polynomial_exact {a b : ℝ} {initial r j : ℕ} (ordered : a < b)
    (positive : 0 < initial) (valid : j ≤ r) (P : ℝ[X]) (degree : P.natDegree ≤ 2 * j + 1) :
    trapezoidalEntry P.eval initial a b r j = ∫ t in a..b, P.eval t := by
  let d := fun i => (derivative^[i] P).eval
  have high_zero : derivative^[2 * (j + 1)] P = 0 :=
    iterate_derivative_eq_zero (by omega)
  have last_const : derivative^[2 * j + 1] P =
      C ((derivative^[2 * j + 1] P).coeff 0) := by
    apply eq_C_of_derivative_eq_zero
    have zero : derivative^[Nat.succ (2 * j + 1)] P = 0 := high_zero
    simpa only [Function.iterate_succ_apply'] using zero
  have boundary : endpointCoefficient d a b j = 0 := by
    have lo := congrArg (fun Q : ℝ[X] => Q.eval a) last_const
    have hi := congrArg (fun Q : ℝ[X] => Q.eval b) last_const
    simp only [eval_C] at lo hi
    dsimp only [endpointCoefficient, d]
    rw [lo, hi, sub_self, mul_zero]
  have residual : baseRemainder d a b initial (j + 1) = fun _ => 0 := by
    funext s
    simp [baseRemainder, compositeBernoulliIntegral, panelBernoulliIntegral, d, high_zero]
  have expansion := fixedColumn_error_decomposition ordered positive (Nat.succ_pos j) valid
    (polynomial_derivative_chain P (2 * (j + 1)) a b)
  change _ = (∑ k ∈ (range (j + 1)).filter (fun k => j ≤ k),
    endpointCoefficient d a b k * columnMultiplier j (k + 1) *
      dyadicStep a b initial r ^ (2 * k + 2)) + entry (baseRemainder d a b initial (j + 1)) r j at expansion
  rw [remaining_one_term, sum_singleton, boundary, residual, entry_const] at expansion
  exact sub_eq_zero.mp (by simpa only [zero_mul, zero_add] using expansion :
    trapezoidalEntry P.eval initial a b r j - (∫ t in a..b, P.eval t) = 0)

end

end MathLibrary.NumericalAnalysis.Quadrature.Romberg
