import MathLibrary.FunctionalAnalysis.PolynomialLimits
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Absolute convergence and a polynomial counterexample

Exercise 1.4 bounds the tail in a Banach space and uses the geometric series of
polynomial restrictions when completeness is dropped.
-/

open Filter
open scoped Polynomial Topology

namespace MathLibrary.FunctionalAnalysis

/-- Absolute convergence in a complete normed additive group, with the tail estimate.
The term indexed by `j` here is term `j + 1` in the exercise.

Math Workspace anchor: h-964425ea9f47914f
-/
theorem absoluteSeries_limit_and_tail {X : Type*} [NormedAddCommGroup X] [CompleteSpace X]
    (x : ℕ → X) (hx : Summable (fun j => ‖x j‖)) :
    Tendsto (fun m => ∑ j ∈ Finset.range m, x j) atTop (𝓝 (∑' j, x j)) ∧
      ∀ m : ℕ, ‖(∑' j, x j) - ∑ j ∈ Finset.range m, x j‖ ≤ ∑' j, ‖x (j + m)‖ := by
  have hs : Summable x := hx.of_norm
  refine ⟨hs.hasSum.tendsto_sum_nat, fun m => ?_⟩
  rw [← hs.sum_add_tsum_nat_add m, add_sub_cancel_left]
  exact norm_tsum_le_tsum_norm ((summable_nat_add_iff m).2 hx)

/-- The polynomial term `t ^ n / 2 ^ (n + 1)` as an element of the restriction subspace.

Math Workspace anchor: h-db43b9751f41dbb6
-/
noncomputable def polynomialGeometricTerm (n : ℕ) : polynomialRestrictions :=
  let p : ℝ[X] := Polynomial.C (1 / (2 : ℝ) ^ (n + 1)) * Polynomial.X ^ n
  ⟨restrictPolynomial p, ⟨p, rfl⟩⟩

theorem polynomialGeometricTerm_apply (n : ℕ) (t : unitInterval) :
    (polynomialGeometricTerm n : C(unitInterval, ℝ)) t = (t : ℝ) ^ n / 2 ^ (n + 1) := by
  change (Polynomial.C (1 / (2 : ℝ) ^ (n + 1)) * Polynomial.X ^ n).eval (t : ℝ) = _
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- Each term attains its supremum norm at the right endpoint.

Math Workspace anchor: h-db43b9751f41dbb6
-/
theorem polynomialGeometricTerm_norm (n : ℕ) :
    ‖polynomialGeometricTerm n‖ = 1 / (2 : ℝ) ^ (n + 1) := by
  change ‖(polynomialGeometricTerm n : C(unitInterval, ℝ))‖ = _
  apply le_antisymm
  · have hnonneg : 0 ≤ 1 / (2 : ℝ) ^ (n + 1) := by positivity
    refine (ContinuousMap.norm_le _ hnonneg).2 fun t => ?_
    rw [Real.norm_eq_abs, polynomialGeometricTerm_apply,
      abs_of_nonneg (div_nonneg (pow_nonneg t.property.1 _) (by positivity))]
    exact div_le_div_of_nonneg_right
      (by simpa only [one_pow] using pow_le_pow_left₀ t.property.1 t.property.2 n)
      (by positivity)
  · have h := ContinuousMap.norm_coe_le_norm
      (polynomialGeometricTerm n : C(unitInterval, ℝ)) (1 : unitInterval)
    rw [Real.norm_eq_abs, polynomialGeometricTerm_apply] at h
    change |(1 : ℝ) ^ n / 2 ^ (n + 1)| ≤ _ at h
    rwa [one_pow, abs_of_nonneg (by positivity)] at h

theorem polynomialGeometricTerm_summable_norm :
    Summable (fun n => ‖polynomialGeometricTerm n‖) := by
  have hgeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  exact hgeo.congr (fun n => by rw [polynomialGeometricTerm_norm, div_pow, one_pow])

theorem polynomialGeometricTerm_partial_sums (m : ℕ) :
    ((∑ j ∈ Finset.range (m + 1), polynomialGeometricTerm j : polynomialRestrictions) :
      C(unitInterval, ℝ)) = restrictPolynomial (geometricPartialPolynomial m) := by
  simp only [Submodule.coe_sum, geometricPartialPolynomial, map_sum, polynomialGeometricTerm]

/-- The absolutely summable sequence of polynomial terms has no limit for its partial sums
in the polynomial restriction subspace.

Math Workspace anchor: h-db43b9751f41dbb6
-/
theorem polynomialGeometricTerm_no_limit :
    ¬ ∃ p : polynomialRestrictions,
      Tendsto (fun m => ∑ j ∈ Finset.range (m + 1), polynomialGeometricTerm j) atTop (𝓝 p) := by
  rintro ⟨p, hp⟩
  have hambient := (continuous_subtype_val.tendsto p).comp hp
  have hlim : Tendsto (fun m => restrictPolynomial (geometricPartialPolynomial m)) atTop
      (𝓝 (p : C(unitInterval, ℝ))) := by
    simpa only [Function.comp_def, polynomialGeometricTerm_partial_sums] using hambient
  have heq := tendsto_nhds_unique geometricPartialPolynomial_tendsto hlim
  apply reciprocalLimit_not_mem_polynomialRestrictions
  rw [heq]
  exact p.property

end MathLibrary.FunctionalAnalysis
