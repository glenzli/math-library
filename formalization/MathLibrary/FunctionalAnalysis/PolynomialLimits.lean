import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

/-!
# A uniformly convergent sequence in the polynomial subspace

The uniform limit of the geometric partial sums from example 1.12
does not belong to the subspace of polynomial restrictions.
-/

open Filter Set
open scoped Polynomial Topology

namespace MathLibrary.FunctionalAnalysis

/-- Restrict a real polynomial to the unit interval as a continuous function.

Math Workspace anchor: h-53bafaa6542ec5d1
-/
noncomputable def restrictPolynomial : ℝ[X] →ₗ[ℝ] C(unitInterval, ℝ) where
  toFun p := ⟨fun t => p.eval (t : ℝ), p.continuous.comp continuous_subtype_val⟩
  map_add' p q := by
    ext t
    exact Polynomial.eval_add
  map_smul' a p := by
    ext t
    exact Polynomial.eval_smul a p (t : ℝ)

/-- The subspace of polynomial restrictions, with the inherited supremum norm.

Math Workspace anchor: h-53bafaa6542ec5d1
-/
noncomputable def polynomialRestrictions : Submodule ℝ C(unitInterval, ℝ) :=
  restrictPolynomial.range

/-- The polynomial with terms `t ^ j / 2 ^ (j + 1)` for `0 ≤ j ≤ m`.

Math Workspace anchor: h-53bafaa6542ec5d1
-/
noncomputable def geometricPartialPolynomial (m : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C (1 / (2 : ℝ) ^ (j + 1)) * Polynomial.X ^ j

theorem geometricPartialPolynomial_eval (m : ℕ) (t : ℝ) :
    (geometricPartialPolynomial m).eval t =
      ∑ j ∈ Finset.range (m + 1), t ^ j / 2 ^ (j + 1) := by
  simp only [geometricPartialPolynomial, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Multiplying the finite geometric sum by `2 - t` leaves only the first and last terms.

Math Workspace anchor: h-53bafaa6542ec5d1
-/
theorem two_sub_mul_geometricPartialPolynomial_eval (m : ℕ) (t : ℝ) :
    (2 - t) * (geometricPartialPolynomial m).eval t = 1 - (t / 2) ^ (m + 1) := by
  rw [geometricPartialPolynomial_eval]
  calc
    _ = (∑ j ∈ Finset.range (m + 1), (t / 2) ^ j) * (1 - t / 2) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_pow, pow_succ (2 : ℝ) j]
      field_simp
    _ = _ := geom_sum_mul_neg _ _

/-- The continuous limit of the geometric partial sums.

Math Workspace anchor: h-53bafaa6542ec5d1
-/
noncomputable def reciprocalLimit : C(unitInterval, ℝ) :=
  ⟨fun t => 1 / (2 - (t : ℝ)),
    continuous_const.div (continuous_const.sub continuous_subtype_val)
      (fun t => ne_of_gt (by linarith [t.property.2] : 0 < 2 - (t : ℝ)))⟩

/-- The error at each point is the geometric remainder divided by `2 - t`.

Math Workspace anchor: h-53bafaa6542ec5d1
-/
theorem geometricPartialPolynomial_error (m : ℕ) (t : unitInterval) :
    |reciprocalLimit t - restrictPolynomial (geometricPartialPolynomial m) t| =
      ((t : ℝ) / 2) ^ (m + 1) / (2 - (t : ℝ)) := by
  have ht : 0 < 2 - (t : ℝ) := by linarith [t.property.2]
  have ht₀ : 0 ≤ (t : ℝ) := t.property.1
  change |1 / (2 - (t : ℝ)) - (geometricPartialPolynomial m).eval (t : ℝ)| = _
  have hdiff :
      1 / (2 - (t : ℝ)) - (geometricPartialPolynomial m).eval (t : ℝ) =
        ((t : ℝ) / 2) ^ (m + 1) / (2 - (t : ℝ)) := by
    apply (eq_div_iff ht.ne').2
    calc
      _ = 1 - (2 - (t : ℝ)) * (geometricPartialPolynomial m).eval (t : ℝ) := by
        field_simp
      _ = _ := by rw [two_sub_mul_geometricPartialPolynomial_eval, sub_sub_cancel]
  rw [hdiff, abs_of_nonneg (by positivity)]

/-- The error in the supremum norm is bounded by `(1 / 2) ^ (m + 1)`.

Math Workspace anchor: h-53bafaa6542ec5d1
-/
theorem geometricPartialPolynomial_norm_error_le (m : ℕ) :
    ‖reciprocalLimit - restrictPolynomial (geometricPartialPolynomial m)‖ ≤
      (1 / 2 : ℝ) ^ (m + 1) := by
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
  refine (ContinuousMap.norm_le _ hnonneg).2 fun t => ?_
  change |reciprocalLimit t - restrictPolynomial (geometricPartialPolynomial m) t| ≤ _
  rw [geometricPartialPolynomial_error]
  calc
    _ ≤ ((t : ℝ) / 2) ^ (m + 1) :=
      div_le_self (pow_nonneg (div_nonneg t.property.1 (by norm_num)) _) (by linarith [t.property.2])
    _ ≤ _ := pow_le_pow_left₀ (div_nonneg t.property.1 (by norm_num)) (by linarith [t.property.2]) _

/-- Convergence of the polynomial restrictions in the supremum norm.

Math Workspace anchor: h-53bafaa6542ec5d1
-/
theorem geometricPartialPolynomial_tendsto :
    Tendsto (fun m => restrictPolynomial (geometricPartialPolynomial m)) atTop
      (𝓝 reciprocalLimit) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (g := fun m => (1 / 2 : ℝ) ^ (m + 1))
    (fun _ => dist_nonneg) (fun m => ?_) ?_
  · rw [dist_eq_norm, norm_sub_rev]
    exact geometricPartialPolynomial_norm_error_le m
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).comp (tendsto_add_atTop_nat 1)

theorem geometricPartialPolynomial_tendstoUniformly :
    TendstoUniformly (fun m t => restrictPolynomial (geometricPartialPolynomial m) t)
      reciprocalLimit atTop :=
  ContinuousMap.tendsto_iff_tendstoUniformly.mp geometricPartialPolynomial_tendsto

/-- If a polynomial agreed with the limit, multiplying it by `2 - X`
would give the constant polynomial one. Evaluation at two rules this out.

Math Workspace anchor: h-53bafaa6542ec5d1
-/
theorem reciprocalLimit_not_mem_polynomialRestrictions :
    reciprocalLimit ∉ polynomialRestrictions := by
  intro h
  obtain ⟨p, hp⟩ := h
  let q : ℝ[X] := (Polynomial.C 2 - Polynomial.X) * p - 1
  have hroots : Set.Infinite {t : ℝ | q.IsRoot t} := by
    refine (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono ?_
    intro t ht
    have heval := DFunLike.congr_fun hp (⟨t, ht⟩ : unitInterval)
    change p.eval t = 1 / (2 - t) at heval
    change q.eval t = 0
    have ht₂ : 0 < 2 - t := by linarith [ht.2]
    simp [q, heval, ht₂.ne']
  have hq := q.eq_zero_of_infinite_isRoot hroots
  have h2 := congrArg (Polynomial.eval (2 : ℝ)) hq
  norm_num [q] at h2

/-- The polynomial restriction space is neither closed nor complete.

Math Workspace anchor: h-53bafaa6542ec5d1
-/
theorem polynomialRestrictions_not_closed_and_not_complete :
    ¬ IsClosed (polynomialRestrictions : Set C(unitInterval, ℝ)) ∧
      ¬ CompleteSpace polynomialRestrictions := by
  have hnotClosed : ¬ IsClosed (polynomialRestrictions : Set C(unitInterval, ℝ)) := by
    intro hclosed
    apply reciprocalLimit_not_mem_polynomialRestrictions
    exact hclosed.mem_of_tendsto geometricPartialPolynomial_tendsto
      (Eventually.of_forall fun m => ⟨geometricPartialPolynomial m, rfl⟩)
  exact ⟨hnotClosed, fun hcomplete =>
    hnotClosed (completeSpace_coe_iff_isComplete.mp hcomplete).isClosed⟩

end MathLibrary.FunctionalAnalysis
