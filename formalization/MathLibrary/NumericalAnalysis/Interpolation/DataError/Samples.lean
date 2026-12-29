import MathLibrary.NumericalAnalysis.Interpolation.Applications.Linear
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! # What interpolation data determine, and how a single sample perturbation enters the error -/

open Finset Polynomial

namespace MathLibrary.NumericalAnalysis.Interpolation

noncomputable section

/-- Math Workspace anchor: h-4ffacf068e9cde8b
At a repeated node, incompatible values have no solution and equal zero values leave
an injective family of distinct degree-at-most-one solutions. -/
theorem repeated_node_counterexamples :
    (¬ ∃ p : ℝ[X], p.eval 0 = 0 ∧ p.eval 0 = 1) ∧
      Function.Injective (fun c : ℝ => C c * X) ∧
      ∀ c : ℝ, (C c * X).natDegree ≤ 1 ∧ (C c * X).eval 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, zero, one⟩
    exact zero_ne_one (zero.symm.trans one)
  · intro c d equal
    simpa using congrArg (fun q : ℝ[X] => q.eval 1) equal
  · intro c
    refine ⟨?_, by simp⟩
    have degree : (C c * X).natDegree ≤ (C c).natDegree + (X : ℝ[X]).natDegree := natDegree_mul_le
    simpa using degree

/-- Math Workspace anchor: h-4ffacf068e9cde8b
Adding any multiple of the actual nodal polynomial preserves the sample table. -/
theorem nodal_perturbation_samples {ι : Type*} [Fintype ι] (nodes : ι → ℝ)
    (p : ℝ[X]) (c : ℝ) (i : ι) :
    (p + C c * Lagrange.nodal Finset.univ nodes).eval (nodes i) = p.eval (nodes i) := by
  rw [eval_add, eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ i), mul_zero, add_zero]

/-- Math Workspace anchor: h-4ffacf068e9cde8b
Without a degree limit, the explicit nodal adjustment achieves every prescribed value
at a non-node. In particular even smooth polynomial data have no finite error bound there. -/
theorem arbitrary_off_node_value {ι : Type*} [Fintype ι] (nodes : ι → ℝ) (p : ℝ[X])
    {x : ℝ} (off_nodes : ∀ i, x ≠ nodes i) :
    (∀ y : ℝ,
      (p + C ((y - p.eval x) / (Lagrange.nodal Finset.univ nodes).eval x) *
        Lagrange.nodal Finset.univ nodes).eval x = y) ∧
    ∀ B : ℝ, 0 ≤ B → ∃ q : ℝ[X], ContDiff ℝ ⊤ q.eval ∧
      (∀ i, q.eval (nodes i) = p.eval (nodes i)) ∧ B < |q.eval x - p.eval x| := by
  let w := Lagrange.nodal Finset.univ nodes
  have wn : w.eval x ≠ 0 := Lagrange.eval_nodal_not_at_node (fun i _ => off_nodes i)
  have achieves (y : ℝ) : (p + C ((y - p.eval x) / w.eval x) * w).eval x = y := by
    rw [eval_add, eval_mul, eval_C, div_mul_cancel₀ _ wn]
    ring
  refine ⟨achieves, ?_⟩
  intro B nonnegative
  let y := p.eval x + B + 1
  let witness := p + C ((y - p.eval x) / w.eval x) * w
  refine ⟨witness, ?_, nodal_perturbation_samples nodes p _, ?_⟩
  · simpa only [coe_aeval_eq_eval] using Polynomial.contDiff_aeval witness (𝕜 := ℝ) ⊤
  · change B < |(p + C ((y - p.eval x) / w.eval x) * w).eval x - p.eval x|
    rw [achieves]
    have offset : y - p.eval x = B + 1 := by dsimp [y]; ring
    rw [offset, abs_of_nonneg (by linarith)]
    linarith

private def cubic_derivatives : ℕ → ℝ → ℝ
  | 0 => fun t => t ^ 3
  | 1 => fun t => 3 * t ^ 2
  | 2 => fun t => 6 * t
  | _ + 3 => fun _ => 6

private theorem cubic_smooth :
    ClosedIntervalDerivatives (fun t => t ^ 3) cubic_derivatives 3 0 2 where
  value := rfl
  continuous := by
    intro k hk
    interval_cases k
    · exact (continuous_id.pow 3).continuousOn
    · exact (continuous_const.mul (continuous_id.pow 2)).continuousOn
    · exact (continuous_const.mul continuous_id).continuousOn
    · exact continuous_const.continuousOn
  next := by
    intro k hk t _
    interval_cases k
    · simpa [cubic_derivatives, id_eq] using (hasDerivAt_id t).pow 3
    · convert ((hasDerivAt_id t).pow 2).const_mul (3 : ℝ) using 1
      simp only [cubic_derivatives, id_eq]
      ring
    · simpa [cubic_derivatives, id_eq] using (hasDerivAt_id t).const_mul (6 : ℝ)

private theorem unit_spaced_at (i : Fin 3) : unit_spaced_nodes i = (i.val : ℝ) := by
  fin_cases i <;> norm_num [unit_spaced_nodes, Matrix.cons_val_two]

private theorem unit_spaced_distinct : Function.Injective unit_spaced_nodes := by
  intro i j equal
  rw [unit_spaced_at, unit_spaced_at] at equal
  exact Fin.ext (by exact_mod_cast equal)

private theorem unit_spaced_contained (i : Fin 3) : unit_spaced_nodes i ∈ Set.Icc (0 : ℝ) 2 := by
  rw [unit_spaced_at]
  have hi : i.val ≤ 2 := by omega
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast hi⟩

private theorem cubic_table (i : Fin 3) : cubic_samples i = (unit_spaced_nodes i) ^ 3 := by
  fin_cases i
  · change (0 : ℝ) = 0 ^ 3
    norm_num
  · change (1 : ℝ) = 1 ^ 3
    norm_num
  · change (8 : ℝ) = 2 ^ 3
    norm_num

/-- Math Workspace anchor: h-97f35a3ecf21fa37
On the cubic table, the theoretical bound is attained. The line through the first two
samples has the opposite signed error and the same absolute error at the half point. -/
theorem cubic_half_interpolation_error :
    let f := fun t : ℝ => t ^ 3
    let p := Lagrange.interpolate Finset.univ unit_spaced_nodes cubic_samples
    let line := Lagrange.interpolate Finset.univ unit_end_nodes (f ∘ unit_end_nodes)
    |f (1 / 2) - p.eval (1 / 2)| ≤ 3 / 8 ∧ f (1 / 2) - p.eval (1 / 2) = 3 / 8 ∧
      f (1 / 2) = 1 / 8 ∧ p.eval (1 / 2) = -1 / 4 ∧ line.eval (1 / 2) = 1 / 2 ∧
      f (1 / 2) - line.eval (1 / 2) = -3 / 8 ∧
      |f (1 / 2) - line.eval (1 / 2)| = |f (1 / 2) - p.eval (1 / 2)| := by
  intro f p line
  have samples (i : Fin 3) : p.eval (unit_spaced_nodes i) = f (unit_spaced_nodes i) := by
    rw [show p.eval (unit_spaced_nodes i) = cubic_samples i from
      Lagrange.eval_interpolate_at_node _ unit_spaced_distinct.injOn (Finset.mem_univ i)]
    exact cubic_table i
  have degree : p.natDegree ≤ 2 := by
    by_cases zero : p = 0
    · simp [zero]
    · apply Nat.le_of_lt_succ
      apply (natDegree_lt_iff_degree_lt zero).2
      simpa using Lagrange.degree_interpolate_lt (s := Finset.univ) cubic_samples unit_spaced_distinct.injOn
  have off_nodes (i : Fin 3) : (1 / 2 : ℝ) ≠ unit_spaced_nodes i := by
    rw [unit_spaced_at]
    fin_cases i <;> norm_num
  have inside : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by norm_num
  have mag : (∏ i : Fin 3, |(1 / 2 : ℝ) - unit_spaced_nodes i|) = 3 / 8 := by
    rw [Fin.prod_univ_three, unit_spaced_at, unit_spaced_at, unit_spaced_at]
    norm_num
  have prod_value : (∏ i : Fin 3, ((1 / 2 : ℝ) - unit_spaced_nodes i)) = 3 / 8 := by
    rw [Fin.prod_univ_three, unit_spaced_at, unit_spaced_at, unit_spaced_at]
    norm_num
  have bound := lagrange_error_bound (M := 6) unit_spaced_distinct unit_spaced_contained cubic_smooth
    degree samples inside (fun t _ => by norm_num [cubic_derivatives])
  have factorial_three : (2 + 1 : ℕ).factorial = 6 := by decide
  have factor : (6 : ℝ) / ((2 + 1 : ℕ).factorial : ℝ) * (3 / 8) = 3 / 8 := by
    rw [factorial_three]
    norm_num
  rw [mag, factor] at bound
  obtain ⟨ξ, _, signed⟩ := lagrange_remainder (f := f) unit_spaced_distinct unit_spaced_contained
    cubic_smooth degree samples inside off_nodes
  rw [prod_value] at signed
  have exact_error : f (1 / 2) - p.eval (1 / 2) = 3 / 8 := by
    have value : cubic_derivatives (2 + 1) ξ / ((2 + 1 : ℕ).factorial : ℝ) * (3 / 8) = 3 / 8 := by
      rw [factorial_three]
      norm_num [cubic_derivatives]
    exact signed.trans value
  have f_half : f (1 / 2) = 1 / 8 := by norm_num [f]
  have p_half : p.eval (1 / 2) = -1 / 4 := cubic_samples_values.2.2.2
  have line_half : line.eval (1 / 2) = 1 / 2 := by
    simp only [line, unit_end_interpolate]
    norm_num [f, unit_end_nodes, Function.comp_def]
  refine ⟨bound, exact_error, f_half, p_half, line_half, ?_, ?_⟩
  · rw [f_half, line_half]
    norm_num
  · rw [f_half, line_half, p_half]
    norm_num

/-- Replace only the middle sample in the actual three-node table. -/
def perturbed_cubic_samples (δ : ℝ) : Fin 3 → ℝ := Function.update cubic_samples 1 (1 + δ)

/-- Math Workspace anchor: h-a33a29c107f7b7a1
The perturbation scales precisely the middle Lagrange basis function. -/
theorem cubic_sample_perturbation (δ t : ℝ) :
    (Lagrange.interpolate Finset.univ unit_spaced_nodes (perturbed_cubic_samples δ)).eval t -
    (Lagrange.interpolate Finset.univ unit_spaced_nodes cubic_samples).eval t = δ * t * (2 - t) := by
  let increment := fun i : Fin 3 => if i = 1 then δ else 0
  have changed : perturbed_cubic_samples δ = cubic_samples + increment := by
    funext i
    by_cases at_middle : i = 1
    · subst i
      simp [perturbed_cubic_samples, cubic_samples, increment]
    · simp [perturbed_cubic_samples, increment, at_middle]
  have increment_poly : Lagrange.interpolate Finset.univ unit_spaced_nodes increment =
      C δ * Lagrange.basis Finset.univ unit_spaced_nodes 1 := by
    rw [Lagrange.interpolate_apply, Finset.sum_eq_single (1 : Fin 3)]
    · simp [increment]
    · intro i _ different
      simp [increment, different]
    · simp
  rw [changed, map_add, eval_add]
  rw [show Lagrange.interpolate Finset.univ unit_spaced_nodes increment = _ from increment_poly]
  rw [eval_mul, eval_C, (unit_spaced_lagrange_basis t).2.1]
  ring

/-- Math Workspace anchor: h-a33a29c107f7b7a1
Signed interpolation, sample, and calculation errors add, with an explicit absolute bound. -/
theorem cubic_perturbed_error_bound (δ ε r : ℝ)
    (calculation : |r - (Lagrange.interpolate Finset.univ unit_spaced_nodes
      (perturbed_cubic_samples δ)).eval (1 / 2)| ≤ ε) :
    let p := Lagrange.interpolate Finset.univ unit_spaced_nodes cubic_samples
    let q := Lagrange.interpolate Finset.univ unit_spaced_nodes (perturbed_cubic_samples δ)
    let value := (1 / 2 : ℝ) ^ 3
    value - r = (value - p.eval (1 / 2)) + (p.eval (1 / 2) - q.eval (1 / 2)) + (q.eval (1 / 2) - r) ∧
      value - p.eval (1 / 2) = 3 / 8 ∧ p.eval (1 / 2) - q.eval (1 / 2) = -(3 / 4) * δ ∧
      |value - r| ≤ 3 / 8 + (3 / 4) * |δ| + ε := by
  intro p q value
  have original : value - p.eval (1 / 2) = 3 / 8 := cubic_half_interpolation_error.2.1
  have data : p.eval (1 / 2) - q.eval (1 / 2) = -(3 / 4) * δ := by
    have change_at_half := cubic_sample_perturbation δ (1 / 2)
    change q.eval (1 / 2) - p.eval (1 / 2) = δ * (1 / 2) * (2 - 1 / 2) at change_at_half
    linarith
  have exact_error : value - r = (value - p.eval (1 / 2)) +
      (p.eval (1 / 2) - q.eval (1 / 2)) + (q.eval (1 / 2) - r) := by ring
  have round_error : |q.eval (1 / 2) - r| ≤ ε := by
    rw [abs_sub_comm]
    exact calculation
  refine ⟨exact_error, original, data, ?_⟩
  rw [exact_error, original, data]
  calc
    |3 / 8 + -(3 / 4) * δ + (q.eval (1 / 2) - r)| ≤
        |3 / 8 + -(3 / 4) * δ| + |q.eval (1 / 2) - r| := abs_add_le _ _
    _ ≤ (|3 / 8| + |-(3 / 4) * δ|) + ε := add_le_add (abs_add_le _ _) round_error
    _ = 3 / 8 + (3 / 4) * |δ| + ε := by rw [abs_mul]; norm_num

/-- Math Workspace anchor: h-b7bc9b8db6dd12d6
Exact evaluation of the corrupted interpolant agrees with the cubic at the half point
if and only if the offset of the middle sample is one half. -/
theorem cubic_perturbation_exact_cancellation (δ : ℝ) :
    (Lagrange.interpolate Finset.univ unit_spaced_nodes (perturbed_cubic_samples δ)).eval (1 / 2) =
      (1 / 2 : ℝ) ^ 3 ↔ δ = 1 / 2 := by
  have original := cubic_samples_values.2.2.2
  have data := cubic_sample_perturbation δ (1 / 2)
  rw [original] at data
  constructor <;> intro equal <;> linarith

end

end MathLibrary.NumericalAnalysis.Interpolation
