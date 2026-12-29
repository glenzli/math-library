import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Evaluated Lagrange formulas and exact interpolation examples -/

open Finset Polynomial

namespace MathLibrary.NumericalAnalysis.Interpolation

noncomputable section

/-- Math Workspace anchor: h-8e09559762934f23
Evaluation of the actual Mathlib Lagrange basis gives the textbook product of quotients. -/
theorem lagrange_basis_eval_product {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (nodes : ι → ℝ) (i : ι) (t : ℝ) :
    (Lagrange.basis s nodes i).eval t =
      ∏ j ∈ s.erase i, (t - nodes j) / (nodes i - nodes j) := by
  simp only [Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_mul, eval_sub, eval_C, eval_X,
    div_eq_mul_inv, mul_comm]

/-- Math Workspace anchor: h-8e09559762934f23
The sampled values multiply the scalar basis products in the interpolation polynomial. -/
theorem lagrange_interpolate_eval_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (nodes values : ι → ℝ) (t : ℝ) :
    (Lagrange.interpolate s nodes values).eval t =
      ∑ i ∈ s, values i * (∏ j ∈ s.erase i, (t - nodes j) / (nodes i - nodes j)) := by
  simp only [Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C, lagrange_basis_eval_product]

private theorem erase_fin3_first : (univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
private theorem erase_fin3_middle : (univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
private theorem erase_fin3_last : (univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide

def unit_spaced_nodes : Fin 3 → ℝ := ![0, 1, 2]
def cubic_samples : Fin 3 → ℝ := ![0, 1, 8]

private theorem unit_spaced_last : unit_spaced_nodes 2 = 2 := rfl
private theorem cubic_sample_last : cubic_samples 2 = 8 := rfl

/-- Math Workspace anchor: h-4f31fadd9ba0d7bb
The three evaluated basis polynomials on the nodes zero, one, and two. -/
theorem unit_spaced_lagrange_basis (t : ℝ) :
    (Lagrange.basis univ unit_spaced_nodes 0).eval t = (t - 1) * (t - 2) / 2 ∧
    (Lagrange.basis univ unit_spaced_nodes 1).eval t = -t * (t - 2) ∧
    (Lagrange.basis univ unit_spaced_nodes 2).eval t = t * (t - 1) / 2 := by
  simp only [lagrange_basis_eval_product, erase_fin3_first, erase_fin3_middle, erase_fin3_last]
  constructor
  · rw [prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    rw [unit_spaced_last]
    norm_num [unit_spaced_nodes]
    ring
  · constructor
    · rw [prod_pair (by decide : (0 : Fin 3) ≠ 2)]
      rw [unit_spaced_last]
      norm_num [unit_spaced_nodes]
      ring
    · rw [prod_pair (by decide : (0 : Fin 3) ≠ 1)]
      rw [unit_spaced_last]
      norm_num [unit_spaced_nodes]
      ring

/-- Math Workspace anchor: h-4f31fadd9ba0d7bb
The cubic sample table gives the actual polynomial `3 X² − 2 X`. -/
theorem cubic_samples_interpolant :
    Lagrange.interpolate univ unit_spaced_nodes cubic_samples = C 3 * X ^ 2 - C 2 * X := by
  apply Polynomial.funext
  intro t
  obtain ⟨b₀, b₁, b₂⟩ := unit_spaced_lagrange_basis t
  simp only [Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
  rw [Fin.sum_univ_three, b₀, b₁, b₂, cubic_sample_last]
  norm_num [cubic_samples]
  ring

/-- Math Workspace anchor: h-4f31fadd9ba0d7bb
The three table values and the negative half-point value are exact. -/
theorem cubic_samples_values :
    let p := Lagrange.interpolate univ unit_spaced_nodes cubic_samples
    p.eval 0 = 0 ∧ p.eval 1 = 1 ∧ p.eval 2 = 8 ∧ p.eval (1 / 2) = -1 / 4 := by
  rw [show Lagrange.interpolate univ unit_spaced_nodes cubic_samples =
    C 3 * X ^ 2 - C 2 * X from cubic_samples_interpolant]
  norm_num

def nonuniform_three_nodes : Fin 3 → ℝ := ![-1, 0, 2]
def quadratic_samples : Fin 3 → ℝ := ![2, 1, 5]

private theorem nonuniform_last : nonuniform_three_nodes 2 = 2 := rfl
private theorem quadratic_sample_last : quadratic_samples 2 = 5 := rfl

/-- Math Workspace anchor: h-1683d54745a9d548
The actual three basis evaluations for the nodes minus one, zero, and two. -/
theorem lagrange_exercise_basis (t : ℝ) :
    (Lagrange.basis univ nonuniform_three_nodes 0).eval t = t * (t - 2) / 3 ∧
    (Lagrange.basis univ nonuniform_three_nodes 1).eval t = -(t + 1) * (t - 2) / 2 ∧
    (Lagrange.basis univ nonuniform_three_nodes 2).eval t = (t + 1) * t / 6 := by
  simp only [lagrange_basis_eval_product, erase_fin3_first, erase_fin3_middle, erase_fin3_last]
  constructor
  · rw [prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    rw [nonuniform_last]
    norm_num [nonuniform_three_nodes]
    ring
  · constructor
    · rw [prod_pair (by decide : (0 : Fin 3) ≠ 2)]
      rw [nonuniform_last]
      norm_num [nonuniform_three_nodes]
      ring
    · rw [prod_pair (by decide : (0 : Fin 3) ≠ 1)]
      rw [nonuniform_last]
      norm_num [nonuniform_three_nodes]
      ring

/-- Math Workspace anchor: h-04f0466ea1b8ed3d
Expanding the three basis terms gives `X² + 1` and verifies each requested value. -/
theorem lagrange_exercise_polynomial :
    let p := Lagrange.interpolate univ nonuniform_three_nodes quadratic_samples
    p = X ^ 2 + 1 ∧ p.eval (-1) = 2 ∧ p.eval 0 = 1 ∧ p.eval 2 = 5 ∧ p.eval 1 = 2 := by
  intro p
  have expansion : p = X ^ 2 + 1 := by
    apply Polynomial.funext
    intro t
    obtain ⟨b₀, b₁, b₂⟩ := lagrange_exercise_basis t
    simp only [p, Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_add, eval_pow, eval_X,
      eval_C, eval_one]
    rw [Fin.sum_univ_three, b₀, b₁, b₂, quadratic_sample_last]
    norm_num [quadratic_samples]
    ring
  rw [expansion]
  norm_num

/-- Math Workspace anchor: h-a22a7898512d1d7d
A constant is reproduced on every admissible grid by Mathlib's partition of unity. -/
theorem lagrange_basis_partition {n : ℕ} (nodes : Fin (n + 1) → ℝ)
    (distinct : Function.Injective nodes) (t : ℝ) :
    ∑ i : Fin (n + 1), (Lagrange.basis univ nodes i).eval t = 1 := by
  rw [← eval_finset_sum, Lagrange.sum_basis distinct.injOn univ_nonempty, eval_one]

/-- Math Workspace anchor: h-a22a7898512d1d7d
At least two nodes reproduce the identity polynomial, by interpolation uniqueness. -/
theorem lagrange_basis_reproduce_linear {n : ℕ} (nodes : Fin (n + 1) → ℝ)
    (distinct : Function.Injective nodes) (positive : 0 < n) (t : ℝ) :
    ∑ i : Fin (n + 1), nodes i * (Lagrange.basis univ nodes i).eval t = t := by
  have degree : (X : ℝ[X]).degree < ((univ : Finset (Fin (n + 1))).card : WithBot ℕ) := by
    rw [degree_X, card_univ, Fintype.card_fin]
    exact_mod_cast (show 1 < n + 1 by omega)
  have recovered : (X : ℝ[X]) = Lagrange.interpolate univ nodes nodes := by
    simpa only [eval_X] using (Lagrange.eq_interpolate (f := (X : ℝ[X])) distinct.injOn degree)
  calc
    (∑ i : Fin (n + 1), nodes i * (Lagrange.basis univ nodes i).eval t) =
        (Lagrange.interpolate univ nodes nodes).eval t := by
      simp only [Lagrange.interpolate_apply, eval_finset_sum, eval_mul, eval_C]
    _ = t := by rw [← recovered, eval_X]

/-- Math Workspace anchor: h-495ef1defcdbebce
With one node, the linear weighted sum is constant and agrees with `t` exactly at the node. -/
theorem lagrange_single_node_linear (nodes : Fin 1 → ℝ) (t : ℝ) :
    let value := ∑ i : Fin 1, nodes i * (Lagrange.basis univ nodes i).eval t
    value = nodes 0 ∧ (value = t ↔ t = nodes 0) := by
  intro value
  have constant : value = nodes 0 := by
    simp [value, Lagrange.basis_singleton]
  rw [constant]
  exact ⟨rfl, eq_comm⟩

end

end MathLibrary.NumericalAnalysis.Interpolation
