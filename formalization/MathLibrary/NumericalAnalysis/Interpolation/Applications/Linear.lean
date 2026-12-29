import MathLibrary.NumericalAnalysis.Interpolation.Construction.Lagrange
import MathLibrary.NumericalAnalysis.Interpolation.Remainder.Error
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Linear interpolation: exterior evaluation and the sharp uniform error constant -/

open Finset Polynomial Set

namespace MathLibrary.NumericalAnalysis.Interpolation

noncomputable section

def unit_end_nodes : Fin 2 → ℝ := ![0, 1]

private theorem unit_end_distinct : Function.Injective unit_end_nodes := by
  intro i j equal
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [unit_end_nodes] at equal

private theorem unit_end_contained (i : Fin 2) : unit_end_nodes i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> norm_num [unit_end_nodes]

/-- Applying the Lagrange basis to the endpoint data gives the actual affine polynomial. -/
theorem unit_end_interpolate (values : Fin 2 → ℝ) :
    Lagrange.interpolate Finset.univ unit_end_nodes values = C (values 0) + C (values 1 - values 0) * X := by
  apply Polynomial.funext
  intro t
  rw [lagrange_interpolate_eval_sum, Fin.sum_univ_two]
  have first : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have second : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [first, second, Finset.prod_singleton, Finset.prod_singleton]
  norm_num [unit_end_nodes]
  ring

private theorem unit_end_degree (values : Fin 2 → ℝ) :
    (Lagrange.interpolate Finset.univ unit_end_nodes values).natDegree ≤ 1 := by
  by_cases zero : Lagrange.interpolate Finset.univ unit_end_nodes values = 0
  · simp [zero]
  · apply Nat.le_of_lt_succ
    apply (natDegree_lt_iff_degree_lt zero).2
    simpa using Lagrange.degree_interpolate_lt (s := Finset.univ) values unit_end_distinct.injOn

private def reciprocal_jet : ℕ → ℝ → ℝ
  | 0 => fun t => (1 + t)⁻¹
  | 1 => fun t => -((1 + t)⁻¹) ^ 2
  | _ + 2 => fun t => 2 / (1 + t) ^ 3

private theorem reciprocal_first (t : ℝ) (nonzero : 1 + t ≠ 0) :
    HasDerivAt (reciprocal_jet 0) (reciprocal_jet 1 t) t := by
  convert ((hasDerivAt_id t).const_add (1 : ℝ)).inv nonzero using 1
  simp only [reciprocal_jet, id_eq]
  field_simp

private theorem reciprocal_smooth :
    ClosedIntervalDerivatives (reciprocal_jet 0) reciprocal_jet 2 0 2 where
  value := rfl
  continuous := by
    intro k hk
    have denominator : ContinuousOn (fun t : ℝ => 1 + t) (Set.Icc 0 2) :=
      continuousOn_const.add continuousOn_id
    have nonzero (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 2) : 1 + t ≠ 0 := by linarith [ht.1]
    interval_cases k
    · exact denominator.inv₀ nonzero
    · exact ((denominator.inv₀ nonzero).pow 2).neg
    · exact continuousOn_const.div (denominator.pow 3) (fun t ht => pow_ne_zero _ (nonzero t ht))
  next := by
    intro k hk t ht
    have nonzero : 1 + t ≠ 0 := by linarith [ht.1]
    interval_cases k
    · exact reciprocal_first t nonzero
    · convert ((reciprocal_first t nonzero).pow 2).neg using 1
      simp only [reciprocal_jet, div_eq_mul_inv, ← inv_pow]
      ring

private theorem reciprocal_curvature (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    0 < reciprocal_jet 2 t ∧ |reciprocal_jet 2 t| ≤ 2 := by
  change 0 < 2 / (1 + t) ^ 3 ∧ |2 / (1 + t) ^ 3| ≤ 2
  have positive : 0 < 1 + t := by linarith [ht.1]
  have lower : 1 ≤ (1 + t) ^ 3 := one_le_pow₀ (by linarith [ht.1])
  have curvature : 0 < 2 / (1 + t) ^ 3 := by positivity
  refine ⟨curvature, ?_⟩
  rw [abs_of_pos curvature, div_le_iff₀ (by positivity : 0 < (1 + t) ^ 3)]
  linarith

/-- Math Workspace anchor: h-03c59f0ac12055ec
The interpolant for the two samples of `1/(1+t)` is `1 − X/2`. -/
theorem reciprocal_linear_interpolant :
    Lagrange.interpolate Finset.univ unit_end_nodes ((fun t : ℝ => (1 + t)⁻¹) ∘ unit_end_nodes) =
      1 - C (1 / 2) * X := by
  apply Polynomial.funext
  intro t
  rw [unit_end_interpolate]
  norm_num [reciprocal_jet, unit_end_nodes, Function.comp_def]
  ring

private theorem unit_hull_at_three_halves :
    interpolation_hull_lower unit_end_nodes (3 / 2) = 0 ∧
      interpolation_hull_upper unit_end_nodes (3 / 2) = 3 / 2 := by
  let s := nodes_with_target unit_end_nodes (3 / 2)
  have member (t : ℝ) (ht : t ∈ s) : t ∈ Set.Icc (0 : ℝ) (3 / 2) := by
    rcases Finset.mem_insert.mp ht with rfl | at_node
    · norm_num
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp at_node
      exact Icc_subset_Icc le_rfl (by norm_num) (unit_end_contained i)
  have zero_mem : (0 : ℝ) ∈ s := by
    change (0 : ℝ) ∈ insert (3 / 2) (Finset.univ.image unit_end_nodes)
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem unit_end_nodes (Finset.mem_univ 0))
  have target_mem : (3 / 2 : ℝ) ∈ s := Finset.mem_insert_self _ _
  constructor
  · exact le_antisymm (Finset.min'_le s 0 zero_mem)
      (Finset.le_min' s (insert_nonempty _ _) 0 (fun t ht => (member t ht).1))
  · exact le_antisymm (Finset.max'_le s (insert_nonempty _ _) (3 / 2) (fun t ht => (member t ht).2))
      (Finset.le_max' s (3 / 2) target_mem)

/-- Math Workspace anchor: h-ebc70c5644c2ff29
The signed remainder is positive at the exterior evaluation point. Its derivative bound
is `3/4`, and direct evaluation subsequently gives the exact signed error `3/20`. -/
theorem reciprocal_extrapolation_error :
    let f := fun t : ℝ => (1 + t)⁻¹
    let p := Lagrange.interpolate Finset.univ unit_end_nodes (f ∘ unit_end_nodes)
    ∃ ξ ∈ Set.Ioo (0 : ℝ) (3 / 2),
      f (3 / 2) - p.eval (3 / 2) = (2 / (1 + ξ) ^ 3) / 2 * (3 / 2) * (1 / 2) ∧
      0 < f (3 / 2) - p.eval (3 / 2) ∧ |f (3 / 2) - p.eval (3 / 2)| ≤ 3 / 4 ∧
      f (3 / 2) = 2 / 5 ∧ p.eval (3 / 2) = 1 / 4 ∧ f (3 / 2) - p.eval (3 / 2) = 3 / 20 := by
  intro f p
  have nodes_inside (i : Fin 2) : unit_end_nodes i ∈ Set.Icc (0 : ℝ) 2 :=
    Icc_subset_Icc le_rfl (by norm_num) (unit_end_contained i)
  have inside : (3 / 2 : ℝ) ∈ Set.Icc 0 2 := by norm_num
  have off_nodes (i : Fin 2) : (3 / 2 : ℝ) ≠ unit_end_nodes i := by
    fin_cases i <;> norm_num [unit_end_nodes]
  have samples (i : Fin 2) : p.eval (unit_end_nodes i) = f (unit_end_nodes i) :=
    Lagrange.eval_interpolate_at_node _ unit_end_distinct.injOn (Finset.mem_univ i)
  have degree : p.natDegree ≤ 1 := unit_end_degree _
  obtain ⟨ξ, hξ, formula⟩ :=
    lagrange_remainder (f := f) unit_end_distinct nodes_inside reciprocal_smooth degree samples inside off_nodes
  rw [unit_hull_at_three_halves.1, unit_hull_at_three_halves.2] at hξ
  have signed_product : (∏ i : Fin 2, ((3 / 2 : ℝ) - unit_end_nodes i)) = 3 / 4 := by
    rw [Fin.prod_univ_two]
    norm_num [unit_end_nodes]
  have signed : f (3 / 2) - p.eval (3 / 2) = (2 / (1 + ξ) ^ 3) / 2 * (3 / 2) * (1 / 2) := by
    rw [formula, signed_product]
    norm_num [reciprocal_jet]
    ring
  have error_positive : 0 < f (3 / 2) - p.eval (3 / 2) := by
    rw [signed]
    have positive : 0 < 1 + ξ := by linarith [hξ.1]
    positivity
  have absolute := lagrange_error_bound (f := f) (M := 2) unit_end_distinct nodes_inside reciprocal_smooth
    degree samples inside (fun t ht => (reciprocal_curvature t ht).2)
  have magnitude_product : (∏ i : Fin 2, |(3 / 2 : ℝ) - unit_end_nodes i|) = 3 / 4 := by
    rw [Fin.prod_univ_two]
    norm_num [unit_end_nodes]
  have coefficient : (2 : ℝ) / ((1 + 1 : ℕ).factorial : ℝ) * (3 / 4) = 3 / 4 := by norm_num
  rw [magnitude_product, coefficient] at absolute
  have exact_f : f (3 / 2) = 2 / 5 := by norm_num [f, reciprocal_jet]
  have p_eq : p = 1 - C (1 / 2) * X := reciprocal_linear_interpolant
  have exact_p : p.eval (3 / 2) = 1 / 4 := by rw [p_eq]; norm_num
  refine ⟨ξ, hξ, signed, error_positive, absolute, exact_f, exact_p, ?_⟩
  rw [exact_f, exact_p]
  norm_num

/-- Math Workspace anchor: h-30a2a5a50b2f2a0d
The two endpoints give at most `M/8` error throughout the unit interval. -/
theorem endpoint_linear_error_bound {f : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {x M : ℝ}
    (smooth : ClosedIntervalDerivatives f d 2 0 1) (inside : x ∈ Set.Icc 0 1) (nonnegative : 0 ≤ M)
    (bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |d 2 t| ≤ M) :
    |f x - (Lagrange.interpolate Finset.univ unit_end_nodes (f ∘ unit_end_nodes)).eval x| ≤ M / 8 := by
  let p := Lagrange.interpolate Finset.univ unit_end_nodes (f ∘ unit_end_nodes)
  have samples (i : Fin 2) : p.eval (unit_end_nodes i) = f (unit_end_nodes i) :=
    Lagrange.eval_interpolate_at_node _ unit_end_distinct.injOn (Finset.mem_univ i)
  have absolute := lagrange_error_bound unit_end_distinct unit_end_contained smooth
    (unit_end_degree _) samples inside bound
  have node_product : (∏ i : Fin 2, |x - unit_end_nodes i|) = x * (1 - x) := by
    rw [Fin.prod_univ_two]
    change |x - 0| * |x - 1| = _
    rw [sub_zero, abs_of_nonneg inside.1, abs_of_nonpos (sub_nonpos.mpr inside.2)]
    ring
  have coefficient : M / ((1 + 1 : ℕ).factorial : ℝ) = M / 2 := by norm_num
  rw [node_product, coefficient] at absolute
  change |f x - p.eval x| ≤ _
  calc
    |f x - p.eval x| ≤ (M / 2) * (x * (1 - x)) := absolute
    _ ≤ (M / 2) * (1 / 4) := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_nonneg (x - 1 / 2)]) (by positivity)
    _ = M / 8 := by ring

private def sharp_quadratic_jet (M : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun t => (M / 2) * t * (1 - t)
  | 1 => fun t => (M / 2) * (1 - 2 * t)
  | _ + 2 => fun _ => -M

private theorem sharp_quadratic_smooth (M : ℝ) :
    ClosedIntervalDerivatives (sharp_quadratic_jet M 0) (sharp_quadratic_jet M) 2 0 1 where
  value := rfl
  continuous := by
    intro k hk
    interval_cases k
    · exact ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id)).continuousOn
    · exact (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))).continuousOn
    · exact continuous_const.continuousOn
  next := by
    intro k hk t _
    interval_cases k
    · convert (((hasDerivAt_id t).const_mul (M / 2)).mul ((hasDerivAt_id t).const_sub 1)) using 1
      simp only [sharp_quadratic_jet, id_eq]
      ring
    · convert (((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub 1).const_mul (M / 2) using 1
      simp only [sharp_quadratic_jet]
      ring

/-- Math Workspace anchor: h-b1b6aba37db0b79d
The explicit quadratic `M t(1-t)/2` attains the error bound at the midpoint. -/
theorem endpoint_linear_error_sharp {M : ℝ} (positive : 0 < M) :
    ∃ f d, ClosedIntervalDerivatives f d 2 0 1 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |d 2 t| = M) ∧
      (Lagrange.interpolate Finset.univ unit_end_nodes (f ∘ unit_end_nodes)) = (0 : ℝ[X]) ∧
      |f (1 / 2) - (Lagrange.interpolate Finset.univ unit_end_nodes (f ∘ unit_end_nodes)).eval (1 / 2)| =
        M / 8 := by
  let f := sharp_quadratic_jet M 0
  have zero_samples : f ∘ unit_end_nodes = fun _ => 0 := by
    funext i
    fin_cases i <;> norm_num [f, Function.comp_def, sharp_quadratic_jet, unit_end_nodes]
  have zero_interp : Lagrange.interpolate Finset.univ unit_end_nodes (f ∘ unit_end_nodes) = 0 := by
    rw [zero_samples, unit_end_interpolate]
    simp
  have midpoint : f (1 / 2) = M / 8 := by
    dsimp [f, sharp_quadratic_jet]
    ring
  refine ⟨f, sharp_quadratic_jet M, sharp_quadratic_smooth M, ?_, zero_interp, ?_⟩
  · intro t _
    change |-M| = M
    rw [abs_neg, abs_of_pos positive]
  · rw [zero_interp, eval_zero, sub_zero, midpoint, abs_of_pos (by positivity)]

end

end MathLibrary.NumericalAnalysis.Interpolation
