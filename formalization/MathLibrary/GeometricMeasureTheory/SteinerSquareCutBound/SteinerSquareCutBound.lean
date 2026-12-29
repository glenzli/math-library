import MathLibrary.GeometricMeasureTheory.SteinerSquareJunction.SteinerSquareCoordinates
import Mathlib.Algebra.BigOperators.Fin

open Set

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "p" => SteinerSquare.vertices

/-- The original force balance and the cut inequality for every actual subset of terminals. -/
def SteinerSquareCutFeasible (f : Fin 4 → Plane) : Prop :=
  (∑ i, f i) = 0 ∧ ∀ I : Finset (Fin 4), ‖∑ i ∈ I, f i‖ ≤ 1

/-- The sum of the real inner products with the four physical square terminals. -/
noncomputable def steiner_square_cut_value (f : Fin 4 → Plane) : ℝ :=
  ∑ i, inner ℝ (f i) (p i)

private theorem sum_fin_four {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem fin_four_cases {P : Fin 4 → Prop} (h₀ : P 0) (h₁ : P 1) (h₂ : P 2) (h₃ : P 3) : ∀ i, P i := by
  intro i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

private theorem square_cut_inner (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change y 0 * x 0 + y 1 * x 1 = _
  ring

private theorem square_cut_norm_sq (x : Plane) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem steiner_square_cut_vertices_sum : (∑ i : Fin 4, p i) = 0 := by
  rw [sum_fin_four]
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num

theorem steiner_square_cut_vertex_norm : ∀ i : Fin 4, ‖p i‖ = 1 := by
  apply fin_four_cases
  all_goals rw [← Real.sqrt_sq (norm_nonneg _), square_cut_norm_sq]; norm_num

/-- A pair of opposite terminals cancels, while any adjacent pair has norm `√2`. -/
theorem steiner_square_cut_pair_norm {i j : Fin 4} (hij : i ≠ j) :
    ‖p i + p j‖ = if (i.val + 2) % 4 = j.val then 0 else Real.sqrt 2 := by
  revert i j
  apply fin_four_cases
  all_goals apply fin_four_cases
  all_goals
    intro h
    first
    | exact (h rfl).elim
    | rw [← Real.sqrt_sq (norm_nonneg _), square_cut_norm_sq]; norm_num

private theorem square_cut_coordinate_values : ∀ i : Fin 4,
    (p i 0 = (if i = 0 then (1 : ℝ) else 0) - (if i = 2 then (1 : ℝ) else 0)) ∧
      (p i 1 = (if i = 1 then (1 : ℝ) else 0) - (if i = 3 then (1 : ℝ) else 0)) := by
  apply fin_four_cases
  all_goals norm_num [Fin.ext_iff]

private theorem signed_indicator_difference_square_le_one (I : Finset (Fin 4)) (i j : Fin 4) :
    ((if i ∈ I then (1 : ℝ) else 0) - (if j ∈ I then (1 : ℝ) else 0)) ^ 2 ≤ 1 := by
  by_cases hi : i ∈ I <;> by_cases hj : j ∈ I <;> norm_num [hi, hj]

/-- The norm bound holds for the sum of any of the sixteen genuine terminal subsets. -/
theorem steiner_square_cut_subset_vertex_norm_le (I : Finset (Fin 4)) :
    ‖∑ i ∈ I, p i‖ ≤ Real.sqrt 2 := by
  let v := ∑ i ∈ I, p i
  have hProj (j : Fin 2) : v j = ∑ i ∈ I, p i j :=
    map_sum (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) j) p I
  have hx : v 0 = (if (0 : Fin 4) ∈ I then (1 : ℝ) else 0) - (if (2 : Fin 4) ∈ I then (1 : ℝ) else 0) := by
    rw [hProj]
    simp_rw [(square_cut_coordinate_values _).1]
    simp [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hy : v 1 = (if (1 : Fin 4) ∈ I then (1 : ℝ) else 0) - (if (3 : Fin 4) ∈ I then (1 : ℝ) else 0) := by
    rw [hProj]
    simp_rw [(square_cut_coordinate_values _).2]
    simp [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have h₀ : (v 0) ^ 2 ≤ 1 := by rw [hx]; exact signed_indicator_difference_square_le_one I 0 2
  have h₁ : (v 1) ^ 2 ≤ 1 := by rw [hy]; exact signed_indicator_difference_square_le_one I 1 3
  apply (sq_le_sq₀ (norm_nonneg v) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by norm_num), square_cut_norm_sq]
  linarith

/-- The balanced objective is exactly the sum of the two adjacent-cut projections. -/
theorem steiner_square_cut_value_eq_adjacent (f : Fin 4 → Plane) (hBalance : (∑ i, f i) = 0) :
    steiner_square_cut_value f =
      inner ℝ (f 0 + f 1) (p 0 + p 1) + inner ℝ (f 0 + f 3) (p 0 + p 3) := by
  rw [sum_fin_four] at hBalance
  have hHorizontal := congrArg (fun v : Plane => v 0) hBalance
  change f 0 0 + f 1 0 + f 2 0 + f 3 0 = 0 at hHorizontal
  rw [steiner_square_cut_value, sum_fin_four]
  simp only [square_cut_inner, SteinerSquare.vertices_zero, SteinerSquare.vertices_one,
    SteinerSquare.vertices_two, SteinerSquare.vertices_three,
    SteinerSquare.p₁_zero, SteinerSquare.p₁_one, SteinerSquare.p₂_zero, SteinerSquare.p₂_one,
    SteinerSquare.p₃_zero, SteinerSquare.p₃_one, SteinerSquare.p₄_zero, SteinerSquare.p₄_one,
    PiLp.add_apply]
  linarith only [hHorizontal]

/-- The maximum possible common cut lower bound is at most `2√2`.

Math Workspace anchor: h-1bfd1a8939ba3c53
-/
theorem steiner_square_cut_value_le (f : Fin 4 → Plane) (hf : SteinerSquareCutFeasible f) :
    steiner_square_cut_value f ≤ 2 * Real.sqrt 2 := by
  have hCut {i j : Fin 4} (hij : i ≠ j) (hAdj : (i.val + 2) % 4 ≠ j.val) :
      inner ℝ (f i + f j) (p i + p j) ≤ Real.sqrt 2 := by
    have hF := hf.2 ({i, j} : Finset (Fin 4))
    rw [Finset.sum_pair hij] at hF
    have hP := steiner_square_cut_pair_norm hij
    rw [if_neg hAdj] at hP
    calc
      _ ≤ ‖f i + f j‖ * ‖p i + p j‖ := real_inner_le_norm _ _
      _ ≤ 1 * Real.sqrt 2 := by rw [hP]; exact mul_le_mul_of_nonneg_right hF (Real.sqrt_nonneg _)
      _ = _ := one_mul _
  rw [steiner_square_cut_value_eq_adjacent f hf.1, two_mul]
  exact add_le_add (hCut (i := 0) (j := 1) (by decide) (by decide))
    (hCut (i := 0) (j := 3) (by decide) (by decide))

/-- For a radial assignment, the exact feasibility condition is `√2 |c| ≤ 1`. -/
theorem steiner_square_cut_radial_iff (c : ℝ) :
    SteinerSquareCutFeasible (fun i => c • p i) ↔ Real.sqrt 2 * |c| ≤ 1 := by
  have hScale (I : Finset (Fin 4)) : (∑ i ∈ I, c • p i) = c • (∑ i ∈ I, p i) := by
    rw [Finset.smul_sum]
  constructor
  · intro h
    have hPair := h.2 ({0, 1} : Finset (Fin 4))
    have hNorm := steiner_square_cut_pair_norm (i := 0) (j := 1) (by decide)
    rw [if_neg (by decide)] at hNorm
    rw [hScale, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), norm_smul, Real.norm_eq_abs, hNorm, mul_comm] at hPair
    exact hPair
  · intro h
    refine ⟨?_, fun I => ?_⟩
    · rw [hScale, steiner_square_cut_vertices_sum, smul_zero]
    · rw [hScale, norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (steiner_square_cut_subset_vertex_norm_le I) (abs_nonneg c)).trans
        (by rwa [mul_comm])

theorem steiner_square_cut_radial_value (c : ℝ) :
    steiner_square_cut_value (fun i => c • p i) = 4 * c := by
  rw [steiner_square_cut_value, sum_fin_four]
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, steiner_square_cut_vertex_norm, one_pow, mul_one]
  ring

/-- The actual attaining assignment has force `pᵢ/√2` at each of the four given terminals. -/
noncomputable def steiner_square_cut_witness (i : Fin 4) : Plane := (1 / Real.sqrt 2) • p i

private theorem steiner_square_cut_witness_sum_scale (I : Finset (Fin 4)) :
    ‖∑ i ∈ I, steiner_square_cut_witness i‖ = (1 / Real.sqrt 2) * ‖∑ i ∈ I, p i‖ := by
  change ‖∑ i ∈ I, (1 / Real.sqrt 2) • p i‖ = _
  rw [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (by positivity)]

theorem steiner_square_cut_witness_empty_and_all :
    ‖∑ i ∈ (∅ : Finset (Fin 4)), steiner_square_cut_witness i‖ = 0 ∧
      ‖∑ i, steiner_square_cut_witness i‖ = 0 := by
  constructor
  · simp
  · rw [steiner_square_cut_witness_sum_scale, steiner_square_cut_vertices_sum, norm_zero, mul_zero]

/-- Every singleton or three-point cut of the witness has norm `1/√2`. -/
theorem steiner_square_cut_witness_singleton_or_triple {I : Finset (Fin 4)} (hI : I.card = 1 ∨ I.card = 3) :
    ‖∑ i ∈ I, steiner_square_cut_witness i‖ = 1 / Real.sqrt 2 := by
  have hNorm : ‖∑ i ∈ I, p i‖ = 1 := by
    rcases hI with hI | hI
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
      rw [Finset.sum_singleton, steiner_square_cut_vertex_norm]
    · have hCompl : (Iᶜ).card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, hI]
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hCompl
      have hSum := Finset.sum_add_sum_compl I p
      rw [hi, Finset.sum_singleton, steiner_square_cut_vertices_sum] at hSum
      rw [eq_neg_iff_add_eq_zero.mpr hSum, norm_neg, steiner_square_cut_vertex_norm]
  rw [steiner_square_cut_witness_sum_scale, hNorm, mul_one]

/-- For the witness the opposite pair cuts have norm zero and the adjacent pair cuts have norm one. -/
theorem steiner_square_cut_witness_pair {i j : Fin 4} (hij : i ≠ j) :
    ‖∑ k ∈ ({i, j} : Finset (Fin 4)), steiner_square_cut_witness k‖ =
      if (i.val + 2) % 4 = j.val then 0 else 1 := by
  rw [steiner_square_cut_witness_sum_scale, Finset.sum_pair hij, steiner_square_cut_pair_norm hij]
  split
  · rw [mul_zero]
  · exact div_mul_cancel₀ _ (by positivity)

/-- The attaining assignment satisfies every cut, including the two adjacent cuts used for the bound.

Math Workspace anchor: h-11e11e70b657dbc2
-/
theorem steiner_square_cut_witness_feasible : SteinerSquareCutFeasible steiner_square_cut_witness := by
  change SteinerSquareCutFeasible (fun i => (1 / Real.sqrt 2) • p i)
  rw [steiner_square_cut_radial_iff, abs_of_nonneg (by positivity), mul_comm, div_mul_cancel₀ _ (by positivity)]

/-- The feasible radial witness attains the stated maximum.

Math Workspace anchor: h-11e11e70b657dbc2
-/
theorem steiner_square_cut_witness_value : steiner_square_cut_value steiner_square_cut_witness = 2 * Real.sqrt 2 := by
  change steiner_square_cut_value (fun i => (1 / Real.sqrt 2) • p i) = 2 * Real.sqrt 2
  rw [steiner_square_cut_radial_value]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp
  nlinarith only [hs]

/-- The original objective has this greatest value among all the feasible physical assignments.

Math Workspace anchor: h-1bfd1a8939ba3c53
-/
theorem steiner_square_cut_isGreatest :
    IsGreatest (steiner_square_cut_value '' {f | SteinerSquareCutFeasible f}) (2 * Real.sqrt 2) := by
  refine ⟨⟨steiner_square_cut_witness, steiner_square_cut_witness_feasible, steiner_square_cut_witness_value⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact steiner_square_cut_value_le f hf

/-- The common cut estimate is strictly below the exact square-network length from the chapter.

Math Workspace anchor: h-11e11e70b657dbc2
-/
theorem steiner_square_cut_strict_length_comparison :
    2 * Real.sqrt 2 < Real.sqrt 2 + Real.sqrt 6 := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 6)
  linarith only [h]

end MathLibrary.GeometricMeasureTheory
