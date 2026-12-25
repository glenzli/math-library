import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Vector spaces and dimension

Concrete finite-dimensional examples and exercises from the real linear algebra text.
-/

namespace MathLibrary.LinearAlgebra.VectorSpaces

open Module Polynomial
open scoped Polynomial

/-- 解空间里哪些方向够用. A basis of the homogeneous plane, its redundant enlargement, and the independent
one-vector family that fails to span the plane. -/
theorem homogeneous_plane_directions :
    let u : Fin 3 → ℝ := ![-1, 1, 0]
    let v : Fin 3 → ℝ := ![-1, 0, 1]
    let pair : Fin 2 → (Fin 3 → ℝ) := ![u, v]
    let triple : Fin 3 → (Fin 3 → ℝ) := ![u, v, u + v]
    let single : Fin 1 → (Fin 3 → ℝ) := ![u]
    LinearIndependent ℝ pair ∧
      (↑(Submodule.span ℝ (Set.range pair)) : Set (Fin 3 → ℝ)) =
        {x | x 0 + x 1 + x 2 = 0} ∧
      Submodule.span ℝ (Set.range triple) = Submodule.span ℝ (Set.range pair) ∧
      ¬ LinearIndependent ℝ triple ∧
      LinearIndependent ℝ single ∧ v ∉ Submodule.span ℝ (Set.range single) := by
  intro u v pair triple single
  have pair_independent : LinearIndependent ℝ pair := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    fin_cases i
    · simpa [pair, u, v] using congrFun hc (1 : Fin 3)
    · simpa [pair, u, v] using congrFun hc (2 : Fin 3)
  refine ⟨pair_independent, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    change x ∈ Submodule.span ℝ (Set.range pair) ↔ x 0 + x 1 + x 2 = 0
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      rw [Fin.sum_univ_two]
      simp [pair, u, v]
    · intro hx
      refine ⟨![x 1, x 2], ?_⟩
      rw [Fin.sum_univ_two]
      ext i
      fin_cases i
      · simp [pair, u, v]
        linarith
      · simp [pair, u, v]
      · simp [pair, u, v]
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩)
          (Submodule.subset_span ⟨1, rfl⟩)
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
  · intro h
    have coefficients_zero := (Fintype.linearIndependent_iff.mp h)
      ![1, 1, -1] (by
        rw [Fin.sum_univ_three]
        change (1 : ℝ) • u + (1 : ℝ) • v + (-1 : ℝ) • (u + v) = 0
        simp only [one_smul, neg_one_smul, add_neg_cancel])
    exact one_ne_zero (coefficients_zero 0)
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_one] at hc
    fin_cases i
    simpa [single, u] using congrFun hc (1 : Fin 3)
  · rw [Submodule.mem_span_range_iff_exists_fun]
    rintro ⟨c, hc⟩
    rw [Fin.sum_univ_one] at hc
    have h : (0 : ℝ) = 1 := by simpa [single, u, v] using congrFun hc (2 : Fin 3)
    exact zero_ne_one h

/-- The diagonal and off-diagonal generators of the constrained real matrix space. -/
def constrained_matrix_generators : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.of ![![1, 0], ![0, -1]], Matrix.of ![![0, 1], ![1, 0]]]

/-- 带两个条件的矩阵空间. The trace-zero symmetric 2-by-2 matrices form the two-dimensional subspace
spanned by the two displayed generators. -/
theorem constrained_matrices_basis :
    LinearIndependent ℝ constrained_matrix_generators ∧
      (↑(Submodule.span ℝ (Set.range constrained_matrix_generators)) :
        Set (Matrix (Fin 2) (Fin 2) ℝ)) =
        {a | a 0 0 + a 1 1 = 0 ∧ a 0 1 - a 1 0 = 0} ∧
      finrank ℝ (Submodule.span ℝ (Set.range constrained_matrix_generators)) = 2 := by
  have independent : LinearIndependent ℝ constrained_matrix_generators := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    fin_cases i
    · simpa [constrained_matrix_generators] using
        congrArg (fun a : Matrix (Fin 2) (Fin 2) ℝ ↦ a 0 0) hc
    · simpa [constrained_matrix_generators] using
        congrArg (fun a : Matrix (Fin 2) (Fin 2) ℝ ↦ a 0 1) hc
  refine ⟨independent, ?_, by rw [finrank_span_eq_card independent, Fintype.card_fin]⟩
  ext a
  change a ∈ Submodule.span ℝ (Set.range constrained_matrix_generators) ↔
    a 0 0 + a 1 1 = 0 ∧ a 0 1 - a 1 0 = 0
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    rw [Fin.sum_univ_two]
    simp [constrained_matrix_generators]
  · rintro ⟨trace_zero, symmetric⟩
    refine ⟨![a 0 0, a 0 1], ?_⟩
    rw [Fin.sum_univ_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [constrained_matrix_generators] <;> linarith

/-- The map with coordinate outputs given by the trace, the difference of off-diagonal
entries, and a linear combination of these two values. -/
noncomputable def constrained_matrix_map : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun a := ![a 0 0 + a 1 1, a 0 1 - a 1 0, a 0 0 + a 1 1 + 2 * (a 0 1 - a 1 0)]
  map_add' a b := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' t a := by
    ext i
    fin_cases i <;> simp <;> ring

/-- 求一个矩阵空间映射的核与像. The matrix map has the constrained matrix space as its kernel and nullity two. -/
theorem constrained_matrix_map_kernel :
    constrained_matrix_map.ker = Submodule.span ℝ (Set.range constrained_matrix_generators) ∧
      finrank ℝ constrained_matrix_map.ker = 2 := by
  have span_eq : constrained_matrix_map.ker = Submodule.span ℝ (Set.range constrained_matrix_generators) := by
    ext a
    rw [LinearMap.mem_ker]
    change constrained_matrix_map a = 0 ↔ a ∈
      (↑(Submodule.span ℝ (Set.range constrained_matrix_generators)) : Set (Matrix (Fin 2) (Fin 2) ℝ))
    rw [constrained_matrices_basis.2.1]
    change constrained_matrix_map a = 0 ↔ a 0 0 + a 1 1 = 0 ∧ a 0 1 - a 1 0 = 0
    constructor
    · intro ha
      exact ⟨congrFun ha 0, congrFun ha 1⟩
    · rintro ⟨hp, hq⟩
      ext i
      fin_cases i <;> simp [constrained_matrix_map, hp, hq, Matrix.cons_val_two]
  exact ⟨span_eq, span_eq ▸ constrained_matrices_basis.2.2⟩

/-- The range of the matrix map is a plane with the indicated independent generators,
has dimension two, and excludes the third standard vector. -/
theorem constrained_matrix_map_range :
    let basisVectors : Fin 2 → (Fin 3 → ℝ) := ![![1, 0, 1], ![0, 1, 2]]
    LinearIndependent ℝ basisVectors ∧
      constrained_matrix_map.range = Submodule.span ℝ (Set.range basisVectors) ∧
      finrank ℝ constrained_matrix_map.range = 2 ∧
      (![0, 0, 1] : Fin 3 → ℝ) ∉ constrained_matrix_map.range := by
  intro basisVectors
  have independent : LinearIndependent ℝ basisVectors := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    fin_cases i
    · simpa [basisVectors] using congrFun hc (0 : Fin 3)
    · simpa [basisVectors] using congrFun hc (1 : Fin 3)
  have span_eq : constrained_matrix_map.range = Submodule.span ℝ (Set.range basisVectors) := by
    ext y
    rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨![a 0 0 + a 1 1, a 0 1 - a 1 0], ?_⟩
      rw [Fin.sum_univ_two]
      ext i
      fin_cases i <;> simp [constrained_matrix_map, basisVectors, Matrix.cons_val_two, mul_comm]
    · rintro ⟨c, rfl⟩
      refine ⟨Matrix.of ![![c 0, c 1], ![0, 0]], ?_⟩
      rw [Fin.sum_univ_two]
      ext i
      fin_cases i <;> simp [constrained_matrix_map, basisVectors, Matrix.cons_val_two, mul_comm]
  refine ⟨independent, span_eq, ?_, ?_⟩
  · rw [span_eq, finrank_span_eq_card independent, Fintype.card_fin]
  · rw [span_eq, Submodule.mem_span_range_iff_exists_fun]
    rintro ⟨c, hc⟩
    rw [Fin.sum_univ_two] at hc
    have h₀ : c 0 = 0 := by simpa [basisVectors] using congrFun hc (0 : Fin 3)
    have h₁ : c 1 = 0 := by simpa [basisVectors] using congrFun hc (1 : Fin 3)
    have h : (0 : ℝ) = 1 := by simpa [basisVectors, h₀, h₁] using congrFun hc (2 : Fin 3)
    exact zero_ne_one h

private theorem coefficients_mem_quadratics (a b c : ℝ) :
    C a + C b * X + C c * X ^ 2 ∈ degreeLT ℝ 3 := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro i hi
  have h₀ : i ≠ 0 := by omega
  have h₁ : i ≠ 1 := by omega
  have h₂ : i ≠ 2 := by omega
  simp [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow, h₀, h₂, Ne.symm h₁]

private theorem expand_quadratic {p : ℝ[X]} (hp : p ∈ degreeLT ℝ 3) :
    p = C (p.coeff 0) + C (p.coeff 1) * X + C (p.coeff 2) * X ^ 2 := by
  ext i
  by_cases hi : i < 3
  · interval_cases i <;> simp [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
  · have hcoeff := (degree_lt_iff_coeff_zero p 3).mp (mem_degreeLT.mp hp)
    rw [hcoeff i (by omega)]
    have h₀ : i ≠ 0 := by omega
    have h₁ : i ≠ 1 := by omega
    have h₂ : i ≠ 2 := by omega
    simp [coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow, h₀, h₂, Ne.symm h₁]

/-- The degree-at-most-two polynomials vanishing at one form a subspace with basis
`(X - 1, X² - 1)` and dimension two. -/
theorem quadratics_vanishing_at_one :
    let U := degreeLT ℝ 3 ⊓ (leval (1 : ℝ)).ker
    let basisVectors : Fin 2 → ℝ[X] := ![X - 1, X ^ 2 - 1]
    LinearIndependent ℝ basisVectors ∧ Submodule.span ℝ (Set.range basisVectors) = U ∧
      finrank ℝ U = 2 := by
  intro U basisVectors
  have independent : LinearIndependent ℝ basisVectors := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    fin_cases i
    · simpa [basisVectors, coeff_add, coeff_smul, coeff_sub, coeff_X, coeff_X_pow, coeff_one] using
        congrArg (fun p : ℝ[X] ↦ p.coeff 1) hc
    · simpa [basisVectors, coeff_add, coeff_smul, coeff_sub, coeff_X, coeff_X_pow, coeff_one] using
        congrArg (fun p : ℝ[X] ↦ p.coeff 2) hc
  have span_eq : Submodule.span ℝ (Set.range basisVectors) = U := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro p ⟨i, rfl⟩
      fin_cases i
      · change X - 1 ∈ U
        refine ⟨?_, by simp [LinearMap.mem_ker]⟩
        convert coefficients_mem_quadratics (-1) 1 0 using 1
        simp
        ring
      · change X ^ 2 - 1 ∈ U
        refine ⟨?_, by simp [LinearMap.mem_ker]⟩
        convert coefficients_mem_quadratics (-1) 0 1 using 1
        simp
        ring
    · intro p hp
      have p_expand := expand_quadratic (show p ∈ degreeLT ℝ 3 from hp.1)
      have eval_zero : p.eval 1 = 0 := hp.2
      have coeff_sum_zero : p.coeff 0 + p.coeff 1 + p.coeff 2 = 0 := by
        conv_lhs at eval_zero => rw [p_expand]
        simpa using eval_zero
      have coeff_zero : p.coeff 0 = -p.coeff 1 - p.coeff 2 := by linarith
      refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨![p.coeff 1, p.coeff 2], ?_⟩
      rw [Fin.sum_univ_two]
      simp only [basisVectors, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_C_mul]
      conv_rhs => rw [p_expand, coeff_zero]
      rw [map_sub, map_neg]
      ring
  exact ⟨independent, span_eq, by
    rw [← span_eq, finrank_span_eq_card independent, Fintype.card_fin]⟩

/-- The zero polynomial together with those of exact degree two is not a subspace
of the polynomials of degree at most two. -/
theorem exact_quadratics_not_subspace :
    ¬ ∃ U : Submodule ℝ (degreeLT ℝ 3),
      (U : Set (degreeLT ℝ 3)) = {p : degreeLT ℝ 3 | (p : ℝ[X]) = 0 ∨ (p : ℝ[X]).degree = 2} := by
  rintro ⟨U, hU⟩
  let p : degreeLT ℝ 3 := ⟨X ^ 2, by
    convert coefficients_mem_quadratics 0 0 1 using 1
    simp⟩
  let q : degreeLT ℝ 3 := ⟨X - X ^ 2, by
    convert coefficients_mem_quadratics 0 1 (-1) using 1
    simp
    ring⟩
  have hp : p ∈ U := by
    change p ∈ (U : Set (degreeLT ℝ 3))
    rw [hU]
    exact Or.inr (by simp [p])
  have hq : q ∈ U := by
    change q ∈ (U : Set (degreeLT ℝ 3))
    rw [hU]
    apply Or.inr
    change degree (X - X ^ 2 : ℝ[X]) = 2
    apply degree_eq_of_le_of_coeff_ne_zero (n := 2)
    · exact (degree_sub_le _ _).trans (by simp)
    · norm_num [coeff_sub, coeff_X, coeff_X_pow]
  have hsum : p + q ∈ (U : Set (degreeLT ℝ 3)) := U.add_mem hp hq
  rw [hU] at hsum
  have sum_eq : ((p + q : degreeLT ℝ 3) : ℝ[X]) = X := by
    change (X ^ 2 : ℝ[X]) + (X - X ^ 2) = X
    ring
  change (((p + q : degreeLT ℝ 3) : ℝ[X]) = 0 ∨
    ((p + q : degreeLT ℝ 3) : ℝ[X]).degree = 2) at hsum
  rw [sum_eq] at hsum
  exact hsum.elim X_ne_zero (by simp [degree_X])

/-- The two fixed vectors in the parameter exercise. -/
def parameter_plane_pair : Fin 2 → Fin 3 → ℝ :=
  ![![1, 1, 0], ![0, 1, 1]]

/-- The three given vectors at the chosen parameter. -/
def parameter_plane_triple (parameter : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1, 1, 0], ![0, 1, 1], ![1, parameter, 1]]

/-- The fixed vectors followed by the second standard vector. -/
def parameter_plane_completion : Fin 3 → Fin 3 → ℝ :=
  ![![1, 1, 0], ![0, 1, 1], ![0, 1, 0]]

private theorem parameter_plane_pair_independent : LinearIndependent ℝ parameter_plane_pair := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  fin_cases i
  · simpa [parameter_plane_pair] using congrFun hc (0 : Fin 3)
  · simpa [parameter_plane_pair] using congrFun hc (2 : Fin 3)

/-- A vector belongs to the span of the two fixed vectors exactly when its middle
coordinate equals the sum of its other two coordinates. -/
theorem parameter_plane_membership (x : Fin 3 → ℝ) :
    x ∈ Submodule.span ℝ (Set.range parameter_plane_pair) ↔ x 1 = x 0 + x 2 := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    rw [Fin.sum_univ_two]
    simp [parameter_plane_pair]
  · intro hx
    refine ⟨![x 0, x 2], ?_⟩
    rw [Fin.sum_univ_two]
    ext i
    fin_cases i <;> simp [parameter_plane_pair, hx]

/-- The two fixed vectors form a basis of the parameter-dependent span at the exceptional
parameter, and appending the second standard vector gives a basis of the ambient space. -/
theorem parameter_plane_at_two :
    Submodule.span ℝ (Set.range parameter_plane_pair) =
      Submodule.span ℝ (Set.range (parameter_plane_triple 2)) ∧
    LinearIndependent ℝ parameter_plane_pair ∧
    finrank ℝ (Submodule.span ℝ (Set.range (parameter_plane_triple 2))) = 2 ∧
    LinearIndependent ℝ parameter_plane_completion ∧
    Submodule.span ℝ (Set.range parameter_plane_completion) = ⊤ := by
  have span_eq : Submodule.span ℝ (Set.range parameter_plane_pair) =
      Submodule.span ℝ (Set.range (parameter_plane_triple 2)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
    · rw [Submodule.span_le]
      rintro x ⟨i, rfl⟩
      fin_cases i
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact (parameter_plane_membership _).2 (by
          norm_num [parameter_plane_triple, Matrix.cons_val_two])
  have completion_independent : LinearIndependent ℝ parameter_plane_completion := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_three] at hc
    have h₀ : c 0 = 0 := by simpa [parameter_plane_completion] using congrFun hc (0 : Fin 3)
    have h₁ : c 1 = 0 := by simpa [parameter_plane_completion] using congrFun hc (2 : Fin 3)
    have h₂ : c 2 = 0 := by
      simpa [parameter_plane_completion, h₀, h₁] using congrFun hc (1 : Fin 3)
    fin_cases i <;> assumption
  refine ⟨span_eq, parameter_plane_pair_independent, ?_, completion_independent, ?_⟩
  · rw [← span_eq, finrank_span_eq_card parameter_plane_pair_independent, Fintype.card_fin]
  · apply completion_independent.span_eq_top_of_card_eq_finrank
    rw [Module.finrank_pi]

/-- Away from the exceptional parameter, the three given vectors form a basis of the ambient
space and have a three-dimensional span. -/
theorem parameter_plane_away_from_two (parameter : ℝ) (hparameter : parameter ≠ 2) :
    LinearIndependent ℝ (parameter_plane_triple parameter) ∧
    Submodule.span ℝ (Set.range (parameter_plane_triple parameter)) = ⊤ ∧
    finrank ℝ (Submodule.span ℝ (Set.range (parameter_plane_triple parameter))) = 3 := by
  have independent : LinearIndependent ℝ (parameter_plane_triple parameter) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_three] at hc
    have h₀ : c 0 + c 2 = 0 := by simpa [parameter_plane_triple] using congrFun hc (0 : Fin 3)
    have h₁ : c 0 + c 1 + c 2 * parameter = 0 := by
      simpa [parameter_plane_triple] using congrFun hc (1 : Fin 3)
    have h₂ : c 1 + c 2 = 0 := by simpa [parameter_plane_triple] using congrFun hc (2 : Fin 3)
    have product_zero : (parameter - 2) * c 2 = 0 := by
      calc
        (parameter - 2) * c 2 = (c 0 + c 1 + c 2 * parameter) - (c 0 + c 2) - (c 1 + c 2) := by ring
        _ = 0 := by rw [h₁, h₀, h₂, sub_zero, sub_zero]
    have last_zero : c 2 = 0 := (mul_eq_zero.mp product_zero).resolve_left (sub_ne_zero.mpr hparameter)
    fin_cases i
    · simpa [last_zero] using h₀
    · simpa [last_zero] using h₂
    · exact last_zero
  refine ⟨independent, ?_, ?_⟩
  · apply independent.span_eq_top_of_card_eq_finrank
    rw [Module.finrank_pi]
  · rw [finrank_span_eq_card independent, Fintype.card_fin]

/-- The coordinate map whose third output is twice the first plus the second. -/
noncomputable def coordinate_sum_map : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x := ![x 0 + 2 * x 1 - x 3, x 1 + x 2 + x 3,
    2 * x 0 + 5 * x 1 + x 2 - x 3]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a x := by
    ext i
    fin_cases i <;> simp <;> ring

/-- Solvability and the full affine fiber of the coordinate map. -/
theorem coordinate_sum_map_fiber (x : Fin 4 → ℝ) (u v w : ℝ) :
    coordinate_sum_map x = ![u, v, w] ↔
      w = 2 * u + v ∧ ∃ s t : ℝ, x = ![u - 2 * s + t, s, v - s - t, t] := by
  constructor
  · intro hx
    have h₀ : x 0 + 2 * x 1 - x 3 = u := congrFun hx 0
    have h₁ : x 1 + x 2 + x 3 = v := congrFun hx 1
    have h₂ : 2 * x 0 + 5 * x 1 + x 2 - x 3 = w := congrFun hx 2
    refine ⟨by linarith, x 1, x 3, ?_⟩
    ext i
    fin_cases i
    · change x 0 = u - 2 * x 1 + x 3
      linarith
    · rfl
    · change x 2 = v - x 1 - x 3
      linarith
    · rfl
  · rintro ⟨rfl, s, t, rfl⟩
    ext i
    fin_cases i <;> simp [coordinate_sum_map] <;> ring

/-- The two independent kernel vectors of the coordinate map, and its nullity. -/
theorem coordinate_sum_map_kernel :
    let basisVectors : Fin 2 → (Fin 4 → ℝ) := ![![-2, 1, -1, 0], ![1, 0, -1, 1]]
    LinearIndependent ℝ basisVectors ∧
      Submodule.span ℝ (Set.range basisVectors) = coordinate_sum_map.ker ∧
      finrank ℝ coordinate_sum_map.ker = 2 := by
  intro basisVectors
  have independent : LinearIndependent ℝ basisVectors := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    fin_cases i
    · simpa [basisVectors] using congrFun hc (1 : Fin 4)
    · simpa [basisVectors] using congrFun hc (3 : Fin 4)
  have span_eq : Submodule.span ℝ (Set.range basisVectors) = coordinate_sum_map.ker := by
    ext x
    rw [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_ker]
    have zero_eq : (0 : Fin 3 → ℝ) = ![0, 0, 0] := by
      ext i
      fin_cases i <;> rfl
    rw [zero_eq, coordinate_sum_map_fiber]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨by ring, c 0, c 1, ?_⟩
      rw [Fin.sum_univ_two]
      ext i
      fin_cases i <;> simp [basisVectors] <;> ring
    · rintro ⟨_, s, t, rfl⟩
      refine ⟨![s, t], ?_⟩
      rw [Fin.sum_univ_two]
      ext i
      fin_cases i <;> simp [basisVectors] <;> ring
  exact ⟨independent, span_eq, by
    rw [← span_eq, finrank_span_eq_card independent, Fintype.card_fin]⟩

/-- The two independent range vectors of the coordinate map, and its rank. -/
theorem coordinate_sum_map_range :
    let basisVectors : Fin 2 → (Fin 3 → ℝ) := ![![1, 0, 2], ![0, 1, 1]]
    LinearIndependent ℝ basisVectors ∧
      Submodule.span ℝ (Set.range basisVectors) = coordinate_sum_map.range ∧
      finrank ℝ coordinate_sum_map.range = 2 := by
  intro basisVectors
  have independent : LinearIndependent ℝ basisVectors := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    fin_cases i
    · simpa [basisVectors] using congrFun hc (0 : Fin 3)
    · simpa [basisVectors] using congrFun hc (1 : Fin 3)
  have span_eq : Submodule.span ℝ (Set.range basisVectors) = coordinate_sum_map.range := by
    ext y
    rw [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
    conv_rhs => rw [show y = ![y 0, y 1, y 2] by ext i; fin_cases i <;> rfl]
    simp_rw [coordinate_sum_map_fiber]
    constructor
    · rintro ⟨c, hc⟩
      rw [Fin.sum_univ_two] at hc
      have h₀ : c 0 = y 0 := by simpa [basisVectors] using congrFun hc (0 : Fin 3)
      have h₁ : c 1 = y 1 := by simpa [basisVectors] using congrFun hc (1 : Fin 3)
      have h₂ : c 0 * 2 + c 1 = y 2 := by simpa [basisVectors] using congrFun hc (2 : Fin 3)
      exact ⟨![y 0, 0, y 1, 0], by linarith, 0, 0, by simp⟩
    · rintro ⟨_, hw, _⟩
      refine ⟨![y 0, y 1], ?_⟩
      rw [Fin.sum_univ_two]
      ext i
      fin_cases i <;> simp [basisVectors, hw, mul_comm]
  exact ⟨independent, span_eq, by
    rw [← span_eq, finrank_span_eq_card independent, Fintype.card_fin]⟩

/-- The quadratic-polynomial map whose two coordinates are differences of coefficients. -/
noncomputable def quadratic_interpolation_map : degreeLT ℝ 3 →ₗ[ℝ] (Fin 2 → ℝ) :=
  let coordinate (i : Fin 3) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let component : Fin 2 → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) :=
    ![coordinate 1 - coordinate 2, coordinate 1 - coordinate 0]
  (LinearMap.pi component).comp (degreeLTEquiv ℝ 3).toLinearMap

/-- Coefficient formula for the quadratic-polynomial map. -/
theorem quadratic_interpolation_map_apply (p : degreeLT ℝ 3) :
    quadratic_interpolation_map p =
      ![(p : ℝ[X]).coeff 1 - (p : ℝ[X]).coeff 2, (p : ℝ[X]).coeff 1 - (p : ℝ[X]).coeff 0] := by
  ext i
  fin_cases i <;> rfl

private theorem quadratic_interpolation_map_apply_coefficients (c : Fin 3 → ℝ) :
    quadratic_interpolation_map ((degreeLTEquiv ℝ 3).symm c) = ![c 1 - c 2, c 1 - c 0] := by
  have hc (i : Fin 3) : (((degreeLTEquiv ℝ 3).symm c : degreeLT ℝ 3) : ℝ[X]).coeff i = c i :=
    congrFun ((degreeLTEquiv ℝ 3).apply_symm_apply c) i
  have h₀ : (((degreeLTEquiv ℝ 3).symm c : degreeLT ℝ 3) : ℝ[X]).coeff 0 = c 0 := hc 0
  have h₁ : (((degreeLTEquiv ℝ 3).symm c : degreeLT ℝ 3) : ℝ[X]).coeff 1 = c 1 := hc 1
  have h₂ : (((degreeLTEquiv ℝ 3).symm c : degreeLT ℝ 3) : ℝ[X]).coeff 2 = c 2 := hc 2
  rw [quadratic_interpolation_map_apply, h₀, h₁, h₂]

/-- Exactly one linear map takes the three prescribed values on the polynomials
`1 + X + X²`, `1 + X`, and `X + X²`. The coordinates of `degreeLTEquiv` are
the coefficients in increasing order of degree. -/
theorem quadratic_interpolation_map_exists_unique :
    let e := degreeLTEquiv ℝ 3
    let p₁ := e.symm ![1, 1, 1]
    let p₂ := e.symm ![1, 1, 0]
    let p₃ := e.symm ![0, 1, 1]
    let satisfies := fun f : degreeLT ℝ 3 →ₗ[ℝ] (Fin 2 → ℝ) ↦
      f p₁ = 0 ∧ f p₂ = ![1, 0] ∧ f p₃ = ![0, 1]
    satisfies quadratic_interpolation_map ∧ ∃! f, satisfies f := by
  intro e p₁ p₂ p₃ satisfies
  have h₁ : quadratic_interpolation_map p₁ = 0 := by
    change quadratic_interpolation_map ((degreeLTEquiv ℝ 3).symm ![1, 1, 1]) = 0
    rw [quadratic_interpolation_map_apply_coefficients]
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two]
  have h₂ : quadratic_interpolation_map p₂ = ![1, 0] := by
    change quadratic_interpolation_map ((degreeLTEquiv ℝ 3).symm ![1, 1, 0]) = _
    rw [quadratic_interpolation_map_apply_coefficients]
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two]
  have h₃ : quadratic_interpolation_map p₃ = ![0, 1] := by
    change quadratic_interpolation_map ((degreeLTEquiv ℝ 3).symm ![0, 1, 1]) = _
    rw [quadratic_interpolation_map_apply_coefficients]
    ext i
    fin_cases i <;> norm_num [Matrix.cons_val_two]
  refine ⟨⟨h₁, h₂, h₃⟩, quadratic_interpolation_map, ⟨h₁, h₂, h₃⟩, ?_⟩
  rintro f ⟨hf₁, hf₂, hf₃⟩
  apply LinearMap.ext
  intro p
  let c := e p
  have expand : p = (c 0 + c 2 - c 1) • p₁ + (c 1 - c 2) • p₂ + (c 1 - c 0) • p₃ := by
    apply e.injective
    simp only [map_add, map_smul, p₁, p₂, p₃, LinearEquiv.apply_symm_apply]
    change c = _
    ext i
    fin_cases i <;> simp [Matrix.cons_val_two]
  rw [expand, map_add, map_add, map_smul, map_smul, map_smul, hf₁, hf₂, hf₃,
    map_add, map_add, map_smul, map_smul, map_smul, h₁, h₂, h₃]

/-- The interpolation map has kernel spanned by `1 + X + X²`, nullity one,
and full two-dimensional range. -/
theorem quadratic_interpolation_map_kernel_range :
    let p := (degreeLTEquiv ℝ 3).symm ![1, 1, 1]
    quadratic_interpolation_map.ker = Submodule.span ℝ {p} ∧
      finrank ℝ quadratic_interpolation_map.ker = 1 ∧
      quadratic_interpolation_map.range = ⊤ ∧ finrank ℝ quadratic_interpolation_map.range = 2 := by
  intro p
  let e := degreeLTEquiv ℝ 3
  have ep : e p = ![1, 1, 1] := LinearEquiv.apply_symm_apply _ _
  have ker_eq : quadratic_interpolation_map.ker = Submodule.span ℝ {p} := by
    ext q
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro h
      have h' : ![(e q) 1 - (e q) 2, (e q) 1 - (e q) 0] = 0 :=
        (quadratic_interpolation_map_apply q).symm.trans h
      have h₂ : (e q) 1 - (e q) 2 = 0 := congrFun h' 0
      have h₀ : (e q) 1 - (e q) 0 = 0 := congrFun h' 1
      refine ⟨(e q) 1, ?_⟩
      apply e.injective
      rw [map_smul, ep]
      ext i
      fin_cases i <;> simp [Matrix.cons_val_two] <;> linarith
    · rintro ⟨a, rfl⟩
      rw [map_smul]
      have hp : quadratic_interpolation_map p = 0 := by
        change quadratic_interpolation_map (e.symm ![1, 1, 1]) = 0
        rw [quadratic_interpolation_map_apply_coefficients]
        ext i
        fin_cases i <;> norm_num [Matrix.cons_val_two]
      simp [hp]
  have p_ne_zero : p ≠ 0 := by
    intro h
    rw [h, map_zero] at ep
    have h' : (0 : ℝ) = 1 := congrFun ep 0
    exact zero_ne_one h'
  have range_eq : quadratic_interpolation_map.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨e.symm ![-y 1, 0, -y 0], ?_⟩
    rw [quadratic_interpolation_map_apply_coefficients]
    ext i
    fin_cases i <;> simp [Matrix.cons_val_two]
  exact ⟨ker_eq, by rw [ker_eq, finrank_span_singleton p_ne_zero], range_eq, by
    rw [range_eq, finrank_top, Module.finrank_pi, Fintype.card_fin]⟩

end MathLibrary.LinearAlgebra.VectorSpaces
