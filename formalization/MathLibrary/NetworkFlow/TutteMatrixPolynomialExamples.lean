import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.TutteMatrix

open MvPolynomial

/-- The fraction of uniform evaluation points on a finite product grid that are roots. -/
noncomputable def zeroFraction {K : Type*} [Field K] {n : ℕ} (p : MvPolynomial (Fin n) K) (S : Finset K) : ℚ≥0 := by
  classical
  exact ((Fintype.piFinset (fun _ : Fin n => S)).filter (fun x => eval x p = 0)).card / (S.card ^ n : ℚ≥0)

/-- The uniform grid root bound used in the analysis of numeric Tutte matrices.

Math Workspace anchor: h-2a01cd2085af68c7 -/
theorem zero_fraction_le_degree {K : Type*} [Field K] {n d : ℕ} {p : MvPolynomial (Fin n) K}
    (hp : p ≠ 0) (S : Finset K) (hd : p.totalDegree ≤ d) : zeroFraction p S ≤ (d : ℚ≥0) / S.card := by
  classical
  exact (MvPolynomial.schwartz_zippel_totalDegree hp S).trans (by gcongr)

theorem zero_fraction_le_one {K : Type*} [Field K] {n : ℕ} (p : MvPolynomial (Fin n) K)
    (S : Finset K) (hS : S.Nonempty) : zeroFraction p S ≤ 1 := by
  classical
  have hp : (0 : ℚ≥0) < (S.card : ℚ≥0) ^ n := pow_pos (by exact_mod_cast Finset.card_pos.mpr hS) _
  unfold zeroFraction
  apply (div_le_iff₀ hp).mpr
  rw [one_mul]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_piFinset_const S n)

section FourByFour

variable {R : Type*} [CommRing R]

/-- The three pairings of four ordered vertices give the three signed terms. -/
def pfaffianFour (A : Matrix (Fin 4) (Fin 4) R) : R :=
  ∑ i : Fin 3, ![A 0 1 * A 2 3, -(A 0 2 * A 1 3), A 0 3 * A 1 2] i

/-- Math Workspace anchor: h-9c04a66856a3aaaa -/
theorem pfaffian_four_formula (A : Matrix (Fin 4) (Fin 4) R) :
    pfaffianFour A = A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
  simp [pfaffianFour, Fin.sum_univ_succ]
  ring

/-- A four-vertex Tutte matrix with only the four edges of Exercise 19.1 present. -/
def fourCycleMatrix (x12 x34 x13 x24 : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, x12, x13, 0; -x12, 0, 0, x24; -x13, 0, 0, x34; 0, -x24, -x34, 0]

theorem four_cycle_pfaffian (a b c d : R) : pfaffianFour (fourCycleMatrix a b c d) = a * b - c * d := by
  rw [pfaffian_four_formula]
  simp [fourCycleMatrix]

theorem four_cycle_det (a b c d : R) : (fourCycleMatrix a b c d).det = (a * b - c * d) ^ 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, fourCycleMatrix, Fin.succAbove]
  ring

end FourByFour

namespace FourCycleExample

/-- The sides `{1,4}` and `{2,3}` give exactly the stated four unordered edges. -/
def graph : SimpleGraph (Fin 4) where
  Adj i j := ¬ ((i = 0 ∨ i = 3) ↔ (j = 0 ∨ j = 3))
  symm := fun _ _ h he => h he.symm
  loopless := ⟨fun _ h => h Iff.rfl⟩

theorem graph_upper_edges (i j : Fin 4) (h : i < j) : graph.Adj i j ↔
    (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (j = 3 ∧ (i = 1 ∨ i = 2)) := by
  exact (by decide : ∀ u v : Fin 4, u < v →
    ((¬ ((u = 0 ∨ u = 3) ↔ (v = 0 ∨ v = 3))) ↔
      (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ (v = 3 ∧ (u = 1 ∨ u = 2)))) i j h

private def mate : Fin 4 → Fin 4 := ![1, 0, 3, 2]

private def oneMatching : graph.Subgraph where
  Adj i j := mate i = j
  verts := Set.univ
  adj_sub := by
    intro i j h
    subst j
    exact (by decide : ∀ i : Fin 4, ¬ ((i = 0 ∨ i = 3) ↔ (mate i = 0 ∨ mate i = 3))) i
  edge_vert _ := Set.mem_univ _
  symm i j h := h ▸ (by decide : ∀ x : Fin 4, mate (mate x) = x) i

theorem has_perfect_matching : ∃ M : graph.Subgraph, M.IsPerfectMatching :=
  ⟨oneMatching, SimpleGraph.Subgraph.isPerfectMatching_iff.mpr
    (fun i => ⟨mate i, rfl, fun j h => (show mate i = j from h).symm⟩)⟩

noncomputable def symbolic : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℚ) :=
  fourCycleMatrix (X 0) (X 1) (X 2) (X 3)

/-- Exercise 19.1, the symbolic Pfaffian and determinant have distinct edge variables.

Math Workspace anchor: h-e6ac8b2e57ae1c06 -/
theorem cycle_symbolic_formula :
    pfaffianFour symbolic = X 0 * X 1 - X 2 * X 3 ∧ symbolic.det = (X 0 * X 1 - X 2 * X 3) ^ 2 :=
  ⟨four_cycle_pfaffian _ _ _ _, four_cycle_det _ _ _ _⟩

theorem symbolic_det_ne_zero : symbolic.det ≠ 0 := by
  intro h
  rw [cycle_symbolic_formula.2] at h
  have he := congrArg (MvPolynomial.eval (![2, 1, 1, 1] : Fin 4 → ℚ)) h
  have h2 : (![2, 1, 1, 1] : Fin 4 → ℚ) 2 = 1 := rfl
  have h3 : (![2, 1, 1, 1] : Fin 4 → ℚ) 3 = 1 := rfl
  norm_num [map_pow, map_sub, map_mul, MvPolynomial.eval_X, h2, h3] at he

theorem numeric_specializations :
    (fourCycleMatrix (1 : ℝ) 1 1 1).det = 0 ∧ (fourCycleMatrix (2 : ℝ) 1 1 1).det = 1 := by
  constructor <;> rw [four_cycle_det] <;> norm_num

end FourCycleExample

end MathLibrary.NetworkFlow.TutteMatrix
