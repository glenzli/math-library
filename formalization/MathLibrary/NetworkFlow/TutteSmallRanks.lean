import MathLibrary.NetworkFlow.TutteMatrixPolynomialExamples
import MathLibrary.NetworkFlow.MatchingVertexDeletion
import MathLibrary.NetworkFlow.CompleteBipartiteDecomposition
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.TutteMatrix.SmallRanks

open MvPolynomial

variable {K : Type*} [Field K]

abbrev EdgeFraction (K : Type*) [Field K] (n : ℕ) := FractionRing (MvPolynomial (Fin n) K)

noncomputable def edgeVariable (K : Type*) [Field K] {n : ℕ} (i : Fin n) : EdgeFraction K n :=
  algebraMap (MvPolynomial (Fin n) K) (EdgeFraction K n) (X i)

private theorem edgeVariable_ne_zero {n : ℕ} (i : Fin n) : edgeVariable K i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin n) K) (EdgeFraction K n))).mpr (X_ne_zero i)

private theorem principal_rank_le {X Y : Type*} [Fintype X] [Fintype Y]
    (A : Matrix X X K) (f : Y → X) : (A.submatrix f f).rank ≤ A.rank := by
  let B := A.submatrix f (Equiv.refl X)
  have hB : B.rank ≤ A.rank := Matrix.rank_submatrix_le f (Equiv.refl X) A
  have h := Matrix.rank_submatrix_le f (Equiv.refl Y) B.transpose
  change (A.submatrix f f).transpose.rank ≤ B.transpose.rank at h
  rw [Matrix.rank_transpose, Matrix.rank_transpose] at h
  exact h.trans hB

private theorem rank_ge_of_minor {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : Matrix X X K) (f : Y → X) (h : (A.submatrix f f).det ≠ 0) : Fintype.card Y ≤ A.rank := by
  have hUnit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  exact (Matrix.rank_of_isUnit _ hUnit).symm.trans_le (principal_rank_le A f)

/-- The six weights of the complete bipartite graph with two left vertices and three right vertices. -/
def twoByThreeMatrix (a b c d e f : K) : Matrix (Fin 5) (Fin 5) K :=
  !![0, 0, a, b, c; 0, 0, d, e, f; -a, -d, 0, 0, 0; -b, -e, 0, 0, 0; -c, -f, 0, 0, 0]

theorem two_by_three_rank_le (a b c d e f : K) : (twoByThreeMatrix a b c d e f).rank ≤ 4 := by
  let A : Matrix (Fin 5) (Fin 4) K := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -a, -d; 0, 0, -b, -e; 0, 0, -c, -f]
  let B : Matrix (Fin 4) (Fin 5) K := !![0, 0, a, b, c; 0, 0, d, e, f; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0]
  have h : twoByThreeMatrix a b c d e f = A * B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoByThreeMatrix, A, B, Matrix.mul_apply, Fin.sum_univ_succ]
  rw [h]
  exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_width A)

private def selectedCorners : Fin 4 → Fin 5 := ![0, 2, 3, 1]

private theorem two_by_three_minor (a b c d e f : K) :
    ((twoByThreeMatrix a b c d e f).submatrix selectedCorners selectedCorners).det = (b * d - a * e) ^ 2 := by
  have h : (twoByThreeMatrix a b c d e f).submatrix selectedCorners selectedCorners = fourCycleMatrix a (-e) b (-d) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twoByThreeMatrix, selectedCorners, fourCycleMatrix, Matrix.submatrix_apply]
  rw [h, four_cycle_det]
  ring

theorem two_by_three_rank_of_minor (a b c d e f : K) (h : b * d - a * e ≠ 0) :
    (twoByThreeMatrix a b c d e f).rank = 4 := by
  refine le_antisymm (two_by_three_rank_le a b c d e f) ?_
  have hLower := rank_ge_of_minor (twoByThreeMatrix a b c d e f) selectedCorners
    (by rw [two_by_three_minor]; exact pow_ne_zero _ h)
  simpa using hLower

noncomputable def symbolicTwoByThree (K : Type*) [Field K] : Matrix (Fin 5) (Fin 5) (EdgeFraction K 6) :=
  twoByThreeMatrix (edgeVariable K 0) (edgeVariable K 1) (edgeVariable K 2)
    (edgeVariable K 3) (edgeVariable K 4) (edgeVariable K 5)

/-- Exercise 19.3, the symbolic rank is four over the rational function field.

Math Workspace anchor: h-2125b5457cc7767f -/
theorem symbolic_bipartite_rank : (symbolicTwoByThree K).rank = 4 := by
  apply two_by_three_rank_of_minor
  have hP : (X 1 * X 3 - X 0 * X 4 : MvPolynomial (Fin 6) K) ≠ 0 := by
    intro h
    let f : Fin 6 → K := ![1, 0, 0, 0, 1, 0]
    have he := congrArg (MvPolynomial.eval f) h
    have h3 : f 3 = 0 := rfl
    have h4 : f 4 = 1 := rfl
    simp only [map_sub, map_mul, map_zero, eval_X, show f 0 = 1 by rfl, show f 1 = 0 by rfl,
      h3, h4, zero_mul, one_mul, zero_sub, neg_eq_zero, one_ne_zero] at he
  have h := (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin 6) K) (EdgeFraction K 6))).mpr hP
  simpa only [map_mul, map_sub, edgeVariable] using h

private def singleEdgeCorners : Fin 2 → Fin 5 := ![0, 2]

theorem all_ones_bipartite_rank : (twoByThreeMatrix (1 : K) 1 1 1 1 1).rank = 2 := by
  let A := twoByThreeMatrix (1 : K) 1 1 1 1 1
  let B : Matrix (Fin 5) (Fin 2) K := !![1, 0; 1, 0; 0, -1; 0, -1; 0, -1]
  let C : Matrix (Fin 2) (Fin 5) K := !![0, 0, 1, 1, 1; 1, 1, 0, 0, 0]
  have h : A = B * C := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, C, twoByThreeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  have hu : A.rank ≤ 2 := h ▸ (Matrix.rank_mul_le_left B C).trans (Matrix.rank_le_width B)
  have hMinor : A.submatrix singleEdgeCorners singleEdgeCorners = !![0, 1; -1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hl := rank_ge_of_minor A singleEdgeCorners (by rw [hMinor]; simp)
  exact le_antisymm hu (by simpa using hl)

theorem zero_one_bipartite_rank : (twoByThreeMatrix (1 : K) 0 1 0 1 1).rank = 4 :=
  two_by_three_rank_of_minor _ _ _ _ _ _ (by simp)

theorem two_by_three_matching_number :
    TutteDeficiency.GallaiEdmonds.matchingNumber (completeBipartiteGraph (Fin 2) (Fin 3)) = 2 := by
  simp [TutteDeficiency.GallaiEdmonds.matchingNumber, TutteDeficiency.CompleteBipartite.deficiency_complete_bipartite]

/-- The symbolic pattern of the path on five ordered vertices. -/
def pathMatrix (a b c d : K) : Matrix (Fin 5) (Fin 5) K :=
  !![0, a, 0, 0, 0; -a, 0, b, 0, 0; 0, -b, 0, c, 0; 0, 0, -c, 0, d; 0, 0, 0, -d, 0]

private def orderPathSides : Fin 5 → Fin 5 := ![1, 3, 0, 2, 4]

private noncomputable def pathSideEquiv : Fin 5 ≃ Fin 5 :=
  Equiv.ofBijective orderPathSides ⟨(by decide : ∀ a b, orderPathSides a = orderPathSides b → a = b),
    (by decide : ∀ a, ∃ b, orderPathSides b = a)⟩

theorem path_rank_le (a b c d : K) : (pathMatrix a b c d).rank ≤ 4 := by
  have h : (pathMatrix a b c d).submatrix pathSideEquiv pathSideEquiv = twoByThreeMatrix (-a) b 0 0 (-c) d := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pathMatrix, twoByThreeMatrix, pathSideEquiv, orderPathSides, Matrix.submatrix_apply]
  rw [← Matrix.rank_submatrix (pathMatrix a b c d) pathSideEquiv pathSideEquiv, h]
  exact two_by_three_rank_le _ _ _ _ _ _

theorem path_deleted_determinant (a b c d : K) (v : Fin 5) :
    ((pathMatrix a b c d).submatrix v.succAbove v.succAbove).det = ![(b * d) ^ 2, 0, (a * d) ^ 2, 0, (a * c) ^ 2] v := by
  fin_cases v <;> rw [Matrix.det_succ_row_zero] <;>
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, pathMatrix, Fin.succAbove] <;> ring

noncomputable def symbolicPath (K : Type*) [Field K] : Matrix (Fin 5) (Fin 5) (EdgeFraction K 4) :=
  pathMatrix (edgeVariable K 0) (edgeVariable K 1) (edgeVariable K 2) (edgeVariable K 3)

theorem symbolic_path_minor_ne_zero (v : Fin 5) :
    (((symbolicPath K).submatrix v.succAbove v.succAbove).det ≠ 0) ↔ v = 0 ∨ v = 2 ∨ v = 4 := by
  unfold symbolicPath
  rw [path_deleted_determinant]
  fin_cases v <;> simp [edgeVariable_ne_zero]

/-- Exercise 19.2, the symbolic five-vertex path has rank four.

Math Workspace anchor: h-5d5a1dd951b3da9d -/
theorem symbolic_path_rank : (symbolicPath K).rank = 4 := by
  refine le_antisymm (path_rank_le _ _ _ _) ?_
  have h := rank_ge_of_minor (symbolicPath K) (0 : Fin 5).succAbove ((symbolic_path_minor_ne_zero 0).mpr (Or.inl rfl))
  simpa using h

theorem symbolic_path_minor_iff_two_path_lengths (v : Fin 5) :
    (((symbolicPath K).submatrix v.succAbove v.succAbove).det ≠ 0) ↔ v.val / 2 + (4 - v.val) / 2 = 2 := by
  rw [symbolic_path_minor_ne_zero]
  exact (by decide : ∀ u : Fin 5, (u = 0 ∨ u = 2 ∨ u = 4) ↔ u.val / 2 + (4 - u.val) / 2 = 2) v

end MathLibrary.NetworkFlow.TutteMatrix.SmallRanks
