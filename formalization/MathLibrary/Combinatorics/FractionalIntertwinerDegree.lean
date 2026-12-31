import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-! # Total degree as a fractional-isomorphism invariant -/

set_option autoImplicit false
set_option warningAsError true

open Matrix SimpleGraph
open scoped BigOperators Matrix

namespace MathLibrary.Combinatorics.FractionalIntertwiner

section MatrixConditions

variable {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The four conditions in (114.1) on a real matrix from the right graph to the left.

Math Workspace anchor: h-e0071154be9a907f -/
def IsFractionalIsoMatrix (X : Matrix V W ℝ) : Prop :=
  (∀ u v, 0 ≤ X u v) ∧
    (X *ᵥ (fun _ : W => (1 : ℝ))) = (fun _ : V => 1) ∧
    (X.transpose *ᵥ (fun _ : V => (1 : ℝ))) = (fun _ : W => 1) ∧
    G.adjMatrix ℝ * X = X * H.adjMatrix ℝ

def FractionallyIsomorphic : Prop :=
  ∃ X : Matrix V W ℝ, IsFractionalIsoMatrix G H X

private theorem adj_mul_ones {U : Type*} [Fintype U] (K : SimpleGraph U)
    [DecidableRel K.Adj] :
    K.adjMatrix ℝ *ᵥ (fun _ : U => (1 : ℝ)) = fun u => (K.degree u : ℝ) := by
  funext u
  exact (SimpleGraph.adjMatrix_mulVec_const_apply (G := K) (a := (1 : ℝ)) (v := u)).trans
    (mul_one _)

/-- Multiplying the intertwining equation by the all-ones vector gives
the corresponding identity for the actual degree vectors.

Math Workspace anchor: h-e0071154be9a907f -/
theorem degree_vector_eq_mulVec (X : Matrix V W ℝ)
    (rows : X *ᵥ (fun _ : W => (1 : ℝ)) = fun _ : V => 1)
    (equation : G.adjMatrix ℝ * X = X * H.adjMatrix ℝ) :
    (fun u => (G.degree u : ℝ)) = X *ᵥ (fun v => (H.degree v : ℝ)) := by
  calc
    _ = G.adjMatrix ℝ *ᵥ (fun _ : V => (1 : ℝ)) := (adj_mul_ones G).symm
    _ = G.adjMatrix ℝ *ᵥ (X *ᵥ (fun _ : W => (1 : ℝ))) := by rw [rows]
    _ = (G.adjMatrix ℝ * X) *ᵥ (fun _ : W => (1 : ℝ)) := Matrix.mulVec_mulVec _ _ _
    _ = (X * H.adjMatrix ℝ) *ᵥ (fun _ : W => (1 : ℝ)) := by rw [equation]
    _ = X *ᵥ (H.adjMatrix ℝ *ᵥ (fun _ : W => (1 : ℝ))) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = _ := by rw [adj_mul_ones H]

omit [Fintype W] in
private theorem column_sum_of_ones (X : Matrix V W ℝ)
    (columns : X.transpose *ᵥ (fun _ : V => (1 : ℝ)) = fun _ : W => 1) (j : W) :
    ∑ i, X i j = 1 := by
  have h := congrFun columns j
  simpa only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_one] using h

/-- Row sums, column sums, and the adjacency interchange equation force
equal total degree.

Math Workspace anchor: h-e0071154be9a907f -/
theorem total_degree_eq_of_intertwining (X : Matrix V W ℝ)
    (rows : X *ᵥ (fun _ : W => (1 : ℝ)) = fun _ : V => 1)
    (columns : X.transpose *ᵥ (fun _ : V => (1 : ℝ)) = fun _ : W => 1)
    (equation : G.adjMatrix ℝ * X = X * H.adjMatrix ℝ) :
    (∑ u : V, (G.degree u : ℝ)) = ∑ v : W, (H.degree v : ℝ) := by
  calc
    _ = ∑ u : V, (X *ᵥ (fun v => (H.degree v : ℝ))) u :=
      congrArg (fun d : V → ℝ => ∑ i, d i) (degree_vector_eq_mulVec G H X rows equation)
    _ = ∑ u : V, ∑ v : W, X u v * (H.degree v : ℝ) := rfl
    _ = ∑ v : W, (∑ u : V, X u v) * (H.degree v : ℝ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact (Finset.sum_mul _ _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [column_sum_of_ones X columns j, one_mul]

end MatrixConditions

section ThreeVertices

local instance path_three_adj_decidable : DecidableRel (pathGraph 3).Adj :=
  fun u v => decidable_of_iff (u.val + 1 = v.val ∨ v.val + 1 = u.val) pathGraph_adj.symm

private theorem path_three_degree_eq_filter (v : Fin 3) :
    (pathGraph 3).degree v =
      ((Finset.univ : Finset (Fin 3)).filter (fun w => (pathGraph 3).Adj v w)).card :=
  congrArg Finset.card ((pathGraph 3).neighborFinset_eq_filter (v := v))

/-- The actual three-vertex path has total degree four.

Math Workspace anchor: h-e0071154be9a907f -/
theorem path_three_total_degree : (∑ v : Fin 3, ((pathGraph 3).degree v : ℝ)) = 4 := by
  have h : (∑ v : Fin 3, (pathGraph 3).degree v) = 4 := by
    simp only [path_three_degree_eq_filter]
    decide
  exact_mod_cast h

/-- The actual three-cycle has total degree six.

Math Workspace anchor: h-e0071154be9a907f -/
theorem cycle_three_total_degree : (∑ v : Fin 3, ((cycleGraph 3).degree v : ℝ)) = 6 := by
  have h (v : Fin 3) : (cycleGraph 3).degree v = 2 :=
    cycleGraph_degree_three_le (n := 0) (v := v)
  norm_num [h, nsmul_eq_mul]

/-- The path and triangle cannot satisfy (114.1).

Math Workspace anchor: h-e0071154be9a907f -/
theorem path_three_not_fractionally_isomorphic_cycle_three :
    ¬FractionallyIsomorphic (pathGraph 3) (cycleGraph 3) := by
  rintro ⟨X, _, rows, columns, equation⟩
  have h := total_degree_eq_of_intertwining (pathGraph 3) (cycleGraph 3) X rows columns equation
  rw [path_three_total_degree, cycle_three_total_degree] at h
  norm_num at h

end ThreeVertices

end MathLibrary.Combinatorics.FractionalIntertwiner
