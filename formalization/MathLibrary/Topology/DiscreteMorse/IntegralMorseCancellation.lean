import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# Integral Morse cancellation on three generators in each degree

The two coordinate orders are `(p₁, p₂, a)` in degree one and `(q₁, q₂, b)`
in degree zero. The path calculation uses the nonzero entries of the same
differential, with the two matched arrows reversed and signed.
-/

namespace MathLibrary.Topology.DiscreteMorse.IntegralCancellation

open CategoryTheory
open scoped BigOperators Matrix

abbrev Chains := Fin 3 → ℤ

def p₁ : Chains := ![1, 0, 0]
def p₂ : Chains := ![0, 1, 0]
def a : Chains := ![0, 0, 1]
def q₁ : Chains := ![1, 0, 0]
def q₂ : Chains := ![0, 1, 0]
def b : Chains := ![0, 0, 1]

/-- Matrix of the integral differential with columns `p₁, p₂, a` and rows `q₁, q₂, b`. -/
def boundary_matrix : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 1; 2, -1, 0; 1, 3, 1]

/-- Integral differential from degree one to degree zero. -/
def boundary : Chains →ₗ[ℤ] Chains := boundary_matrix.mulVecLin

private def chain_group : ℕ → ModuleCat ℤ
  | 0 | 1 => ModuleCat.of ℤ Chains
  | _ + 2 => ModuleCat.of ℤ (Fin 0 → ℤ)

private def differential : (n : ℕ) → chain_group (n + 1) ⟶ chain_group n
  | 0 => ModuleCat.ofHom boundary
  | _ + 1 => 0

/-- The actual two-degree ordinary integral chain complex.

Math Workspace anchor: h-2fc83e68ff7e1b33 -/
def integral_complex : ChainComplex (ModuleCat ℤ) ℕ :=
  ChainComplex.of chain_group differential (by
    intro n
    cases n <;> simp [differential])

/-- All three columns of the differential in the given bases.

Math Workspace anchor: h-2fc83e68ff7e1b33 -/
theorem boundary_on_generators :
    boundary p₁ = q₁ + (2 : ℤ) • q₂ + b ∧
    boundary p₂ = -q₂ + (3 : ℤ) • b ∧
    boundary a = q₁ + b := by
  decide

theorem integral_complex_d :
    (integral_complex.d 1 0 : ModuleCat.of ℤ Chains ⟶ ModuleCat.of ℤ Chains) =
      ModuleCat.ofHom boundary :=
  ChainComplex.of_d chain_group differential _ 0

/-- The `q₁,q₂` coordinates in degree zero. -/
def q_coordinates (v : Chains) : Fin 2 → ℤ := v ∘ Fin.castSucc

/-- The chain supported on `p₁,p₂` with the given coefficients. -/
def p_chain (v : Fin 2 → ℤ) : Chains := ![v 0, v 1, 0]

/-- The paired block, extracted from the actual differential. -/
def paired_block : Matrix (Fin 2) (Fin 2) ℤ :=
  boundary_matrix.submatrix Fin.castSucc Fin.castSucc

theorem paired_block_entries : paired_block = !![1, 0; 2, -1] := by
  decide

/-- The explicit candidate for the inverse of the paired block. -/
def paired_inverse : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 2, -1]

/-- The paired block is its own two-sided inverse over the integers.

Math Workspace anchor: h-2fc83e68ff7e1b33 -/
theorem paired_inverse_eq_and_mul :
    paired_inverse = paired_block ∧
    paired_block * paired_inverse = 1 ∧ paired_inverse * paired_block = 1 := by
  decide

theorem boundary_p_chain_q_coordinates (v : Fin 2 → ℤ) :
    q_coordinates (boundary (p_chain v)) = paired_block *ᵥ v := by
  ext i
  fin_cases i <;>
    simp [q_coordinates, boundary, p_chain, paired_block, boundary_matrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ, mul_comm]

/-- The integer correction produced by applying the inverse to the paired rows of `da`. -/
def cancellation_chain : Chains :=
  p_chain (paired_inverse *ᵥ q_coordinates (boundary a))

/-- The actual residual chain obtained by subtracting the correcting boundary. -/
def morse_boundary_a : Chains := boundary a - boundary cancellation_chain

theorem cancellation_chain_unique (v : Fin 2 → ℤ)
    (h : q_coordinates (boundary (p_chain v)) = q_coordinates (boundary a)) :
    p_chain v = cancellation_chain := by
  rw [boundary_p_chain_q_coordinates] at h
  unfold cancellation_chain
  rw [← h, Matrix.mulVec_mulVec, paired_inverse_eq_and_mul.2.2, Matrix.one_mulVec]

/-- The correction is `p₁ + 2p₂`, cancels both paired rows and leaves `-6b`.

Math Workspace anchor: h-2fc83e68ff7e1b33 -/
theorem integral_cancellation :
    q_coordinates (boundary a) = ![1, 0] ∧
    cancellation_chain = p₁ + (2 : ℤ) • p₂ ∧
    q_coordinates (boundary cancellation_chain) = q_coordinates (boundary a) ∧
    morse_boundary_a = (-6 : ℤ) • b := by
  decide

/-- The vertices of the oriented, matched differential graph. -/
inductive Vertex
  | a | q₁ | p₁ | q₂ | p₂ | b
  deriving DecidableEq

/-- All unmatched downward entries are retained, including possible zero entries.
The reversed arrows have weight minus the matched unit's inverse.
The matched units are ±1, so each is its own inverse. -/
def gradient_weight : Vertex → Vertex → ℤ
  | .a, .q₁ => boundary_matrix 0 2
  | .a, .q₂ => boundary_matrix 1 2
  | .a, .b => boundary_matrix 2 2
  | .p₁, .q₂ => boundary_matrix 1 0
  | .p₁, .b => boundary_matrix 2 0
  | .p₂, .q₁ => boundary_matrix 0 1
  | .p₂, .b => boundary_matrix 2 1
  | .q₁, .p₁ => -boundary_matrix 0 0
  | .q₂, .p₂ => -boundary_matrix 1 1
  | _, _ => 0

theorem reversed_edge_signs :
    gradient_weight .q₁ .p₁ = -1 ∧ gradient_weight .q₂ .p₂ = 1 ∧
    gradient_weight .q₁ .p₁ * boundary_matrix 0 0 = -1 ∧
    gradient_weight .q₂ .p₂ * boundary_matrix 1 1 = -1 := by
  decide

/-- A strict order extended by every nonzero edge in this graph. -/
def vertex_rank : Vertex → ℕ
  | .a => 0
  | .q₁ => 1
  | .p₁ => 2
  | .q₂ => 3
  | .p₂ => 4
  | .b => 5

theorem gradient_rank_strict (u v : Vertex) :
    gradient_weight u v ≠ 0 → vertex_rank u < vertex_rank v := by
  cases u <;> cases v <;> decide

/-- No nonempty directed path returns to its starting vertex. -/
theorem gradient_no_cycle (u : Vertex) :
    ¬ Relation.TransGen (fun s t => gradient_weight s t ≠ 0) u u := by
  have rank_increases {s t : Vertex}
      (path : Relation.TransGen (fun x y => gradient_weight x y ≠ 0) s t) :
      vertex_rank s < vertex_rank t := by
    induction path with
    | single edge => exact gradient_rank_strict _ _ edge
    | tail _ edge ih => exact lt_trans ih (gradient_rank_strict _ _ edge)
  exact fun path => (lt_irrefl _) (rank_increases path)

/-- A directed route to `b`. The list records each vertex after the initial vertex. -/
inductive GradientRoute : Vertex → List Vertex → Prop
  | finish : GradientRoute .b []
  | step {u v tail} (edge : gradient_weight u v ≠ 0) (rest : GradientRoute v tail) :
      GradientRoute u (v :: tail)

private theorem gradient_route_nil (u : Vertex) : GradientRoute u [] ↔ u = .b := by
  constructor
  · intro path
    cases path
    rfl
  · rintro rfl
    exact .finish

private theorem gradient_route_cons (u v : Vertex) (tail : List Vertex) :
    GradientRoute u (v :: tail) ↔ gradient_weight u v ≠ 0 ∧ GradientRoute v tail := by
  constructor
  · intro path
    cases path with
    | step edge rest => exact ⟨edge, rest⟩
  · rintro ⟨edge, rest⟩
    exact .step edge rest

private def successors : Vertex → List Vertex
  | .a => [.q₁, .b]
  | .q₁ => [.p₁]
  | .p₁ => [.q₂, .b]
  | .q₂ => [.p₂]
  | .p₂ => [.b]
  | .b => []

private theorem gradient_edge_iff (u v : Vertex) :
    gradient_weight u v ≠ 0 ↔ v ∈ successors u := by
  cases u <;> cases v <;> decide

/-- Explicit finite enumeration, with `gradient_routes_complete` checking all starts. -/
def routes_to_b : Vertex → Finset (List Vertex)
  | .a => { [.b], [.q₁, .p₁, .b], [.q₁, .p₁, .q₂, .p₂, .b] }
  | .q₁ => { [.p₁, .b], [.p₁, .q₂, .p₂, .b] }
  | .p₁ => { [.b], [.q₂, .p₂, .b] }
  | .q₂ => { [.p₂, .b] }
  | .p₂ => { [.b] }
  | .b => { [] }

/-- The finite lists describe exactly all paths of nonzero weight, with no length cutoff.

Math Workspace anchor: h-2fc83e68ff7e1b33 -/
theorem gradient_routes_complete (u : Vertex) (tail : List Vertex) :
    GradientRoute u tail ↔ tail ∈ routes_to_b u := by
  induction tail generalizing u with
  | nil =>
      rw [gradient_route_nil]
      cases u <;> simp [routes_to_b]
  | cons v tail ih =>
      rw [gradient_route_cons, gradient_edge_iff, ih]
      cases u <;> cases v <;> simp [successors, routes_to_b]

/-- Product of the edge weights along the specified list. -/
def route_weight : Vertex → List Vertex → ℤ
  | _, [] => 1
  | u, v :: tail => gradient_weight u v * route_weight v tail

/-- The three actual contributions are 1, −1, and −6.

Math Workspace anchor: h-2fc83e68ff7e1b33 -/
theorem critical_route_weights :
    route_weight .a [.b] = 1 ∧
    route_weight .a [.q₁, .p₁, .b] = -1 ∧
    route_weight .a [.q₁, .p₁, .q₂, .p₂, .b] = -6 := by
  decide

/-- Sum of the weights of all the contributing routes. -/
def morse_route_sum : ℤ := ∑ tail ∈ routes_to_b .a, route_weight .a tail

/-- The exhaustive route sum equals the coefficient from integer matrix elimination.

Math Workspace anchor: h-2fc83e68ff7e1b33 -/
theorem path_cancellation :
    morse_route_sum = -6 ∧ morse_boundary_a = morse_route_sum • b := by
  decide

end MathLibrary.Topology.DiscreteMorse.IntegralCancellation
