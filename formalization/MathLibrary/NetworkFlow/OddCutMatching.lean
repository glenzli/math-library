import MathLibrary.NetworkFlow.FiniteNetwork
import MathLibrary.NetworkFlow.TightCutCoupling
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.OddCutMatching

variable {V E : Type*} [Fintype E] [DecidableEq V] (G : Network V E)

/-- Undirected weighted degree, using an arbitrary indexing orientation for the edges. -/
def incidenceWeight (x : E → ℝ) (v : V) : ℝ := G.outflow x v + G.inflow x v

def internalEdges (S : Finset V) : Finset E := Finset.univ.filter fun e => G.tail e ∈ S ∧ G.head e ∈ S

def crossingEdges (S : Finset V) : Finset E := Finset.univ.filter fun e =>
  (G.tail e ∈ S ∧ G.head e ∉ S) ∨ (G.head e ∈ S ∧ G.tail e ∉ S)

def cutWeight (x : E → ℝ) (S : Finset V) : ℝ := ∑ e ∈ crossingEdges G S, x e

/-- Summed degrees count each internal edge twice and each crossing edge once. -/
theorem sum_incidenceWeight (x : E → ℝ) (S : Finset V) :
    (∑ v ∈ S, incidenceWeight G x v) = 2 * (∑ e ∈ internalEdges G S, x e) + cutWeight G x S := by
  unfold incidenceWeight Network.outflow Network.inflow cutWeight internalEdges crossingEdges
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := S), Finset.sum_comm (s := S)]
  simp only [Finset.sum_ite_eq, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : G.tail e ∈ S <;> by_cases hh : G.head e ∈ S <;> simp [ht, hh, two_mul]

/-- The zero-one incidence vectors with degree one everywhere. -/
def IsPerfectVector (x : E → ℝ) : Prop := (∀ e, x e = 0 ∨ x e = 1) ∧ ∀ v, incidenceWeight G x v = 1

/-- The odd-cut relaxation of perfect matching on a finite indexed undirected graph. -/
def PerfectRelaxation : Set (E → ℝ) := {x | (∀ e, 0 ≤ x e) ∧ (∀ v, incidenceWeight G x v = 1) ∧
  ∀ S : Finset V, Odd S.card → 1 ≤ cutWeight G x S}

/-- In the loopless setting of Definition (16.1), singleton cut weight equals weighted degree. -/
theorem incidenceWeight_eq_singleton_cutWeight (hloop : ∀ e, G.tail e ≠ G.head e)
    (x : E → ℝ) (v : V) : incidenceWeight G x v = cutWeight G x {v} := by
  simp only [incidenceWeight, Network.outflow, Network.inflow, cutWeight, crossingEdges, Finset.mem_singleton,
    Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : G.tail e = v <;> by_cases hh : G.head e = v
  · exact (hloop e (ht.trans hh.symm)).elim
  · simp [ht, hh]
  · simp [ht, hh]
  · simp [ht, hh]

/-- Equation (16.1) written using singleton cut weights for the degree constraints.

Math Workspace anchor: h-66fbc3629f07dd9c -/
theorem perfect_relaxation_eq_odd_and_singleton_cuts (hloop : ∀ e, G.tail e ≠ G.head e) :
    PerfectRelaxation G = {x | (∀ e, 0 ≤ x e) ∧ (∀ v, cutWeight G x {v} = 1) ∧
      ∀ S : Finset V, Odd S.card → 1 ≤ cutWeight G x S} := by
  ext x
  simp [PerfectRelaxation, incidenceWeight_eq_singleton_cutWeight G hloop]

omit [Fintype E] in
private theorem sum_eq_cast_card_of_one_or_zero {x : E → ℝ} (hx : ∀ e, x e = 0 ∨ x e = 1) (T : Finset E) :
    (∑ e ∈ T, x e) = ((T.filter (fun e => x e = 1)).card : ℝ) := by
  classical
  calc
    _ = ∑ e ∈ T, if x e = 1 then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      rcases hx e with h | h <;> simp [h]
    _ = _ := by rw [← Finset.sum_filter]; simp

/-- Every odd vertex set has an edge of a perfect matching on its boundary. -/
theorem odd_cut_weight_of_perfectVector {x : E → ℝ} (hx : IsPerfectVector G x)
    (S : Finset V) (hS : Odd S.card) : 1 ≤ cutWeight G x S := by
  classical
  have hsum := sum_incidenceWeight G x S
  simp only [hx.2, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  rw [cutWeight, sum_eq_cast_card_of_one_or_zero hx.1, sum_eq_cast_card_of_one_or_zero hx.1] at hsum
  have hnat : S.card = 2 * ((internalEdges G S).filter (fun e => x e = 1)).card +
      ((crossingEdges G S).filter (fun e => x e = 1)).card := by exact_mod_cast hsum
  obtain ⟨n, hn⟩ := hS
  have hc : 1 ≤ ((crossingEdges G S).filter (fun e => x e = 1)).card := by omega
  rw [cutWeight, sum_eq_cast_card_of_one_or_zero hx.1]
  exact_mod_cast hc

theorem perfectVector_mem_relaxation {x : E → ℝ} (hx : IsPerfectVector G x) : x ∈ PerfectRelaxation G := by
  refine ⟨fun e => ?_, hx.2, odd_cut_weight_of_perfectVector G hx⟩
  rcases hx.1 e with h | h <;> simp [h]

end MathLibrary.NetworkFlow.OddCutMatching
