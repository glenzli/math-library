import MathLibrary.NetworkFlow.OddCutMatching
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

open scoped BigOperators

namespace MathLibrary.NetworkFlow.OddCutMatching.DoubledPathExample

/-- The two path copies followed by the three bridges, oriented only for indexing. -/
def graph : Network (Fin 6) (Fin 7) where
  tail := ![0, 1, 3, 4, 0, 1, 2]
  head := ![1, 2, 4, 5, 3, 4, 5]

def liftWeight (a b : ℝ) : Fin 7 → ℝ := ![a, b, a, b, 1 - a, 1 - a - b, 1 - b]

def useFirstEdges : Fin 7 → ℝ := ![1, 0, 1, 0, 0, 0, 1]
def useSecondEdges : Fin 7 → ℝ := ![0, 1, 0, 1, 1, 0, 0]
def useBridges : Fin 7 → ℝ := ![0, 0, 0, 0, 1, 1, 1]

theorem first_edges_perfect : IsPerfectVector graph useFirstEdges := by
  constructor
  · intro e
    fin_cases e <;> norm_num [useFirstEdges]
  · intro v
    fin_cases v <;> norm_num [incidenceWeight, Network.outflow, Network.inflow, graph, useFirstEdges,
      Fin.sum_univ_succ] <;> simp (config := {decide := true})

theorem second_edges_perfect : IsPerfectVector graph useSecondEdges := by
  constructor
  · intro e
    fin_cases e <;> norm_num [useSecondEdges]
  · intro v
    fin_cases v <;> norm_num [incidenceWeight, Network.outflow, Network.inflow, graph, useSecondEdges,
      Fin.sum_univ_succ] <;> simp (config := {decide := true})

theorem bridges_perfect : IsPerfectVector graph useBridges := by
  constructor
  · intro e
    fin_cases e <;> norm_num [useBridges]
  · intro v
    fin_cases v <;> norm_num [incidenceWeight, Network.outflow, Network.inflow, graph, useBridges,
      Fin.sum_univ_succ] <;> simp (config := {decide := true})

/-- Exercise 16.2, the doubled path has the three explicit perfect matching terms in the answer.

Math Workspace anchor: h-2bdd09a4645ed44d -/
theorem doubled_path_decomposition {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1) :
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ 1 - a - b ∧ a + b + (1 - a - b) = 1 ∧
      IsPerfectVector graph useFirstEdges ∧ IsPerfectVector graph useSecondEdges ∧ IsPerfectVector graph useBridges ∧
      liftWeight a b = a • useFirstEdges + b • useSecondEdges + (1 - a - b) • useBridges := by
  refine ⟨ha, hb, by linarith, by ring, first_edges_perfect, second_edges_perfect, bridges_perfect, ?_⟩
  funext e
  fin_cases e <;> norm_num [liftWeight, useFirstEdges, useSecondEdges, useBridges, Pi.add_apply, Pi.smul_apply]
  ring

end MathLibrary.NetworkFlow.OddCutMatching.DoubledPathExample

namespace MathLibrary.NetworkFlow.OddCutMatching.CompleteFourExample

/-- Edge coordinates are `12,13,14,23,24,34`. -/
def graph : Network (Fin 4) (Fin 6) where
  tail := ![0, 0, 0, 1, 1, 2]
  head := ![1, 2, 3, 2, 3, 3]

def match12 : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 1]
def match13 : Fin 6 → ℝ := ![0, 1, 0, 0, 1, 0]
def match14 : Fin 6 → ℝ := ![0, 0, 1, 1, 0, 0]

private theorem matching_vectors_perfect :
    IsPerfectVector graph match12 ∧ IsPerfectVector graph match13 ∧ IsPerfectVector graph match14 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals intro i
  all_goals fin_cases i <;> norm_num [incidenceWeight, Network.outflow, Network.inflow, graph, match12, match13, match14,
    Fin.sum_univ_succ] <;> simp (config := {decide := true})

private theorem opposite_and_sum {x : Fin 6 → ℝ} (hx : ∀ v, incidenceWeight graph x v = 1) :
    x 0 = x 5 ∧ x 1 = x 4 ∧ x 2 = x 3 ∧ x 0 + x 1 + x 2 = 1 := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have h3 := hx 3
  norm_num [incidenceWeight, Network.outflow, Network.inflow, graph, Fin.sum_univ_succ] at h0 h1 h2 h3
  simp (config := {decide := true}) at h0 h1 h2 h3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- All opposite pairs agree, and the incident weights at vertex 1 are the convex coefficients. -/
theorem complete_four_decomposition {x : Fin 6 → ℝ} (hx : ∀ v, incidenceWeight graph x v = 1)
    (hn : ∀ e, 0 ≤ x e) :
    x 0 = x 5 ∧ x 1 = x 4 ∧ x 2 = x 3 ∧ x 0 + x 1 + x 2 = 1 ∧
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧
      x = x 0 • match12 + x 1 • match13 + x 2 • match14 := by
  obtain ⟨h05, h14, h23, hsum⟩ := opposite_and_sum hx
  refine ⟨h05, h14, h23, hsum, hn 0, hn 1, hn 2, ?_⟩
  funext e
  fin_cases e <;> norm_num [match12, match13, match14, Pi.add_apply, Pi.smul_apply] <;>
    first | rfl | exact h05.symm | exact h14.symm | exact h23.symm

theorem complete_four_odd_cuts_of_degrees {x : Fin 6 → ℝ} (hx : ∀ v, incidenceWeight graph x v = 1)
    (S : Finset (Fin 4)) (ho : Odd S.card) : cutWeight graph x S = 1 := by
  have hloop : ∀ e, graph.tail e ≠ graph.head e := by
    intro e
    fin_cases e <;> decide
  have hsingle (v : Fin 4) : cutWeight graph x {v} = 1 :=
    (incidenceWeight_eq_singleton_cutWeight graph hloop x v).symm.trans (hx v)
  have hsize := Finset.card_le_univ S
  rw [Fintype.card_fin] at hsize
  rw [Nat.odd_iff] at ho
  have hcases : S.card = 1 ∨ S.card = 3 := by omega
  rcases hcases with h | h
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
    exact hsingle v
  · have hcompl : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, h]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcompl
    have he : crossingEdges graph Sᶜ = crossingEdges graph S := by
      ext e
      by_cases ht : graph.tail e ∈ S <;> by_cases hh : graph.head e ∈ S <;> simp [crossingEdges, ht, hh]
    have hCut := hsingle v
    rw [← hv, cutWeight, he] at hCut
    exact hCut

private theorem perfect_classification {x : Fin 6 → ℝ} (hx : IsPerfectVector graph x) :
    x = match12 ∨ x = match13 ∨ x = match14 := by
  have hn (e : Fin 6) : 0 ≤ x e := by
    rcases hx.1 e with h | h <;> simp [h]
  obtain ⟨_, _, _, hsum, _, _, _, h⟩ := complete_four_decomposition hx.2 hn
  rcases hx.1 0 with h0 | h0
  · rcases hx.1 1 with h1 | h1
    · have h2 : x 2 = 1 := by linarith
      exact Or.inr (Or.inr (funext fun e => by
        simpa [Pi.add_apply, Pi.smul_apply, h0, h1, h2] using congrFun h e))
    · have h2 : x 2 = 0 := by linarith
      exact Or.inr (Or.inl (funext fun e => by
        simpa [Pi.add_apply, Pi.smul_apply, h0, h1, h2] using congrFun h e))
  · have h1 : x 1 = 0 := by linarith [hn 1, hn 2]
    have h2 : x 2 = 0 := by linarith [hn 1, hn 2]
    exact Or.inl (funext fun e => by simpa [Pi.add_apply, Pi.smul_apply, h0, h1, h2] using congrFun h e)

private noncomputable def value (w x : Fin 6 → ℝ) : ℝ := ∑ e, w e * x e

private theorem value_matchings (w : Fin 6 → ℝ) :
    value w match12 = w 0 + w 5 ∧ value w match13 = w 1 + w 4 ∧ value w match14 = w 2 + w 3 := by
  constructor
  · simp [value, match12, Fin.sum_univ_succ]
  · constructor
    · simp [value, match13, Fin.sum_univ_succ]
    · simp [value, match14, Fin.sum_univ_succ]

/-- Exercise 16.5, the maximum perfect matching weight for arbitrary real edge weights.

Math Workspace anchor: h-2d07f9a6578e886e -/
theorem complete_four_maximum_weight (w : Fin 6 → ℝ) :
    IsGreatest {z : ℝ | ∃ x : Fin 6 → ℝ, IsPerfectVector graph x ∧ z = ∑ e, w e * x e}
      (max (w 0 + w 5) (max (w 1 + w 4) (w 2 + w 3))) := by
  obtain ⟨h12, h13, h14⟩ := value_matchings w
  obtain ⟨p12, p13, p14⟩ := matching_vectors_perfect
  refine ⟨?_, ?_⟩
  · rcases max_choice (w 0 + w 5) (max (w 1 + w 4) (w 2 + w 3)) with h | h
    · exact ⟨match12, p12, h.trans h12.symm⟩
    · rcases max_choice (w 1 + w 4) (w 2 + w 3) with h' | h'
      · exact ⟨match13, p13, h.trans (h'.trans h13.symm)⟩
      · exact ⟨match14, p14, h.trans (h'.trans h14.symm)⟩
  · rintro z ⟨x, hx, rfl⟩
    change value w x ≤ _
    rcases perfect_classification hx with rfl | rfl | rfl
    · rw [h12]; exact le_max_left _ _
    · rw [h13]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [h14]; exact (le_max_right _ _).trans (le_max_right _ _)

end MathLibrary.NetworkFlow.OddCutMatching.CompleteFourExample
