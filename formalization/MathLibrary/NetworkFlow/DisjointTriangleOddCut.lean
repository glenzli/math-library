import MathLibrary.NetworkFlow.OddCutMatching

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.NetworkFlow.OddCutMatching.DisjointTriangleExample

/-- The two disjoint triangles on `{0, 1, 2}` and `{3, 4, 5}`, with their six edges indexed once. -/
def graph : Network (Fin 6) (Fin 6) where
  tail := ![0, 0, 1, 3, 3, 4]
  head := ![1, 2, 2, 4, 5, 5]

noncomputable def halfWeight (_ : Fin 6) : ℝ := 1 / 2

private theorem loopless (e : Fin 6) : graph.tail e ≠ graph.head e := by
  fin_cases e <;> decide

theorem degree_one (v : Fin 6) : incidenceWeight graph halfWeight v = 1 := by
  fin_cases v <;> norm_num [incidenceWeight, Network.outflow, Network.inflow, graph, halfWeight,
    Fin.sum_univ_succ] <;> simp (config := {decide := true}) <;> norm_num

private theorem cut_complement (x : Fin 6 → ℝ) (S : Finset (Fin 6)) :
    cutWeight graph x Sᶜ = cutWeight graph x S := by
  have h : crossingEdges graph Sᶜ = crossingEdges graph S := by
    ext e
    by_cases ht : graph.tail e ∈ S <;> by_cases hh : graph.head e ∈ S <;> simp [crossingEdges, ht, hh]
  rw [cutWeight, cutWeight, h]

/-- Each of the six singleton and six complementary cuts has weight one. -/
theorem singleton_and_complement_cuts (v : Fin 6) :
    cutWeight graph halfWeight {v} = 1 ∧ cutWeight graph halfWeight ({v} : Finset (Fin 6))ᶜ = 1 := by
  have hv := (incidenceWeight_eq_singleton_cutWeight graph loopless halfWeight v).symm.trans (degree_one v)
  exact ⟨hv, (cut_complement _ _).trans hv⟩

theorem triangle_cuts_zero (x : Fin 6 → ℝ) :
    cutWeight graph x ({0, 1, 2} : Finset (Fin 6)) = 0 ∧
      cutWeight graph x ({3, 4, 5} : Finset (Fin 6)) = 0 := by
  have h₁ : crossingEdges graph ({0, 1, 2} : Finset (Fin 6)) = ∅ := by
    ext e
    fin_cases e <;> decide
  have h₂ : crossingEdges graph ({3, 4, 5} : Finset (Fin 6)) = ∅ := by
    ext e
    fin_cases e <;> decide
  constructor <;> simp [cutWeight, h₁, h₂]

/-- Exercise 16.4, cardinality three is the smallest size of a violated odd cut.

Math Workspace anchor: h-909b51776c59433d -/
theorem smallest_violated_odd_cut :
    IsLeast {n : ℕ | ∃ S : Finset (Fin 6), S.card = n ∧ Odd S.card ∧ cutWeight graph halfWeight S < 1} 3 := by
  refine ⟨⟨{0, 1, 2}, by decide, by decide, ?_⟩, ?_⟩
  · rw [(triangle_cuts_zero halfWeight).1]
    norm_num
  · rintro n ⟨S, rfl, hOdd, hCut⟩
    by_contra! hSmall
    rw [Nat.odd_iff] at hOdd
    have hCard : S.card = 1 := by omega
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hCard
    rw [(singleton_and_complement_cuts v).1] at hCut
    exact (lt_irrefl 1) hCut

theorem halfWeight_degree_feasible :
    (∀ e, 0 ≤ halfWeight e) ∧ (∀ v, incidenceWeight graph halfWeight v = 1) ∧
      halfWeight ∉ PerfectRelaxation graph := by
  refine ⟨fun _ => by norm_num [halfWeight], degree_one, ?_⟩
  intro h
  have hCut := h.2.2 ({0, 1, 2} : Finset (Fin 6)) (by decide)
  rw [(triangle_cuts_zero halfWeight).1] at hCut
  norm_num at hCut

theorem no_perfect_matching : ¬ ∃ x, IsPerfectVector graph x := by
  rintro ⟨x, hx⟩
  have h := odd_cut_weight_of_perfectVector graph hx ({0, 1, 2} : Finset (Fin 6)) (by decide)
  rw [(triangle_cuts_zero x).1] at h
  norm_num at h

end MathLibrary.NetworkFlow.OddCutMatching.DisjointTriangleExample
