import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card

namespace MathLibrary.Combinatorics.IntersectingFamilies

/-- The simple graph on the `r`-element subsets of `Ω` with disjointness as adjacency. -/
def disjointness_graph (Ω : Type*) (r : ℕ) (hr : 0 < r) :
    SimpleGraph {s : Finset Ω // s.card = r} where
  Adj A B := Disjoint A.val B.val
  symm := fun _ _ h ↦ h.symm
  loopless := ⟨fun A h ↦ by
    have hempty := (Finset.disjoint_self_iff_empty A.val).mp h
    have hzero : r = 0 := by rw [← A.property, hempty, Finset.card_empty]
    exact (Nat.ne_of_gt hr) hzero⟩

/-- The disjointness graph on positive-size subsets is connected when the ground set
has at least `2 * r + 1` elements. A one-element replacement admits a common
disjoint neighbor, and each replacement reduces the difference from the target. -/
theorem disjointness_graph_connected {Ω : Type*} [Fintype Ω] {r : ℕ}
    (hr : 0 < r) (hm : 2 * r + 1 ≤ Fintype.card Ω) :
    (disjointness_graph Ω r hr).Connected := by
  classical
  have hr_univ : r ≤ (Finset.univ : Finset Ω).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨vertex, _, hvertex⟩ := Finset.exists_subset_card_eq hr_univ
  refine { preconnected := ?_, nonempty := ⟨⟨vertex, hvertex⟩⟩ }
  have step (A B : {s : Finset Ω // s.card = r}) (hAB : (A.val ∪ B.val).card ≤ r + 1) :
      (disjointness_graph Ω r hr).Reachable A B := by
    have hroom : r ≤ (Finset.univ \ (A.val ∪ B.val)).card := by
      rw [Finset.card_univ_diff]
      omega
    obtain ⟨W, hW, hWr⟩ := Finset.exists_subset_card_eq hroom
    have hdisjoint : Disjoint (A.val ∪ B.val) W :=
      Finset.disjoint_of_subset_right hW Finset.disjoint_sdiff
    have hleft : (disjointness_graph Ω r hr).Adj A ⟨W, hWr⟩ :=
      Finset.disjoint_of_subset_left Finset.subset_union_left hdisjoint
    have hright : (disjointness_graph Ω r hr).Adj ⟨W, hWr⟩ B :=
      (Finset.disjoint_of_subset_left Finset.subset_union_right hdisjoint).symm
    exact hleft.reachable.trans hright.reachable
  intro A B
  generalize hdist : (A.val \ B.val).card = distance
  induction distance using Nat.strong_induction_on generalizing A with
  | h distance ih =>
    by_cases hAB : A.val ⊆ B.val
    · have heq : A = B := Subtype.ext <|
        Finset.eq_of_subset_of_card_le hAB (by rw [A.property, B.property])
      rw [heq]
    · have hBA : ¬ B.val ⊆ A.val := by
        intro h
        have heq := Finset.eq_of_subset_of_card_le h (by rw [A.property, B.property])
        exact hAB (by rw [heq])
      obtain ⟨a, haA, haB⟩ := Finset.not_subset.mp hAB
      obtain ⟨b, hbB, hbA⟩ := Finset.not_subset.mp hBA
      have hcard : (insert b (A.val.erase a)).card = r := by
        rw [Finset.card_insert_of_notMem (fun hb ↦ hbA (Finset.mem_of_mem_erase hb)),
          Finset.card_erase_of_mem haA, A.property]
        omega
      let A' : {s : Finset Ω // s.card = r} := ⟨insert b (A.val.erase a), hcard⟩
      have hunion : (A.val ∪ A'.val).card ≤ r + 1 := by
        have hsubset : A.val ∪ A'.val ⊆ insert b A.val := by
          apply Finset.union_subset (Finset.subset_insert _ _)
          intro x hx
          rcases Finset.mem_insert.mp hx with h | h
          · exact Finset.mem_insert.mpr (Or.inl h)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_of_mem_erase h))
        have hle := Finset.card_le_card hsubset
        rwa [Finset.card_insert_of_notMem hbA, A.property] at hle
      have hdiff : A'.val \ B.val = (A.val \ B.val).erase a := by
        ext x
        simp only [A', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hx, hxB⟩
          rcases hx with rfl | ⟨hxa, hxA⟩
          · exact (hxB hbB).elim
          · exact ⟨hxa, hxA, hxB⟩
        · rintro ⟨hxa, hxA, hxB⟩
          exact ⟨Or.inr ⟨hxa, hxA⟩, hxB⟩
      have hdecreases : (A'.val \ B.val).card < distance := by
        rw [hdiff, ← hdist]
        exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨haA, haB⟩)
      exact (step A A' hunion).trans (ih _ hdecreases A' rfl)

end MathLibrary.Combinatorics.IntersectingFamilies
