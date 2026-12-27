import Mathlib.Data.Fin.VecNotation
import MathLibrary.Combinatorics.LatinRectangles.Completion

namespace MathLibrary.Combinatorics.LatinRectangles

/-- A finite regular bipartite relation on equally large sides decomposes into
perfect matchings. Every matching uses only edges of the relation, and each edge
belongs to exactly one matching. -/
theorem regular_bipartite_matching_decomposition {C S : Type*} [Fintype C] [Fintype S]
    (d : ℕ) (adj : C → S → Prop) [DecidableRel adj]
    (hcard : Fintype.card C = Fintype.card S)
    (hleft : ∀ c, (Finset.univ.filter (adj c)).card = d)
    (hright : ∀ s, (Finset.univ.filter (fun c ↦ adj c s)).card = d) :
    ∃ family : Fin d → C ≃ S,
      (∀ i c, adj c (family i c)) ∧
      (∀ c s, adj c s → ∃! i, family i c = s) := by
  induction d generalizing adj with
  | zero =>
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    intro c s hs
    have hpos : 0 < (Finset.univ.filter (adj c)).card :=
      Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
    rw [hleft c] at hpos
    exact (Nat.lt_irrefl _ hpos).elim
  | succ d ih =>
    classical
    obtain ⟨e, he⟩ := regular_bipartite_perfect_matching adj hcard
      (Nat.zero_lt_succ d) hleft hright
    let rest (c : C) (s : S) : Prop := adj c s ∧ e c ≠ s
    have hleft' (c : C) : (Finset.univ.filter (rest c)).card = d := by
      have herase : Finset.univ.filter (rest c) =
          (Finset.univ.filter (adj c)).erase (e c) := by
        ext s
        simp only [rest, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ ⟨h.2.symm, h.1⟩, fun h ↦ ⟨h.2, h.1.symm⟩⟩
      have hmem : e c ∈ Finset.univ.filter (adj c) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he c⟩
      rw [herase, Finset.card_erase_of_mem hmem, hleft c]
      omega
    have hright' (s : S) : (Finset.univ.filter (fun c ↦ rest c s)).card = d := by
      have herase : Finset.univ.filter (fun c ↦ rest c s) =
          (Finset.univ.filter (fun c ↦ adj c s)).erase (e.symm s) := by
        ext c
        simp only [rest, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        have hne : e c ≠ s ↔ c ≠ e.symm s := not_congr e.apply_eq_iff_eq_symm_apply
        rw [hne]
        exact and_comm
      have hmem : e.symm s ∈ Finset.univ.filter (fun c ↦ adj c s) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        simpa only [e.apply_symm_apply] using he (e.symm s)
      rw [herase, Finset.card_erase_of_mem hmem, hright s]
      omega
    obtain ⟨family, hfamily, hcover⟩ := ih rest hleft' hright'
    refine ⟨Fin.cons e family, ?_, ?_⟩
    · intro i
      refine Fin.cases (fun c ↦ ?_) (fun k c ↦ ?_) i
      · simpa only [Fin.cons_zero] using he c
      · simpa only [Fin.cons_succ] using (hfamily k c).1
    · intro c s hs
      by_cases h : e c = s
      · refine ⟨0, by simpa only [Fin.cons_zero] using h, ?_⟩
        intro i
        refine Fin.cases (fun _ ↦ rfl) (fun k hk ↦ ?_) i
        have hk' : family k c = s := by simpa only [Fin.cons_succ] using hk
        exact ((hfamily k c).2 (h.trans hk'.symm)).elim
      · obtain ⟨i, hi, huniq⟩ := hcover c s ⟨hs, h⟩
        refine ⟨i.succ, by simpa only [Fin.cons_succ] using hi, ?_⟩
        intro j
        refine Fin.cases (fun hj ↦ ?_) (fun k hk ↦ ?_) j
        · exact (h (by simpa only [Fin.cons_zero] using hj)).elim
        · exact congrArg Fin.succ (huniq k (by simpa only [Fin.cons_succ] using hk))

/-- Every unused symbol in a column can be prescribed at that column in the
first new row of a completion. All original row and column indices are kept. -/
theorem latin_rectangle_completion_with_prescribed_entry {r n : ℕ} (hrn : r < n)
    (A : Fin r → Fin n → Fin n) (hA : IsLatinRectangle A)
    (j s : Fin n) (hs : IsCandidate A j s) :
    ∃ L : Fin n × Fin n → Fin n, LatinSquares.IsLatinSquare L ∧
      (∀ i k, L (i.castLE hrn.le, k) = A i k) ∧
      L ((Fin.last r).castLE hrn, j) = s := by
  classical
  have hdegree := candidate_degrees A hA
  obtain ⟨family, hfamily, hcover⟩ :=
    regular_bipartite_matching_decomposition (n - r) (IsCandidate A) rfl hdegree.1 hdegree.2
  obtain ⟨i, hi, _⟩ := hcover j s hs
  obtain ⟨L, hL, hprefix, hrow⟩ :=
    latin_rectangle_completion_with_next_row hrn A hA (family i) (family i).bijective (hfamily i)
  exact ⟨L, hL, hprefix, (hrow j).trans hi⟩

/-- The order-four rectangle with rows (0, 1, 2, 3) and (1, 2, 3, 0). -/
def cyclic_two_row_rectangle : Fin 2 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 2, 3, 0]]

/-- The four columns of the cyclic two-row rectangle have these candidate lists. -/
theorem cyclic_two_row_rectangle_candidates :
    (∀ s, IsCandidate cyclic_two_row_rectangle 0 s ↔ s = 2 ∨ s = 3) ∧
    (∀ s, IsCandidate cyclic_two_row_rectangle 1 s ↔ s = 0 ∨ s = 3) ∧
    (∀ s, IsCandidate cyclic_two_row_rectangle 2 s ↔ s = 0 ∨ s = 1) ∧
    (∀ s, IsCandidate cyclic_two_row_rectangle 3 s ↔ s = 1 ∨ s = 2) := by
  unfold IsCandidate
  decide

/-- The legal choices 2 in the first column and 0 in the second column cannot
both occur in a next row. The fourth column would force 1, exhausting the
third column's options. -/
theorem cyclic_two_row_rectangle_incompatible_entries :
    IsLatinRectangle cyclic_two_row_rectangle ∧
    IsCandidate cyclic_two_row_rectangle 0 2 ∧
    IsCandidate cyclic_two_row_rectangle 1 0 ∧
    (0 : Fin 4) ≠ 1 ∧ (2 : Fin 4) ≠ 0 ∧
    ¬ ∃ f : Fin 4 → Fin 4, Function.Bijective f ∧
      (∀ j, IsCandidate cyclic_two_row_rectangle j (f j)) ∧ f 0 = 2 ∧ f 1 = 0 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := cyclic_two_row_rectangle_candidates
  refine ⟨?_, (h₀ 2).2 (Or.inl rfl), (h₁ 0).2 (Or.inl rfl), by decide, by decide, ?_⟩
  · unfold IsLatinRectangle Function.Bijective Function.Injective Function.Surjective
    decide
  · rintro ⟨f, hf, hfree, hfirst, hsecond⟩
    have hfourth : f 3 = 1 := by
      rcases (h₃ (f 3)).1 (hfree 3) with h | h
      · exact h
      · exact ((by decide : (3 : Fin 4) ≠ 0) (hf.1 (h.trans hfirst.symm))).elim
    rcases (h₂ (f 2)).1 (hfree 2) with h | h
    · exact (by decide : (2 : Fin 4) ≠ 1) (hf.1 (h.trans hsecond.symm))
    · exact (by decide : (2 : Fin 4) ≠ 3) (hf.1 (h.trans hfourth.symm))

end MathLibrary.Combinatorics.LatinRectangles
