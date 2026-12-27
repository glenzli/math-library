import MathLibrary.Combinatorics.LatinSquares.OrthogonalArrays
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fin.Tuple.Basic

namespace MathLibrary.Combinatorics.LatinRectangles

/-- Each row enumerates the symbols bijectively, and each column has no repeats. -/
def IsLatinRectangle {r n : ℕ} (A : Fin r → Fin n → Fin n) : Prop :=
  (∀ i, Function.Bijective (A i)) ∧
    (∀ j, Function.Injective (fun i ↦ A i j))

/-- A candidate edge connects a column to a symbol not yet in that column. -/
def IsCandidate {r n : ℕ} (A : Fin r → Fin n → Fin n) (column symbol : Fin n) : Prop :=
  ∀ i, A i column ≠ symbol

/-- Each column has `n - r` unused symbols and each symbol belongs to `n - r`
candidate lists. -/
theorem candidate_degrees {r n : ℕ} (A : Fin r → Fin n → Fin n)
    (hA : IsLatinRectangle A) [DecidableRel (IsCandidate A)] :
    (∀ j, (Finset.univ.filter (IsCandidate A j)).card = n - r) ∧
      (∀ s, (Finset.univ.filter (fun j ↦ IsCandidate A j s)).card = n - r) := by
  classical
  constructor
  · intro j
    have heq : Finset.univ.filter (IsCandidate A j) =
        (Finset.univ.image (fun i ↦ A i j))ᶜ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_image, not_exists, IsCandidate]
    rw [heq, Finset.card_compl, Finset.card_image_of_injective _ (hA.2 j),
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  · intro s
    let position (i : Fin r) : Fin n := (Equiv.ofBijective (A i) (hA.1 i)).symm s
    have hposition (i : Fin r) : A i (position i) = s :=
      (Equiv.ofBijective (A i) (hA.1 i)).apply_symm_apply s
    have hinj : Function.Injective position := by
      intro i k h
      apply hA.2 (position i)
      calc
        A i (position i) = s := hposition i
        _ = A k (position k) := (hposition k).symm
        _ = A k (position i) := by rw [h]
    have hchar (j : Fin n) (i : Fin r) : A i j = s ↔ position i = j :=
      ⟨fun h ↦ (hA.1 i).1 ((hposition i).trans h.symm),
        fun h ↦ h ▸ hposition i⟩
    have heq : Finset.univ.filter (fun j ↦ IsCandidate A j s) =
        (Finset.univ.image position)ᶜ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
        Finset.mem_image, not_exists, IsCandidate, ← hchar]
    rw [heq, Finset.card_compl, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

/-- A finite bipartite relation with equal side sizes and positive common degree
has a perfect matching. A restricted double count supplies Hall's hypothesis. -/
theorem regular_bipartite_perfect_matching {C S : Type*} [Fintype C] [Fintype S]
    (adj : C → S → Prop) [DecidableRel adj] (hcard : Fintype.card C = Fintype.card S)
    {d : ℕ} (hd : 0 < d)
    (hleft : ∀ c, (Finset.univ.filter (adj c)).card = d)
    (hright : ∀ s, (Finset.univ.filter (fun c ↦ adj c s)).card = d) :
    ∃ e : C ≃ S, ∀ c, adj c (e c) := by
  classical
  have hall : ∀ U : Finset C,
      U.card ≤ (Finset.univ.filter (fun s ↦ ∃ c ∈ U, adj c s)).card := by
    intro U
    let N := Finset.univ.filter (fun s ↦ ∃ c ∈ U, adj c s)
    have left_degree (c : C) (hc : c ∈ U) : d ≤ (N.bipartiteAbove adj c).card := by
      have heq : N.bipartiteAbove adj c = Finset.univ.filter (adj c) := by
        ext s
        simp only [N, Finset.mem_bipartiteAbove, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨And.right, fun h ↦ ⟨⟨c, hc, h⟩, h⟩⟩
      rw [heq, hleft c]
    have right_degree (s : S) (_ : s ∈ N) : (U.bipartiteBelow adj s).card ≤ d := by
      have hsub : U.bipartiteBelow adj s ⊆ Finset.univ.filter (fun c ↦ adj c s) := by
        intro c hc
        simp only [Finset.mem_bipartiteBelow] at hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩
      exact (Finset.card_le_card hsub).trans (hright s).le
    have hcount := Finset.card_nsmul_le_card_nsmul (R := ℕ) adj left_degree right_degree
    exact Nat.le_of_mul_le_mul_right (by simpa only [Nat.nsmul_eq_mul] using hcount) hd
  obtain ⟨f, hf, hmatch⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective adj).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩),
    hmatch⟩

/-- Appending a bijective row of unused symbols preserves the Latin rectangle conditions. -/
theorem latin_rectangle_snoc {r n : ℕ} (A : Fin r → Fin n → Fin n) (hA : IsLatinRectangle A)
    (f : Fin n → Fin n) (hf : Function.Bijective f) (hfree : ∀ j, IsCandidate A j (f j)) :
    IsLatinRectangle (Fin.snoc A f) := by
  constructor
  · intro i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simpa only [Fin.snoc_last] using hf
    · simpa only [Fin.snoc_castSucc] using hA.1 k
  · intro j a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast k =>
        have heq : f j = A k j := by simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hab
        exact (hfree j k heq.symm).elim
    | cast i =>
      induction b using Fin.lastCases with
      | last =>
        have heq : A i j = f j := by simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hab
        exact (hfree j i heq).elim
      | cast k =>
        have heq : A i j = A k j := by simpa only [Fin.snoc_castSucc] using hab
        exact congrArg Fin.castSucc (hA.2 j heq)

/-- After appending a row, the surviving edges are exactly the old candidate edges
with the chosen entry of that column removed. -/
theorem candidate_snoc_iff {r n : ℕ} (A : Fin r → Fin n → Fin n) (f : Fin n → Fin n)
    (j s : Fin n) : IsCandidate (Fin.snoc A f) j s ↔ IsCandidate A j s ∧ f j ≠ s := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_⟩
    · simpa only [Fin.snoc_castSucc] using h i.castSucc
    · simpa only [Fin.snoc_last] using h (Fin.last r)
  · rintro ⟨hold, hnew⟩ i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simpa only [Fin.snoc_last] using hnew
    · simpa only [Fin.snoc_castSucc] using hold k

/-- If rows are missing, a perfect matching of the candidate relation supplies a
legal next row. -/
theorem exists_latin_rectangle_next_row {r n : ℕ} (A : Fin r → Fin n → Fin n)
    (hA : IsLatinRectangle A) (hrn : r < n) :
    ∃ f : Fin n ≃ Fin n, (∀ j, IsCandidate A j (f j)) ∧
      IsLatinRectangle (Fin.snoc A (f : Fin n → Fin n)) := by
  classical
  have degrees := candidate_degrees A hA
  obtain ⟨f, hfree⟩ := regular_bipartite_perfect_matching (IsCandidate A) rfl
    (Nat.sub_pos_of_lt hrn) degrees.1 degrees.2
  exact ⟨f, hfree, latin_rectangle_snoc A hA f f.bijective hfree⟩

/-- A full rectangle is a Latin square since an injective self-map of a finite symbol
set is bijective. -/
theorem latin_square_of_full_rectangle {n : ℕ} (A : Fin n → Fin n → Fin n)
    (hA : IsLatinRectangle A) : LatinSquares.IsLatinSquare (fun p ↦ A p.1 p.2) := by
  exact ⟨hA.1, fun j ↦ (Fintype.bijective_iff_injective_and_card _).mpr ⟨hA.2 j, rfl⟩⟩

/-- Complete a Latin rectangle to a square, preserving every original row at its
original index. The induction measure is the number of missing rows. -/
theorem latin_rectangle_completion {r n : ℕ} (hrn : r ≤ n) (A : Fin r → Fin n → Fin n)
    (hA : IsLatinRectangle A) :
    ∃ L : Fin n × Fin n → Fin n, LatinSquares.IsLatinSquare L ∧
      ∀ i j, L (i.castLE hrn, j) = A i j := by
  have complete (d : ℕ) : ∀ (k : ℕ) (hk : k ≤ n) (B : Fin k → Fin n → Fin n),
      IsLatinRectangle B → n - k = d →
      ∃ L : Fin n × Fin n → Fin n, LatinSquares.IsLatinSquare L ∧
        ∀ i j, L (i.castLE hk, j) = B i j := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro k hk B hB hmissing
      by_cases hkn : k = n
      · subst k
        refine ⟨fun p ↦ B p.1 p.2, latin_square_of_full_rectangle B hB, ?_⟩
        intro i j
        rw [Fin.castLE_rfl]
        rfl
      · have hlt : k < n := Nat.lt_of_le_of_ne hk hkn
        obtain ⟨f, _, hnext⟩ := exists_latin_rectangle_next_row B hB hlt
        obtain ⟨L, hL, hagree⟩ := ih (n - (k + 1)) (by omega)
          (k + 1) hlt (Fin.snoc B (f : Fin n → Fin n)) hnext rfl
        refine ⟨L, hL, ?_⟩
        intro i j
        simpa only [Fin.castLE_castSucc, Fin.snoc_castSucc] using hagree i.castSucc j
  exact complete (n - r) r hrn A hA rfl

/-- A prescribed complete legal next row can be kept in the final square. -/
theorem latin_rectangle_completion_with_next_row {r n : ℕ} (hrn : r < n)
    (A : Fin r → Fin n → Fin n) (hA : IsLatinRectangle A)
    (f : Fin n → Fin n) (hf : Function.Bijective f) (hfree : ∀ j, IsCandidate A j (f j)) :
    ∃ L : Fin n × Fin n → Fin n, LatinSquares.IsLatinSquare L ∧
      (∀ i j, L (i.castLE hrn.le, j) = A i j) ∧
      (∀ j, L ((Fin.last r).castLE hrn, j) = f j) := by
  obtain ⟨L, hL, hagree⟩ := latin_rectangle_completion hrn (Fin.snoc A f)
    (latin_rectangle_snoc A hA f hf hfree)
  refine ⟨L, hL, ?_, ?_⟩
  · intro i j
    simpa only [Fin.castLE_castSucc, Fin.snoc_castSucc] using hagree i.castSucc j
  · intro j
    simpa only [Fin.snoc_last] using hagree (Fin.last r) j

end MathLibrary.Combinatorics.LatinRectangles
