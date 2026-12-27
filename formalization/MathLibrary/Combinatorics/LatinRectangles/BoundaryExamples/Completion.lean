import MathLibrary.Combinatorics.LatinRectangles.SmallOrders.Counts

namespace MathLibrary.Combinatorics.LatinRectangles.BoundaryExamples

/-- When one row is missing, each column has one missing symbol and each symbol
is missing from exactly one column. -/
theorem one_missing_row_candidate_degrees {r : ℕ} (A : Fin r → Fin (r + 1) → Fin (r + 1))
    (hA : IsLatinRectangle A) [DecidableRel (IsCandidate A)] :
    (∀ j, (Finset.univ.filter (IsCandidate A j)).card = 1) ∧
      (∀ s, (Finset.univ.filter (fun j ↦ IsCandidate A j s)).card = 1) := by
  have h : r + 1 - r = 1 := by omega
  simpa only [h] using candidate_degrees A hA

/-- A symbol is missing from a prefix column exactly when it is the last entry
of that column in a completion. -/
theorem one_missing_row_candidate_iff_last_entry {r : ℕ}
    (A : Fin r → Fin (r + 1) → Fin (r + 1))
    (L : Fin (r + 1) × Fin (r + 1) → Fin (r + 1)) (hL : LatinSquares.IsLatinSquare L)
    (hprefix : ∀ i j, L (i.castSucc, j) = A i j) (j s : Fin (r + 1)) :
    IsCandidate A j s ↔ L (Fin.last r, j) = s := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (hL.2 j).2 s
    revert hi
    refine Fin.lastCases (fun hlast ↦ hlast) (fun k hk ↦ ?_) i
    exact (h k ((hprefix k j).symm.trans hk)).elim
  · intro h i hi
    apply Fin.castSucc_ne_last i
    exact (hL.2 j).1 ((hprefix i j).trans (hi.trans h.symm))

/-- A Latin rectangle of order r+1 with only the last row missing has a unique
completion, including r=0. -/
theorem one_missing_row_unique_completion {r : ℕ}
    (A : Fin r → Fin (r + 1) → Fin (r + 1)) (hA : IsLatinRectangle A) :
    ∃! L : Fin (r + 1) × Fin (r + 1) → Fin (r + 1),
      LatinSquares.IsLatinSquare L ∧ ∀ i j, L (i.castSucc, j) = A i j := by
  obtain ⟨L, hL, hprefix⟩ := latin_rectangle_completion (Nat.le_succ r) A hA
  change (∀ i j, L (i.castSucc, j) = A i j) at hprefix
  refine ⟨L, ⟨hL, hprefix⟩, ?_⟩
  rintro M ⟨hM, hMprefix⟩
  funext p
  rcases p with ⟨i, j⟩
  refine Fin.lastCases ?_ (fun k ↦ (hMprefix k j).trans (hprefix k j).symm) i
  have hm : IsCandidate A j (M (Fin.last r, j)) :=
    (one_missing_row_candidate_iff_last_entry A M hM hMprefix j _).mpr rfl
  exact ((one_missing_row_candidate_iff_last_entry A L hL hprefix j _).mp hm).symm

/-- The two given rows of the order-three last-row example. -/
def order_three_missing_row_prefix : Fin 2 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![2, 0, 1]]

/-- The verified order-three square keeps the given rows and fills the third row
by the three missing symbols, in their original column order. -/
theorem order_three_missing_row_example :
    let L := (SmallOrders.order_three_standard_square true).val
    LatinSquares.IsLatinSquare L.val ∧
      (∀ i j, L.val (i.castSucc, j) = order_three_missing_row_prefix i j) ∧
      (∀ j, L.val (2, j) = ![1, 2, 0] j) ∧
      ∀ j s, IsCandidate order_three_missing_row_prefix j s ↔ s = ![1, 2, 0] j := by
  let L := (SmallOrders.order_three_standard_square true).val
  have hprefix : ∀ i j, L.val (i.castSucc, j) = order_three_missing_row_prefix i j := by decide
  have hlast : ∀ j, L.val (2, j) = ![1, 2, 0] j := by decide
  refine ⟨L.property, hprefix, hlast, ?_⟩
  intro j s
  rw [one_missing_row_candidate_iff_last_entry order_three_missing_row_prefix L.val L.property
    hprefix j s]
  change L.val (2, j) = s ↔ _
  rw [hlast, eq_comm]

/-- An empty entry is none, while a filled entry records its symbol. -/
abbrev PartialSquare (n : ℕ) := Fin n × Fin n → Option (Fin n)

/-- The filled entries of each row and column have no repeats. -/
def IsLocallyLatin {n : ℕ} (P : PartialSquare n) : Prop :=
  (∀ r c d s, P (r, c) = some s → P (r, d) = some s → c = d) ∧
    (∀ c r t s, P (r, c) = some s → P (t, c) = some s → r = t)

/-- A square extends a partial square if it agrees at every filled cell. -/
def ExtendsPartialSquare {n : ℕ} (P : PartialSquare n) (L : Fin n × Fin n → Fin n) : Prop :=
  ∀ p s, P p = some s → L p = s

/-- The obstruction has symbols 0, 1, and 2 in the three specified cells. -/
def partial_obstruction : PartialSquare 3 := fun p ↦
  ![![some 0, some 1, none], ![none, none, some 2], ![none, none, none]] p.1 p.2

theorem partial_obstruction_locally_latin : IsLocallyLatin partial_obstruction := by
  unfold IsLocallyLatin
  decide

/-- The first row forces 2 in its last column, which already contains 2. -/
theorem partial_obstruction_cannot_complete :
    ¬ ∃ L : Fin 3 × Fin 3 → Fin 3,
      LatinSquares.IsLatinSquare L ∧ ExtendsPartialSquare partial_obstruction L := by
  rintro ⟨L, hL, h⟩
  have h₀₀ : L (0, 0) = 0 := h (0, 0) 0 (by decide)
  have h₀₁ : L (0, 1) = 1 := h (0, 1) 1 (by decide)
  have h₁₂ : L (1, 2) = 2 := h (1, 2) 2 (by decide)
  have h₀ : L (0, 2) ≠ 0 := fun he ↦
    (by decide : (2 : Fin 3) ≠ 0) ((hL.1 0).1 (he.trans h₀₀.symm))
  have h₁ : L (0, 2) ≠ 1 := fun he ↦
    (by decide : (2 : Fin 3) ≠ 1) ((hL.1 0).1 (he.trans h₀₁.symm))
  have remaining : ∀ v : Fin 3, v ≠ 0 → v ≠ 1 → v = 2 := by decide
  have h₀₂ : L (0, 2) = 2 := remaining _ h₀ h₁
  exact (by decide : (0 : Fin 3) ≠ 1) ((hL.2 2).1 (h₀₂.trans h₁₂.symm))

/-- Erase exactly the entry at row 1 and column 2. -/
def erased_partial_obstruction : PartialSquare 3 := fun p ↦
  if p = (1, 2) then none else partial_obstruction p

/-- After the indicated deletion, the second verified order-three table gives the
displayed completion. -/
theorem erased_partial_obstruction_completes :
    let L := (SmallOrders.order_three_standard_square false).val
    partial_obstruction (1, 2) = some 2 ∧ erased_partial_obstruction (1, 2) = none ∧
      (∀ p : Fin 3 × Fin 3, p ≠ (1, 2) → erased_partial_obstruction p = partial_obstruction p) ∧
      LatinSquares.IsLatinSquare L.val ∧ ExtendsPartialSquare erased_partial_obstruction L.val ∧
      ∀ i j : Fin 3, L.val (i, j) = ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] i j := by
  let L := (SmallOrders.order_three_standard_square false).val
  refine ⟨by decide, by decide, ?_, L.property, ?_, ?_⟩
  · intro p hp
    simp [erased_partial_obstruction, hp]
  · unfold ExtendsPartialSquare
    decide
  · intro i j
    rfl

end MathLibrary.Combinatorics.LatinRectangles.BoundaryExamples
