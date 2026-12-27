import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import MathLibrary.Combinatorics.LatinRectangles.Completion

namespace MathLibrary.Combinatorics.LatinRectangles.SmallOrders

/-- A Latin square with fixed row, column, and symbol labels. -/
abbrev Square (n : ℕ) := {L : Fin n × Fin n → Fin n // LatinSquares.IsLatinSquare L}

/-- Latin squares with a prescribed row at a specified index. -/
abbrev WithRow {n : ℕ} (i : Fin n) (row : Fin n → Fin n) :=
  {L : Square n // ∀ j, L.val (i, j) = row j}

/-- A symbol permutation preserves the bijectivity of every row and column. -/
def relabel_square {n : ℕ} (e : Equiv.Perm (Fin n)) (L : Square n) : Square n :=
  ⟨e ∘ L.val, ⟨fun i ↦ e.bijective.comp (L.property.1 i),
    fun j ↦ e.bijective.comp (L.property.2 j)⟩⟩

/-- Relabeling the symbols by e carries the identity row to e.
Relabeling by its inverse undoes the change. -/
def fixed_row_relabel_equiv {n : ℕ} (i : Fin n) (e : Equiv.Perm (Fin n)) :
    WithRow i id ≃ WithRow i e where
  toFun L := ⟨relabel_square e L.val, fun j ↦ congrArg e (L.property j)⟩
  invFun L := ⟨relabel_square e.symm L.val, fun j ↦
    (congrArg e.symm (L.property j)).trans (e.symm_apply_apply j)⟩
  left_inv L := Subtype.ext (Subtype.ext (funext fun p ↦ e.symm_apply_apply (L.val.val p)))
  right_inv L := Subtype.ext (Subtype.ext (funext fun p ↦ e.apply_symm_apply (L.val.val p)))

/-- Recording the row permutation and normalizing the symbols identifies all squares
with a permutation and a square whose specified row is the identity. -/
noncomputable def squares_equiv_row_permutation_prod {n : ℕ} (i : Fin n) :
    Square n ≃ Equiv.Perm (Fin n) × WithRow i id where
  toFun L :=
    let e := Equiv.ofBijective (fun j ↦ L.val (i, j)) (L.property.1 i)
    (e, ⟨relabel_square e.symm L, fun j ↦ e.symm_apply_apply j⟩)
  invFun p := relabel_square p.1 p.2.val
  left_inv L := by
    let e := Equiv.ofBijective (fun j ↦ L.val (i, j)) (L.property.1 i)
    exact Subtype.ext (funext fun p ↦ e.apply_symm_apply (L.val p))
  right_inv := by
    rintro ⟨e, L⟩
    let M := relabel_square e L.val
    let e' := Equiv.ofBijective (fun j ↦ M.val (i, j)) (M.property.1 i)
    have h : e' = e := by
      apply Equiv.ext
      intro j
      exact congrArg e (L.property j)
    refine Prod.ext h ?_
    apply Subtype.ext
    apply Subtype.ext
    funext p
    change e'.symm (e (L.val.val p)) = L.val.val p
    rw [h, Equiv.symm_apply_apply]

/-- An injective row of length three avoiding the identity row is one of the two
listed cyclic orders. -/
theorem order_three_derangement_cases (r : Fin 3 → Fin 3) (hr : Function.Injective r)
    (hfixed : ∀ j, r j ≠ j) : r = ![1, 2, 0] ∨ r = ![2, 0, 1] := by
  have classify : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → a ≠ 0 → b ≠ 1 → c ≠ 2 →
      (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) := by
    decide
  have h01 : r 0 ≠ r 1 := fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (hr h)
  have h02 : r 0 ≠ r 2 := fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (hr h)
  have h12 : r 1 ≠ r 2 := fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (hr h)
  rcases classify (r 0) (r 1) (r 2) h01 h02 h12 (hfixed 0) (hfixed 1) (hfixed 2) with
    ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩
  · left
    funext j
    fin_cases j <;> assumption
  · right
    funext j
    fin_cases j <;> assumption

/-- The two order-three squares with identity first row, specified by the order of
their second and third rows. -/
def order_three_standard_square (b : Bool) : WithRow (0 : Fin 3) id :=
  let f := fun p : Fin 3 × Fin 3 ↦
    if b then ![![0, 1, 2], ![2, 0, 1], ![1, 2, 0]] p.1 p.2
    else ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] p.1 p.2
  ⟨⟨f, by
      unfold LatinSquares.IsLatinSquare Function.Bijective Function.Injective Function.Surjective
      cases b <;> decide⟩, by
    cases b <;> decide⟩

/-- Every normalized order-three square is one of the two standard squares,
which have different second rows. -/
theorem order_three_standard_square_bijective : Function.Bijective order_three_standard_square := by
  constructor
  · intro b c h
    have hvalue (k : Bool) :
        (order_three_standard_square k).val.val (1, 0) = (if k then 2 else 1) := by
      cases k <;> rfl
    have hcell := congrArg (fun L : WithRow (0 : Fin 3) id ↦ L.val.val (1, 0)) h
    change (order_three_standard_square b).val.val (1, 0) =
      (order_three_standard_square c).val.val (1, 0) at hcell
    rw [hvalue, hvalue] at hcell
    cases b <;> cases c <;> first | rfl | simp at hcell
  · intro L
    let second := fun j : Fin 3 ↦ L.val.val (1, j)
    let third := fun j : Fin 3 ↦ L.val.val (2, j)
    have havoid (i : Fin 3) (hi : i ≠ 0) (j : Fin 3) : L.val.val (i, j) ≠ j := by
      intro h
      exact hi ((L.val.property.2 j).1 (h.trans (L.property j).symm))
    have hsecond := order_three_derangement_cases second (L.val.property.1 1).1
      (havoid 1 (by decide))
    have hthird := order_three_derangement_cases third (L.val.property.1 2).1
      (havoid 2 (by decide))
    have hdistinct : second ≠ third := fun h ↦
      (by decide : (1 : Fin 3) ≠ 2) ((L.val.property.2 0).1 (congrFun h 0))
    have reconstruct (b : Bool)
        (h₁ : second = fun j ↦ (order_three_standard_square b).val.val (1, j))
        (h₂ : third = fun j ↦ (order_three_standard_square b).val.val (2, j)) :
        order_three_standard_square b = L := by
      apply Subtype.ext
      apply Subtype.ext
      funext p
      rcases p with ⟨i, j⟩
      fin_cases i
      · exact ((order_three_standard_square b).property j).trans (L.property j).symm
      · exact (congrFun h₁ j).symm
      · exact (congrFun h₂ j).symm
    rcases hsecond with h₁ | h₁ <;> rcases hthird with h₂ | h₂
    · exact (hdistinct (h₁.trans h₂.symm)).elim
    · exact ⟨false, reconstruct false h₁ h₂⟩
    · exact ⟨true, reconstruct true h₁ h₂⟩
    · exact (hdistinct (h₁.trans h₂.symm)).elim

/-- There are two Latin squares with each prescribed first-row permutation. -/
theorem order_three_count_with_first_row (e : Equiv.Perm (Fin 3)) :
    Nat.card (WithRow (0 : Fin 3) e) = 2 := by
  calc
    Nat.card (WithRow (0 : Fin 3) e) = Nat.card (WithRow (0 : Fin 3) id) :=
      Nat.card_congr (fixed_row_relabel_equiv 0 e).symm
    _ = Nat.card Bool :=
      Nat.card_congr (Equiv.ofBijective _ order_three_standard_square_bijective).symm
    _ = 2 := by simp [Nat.card_eq_fintype_card]

/-- With the row, column, and symbol labels fixed, there are twelve squares of order three. -/
theorem order_three_latin_squares_count : Nat.card (Square 3) = 12 := by
  have hrow : Nat.card (WithRow (0 : Fin 3) id) = 2 :=
    order_three_count_with_first_row (Equiv.refl (Fin 3))
  have hperm : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  rw [Nat.card_congr (squares_equiv_row_permutation_prod (0 : Fin 3)), Nat.card_prod, hrow, hperm]

/-- The fixed first two rows of the order-four rectangle under consideration. -/
def paired_order_four_prefix : Fin 2 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2]]

/-- The two prescribed rows form a Latin rectangle. -/
theorem paired_order_four_prefix_is_latin : IsLatinRectangle paired_order_four_prefix := by
  unfold IsLatinRectangle Function.Bijective Function.Injective Function.Surjective
  decide

/-- The two pairs of columns have respectively the candidates {2, 3} and {0, 1}. -/
theorem paired_order_four_candidates :
    (∀ s, IsCandidate paired_order_four_prefix 0 s ↔ s = 2 ∨ s = 3) ∧
    (∀ s, IsCandidate paired_order_four_prefix 1 s ↔ s = 2 ∨ s = 3) ∧
    (∀ s, IsCandidate paired_order_four_prefix 2 s ↔ s = 0 ∨ s = 1) ∧
    (∀ s, IsCandidate paired_order_four_prefix 3 s ↔ s = 0 ∨ s = 1) := by
  unfold IsCandidate
  decide

/-- A pair of distinct choices from two values has one of the two orientations. -/
theorem exists_pair_orientation {α : Type*} {a b x y : α}
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hxy : x ≠ y) :
    ∃ t : Bool, x = (if t then b else a) ∧ y = (if t then a else b) := by
  rcases hx with h | h
  · exact ⟨false, h, hy.resolve_left (fun h' ↦ hxy (h.trans h'.symm))⟩
  · exact ⟨true, h, hy.resolve_right (fun h' ↦ hxy (h.trans h'.symm))⟩

/-- All legal third rows for the given order-four prefix. -/
abbrev PairedOrderFourRow :=
  {r : Fin 4 → Fin 4 // Function.Bijective r ∧ ∀ j, IsCandidate paired_order_four_prefix j (r j)}

/-- The first bit orients 2 and 3; the second independently orients 0 and 1. -/
def paired_order_four_row (b : Bool × Bool) : PairedOrderFourRow :=
  ⟨![if b.1 then 3 else 2, if b.1 then 2 else 3,
     if b.2 then 1 else 0, if b.2 then 0 else 1], by
    unfold Function.Bijective Function.Injective Function.Surjective IsCandidate
    obtain ⟨b₁, b₂⟩ := b
    cases b₁ <;> cases b₂ <;> decide⟩

/-- The ordered pair of independent choices parametrizes exactly the legal third rows. -/
theorem paired_order_four_row_bijective : Function.Bijective paired_order_four_row := by
  constructor
  · intro a b h
    have h₀ : (if a.1 then (3 : Fin 4) else 2) = (if b.1 then 3 else 2) :=
      congrArg (fun r : PairedOrderFourRow ↦ r.val 0) h
    have h₂ : (if a.2 then (1 : Fin 4) else 0) = (if b.2 then 1 else 0) :=
      congrArg (fun r : PairedOrderFourRow ↦ r.val 2) h
    have hinj₀ : Function.Injective (fun t : Bool ↦ if t then (3 : Fin 4) else 2) := by
      unfold Function.Injective
      decide
    have hinj₂ : Function.Injective (fun t : Bool ↦ if t then (1 : Fin 4) else 0) := by
      unfold Function.Injective
      decide
    exact Prod.ext (hinj₀ h₀) (hinj₂ h₂)
  · intro r
    obtain ⟨h₀, h₁, h₂, h₃⟩ := paired_order_four_candidates
    obtain ⟨a, ha₀, ha₁⟩ := exists_pair_orientation
      ((h₀ _).mp (r.property.2 0)) ((h₁ _).mp (r.property.2 1))
      (fun h ↦ (by decide : (0 : Fin 4) ≠ 1) (r.property.1.1 h))
    obtain ⟨b, hb₂, hb₃⟩ := exists_pair_orientation
      ((h₂ _).mp (r.property.2 2)) ((h₃ _).mp (r.property.2 3))
      (fun h ↦ (by decide : (2 : Fin 4) ≠ 3) (r.property.1.1 h))
    refine ⟨(a, b), Subtype.ext ?_⟩
    funext j
    fin_cases j
    · exact ha₀.symm
    · exact ha₁.symm
    · exact hb₂.symm
    · exact hb₃.symm

/-- Exactly four third rows are compatible with the prescribed order-four prefix. -/
theorem paired_order_four_third_row_count : Nat.card PairedOrderFourRow = 4 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ paired_order_four_row_bijective),
    Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The full order-four squares agreeing with the two prescribed rows. -/
abbrev PairedOrderFourCompletion :=
  {L : Square 4 // ∀ (i : Fin 2) j, L.val (i.castLE (by decide), j) = paired_order_four_prefix i j}

/-- A completion gives its legal third row. -/
def paired_order_four_read_third_row (L : PairedOrderFourCompletion) : PairedOrderFourRow := by
  refine ⟨fun j ↦ L.val.val (2, j), L.val.property.1 2, ?_⟩
  intro j i h
  have hi := (L.val.property.2 j).1 ((L.property i j).trans h)
  exact (Nat.ne_of_lt i.isLt) (congrArg Fin.val hi)

/-- Each legal third row has exactly one completion. Column bijectivity forces
the fourth row, and the general completion theorem gives existence. -/
theorem paired_order_four_read_third_row_bijective :
    Function.Bijective paired_order_four_read_third_row := by
  constructor
  · intro X Y h
    apply Subtype.ext
    apply Subtype.ext
    funext p
    rcases p with ⟨i, j⟩
    have h₀ : X.val.val (0, j) = Y.val.val (0, j) :=
      (X.property 0 j).trans (Y.property 0 j).symm
    have h₁ : X.val.val (1, j) = Y.val.val (1, j) :=
      (X.property 1 j).trans (Y.property 1 j).symm
    have h₂ : X.val.val (2, j) = Y.val.val (2, j) :=
      congrFun (congrArg Subtype.val h) j
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · obtain ⟨k, hk⟩ := (X.val.property.2 j).2 (Y.val.val (3, j))
      have hinj := (Y.val.property.2 j).1
      fin_cases k
      · exact ((by decide : (0 : Fin 4) ≠ 3) (hinj (h₀.symm.trans hk))).elim
      · exact ((by decide : (1 : Fin 4) ≠ 3) (hinj (h₁.symm.trans hk))).elim
      · exact ((by decide : (2 : Fin 4) ≠ 3) (hinj (h₂.symm.trans hk))).elim
      · exact hk
  · intro r
    obtain ⟨L, hL, hprefix, hrow⟩ :=
      latin_rectangle_completion_with_next_row (by decide : 2 < 4) paired_order_four_prefix
        paired_order_four_prefix_is_latin r.val r.property.1 r.property.2
    exact ⟨⟨⟨L, hL⟩, hprefix⟩, Subtype.ext (funext hrow)⟩

/-- There are four completions with the order of the two new rows distinguished. -/
theorem paired_order_four_completion_count : Nat.card PairedOrderFourCompletion = 4 := by
  rw [Nat.card_congr (Equiv.ofBijective _ paired_order_four_read_third_row_bijective),
    paired_order_four_third_row_count]

/-- The specified third row gives the displayed fourth row. -/
theorem paired_order_four_completion_example :
    ∃ L : PairedOrderFourCompletion,
      (∀ j, L.val.val (2, j) = ![2, 3, 0, 1] j) ∧
      (∀ j, L.val.val (3, j) = ![3, 2, 1, 0] j) := by
  let f : Fin 4 × Fin 4 → Fin 4 := fun p ↦
    ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] p.1 p.2
  refine ⟨⟨⟨f, ?_⟩, ?_⟩, ?_, ?_⟩
  · unfold LatinSquares.IsLatinSquare Function.Bijective Function.Injective Function.Surjective
    decide
  · decide
  · decide
  · decide

end MathLibrary.Combinatorics.LatinRectangles.SmallOrders
