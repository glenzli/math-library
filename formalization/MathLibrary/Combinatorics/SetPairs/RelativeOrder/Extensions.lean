import MathLibrary.Combinatorics.SetPairs.SeparationEvents

namespace MathLibrary.Combinatorics.SetPairs

open Finset

noncomputable section

variable {α β : Type*}

private def combine_equivs {p : α → Prop} {q : β → Prop} [DecidablePred p] [DecidablePred q]
    (inside : {x // p x} ≃ {y // q y}) (outside : {x // ¬ p x} ≃ {y // ¬ q y}) :
    α ≃ β :=
  ((Equiv.sumCompl p).symm.trans (Equiv.sumCongr inside outside)).trans (Equiv.sumCompl q)

private theorem combine_equivs_inside {p : α → Prop} {q : β → Prop}
    [DecidablePred p] [DecidablePred q]
    (inside : {x // p x} ≃ {y // q y}) (outside : {x // ¬ p x} ≃ {y // ¬ q y})
    (x : α) (hx : p x) :
    combine_equivs inside outside x = (inside ⟨x, hx⟩).val := by
  simp [combine_equivs, Equiv.sumCompl_symm_apply_of_pos hx]

private theorem combine_equivs_outside {p : α → Prop} {q : β → Prop}
    [DecidablePred p] [DecidablePred q]
    (inside : {x // p x} ≃ {y // q y}) (outside : {x // ¬ p x} ≃ {y // ¬ q y})
    (x : α) (hx : ¬ p x) :
    combine_equivs inside outside x = (outside ⟨x, hx⟩).val := by
  simp [combine_equivs, Equiv.sumCompl_symm_apply_of_neg hx]

variable [Fintype α]

/-- A total order has the prescribed comparisons on the selected labels. -/
def ExtendsRelativeOrder (s : Finset α) (relative : s ≃ Fin s.card)
    (order : LabelOrder α) : Prop :=
  ∀ x y : s, order x < order y ↔ relative x < relative y

instance (s : Finset α) (relative : s ≃ Fin s.card) (order : LabelOrder α) :
    Decidable (ExtendsRelativeOrder s relative order) :=
  inferInstanceAs (Decidable (∀ x y : s, order x < order y ↔ relative x < relative y))

/-- Restrict the rank function to the selected labels and renumber those positions consecutively. -/
def restrict_order (s : Finset α) (order : LabelOrder α) : s ≃ Fin s.card :=
  let positions := s.map order.toEmbedding
  let selected := order.subtypeEquiv (p := fun x => x ∈ s) (q := fun i => i ∈ positions)
    (fun _ => (mem_map' order.toEmbedding).symm)
  selected.trans (positions.orderIsoOfFin (card_map _)).symm.toEquiv

private theorem extends_restriction (s : Finset α) (order : LabelOrder α) :
    ExtendsRelativeOrder s (restrict_order s order) order := by
  intro x y
  let positions := s.map order.toEmbedding
  let sorted := positions.orderIsoOfFin (card_map order.toEmbedding)
  let px : positions := ⟨order x, mem_map_of_mem order.toEmbedding x.property⟩
  let py : positions := ⟨order y, mem_map_of_mem order.toEmbedding y.property⟩
  change px < py ↔ sorted.symm px < sorted.symm py
  exact sorted.symm.lt_iff_lt.symm

/-- The comparisons on the subset determine its relative order uniquely. -/
theorem extends_relative_order_iff (s : Finset α) (relative : s ≃ Fin s.card)
    (order : LabelOrder α) :
    ExtendsRelativeOrder s relative order ↔ restrict_order s order = relative := by
  constructor
  · intro hrelative
    have increasing : StrictMono (fun i => restrict_order s order (relative.symm i)) := by
      intro i j h
      apply (extends_restriction s order _ _).mp
      exact (hrelative _ _).mpr (by simpa using h)
    let full : Finset (Fin s.card) := univ
    have size : full.card = s.card := by simp [full]
    have eq_sorted := full.orderEmbOfFin_unique size (fun _ => mem_univ _) increasing
    have eq_id := full.orderEmbOfFin_unique size (fun _ => mem_univ _)
      (strictMono_id : StrictMono (id : Fin s.card → Fin s.card))
    apply Equiv.ext
    intro x
    simpa using congrFun (eq_sorted.trans eq_id.symm) (relative x)
  · rintro rfl
    exact extends_restriction s order

variable [DecidableEq α]

/-- For a fixed set of occupied positions, only the bijection on the remaining labels varies. -/
private def extensions_at_positions_equiv (s : Finset α) (relative : s ≃ Fin s.card)
    (positions : Finset (Fin (Fintype.card α))) (size : positions.card = s.card) :
    {order : LabelOrder α // ExtendsRelativeOrder s relative order ∧ s.map order.toEmbedding = positions} ≃
      ({x : α // x ∉ s} ≃ {i : Fin (Fintype.card α) // i ∉ positions}) := by
  classical
  let ordered_positions := positions.orderIsoOfFin size
  let inside := relative.trans ordered_positions.toEquiv
  have membership (order : LabelOrder α) (h : s.map order.toEmbedding = positions) (x : α) :
      x ∈ s ↔ order x ∈ positions := by
    rw [← h]
    exact (mem_map' order.toEmbedding).symm
  have forced (order : LabelOrder α)
      (h : ExtendsRelativeOrder s relative order ∧ s.map order.toEmbedding = positions) (x : s) :
      order x = (inside x).val := by
    have increasing : StrictMono (fun j => order (relative.symm j)) := by
      intro i j hij
      exact (h.1 (relative.symm i) (relative.symm j)).mpr (by simpa using hij)
    have range_in k : order (relative.symm k) ∈ positions :=
      (membership order h.2 _).mp (relative.symm k).property
    have formula := Finset.orderEmbOfFin_unique size range_in increasing
    simpa [inside, ordered_positions, Finset.orderEmbOfFin_apply] using
      congrFun formula (relative x)
  let complete (outside : {x : α // x ∉ s} ≃ {i : Fin (Fintype.card α) // i ∉ positions}) :
      LabelOrder α := combine_equivs inside outside
  have completes outside :
      ExtendsRelativeOrder s relative (complete outside) ∧
        s.map (complete outside).toEmbedding = positions := by
    constructor
    · intro x y
      rw [combine_equivs_inside inside outside x x.property,
        combine_equivs_inside inside outside y y.property]
      change ((ordered_positions (relative x) : positions) : Fin (Fintype.card α)) <
            ((ordered_positions (relative y) : positions) : Fin (Fintype.card α)) ↔ _
      exact ordered_positions.lt_iff_lt
    · apply eq_of_subset_of_card_le
      · intro j hj
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
        change complete outside x ∈ positions
        rw [combine_equivs_inside inside outside x hx]
        exact (inside ⟨x, hx⟩).property
      · rw [card_map, size]
  let restrict (order : LabelOrder α) (h : s.map order.toEmbedding = positions) :
      {x : α // x ∉ s} ≃ {i : Fin (Fintype.card α) // i ∉ positions} :=
    order.subtypeEquiv (fun x => not_congr (membership order h x))
  refine
    { toFun := fun order => restrict order.val order.property.2
      invFun := fun outside => ⟨complete outside, completes outside⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro order
    apply Subtype.ext
    apply Equiv.ext
    intro x
    change complete (restrict order.val order.property.2) x = order.val x
    by_cases hx : x ∈ s
    · rw [combine_equivs_inside inside _ x hx]
      exact (forced order.val order.property ⟨x, hx⟩).symm
    · rw [combine_equivs_outside inside _ x hx]
      rfl
  · intro outside
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change complete outside x.val = (outside x).val
    exact combine_equivs_outside inside outside x.val x.property

private theorem card_extensions_at_positions (s : Finset α) (relative : s ≃ Fin s.card)
    (positions : Finset (Fin (Fintype.card α))) (size : positions.card = s.card) :
    Fintype.card
      {order : LabelOrder α // ExtendsRelativeOrder s relative order ∧
        s.map order.toEmbedding = positions} =
      (Fintype.card α - s.card).factorial := by
  classical
  have outside_labels :
      Fintype.card {x : α // x ∉ s} = Fintype.card α - s.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  have outside_positions :
      Fintype.card {i : Fin (Fintype.card α) // i ∉ positions} = Fintype.card α - s.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, size]
  let outside := Fintype.equivOfCardEq (outside_labels.trans outside_positions.symm)
  rw [Fintype.card_congr (extensions_at_positions_equiv s relative positions size),
    Fintype.card_equiv outside, outside_labels]

/-- Fixing the relative order of a d-element subset of an n-element set leaves
exactly n.choose d times (n - d)! total orders. -/
theorem card_extensions_of_relative_order (s : Finset α) (relative : s ≃ Fin s.card) :
    (univ.filter (ExtendsRelativeOrder s relative)).card =
      (Fintype.card α).choose s.card * (Fintype.card α - s.card).factorial := by
  classical
  let orders := univ.filter (ExtendsRelativeOrder s relative)
  let possible := (univ : Finset (Fin (Fintype.card α))).powersetCard s.card
  let occupied (order : LabelOrder α) := s.map order.toEmbedding
  have hmap : Set.MapsTo occupied (orders : Set (LabelOrder α)) possible := by
    intro order _
    exact mem_powersetCard.mpr ⟨subset_univ _, card_map _⟩
  have count := card_eq_sum_card_fiberwise hmap
  change orders.card = _
  rw [count, sum_const_nat, card_powersetCard, card_univ, Fintype.card_fin]
  intro pos hpos
  have size := (mem_powersetCard.mp hpos).2
  have hcount := card_extensions_at_positions s relative pos size
  rw [Fintype.card_subtype] at hcount
  simpa [orders, occupied, filter_filter] using hcount

/-- The probability of any fixed relative order is the reciprocal of the subset-size factorial. -/
theorem probability_of_relative_order (s : Finset α) (relative : s ≃ Fin s.card) :
    ((univ.filter (ExtendsRelativeOrder s relative)).card : ℚ) / Fintype.card (LabelOrder α) =
      (s.card.factorial : ℚ)⁻¹ := by
  let n := Fintype.card α
  let d := s.card
  rw [card_extensions_of_relative_order, Fintype.card_equiv (Fintype.equivFin α)]
  change (↑(n.choose d * (n - d).factorial) : ℚ) / n.factorial = (d.factorial : ℚ)⁻¹
  have total_ne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have relative_ne : (d.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos d).ne'
  have count : (n.choose d : ℚ) * d.factorial * (n - d).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (card_le_univ s)
  apply (div_eq_iff total_ne).mpr
  rw [← count, Nat.cast_mul]
  symm
  calc
    _ = ((d.factorial : ℚ)⁻¹ * d.factorial) * ((n.choose d : ℚ) * (n - d).factorial) := by ac_rfl
    _ = _ := by rw [inv_mul_cancel₀ relative_ne, one_mul]

end

end MathLibrary.Combinatorics.SetPairs
