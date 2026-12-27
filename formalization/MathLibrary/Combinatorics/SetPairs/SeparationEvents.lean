import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.NormNum

namespace MathLibrary.Combinatorics.SetPairs

open Finset
open scoped BigOperators

variable {α β ι : Type*}

/-- Every member of the first set precedes every member of the second set. -/
def Separates [LT β] (rank : α → β) (first second : Finset α) : Prop :=
  ∀ a ∈ first, ∀ b ∈ second, rank a < rank b

/-- Opposite cross-intersections force inconsistent strict comparisons. -/
theorem not_both_separate [Preorder β] (rank : α → β)
    {first second otherFirst otherSecond : Finset α}
    (cross : ∃ x ∈ first, x ∈ otherSecond)
    (reverseCross : ∃ y ∈ otherFirst, y ∈ second) :
    ¬ (Separates rank first second ∧ Separates rank otherFirst otherSecond) := by
  rintro ⟨h, h'⟩
  obtain ⟨x, hx, hx'⟩ := cross
  obtain ⟨y, hy, hy'⟩ := reverseCross
  exact lt_asymm (h x hx y hy') (h' y hy x hx')

noncomputable section

variable [Fintype α] [DecidableEq α]

/-- A permutation of the labels expressed as a bijective rank function. -/
abbrev LabelOrder (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)

/-- The finite event of orders that separate two given subsets of labels. -/
def separation_orders (first second : Finset α) : Finset (LabelOrder α) := by
  classical
  exact univ.filter fun order => Separates order first second

@[simp]
theorem mem_separation_orders {first second : Finset α} {order : LabelOrder α} :
    order ∈ separation_orders first second ↔ Separates order first second := by
  classical
  simp [separation_orders]

private def subset_within {s t : Finset α} (h : s ⊆ t) :
    s ≃ {x : t // (x : α) ∈ s} where
  toFun x := ⟨⟨x, h x.property⟩, x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem relabel_within {s c t : Finset α}
    (hs : s ⊆ t) (hc : c ⊆ t) (hcard : s.card = c.card) :
    ∃ perm : Equiv.Perm α,
      (∀ x, x ∈ s ↔ perm x ∈ c) ∧ (∀ x, x ∈ t \ s ↔ perm x ∈ t \ c) := by
  classical
  let small := (subset_within hs).symm.trans ((Finset.equivOfCardEq hcard).trans (subset_within hc))
  let inside := small.extendSubtype
  let perm := inside.subtypeCongr (Equiv.refl {x : α // x ∉ t})
  have membership (x : t) : (x : α) ∈ s ↔ (inside x : α) ∈ c :=
    ⟨small.extendSubtype_mem x, fun h => not_not.mp fun hn => small.extendSubtype_not_mem x hn h⟩
  have within (x : α) (h : x ∈ t) : perm x = (inside ⟨x, h⟩ : α) :=
    Equiv.Perm.subtypeCongr.left_apply inside _ h
  have outside (x : α) (h : x ∉ t) : perm x = x :=
    Equiv.Perm.subtypeCongr.right_apply inside _ h
  refine ⟨perm, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ t
    · rw [within x h]
      exact membership ⟨x, h⟩
    · rw [outside x h]
      exact iff_of_false (fun h' => h (hs h')) (fun h' => h (hc h'))
  · intro x
    by_cases h : x ∈ t
    · simp only [mem_sdiff, h, within x h, (inside ⟨x, h⟩).property, true_and]
      exact not_congr (membership ⟨x, h⟩)
    · simp [mem_sdiff, outside x h, h]

private theorem sep_card_eq_of_equal_card {s c t : Finset α}
    (hs : s ⊆ t) (hc : c ⊆ t) (hcard : s.card = c.card) :
    (separation_orders s (t \ s)).card = (separation_orders c (t \ c)).card := by
  classical
  obtain ⟨perm, mapFirst, mapSecond⟩ := relabel_within hs hc hcard
  let relabel : LabelOrder α ≃ LabelOrder α := Equiv.equivCongr perm (Equiv.refl _)
  have event (order : LabelOrder α) :
      Separates order s (t \ s) ↔ Separates (relabel order) c (t \ c) := by
    constructor
    · intro h x hx y hy
      apply h (perm.symm x) ((mapFirst _).mpr _) (perm.symm y) ((mapSecond _).mpr _)
      · simpa using hx
      · simpa using hy
    · intro h x hx y hy
      simpa [relabel] using h (perm x) ((mapFirst x).mp hx) (perm y) ((mapSecond y).mp hy)
  have count := Fintype.card_congr (relabel.subtypeEquiv
    (p := fun order : LabelOrder α => Separates order s (t \ s))
    (q := fun order : LabelOrder α => Separates order c (t \ c)) event)
  simpa [Fintype.card_subtype, separation_orders] using count

private theorem exists_separating_prefix (order : LabelOrder α) (t : Finset α) {a : ℕ}
    (ha : a ≤ t.card) : ∃ s ∈ t.powersetCard a, Separates order s (t \ s) := by
  classical
  let ranks := t.map order.toEmbedding
  have hcard : ranks.card = t.card := card_map _
  let sorted := ranks.orderIsoOfFin hcard
  let initial : Fin a ↪ α :=
    (Fin.castLEEmb ha).trans (sorted.toEquiv.toEmbedding.trans
      ((Function.Embedding.subtype fun k => k ∈ ranks).trans order.symm.toEmbedding))
  let s := univ.map initial
  have rank_initial (i : Fin a) : order (initial i) = (sorted (Fin.castLE ha i) : Fin (Fintype.card α)) := by
    simp [initial]
  have hsub : s ⊆ t := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    apply (mem_map' order.toEmbedding).mp
    change order (initial i) ∈ ranks
    rw [rank_initial]
    exact (sorted _).property
  refine ⟨s, mem_powersetCard.mpr ⟨hsub, by simp [s]⟩, ?_⟩
  intro x hx y hy
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  obtain ⟨hy, hnot⟩ := mem_sdiff.mp hy
  let j := sorted.symm ⟨order y, mem_map_of_mem order.toEmbedding hy⟩
  have rank_j : (sorted j : Fin (Fintype.card α)) = order y :=
    congrArg Subtype.val (sorted.apply_symm_apply _)
  have j_large : a ≤ j.val := by
    by_contra! hj
    apply hnot
    apply mem_map.mpr
    refine ⟨⟨j.val, hj⟩, mem_univ _, order.injective ?_⟩
    rw [rank_initial]
    exact rank_j
  rw [rank_initial, ← rank_j]
  apply sorted.strictMono
  change i.val < j.val
  exact i.isLt.trans_le j_large

private theorem prefix_events_disjoint (t : Finset α) (a : ℕ) :
    ((t.powersetCard a : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint
      (fun s => separation_orders s (t \ s)) := by
  classical
  intro s hs c hc hne
  obtain ⟨hs, hs_card⟩ := mem_powersetCard.mp hs
  obtain ⟨hc, hc_card⟩ := mem_powersetCard.mp hc
  have hsc := hs_card.trans hc_card.symm
  have hs_not : ¬ s ⊆ c := fun h => hne (eq_of_subset_of_card_le h hsc.ge)
  have hc_not : ¬ c ⊆ s := fun h => hne (eq_of_subset_of_card_le h hsc.le).symm
  obtain ⟨x, hx, hxc⟩ := not_subset.mp hs_not
  obtain ⟨y, hy, hys⟩ := not_subset.mp hc_not
  apply disjoint_left.mpr
  intro order h h'
  apply not_both_separate order ⟨x, hx, mem_sdiff.mpr ⟨hs hx, hxc⟩⟩
    ⟨y, hy, mem_sdiff.mpr ⟨hc hy, hys⟩⟩
  exact ⟨mem_separation_orders.mp h, mem_separation_orders.mp h'⟩

/-- An order cuts a finite set at a given size in exactly one way. -/
theorem unique_separating_prefix (order : LabelOrder α) (t : Finset α) {a : ℕ}
    (ha : a ≤ t.card) : ∃! s, s ∈ t.powersetCard a ∧ Separates order s (t \ s) := by
  classical
  obtain ⟨s, hs, hsep⟩ := exists_separating_prefix order t ha
  refine ⟨s, ⟨hs, hsep⟩, ?_⟩
  intro c hc
  by_contra hne
  exact disjoint_left.mp (prefix_events_disjoint t a hc.1 hs hne)
    (mem_separation_orders.mpr hc.2) (mem_separation_orders.mpr hsep)

private theorem total_orders_eq_choose_mul {s t : Finset α} (hs : s ⊆ t) :
    Fintype.card (LabelOrder α) = t.card.choose s.card * (separation_orders s (t \ s)).card := by
  classical
  let events := (t.powersetCard s.card).biUnion (fun c => separation_orders c (t \ c))
  have covers : events = univ := by
    ext order
    simp only [events, mem_biUnion, mem_separation_orders, mem_univ, iff_true]
    exact exists_separating_prefix order t (card_le_card hs)
  have total :
      Fintype.card (LabelOrder α) =
        ∑ c ∈ t.powersetCard s.card, (separation_orders c (t \ c)).card := by
    rw [← card_univ, ← covers]
    exact card_biUnion (prefix_events_disjoint t s.card)
  rw [total, sum_const_nat, card_powersetCard]
  intro c hc
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hc
  exact sep_card_eq_of_equal_card hsub hs hcard

/-- Exact favorable-count ratio for a uniformly chosen order, including empty sides. -/
theorem separation_probability {first second : Finset α} (h : Disjoint first second) :
    ((separation_orders first second).card : ℚ) / Fintype.card (LabelOrder α) =
      ((first.card + second.card).choose first.card : ℚ)⁻¹ := by
  classical
  have hsub : first ⊆ first ∪ second := subset_union_left
  have remainder : (first ∪ second) \ first = second := by
    ext x
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h' => h'.1.resolve_left h'.2, fun hx => ⟨Or.inr hx, fun hfirst => disjoint_left.mp h hfirst hx⟩⟩
  have count := total_orders_eq_choose_mul hsub
  rw [remainder, card_union_of_disjoint h] at count
  have htotal_nat : 0 < Fintype.card (LabelOrder α) :=
    Fintype.card_pos_iff.mpr ⟨Fintype.equivFin α⟩
  have htotal : (0 : ℚ) < Fintype.card (LabelOrder α) := by exact_mod_cast htotal_nat
  apply (div_eq_iff htotal.ne').mpr
  rw [count, Nat.cast_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast (Nat.choose_pos (Nat.le_add_right first.card second.card)).ne'

/-- The finite weighted set-pair inequality counts disjoint separation events. -/
theorem bollobas_set_pairs (indices : Finset ι) (first second : ι → Finset α)
    (apart : ∀ i ∈ indices, Disjoint (first i) (second i))
    (cross : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j → ∃ x ∈ first i, x ∈ second j) :
    ∑ i ∈ indices, (((first i).card + (second i).card).choose (first i).card : ℚ)⁻¹ ≤ 1 := by
  classical
  let event i := separation_orders (first i) (second i)
  have events_disjoint : (indices : Set ι).PairwiseDisjoint event := by
    intro i hi j hj hne
    apply disjoint_left.mpr
    intro order h h'
    exact not_both_separate order (cross i hi j hj hne) (cross j hj i hi hne.symm)
      ⟨mem_separation_orders.mp h, mem_separation_orders.mp h'⟩
  have bound : ∑ i ∈ indices, (event i).card ≤ Fintype.card (LabelOrder α) :=
    (card_biUnion events_disjoint).symm.trans_le (card_le_univ _)
  have htotal_nat : 0 < Fintype.card (LabelOrder α) :=
    Fintype.card_pos_iff.mpr ⟨Fintype.equivFin α⟩
  have htotal : (0 : ℚ) < Fintype.card (LabelOrder α) := by exact_mod_cast htotal_nat
  calc
    _ = ∑ i ∈ indices, ((event i).card : ℚ) / Fintype.card (LabelOrder α) :=
      sum_congr rfl fun i hi => (separation_probability (apart i hi)).symm
    _ = (↑(∑ i ∈ indices, (event i).card) : ℚ) / Fintype.card (LabelOrder α) := by
      rw [Nat.cast_sum]
      simp only [div_eq_mul_inv, sum_mul]
    _ ≤ 1 := by
      apply (div_le_iff₀ htotal).mpr
      rw [one_mul]
      exact_mod_cast bound

/-- A uniform upper bound when both sides of every pair have bounded sizes. -/
theorem card_le_choose (indices : Finset ι) (first second : ι → Finset α) (a b : ℕ)
    (apart : ∀ i ∈ indices, Disjoint (first i) (second i))
    (cross : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j → ∃ x ∈ first i, x ∈ second j)
    (first_le : ∀ i ∈ indices, (first i).card ≤ a)
    (second_le : ∀ i ∈ indices, (second i).card ≤ b) :
    indices.card ≤ (a + b).choose a := by
  classical
  let maximum := (a + b).choose a
  have positive : (0 : ℚ) < maximum := by exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
  have comparison (i : ι) (hi : i ∈ indices) :
      ((maximum : ℚ)⁻¹) ≤
        (((first i).card + (second i).card).choose (first i).card : ℚ)⁻¹ := by
    have bound : ((first i).card + (second i).card).choose (first i).card ≤ maximum := by
      calc
        _ ≤ ((first i).card + b).choose (first i).card :=
          Nat.choose_le_choose _ (Nat.add_le_add_left (second_le i hi) _)
        _ = ((first i).card + b).choose b := Nat.choose_symm_add
        _ ≤ (a + b).choose b := Nat.choose_le_choose _ (Nat.add_le_add_right (first_le i hi) _)
        _ = maximum := Nat.choose_symm_add.symm
    have positive_term : (0 : ℚ) < ((first i).card + (second i).card).choose (first i).card := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right (first i).card (second i).card)
    exact inv_anti₀ positive_term (by exact_mod_cast bound)
  have total : ((indices.card : ℚ) / maximum) ≤ 1 := by
    calc
      _ = ∑ _i ∈ indices, ((maximum : ℚ)⁻¹) := by simp [div_eq_mul_inv, nsmul_eq_mul]
      _ ≤ _ := (sum_le_sum comparison).trans (bollobas_set_pairs indices first second apart cross)
  have bound := (div_le_iff₀ positive).mp total
  rw [one_mul] at bound
  exact_mod_cast bound

/-- All subsets of the fixed size paired with their complements attain the bound. -/
theorem complement_set_pairs (a b : ℕ) :
    let ground : Finset (Fin (a + b)) := univ
    let family := ground.powersetCard a
    family.card = (a + b).choose a ∧
      (∀ s ∈ family, s.card = a ∧ (ground \ s).card = b ∧ Disjoint s (ground \ s)) ∧
      (∀ s ∈ family, ∀ t ∈ family, s ≠ t → ∃ x ∈ s, x ∈ ground \ t) ∧
      ∑ s ∈ family, ((s.card + (ground \ s).card).choose s.card : ℚ)⁻¹ = 1 := by
  classical
  dsimp only
  let ground : Finset (Fin (a + b)) := univ
  let family := ground.powersetCard a
  have size : ground.card = a + b := by simp [ground]
  have family_size : family.card = (a + b).choose a := by
    change (ground.powersetCard a).card = _
    rw [card_powersetCard, size]
  have sides (s) (hs : s ∈ family) : s.card = a ∧ (ground \ s).card = b := by
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    refine ⟨hcard, ?_⟩
    rw [card_sdiff_of_subset hsub, size, hcard]
    omega
  change family.card = _ ∧ _ ∧ _ ∧ _
  refine ⟨family_size, ?_, ?_, ?_⟩
  · intro s hs
    exact ⟨(sides s hs).1, (sides s hs).2, disjoint_left.mpr fun _ hx => fun hy => (mem_sdiff.mp hy).2 hx⟩
  · intro s hs t ht hne
    have hnot : ¬ s ⊆ t := fun h => hne (eq_of_subset_of_card_le h
      ((sides t ht).1.trans (sides s hs).1.symm).le)
    obtain ⟨x, hx, hxt⟩ := not_subset.mp hnot
    exact ⟨x, hx, mem_sdiff.mpr ⟨mem_univ _, hxt⟩⟩
  · calc
      _ = ∑ _s ∈ family, (((a + b).choose a : ℕ) : ℚ)⁻¹ := by
        refine sum_congr rfl fun s hs => ?_
        rw [(sides s hs).1, (sides s hs).2]
      _ = 1 := by
        rw [sum_const, nsmul_eq_mul, family_size, mul_inv_cancel₀]
        exact_mod_cast (Nat.choose_pos (Nat.le_add_right a b)).ne'

/-- The size-only bound allows three pairs, but their proposed weights cannot coexist. -/
theorem three_pairs_with_given_sizes (first second : Fin 3 → Finset α)
    (first_card : ∀ i, (first i).card = 1)
    (second_zero : (second 0).card = 1)
    (second_one : (second 1).card = 2)
    (second_two : (second 2).card = 2) :
    3 ≤ (1 + 2 : ℕ).choose 1 ∧
      ¬ ((∀ i, Disjoint (first i) (second i)) ∧
        (∀ i j, i ≠ j → ∃ x ∈ first i, x ∈ second j)) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨apart, cross⟩
  have bound := bollobas_set_pairs univ first second
    (fun i _ => apart i) (fun i _ j _ => cross i j)
  rw [Fin.sum_univ_three, first_card, first_card, first_card,
      second_zero, second_one, second_two] at bound
  norm_num [Nat.choose] at bound

end

/-- The left sets of the one-directional example, with labels x, y, z, w encoded as 0–3. -/
def one_way_first : Fin 3 → Finset (Fin 4) := ![{0}, {2}, {3}]

/-- The right sets of the one-directional example. -/
def one_way_second : Fin 3 → Finset (Fin 4) := ![{1}, {0}, {0, 2}]

/-- The rank function of the common order w, z, x, y. -/
def one_way_rank : Fin 4 → Fin 4 := ![2, 3, 1, 0]

/-- One-directional cross-intersections can coexist with a shared separating order. -/
theorem one_direction_allows_overlapping_events :
    Function.Bijective one_way_rank ∧
      (∀ i, Disjoint (one_way_first i) (one_way_second i)) ∧
      (∀ i j : Fin 3, i < j → (one_way_first i ∩ one_way_second j).Nonempty) ∧
      (∀ i, Separates one_way_rank (one_way_first i) (one_way_second i)) ∧
      (∑ i : Fin 3, (((one_way_first i).card + (one_way_second i).card).choose
        (one_way_first i).card : ℚ)⁻¹) = 4 / 3 ∧ 1 < (4 / 3 : ℚ) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, by norm_num⟩
  · have h : ∀ x y : Fin 4, one_way_rank x = one_way_rank y → x = y := by decide
    exact fun {_ _} => h _ _
  · change ∀ y : Fin 4, ∃ x : Fin 4, one_way_rank x = y
    decide
  · decide
  · decide
  · unfold Separates
    decide
  · rw [Fin.sum_univ_three]
    have h₀ : ((one_way_first 0).card + (one_way_second 0).card).choose
        (one_way_first 0).card = 2 := by decide
    have h₁ : ((one_way_first 1).card + (one_way_second 1).card).choose
        (one_way_first 1).card = 2 := by decide
    have h₂ : ((one_way_first 2).card + (one_way_second 2).card).choose
        (one_way_first 2).card = 3 := by decide
    rw [h₀, h₁, h₂]
    norm_num

end MathLibrary.Combinatorics.SetPairs
