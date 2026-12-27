import MathLibrary.Combinatorics.SetPairs.SeparationEvents
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Tactic.Linarith

namespace MathLibrary.Combinatorics.SetPairs

open Finset
open scoped BigOperators

/-- The two left sets of the three-label example, using zero-based labels. -/
def small_first : Fin 2 → Finset (Fin 3) := ![{0}, {1}]

/-- The two right sets of the three-label example, using zero-based labels. -/
def small_second : Fin 2 → Finset (Fin 3) := ![{1}, {0, 2}]

/-- The two events have probabilities 1/2 and 1/3; their weight sum is 5/6. -/
theorem small_pair_probabilities :
    (∀ i, Disjoint (small_first i) (small_second i)) ∧
    (∀ i j, i ≠ j → (small_first i ∩ small_second j).Nonempty) ∧
    let probability i := ((separation_orders (small_first i) (small_second i)).card : ℚ) /
      Fintype.card (LabelOrder (Fin 3))
    probability 0 = 1 / 2 ∧ probability 1 = 1 / 3 ∧ probability 0 + probability 1 = 5 / 6 := by
  have h₀ : Disjoint (small_first 0) (small_second 0) := by decide
  have h₁ : Disjoint (small_first 1) (small_second 1) := by decide
  have d₀ : ((small_first 0).card + (small_second 0).card).choose (small_first 0).card = 2 := by decide
  have d₁ : ((small_first 1).card + (small_second 1).card).choose (small_first 1).card = 3 := by decide
  refine ⟨by decide, by decide, ?_⟩
  dsimp only
  rw [separation_probability h₀, separation_probability h₁, d₀, d₁]
  norm_num

/-- The rank functions of three concrete orders in the three-label example. -/
def small_example_ranks : Fin 3 → Fin 3 → Fin 3 :=
  ![![0, 2, 1], ![2, 0, 1], ![2, 1, 0]]

/-- The orders 1,3,2 and 2,3,1 select different events; 3,2,1 selects neither. -/
theorem small_pair_order_examples :
    (∀ i, Function.Bijective (small_example_ranks i)) ∧
    Separates (small_example_ranks 0) (small_first 0) (small_second 0) ∧
    Separates (small_example_ranks 1) (small_first 1) (small_second 1) ∧
    ¬ Separates (small_example_ranks 2) (small_first 0) (small_second 0) ∧
    ¬ Separates (small_example_ranks 2) (small_first 1) (small_second 1) := by
  have inj : ∀ i x y : Fin 3, small_example_ranks i x = small_example_ranks i y → x = y := by decide
  have surj : ∀ i y : Fin 3, ∃ x : Fin 3, small_example_ranks i x = y := by decide
  refine ⟨fun i => ⟨fun {_ _} => inj i _ _, surj i⟩, ?_⟩
  unfold Separates
  decide

/-- The rank function of the order 3,1,4,2 on four labels encoded as 0–3. -/
def four_label_rank : Fin 4 → Fin 4 := ![1, 3, 0, 2]

/-- The six two-element prefixes give equal probabilities, and this order selects {1,3}. -/
theorem four_label_pair_example :
    let ground : Finset (Fin 4) := univ
    let pairs := ground.powersetCard 2
    pairs.card = 6 ∧
      (∀ a ∈ pairs,
        ((separation_orders a (ground \ a)).card : ℚ) / Fintype.card (LabelOrder (Fin 4)) = 1 / 6) ∧
      ({0, 2} : Finset (Fin 4)) ∈ pairs ∧
      Separates four_label_rank {0, 2} (ground \ {0, 2}) ∧
      ∃! a, a ∈ pairs ∧ Separates four_label_rank a (ground \ a) := by
  dsimp only
  have inj : ∀ x y : Fin 4, four_label_rank x = four_label_rank y → x = y := by decide
  have surj : ∀ y : Fin 4, ∃ x : Fin 4, four_label_rank x = y := by decide
  let order : LabelOrder (Fin 4) := Equiv.ofBijective four_label_rank ⟨fun {_ _} => inj _ _, surj⟩
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · intro a ha
    obtain ⟨ha, ha_count⟩ := mem_powersetCard.mp ha
    have complement_count : (univ \ a).card = 2 := by rw [card_sdiff_of_subset ha, card_univ, Fintype.card_fin, ha_count]
    rw [separation_probability disjoint_sdiff_self_right, ha_count, complement_count]
    norm_num [Nat.choose]
  · unfold Separates
    decide
  · exact unique_separating_prefix order univ (by decide)

/-- A six-label antichain with the two given layer counts has at most eight triples by LYM. -/
theorem lym_three_element_layer_bound (family : Finset (Finset (Fin 6)))
    (antichain : IsAntichain (· ⊆ ·) (family : Set (Finset (Fin 6))))
    (pairs : (family.slice 2).card = 5) (quadruples : (family.slice 4).card = 4) :
    (family.slice 3).card ≤ 8 := by
  classical
  let w r := ((family.slice r).card : ℚ) / ((6 : ℕ).choose r : ℚ)
  have total : ∑ r ∈ range 7, w r ≤ 1 := by
    simpa [w] using (Finset.lubell_yamamoto_meshalkin_inequality_sum_card_div_choose
      (𝕜 := ℚ) antichain)
  have included : ({2, 3, 4} : Finset ℕ) ⊆ range 7 := by decide
  have restricted : (∑ r ∈ ({2, 3, 4} : Finset ℕ), w r) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg included
      (fun r _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans total
  have three_layers : w 2 + w 3 + w 4 ≤ 1 := by
    simpa [sum_insert, add_assoc] using restricted
  have upper : ((family.slice 3).card : ℚ) ≤ 8 := by
    simp only [w, pairs, quadruples] at three_layers
    norm_num [Nat.choose] at three_layers
    linarith
  exact_mod_cast upper

/-- Five pairs through a fixed label and four four-sets avoiding it attain both given counts. -/
theorem lym_given_layers_are_feasible :
    ∃ family : Finset (Finset (Fin 6)),
      IsAntichain (· ⊆ ·) (family : Set (Finset (Fin 6))) ∧
      (family.slice 2).card = 5 ∧ (family.slice 4).card = 4 := by
  let family : Finset (Finset (Fin 6)) :=
    {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5},
     {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}}
  have property : ∀ a b : family, (a : Finset (Fin 6)) ≠ b.val → ¬ a.val ⊆ b.val := by decide
  refine ⟨family, ?_, by decide, by decide⟩
  intro a ha b hb hne
  exact property ⟨a, ha⟩ ⟨b, hb⟩ hne

/-- A bound on the combined sizes of each set pair yields the middle binomial bound. -/
theorem set_pair_card_le_middle {α ι : Type*} [Fintype α] [DecidableEq α]
    (indices : Finset ι) (first second : ι → Finset α) (d : ℕ)
    (apart : ∀ i ∈ indices, Disjoint (first i) (second i))
    (cross : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j → ∃ x ∈ first i, x ∈ second j)
    (total_le : ∀ i ∈ indices, (first i).card + (second i).card ≤ d) :
    indices.card ≤ d.choose (d / 2) := by
  classical
  let maximum := d.choose (d / 2)
  have maximum_pos : (0 : ℚ) < maximum := by exact_mod_cast Nat.choose_pos (Nat.div_le_self d 2)
  have comparison (i : ι) (hi : i ∈ indices) :
      (maximum : ℚ)⁻¹ ≤
        (((first i).card + (second i).card).choose (first i).card : ℚ)⁻¹ := by
    have bound :
        ((first i).card + (second i).card).choose (first i).card ≤ maximum :=
      (Nat.choose_le_choose _ (total_le i hi)).trans (Nat.choose_le_middle _ _)
    have positive : (0 : ℚ) < ((first i).card + (second i).card).choose (first i).card := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right (first i).card (second i).card)
    exact inv_anti₀ positive (by exact_mod_cast bound)
  have total : (indices.card : ℚ) / maximum ≤ 1 := by
    calc
      _ = ∑ _i ∈ indices, ((maximum : ℚ)⁻¹) := by simp [div_eq_mul_inv, nsmul_eq_mul]
      _ ≤ _ := (sum_le_sum comparison).trans (bollobas_set_pairs indices first second apart cross)
  have bound := (div_le_iff₀ maximum_pos).mp total
  rw [one_mul] at bound
  exact_mod_cast bound

/-- The middle layer paired with complements attains the combined-size bound. -/
theorem middle_pairs_attain_bound (d : ℕ) :
    let ground : Finset (Fin d) := univ
    let family := ground.powersetCard (d / 2)
    family.card = d.choose (d / 2) ∧
      (∀ s ∈ family, s.card + (ground \ s).card = d ∧ Disjoint s (ground \ s)) ∧
      (∀ s ∈ family, ∀ t ∈ family, s ≠ t → ∃ x ∈ s, x ∈ ground \ t) := by
  let ground : Finset (Fin d) := univ
  let family := ground.powersetCard (d / 2)
  have balanced := complement_set_pairs (d / 2) (d - d / 2)
  rw [Nat.add_sub_of_le (Nat.div_le_self d 2)] at balanced
  change family.card = _ ∧ _ ∧ _ at *
  refine ⟨balanced.1, ?_, balanced.2.2.1⟩
  intro s hs
  obtain ⟨hs₁, hs₂, apart⟩ := balanced.2.1 s hs
  exact ⟨by omega, apart⟩

/-- When the combined size is zero, the middle-layer construction is the sole empty pair. -/
theorem zero_size_middle_pair :
    let ground : Finset (Fin 0) := univ
    ground.powersetCard 0 = {∅} ∧ ground \ (∅ : Finset (Fin 0)) = ∅ := by
  decide

end MathLibrary.Combinatorics.SetPairs
