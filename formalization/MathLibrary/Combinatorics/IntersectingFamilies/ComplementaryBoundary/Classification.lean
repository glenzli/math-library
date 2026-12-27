import Mathlib.Combinatorics.SetFamily.Intersecting
import Mathlib.Data.Finset.Slice
import Mathlib.Data.Finset.Sups
import Mathlib.Data.Fintype.Powerset

/-!
# Intersecting families at the complementary boundary

In the middle layer, disjoint sets are complementary. An intersecting family and
its complement-image are disjoint subfamilies of that layer. They fill the layer
exactly when one set has been selected from every complementary pair.
-/

open scoped FinsetFamily

namespace MathLibrary.Combinatorics.IntersectingFamilies.ComplementaryBoundary

variable {α : Type*} [Fintype α]

/-- Every maximum intersecting family of singletons has a common label. -/
theorem maximum_singletons_have_common_label {F : Finset (Finset α)}
    (hU : (F : Set (Finset α)).Sized 1)
    (hMax : F.card = (Fintype.card α - 1).choose 0) :
    ∃ c : α, ∀ A ∈ F, c ∈ A := by
  have hf : F.card = 1 := by simpa using hMax
  obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hf
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp (hU (Finset.mem_singleton_self A))
  exact ⟨c, by simp⟩

variable [DecidableEq α]

private theorem card_complement_at_boundary {k : ℕ} (hn : Fintype.card α = 2 * k)
    {A : Finset α} (hA : A.card = k) : (Aᶜ).card = k := by
  rw [Finset.card_compl, hn, hA]
  omega

/-- At `n = 2k`, disjoint `k`-sets are complementary. -/
theorem disjoint_iff_eq_compl {k : ℕ} (hn : Fintype.card α = 2 * k)
    {A B : Finset α} (hA : A.card = k) (hB : B.card = k) :
    Disjoint A B ↔ B = Aᶜ := by
  constructor
  · intro h
    exact Finset.eq_of_subset_of_card_le (le_compl_iff_disjoint_right.mpr h.symm)
      (by rw [card_complement_at_boundary hn hA, hB])
  · rintro rfl
    exact disjoint_compl_right

/-- A middle-layer family is intersecting exactly when it contains at most one member
of every complementary pair. -/
theorem intersecting_iff_at_most_one {k : ℕ} (hn : Fintype.card α = 2 * k)
    {F : Finset (Finset α)} (hU : (F : Set (Finset α)).Sized k) :
    (F : Set (Finset α)).Intersecting ↔ ∀ ⦃A : Finset α⦄, A ∈ F → Aᶜ ∉ F := by
  constructor
  · exact fun h _ hA => h.compl_notMem hA
  · intro h A hA B hB hd
    exact h hA ((disjoint_iff_eq_compl hn (hU hA) (hU hB)).mp hd ▸ hB)

/-- The number of middle-layer sets is twice the classical intersecting-family bound. -/
theorem middle_choose_twice {n k : ℕ} (hn : n = 2 * k) (hk : 1 ≤ k) :
    n.choose k = 2 * (n - 1).choose (k - 1) := by
  have hn' : n - 1 + 1 = n := by omega
  have hk' : k - 1 + 1 = k := by omega
  have hs := Nat.choose_symm (n := n - 1) (k := k) (by omega)
  rw [show n - 1 - k = k - 1 by omega] at hs
  simpa only [hn', hk', ← hs, Nat.two_mul] using Nat.choose_succ_succ' (n - 1) (k - 1)

private theorem union_complements_subset_layer {F : Finset (Finset α)} {k : ℕ}
    (hn : Fintype.card α = 2 * k) (hU : (F : Set (Finset α)).Sized k) :
    F ∪ Fᶜˢ ⊆ (Finset.univ : Finset α).powersetCard k := by
  intro A hA
  rw [Finset.mem_union, Finset.mem_compls] at hA
  refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, ?_⟩
  rcases hA with h | h
  · exact hU h
  · simpa only [compl_compl] using card_complement_at_boundary hn (hU h)

private theorem union_complements_card {F : Finset (Finset α)}
    (hF : (F : Set (Finset α)).Intersecting) : (F ∪ Fᶜˢ).card = 2 * F.card := by
  have hh : Disjoint F Fᶜˢ := hF.disjoint_map_compl
  rw [Finset.card_union_of_disjoint hh, Finset.card_compls, Nat.two_mul]

/-- The complementary-pair bound on a middle-layer intersecting family. -/
theorem card_le_boundary {k : ℕ} (hn : Fintype.card α = 2 * k) (hk : 1 ≤ k)
    {F : Finset (Finset α)} (hU : (F : Set (Finset α)).Sized k)
    (hF : (F : Set (Finset α)).Intersecting) :
    F.card ≤ (Fintype.card α - 1).choose (k - 1) := by
  have h := Finset.card_le_card (union_complements_subset_layer hn hU)
  rw [union_complements_card hF, Finset.card_powersetCard, Finset.card_univ,
    middle_choose_twice hn hk] at h
  omega

/-- At the maximum size, the family consists of exactly one member of every complementary
pair. Conversely, any such choice is intersecting and has that size. -/
theorem maximum_iff_complementary_choice {k : ℕ}
    (hn : Fintype.card α = 2 * k) (hk : 1 ≤ k) {F : Finset (Finset α)}
    (hU : (F : Set (Finset α)).Sized k) :
    ((F : Set (Finset α)).Intersecting ∧ F.card = (Fintype.card α - 1).choose (k - 1)) ↔
      ∀ A : Finset α, A.card = k → (A ∈ F ↔ Aᶜ ∉ F) := by
  let layer := (Finset.univ : Finset α).powersetCard k
  have hLayer : layer.card = 2 * (Fintype.card α - 1).choose (k - 1) := by
    change ((Finset.univ : Finset α).powersetCard k).card = _
    rw [Finset.card_powersetCard, Finset.card_univ, middle_choose_twice hn hk]
  constructor
  · rintro ⟨hF, hCard⟩ A hA
    have cover : F ∪ Fᶜˢ = layer := by
      apply Finset.eq_of_subset_of_card_le (union_complements_subset_layer hn hU)
      rw [hLayer, union_complements_card hF, hCard]
    have h : A ∈ layer := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA⟩
    rw [← cover, Finset.mem_union, Finset.mem_compls] at h
    exact ⟨fun hAF => hF.compl_notMem hAF, fun hnAc => h.resolve_right hnAc⟩
  · intro choice
    have hF : (F : Set (Finset α)).Intersecting :=
      (intersecting_iff_at_most_one hn hU).mpr (fun A hA => (choice A (hU hA)).mp hA)
    have cover : F ∪ Fᶜˢ = layer := by
      apply le_antisymm (union_complements_subset_layer hn hU)
      intro A hA
      have hAc := (Finset.mem_powersetCard.mp hA).2
      rw [Finset.mem_union, Finset.mem_compls]
      by_cases h : A ∈ F
      · exact Or.inl h
      · right
        by_contra hC
        exact h ((choice A hAc).mpr hC)
    have hc := congrArg Finset.card cover
    rw [union_complements_card hF, hLayer] at hc
    exact ⟨hF, by omega⟩

/-- Any fixed ground-set element selects one set from each complementary pair, so the
complementary-pair bound is attained. -/
theorem exists_boundary_maximum {k : ℕ} (hn : Fintype.card α = 2 * k) (hk : 1 ≤ k) :
    ∃ F : Finset (Finset α), (F : Set (Finset α)).Sized k ∧
      (F : Set (Finset α)).Intersecting ∧ F.card = (Fintype.card α - 1).choose (k - 1) := by
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  let F := ((Finset.univ : Finset α).powersetCard k).filter (fun A => c ∈ A)
  have hU : (F : Set (Finset α)).Sized k := by
    intro A hA
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
  refine ⟨F, hU, (maximum_iff_complementary_choice hn hk hU).mpr ?_⟩
  intro A hA
  have hAc := card_complement_at_boundary hn hA
  simp [F, hA, hAc]

/-- Three two-sets on four labels, with no label common to all of them. -/
def triangle_family : Finset (Finset (Fin 4)) := {{1, 2}, {1, 3}, {2, 3}}

/-- The first positive middle layer admitting a nonstar maximum is the layer of
two-sets on four labels, witnessed by the three edges on labels 1, 2, and 3. -/
theorem triangle_boundary_example :
    (triangle_family : Set (Finset (Fin 4))).Sized 2 ∧
    (triangle_family : Set (Finset (Fin 4))).Intersecting ∧
    triangle_family.card = 3 ∧
    (∀ A : Finset (Fin 4), A.card = 2 → (A ∈ triangle_family ↔ Aᶜ ∉ triangle_family)) ∧
    (¬ ∃ c : Fin 4, ∀ A ∈ triangle_family, c ∈ A) := by
  have hU : (triangle_family : Set (Finset (Fin 4))).Sized 2 := by
    change ∀ A : Finset (Fin 4), A ∈ triangle_family → A.card = 2
    decide
  have choice : ∀ A : Finset (Fin 4), A.card = 2 →
      (A ∈ triangle_family ↔ Aᶜ ∉ triangle_family) := by decide
  have h := (maximum_iff_complementary_choice (by decide) (by decide) hU).mpr choice
  exact ⟨hU, h.1, h.2.trans (by decide), choice, by decide⟩

end MathLibrary.Combinatorics.IntersectingFamilies.ComplementaryBoundary
