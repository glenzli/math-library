import MathLibrary.Combinatorics.IntersectingFamilies.EKREquality.Classification
import Mathlib.Combinatorics.SetFamily.KruskalKatona

/-!
# Worked examples of shifts and intersecting families

A numeral `i : Fin n` represents the textbook label `i + 1`.
The shifts below are the same singleton compressions used in the general proofs.
-/

open scoped FinsetFamily

namespace MathLibrary.Combinatorics.IntersectingFamilies.WorkedExamples

open Finset ShiftPreservation ReverseShifting

def star_before_shift : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {1, 3}}

theorem first_shift_and_potential :
    𝓒 ({0} : Finset (Fin 4)) {1} star_before_shift = {{0, 1}, {0, 2}, {0, 3}} ∧
    shiftPotential star_before_shift = 14 ∧
    shiftPotential (𝓒 ({0} : Finset (Fin 4)) {1} star_before_shift) = 12 := by
  decide

theorem shift_fixed_when_target_occurs :
    𝓒 ({0} : Finset (Fin 4)) {1} {{0, 2}, {1, 2}} = {{0, 2}, {1, 2}} := by
  decide

def disjoint_before_shift : Finset (Finset (Fin 4)) := {{0, 2}, {1, 3}}

theorem disjoint_before_shift_is_not_intersecting :
    ¬ (disjoint_before_shift : Set (Finset (Fin 4))).Intersecting := by
  intro h
  exact h (show ({0, 2} : Finset (Fin 4)) ∈ disjoint_before_shift by decide)
    (show ({1, 3} : Finset (Fin 4)) ∈ disjoint_before_shift by decide) (by decide)

theorem shift_can_create_intersection :
    𝓒 ({0} : Finset (Fin 4)) {1} disjoint_before_shift = {{0, 2}, {0, 3}} ∧
    (𝓒 ({0} : Finset (Fin 4)) {1} disjoint_before_shift : Set (Finset (Fin 4))).Intersecting := by
  have output : 𝓒 ({0} : Finset (Fin 4)) {1} disjoint_before_shift = {{0, 2}, {0, 3}} := by decide
  refine ⟨output, ?_⟩
  rw [output]
  change ∀ A : Finset (Fin 4), A ∈ ({{0, 2}, {0, 3}} : Finset (Finset (Fin 4))) →
    ∀ B : Finset (Fin 4), B ∈ ({{0, 2}, {0, 3}} : Finset (Finset (Fin 4))) → ¬ Disjoint A B
  decide

theorem four_label_complement_pairs :
    ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} ∧
    ({0, 2} : Finset (Fin 4))ᶜ = {1, 3} ∧
    ({0, 3} : Finset (Fin 4))ᶜ = {1, 2} ∧
    (univ : Finset (Fin 4)).powersetCard 2 = {{0, 1}, {2, 3}, {0, 2}, {1, 3}, {0, 3}, {1, 2}} := by
  decide

/-- All intersecting size-three families in the layer of two-sets on four points. -/
def maximum_four_families : Finset (Finset (Finset (Fin 4))) :=
  (((univ : Finset (Fin 4)).powersetCard 2).powersetCard 3).filter
    (fun F => ∀ A ∈ F, ∀ B ∈ F, ¬ Disjoint A B)

theorem mem_maximum_four_families (F : Finset (Finset (Fin 4))) :
    F ∈ maximum_four_families ↔ (F : Set (Finset (Fin 4))).Sized 2 ∧
      (F : Set (Finset (Fin 4))).Intersecting ∧ F.card = 3 := by
  rw [maximum_four_families, mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨layer, card⟩, intersecting⟩
    exact ⟨fun _ h => (mem_powersetCard.mp (layer h)).2, intersecting, card⟩
  · rintro ⟨uniform, intersecting, card⟩
    exact ⟨⟨fun A hA => mem_powersetCard.mpr ⟨subset_univ A, uniform hA⟩, card⟩, intersecting⟩

theorem maximum_four_is_complementary_selection {F : Finset (Finset (Fin 4))}
    (uniform : (F : Set (Finset (Fin 4))).Sized 2) :
    F ∈ maximum_four_families ↔ ∀ A : Finset (Fin 4), A.card = 2 → (A ∈ F ↔ Aᶜ ∉ F) := by
  rw [mem_maximum_four_families, and_iff_right uniform]
  exact ComplementaryBoundary.maximum_iff_complementary_choice (by decide) (by decide) uniform

theorem four_label_extremal_family_count : maximum_four_families.card = 8 := by
  decide

theorem four_label_star_count :
    ((univ : Finset (Fin 4)).image (uniform_star 2)) ⊆ maximum_four_families ∧
    ((univ : Finset (Fin 4)).image (uniform_star 2)).card = 4 := by
  decide

theorem four_label_triangle :
    ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4))) ∈ maximum_four_families ∧
    ¬ ∃ c : Fin 4, ∀ A ∈ ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 4))), c ∈ A := by
  decide

theorem four_label_bound {F : Finset (Finset (Fin 4))}
    (uniform : (F : Set (Finset (Fin 4))).Sized 2)
    (intersecting : (F : Set (Finset (Fin 4))).Intersecting) : F.card ≤ 3 :=
  ComplementaryBoundary.card_le_boundary (by decide) (by decide) uniform intersecting

/-- Every triple on five points meets every other triple. The full layer attains the bound. -/
theorem triple_maximum_five :
    (∀ F : Finset (Finset (Fin 5)), (F : Set (Finset (Fin 5))).Sized 3 → F.card ≤ 10) ∧
    ((univ : Finset (Fin 5)).powersetCard 3 : Set (Finset (Fin 5))).Sized 3 ∧
    ((univ : Finset (Fin 5)).powersetCard 3 : Set (Finset (Fin 5))).Intersecting ∧
    ((univ : Finset (Fin 5)).powersetCard 3).card = 10 := by
  refine ⟨?_, (fun _ h => (mem_powersetCard.mp h).2), ?_, by decide⟩
  · intro F hU
    have hsub : F ⊆ (univ : Finset (Fin 5)).powersetCard 3 :=
      fun A hA => mem_powersetCard.mpr ⟨subset_univ A, hU hA⟩
    exact card_le_card hsub
  · intro A hA B hB hDisjoint
    have upper := card_le_card (subset_univ (A ∪ B))
    rw [card_union_of_disjoint hDisjoint, (mem_powersetCard.mp hA).2,
      (mem_powersetCard.mp hB).2, card_univ, Fintype.card_fin] at upper
    omega

private theorem triple_star_properties {n : ℕ} (center : Fin n) :
    (uniform_star 3 center : Set (Finset (Fin n))).Sized 3 ∧
    (uniform_star 3 center : Set (Finset (Fin n))).Intersecting ∧
    (uniform_star 3 center).card = (n - 1).choose 2 := by
  refine ⟨(fun _ h => (mem_uniform_star.mp h).1), uniform_star_intersecting 3 center, ?_⟩
  simpa only [Fintype.card_fin] using uniform_star_card (by decide : 1 ≤ 3) center

/-- In the balanced case the complementary-pair bound is attained by the indicated star. -/
theorem triple_maximum_six :
    (∀ F : Finset (Finset (Fin 6)), (F : Set (Finset (Fin 6))).Sized 3 →
      (F : Set (Finset (Fin 6))).Intersecting → F.card ≤ 10) ∧
    (uniform_star 3 (0 : Fin 6) : Set (Finset (Fin 6))).Sized 3 ∧
    (uniform_star 3 (0 : Fin 6) : Set (Finset (Fin 6))).Intersecting ∧
    (uniform_star 3 (0 : Fin 6)).card = 10 := by
  exact ⟨fun _ hU hI => ComplementaryBoundary.card_le_boundary (by decide) (by decide) hU hI,
    triple_star_properties 0⟩

/-- In the strict range the EKR bound is attained by the indicated star. -/
theorem triple_maximum_seven :
    (∀ F : Finset (Finset (Fin 7)), (F : Set (Finset (Fin 7))).Sized 3 →
      (F : Set (Finset (Fin 7))).Intersecting → F.card ≤ 15) ∧
    (uniform_star 3 (0 : Fin 7) : Set (Finset (Fin 7))).Sized 3 ∧
    (uniform_star 3 (0 : Fin 7) : Set (Finset (Fin 7))).Intersecting ∧
    (uniform_star 3 (0 : Fin 7)).card = 15 := by
  exact ⟨fun _ hU hI => Finset.erdos_ko_rado hI hU (by decide), triple_star_properties 0⟩

def last_label_counterexample : Finset (Finset (Fin 6)) := {{0, 1, 5}, {2, 3, 5}}

theorem last_label_counterexample_split :
    (last_label_counterexample : Set (Finset (Fin 6))).Sized 3 ∧
    (last_label_counterexample : Set (Finset (Fin 6))).Intersecting ∧
    erase_last last_label_counterexample 5 = {{0, 1}, {2, 3}} := by
  refine ⟨?_, ?_, by decide⟩
  · change ∀ A : Finset (Fin 6), A ∈ last_label_counterexample → A.card = 3
    decide
  · change ∀ A : Finset (Fin 6), A ∈ last_label_counterexample →
      ∀ B : Finset (Fin 6), B ∈ last_label_counterexample → ¬ Disjoint A B
    decide

theorem last_label_counterexample_erased_not_intersecting :
    ¬ (erase_last last_label_counterexample 5 : Set (Finset (Fin 6))).Intersecting := by
  rw [last_label_counterexample_split.2.2]
  intro h
  exact h (show ({0, 1} : Finset (Fin 6)) ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 6))) by decide)
    (show ({2, 3} : Finset (Fin 6)) ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 6))) by decide)
    (by decide)

theorem last_label_counterexample_not_shifted :
    𝓒 ({4} : Finset (Fin 6)) {5} last_label_counterexample = {{0, 1, 4}, {2, 3, 4}} ∧
    ¬ IsShifted last_label_counterexample := by
  have actual : 𝓒 ({4} : Finset (Fin 6)) {5} last_label_counterexample = {{0, 1, 4}, {2, 3, 4}} := by decide
  refine ⟨actual, ?_⟩
  intro h
  have different : 𝓒 ({4} : Finset (Fin 6)) {5} last_label_counterexample ≠ last_label_counterexample := by
    rw [actual]
    decide
  exact different (h 4 5 (by decide))

end MathLibrary.Combinatorics.IntersectingFamilies.WorkedExamples
