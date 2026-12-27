import MathLibrary.Combinatorics.IntersectingFamilies.ShiftPreservation.Singleton
import MathLibrary.Combinatorics.IntersectingFamilies.ReverseShifting.Star
import MathLibrary.Combinatorics.IntersectingFamilies.ComplementaryBoundary.Classification
import MathLibrary.Combinatorics.IntersectingFamilies.ShiftedStars.Extremal

namespace MathLibrary.Combinatorics.IntersectingFamilies

open Finset
open ShiftPreservation ReverseShifting
open scoped FinsetFamily

/-- Erasing the center of every member identifies a uniform star with the lower layer
of the ground set with its center removed. -/
theorem uniform_star_card {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) (center : α) :
    (uniform_star k center).card = (Fintype.card α - 1).choose (k - 1) := by
  let layer := ((univ : Finset α).erase center).powersetCard (k - 1)
  have layer_card : layer.card = (Fintype.card α - 1).choose (k - 1) := by
    dsimp [layer]
    rw [card_powersetCard, card_erase_of_mem (mem_univ center), card_univ]
  rw [← layer_card]
  refine card_bij' (fun A _ => A.erase center) (fun B _ => insert center B) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨size, has_center⟩ := mem_uniform_star.mp hA
    refine mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem has_center, size]⟩
    intro a ha
    exact mem_erase.mpr ⟨(mem_erase.mp ha).1, mem_univ _⟩
  · intro B hB
    have h := mem_powersetCard.mp hB
    have absent : center ∉ B := fun hc => (mem_erase.mp (h.1 hc)).1 rfl
    exact mem_uniform_star.mpr ⟨by rw [card_insert_of_notMem absent, h.2]; omega, mem_insert_self _ _⟩
  · intro A hA
    exact insert_erase (mem_uniform_star.mp hA).2
  · intro B hB
    have h := mem_powersetCard.mp hB
    exact erase_insert (fun hc => (mem_erase.mp (h.1 hc)).1 rfl)

/-- Any two members of a star both contain its center. -/
theorem uniform_star_intersecting {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (center : α) :
    (uniform_star k center : Set (Finset α)).Intersecting := by
  intro A hA B hB distinct
  exact Finset.disjoint_left.mp distinct (mem_uniform_star.mp hA).2 (mem_uniform_star.mp hB).2

/-- If an actual finite sequence of proper shifts ends at a star in the strict range,
the original uniform intersecting family was also a star. -/
theorem star_of_shift_path {n k : ℕ} {F G : Finset (Finset (Fin n))}
    (positive : 1 ≤ k) (strict_range : 2 * k < n)
    (path : Relation.ReflTransGen ProperShift F G)
    (uniform : (F : Set (Finset (Fin n))).Sized k)
    (intersecting : (F : Set (Finset (Fin n))).Intersecting)
    (terminal : ∃ c, G = uniform_star k c) :
    ∃ c, F = uniform_star k c := by
  revert uniform intersecting
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _; exact terminal
  | @head A B step _ ih =>
    intro uniform intersecting
    obtain ⟨i, j, hij, rfl, _⟩ := step
    obtain ⟨center, shifted⟩ := ih
      (uniform.uvCompression (by simp))
      (singleton_shift_intersecting (ne_of_lt hij) intersecting)
    exact star_of_singleton_compression (ne_of_lt hij) positive (by simpa using strict_range)
      (fun _ hA => uniform hA) intersecting shifted

/-- In the strict range, the maximum intersecting uniform families are exactly the stars. -/
theorem ekr_strict_equality_iff {n k : ℕ} {F : Finset (Finset (Fin n))}
    (positive : 1 ≤ k) (strict_range : 2 * k < n) (uniform : (F : Set (Finset (Fin n))).Sized k) :
    ((F : Set (Finset (Fin n))).Intersecting ∧ F.card = (n - 1).choose (k - 1)) ↔
      ∃ c : Fin n, F = uniform_star k c := by
  constructor
  · rintro ⟨intersecting, maximum⟩
    obtain ⟨G, path, shifted, card, keep_intersection, keep_size⟩ := exists_shifted_family F
    obtain ⟨center, centered⟩ := ShiftedStars.shifted_extremal_is_star n k G positive strict_range
      (keep_size k uniform) (keep_intersection intersecting) shifted (card.trans maximum)
    have terminal : G = uniform_star k center := by
      ext A
      exact (centered A).trans mem_uniform_star.symm
    exact star_of_shift_path positive strict_range path uniform intersecting ⟨center, terminal⟩
  · rintro ⟨center, rfl⟩
    exact ⟨uniform_star_intersecting k center, by simpa using uniform_star_card positive center⟩

/-- In the balanced case every complementary pair contributes exactly one set;
in the strict case the extremal family is a star. -/
theorem ekr_equality_classification {n k : ℕ} {F : Finset (Finset (Fin n))}
    (positive : 1 ≤ k) (range : 2 * k ≤ n) (uniform : (F : Set (Finset (Fin n))).Sized k) :
    ((F : Set (Finset (Fin n))).Intersecting ∧ F.card = (n - 1).choose (k - 1)) ↔
      if 2 * k < n then ∃ c : Fin n, F = uniform_star k c
      else ∀ A : Finset (Fin n), A.card = k → (A ∈ F ↔ Aᶜ ∉ F) := by
  by_cases strict_range : 2 * k < n
  · rw [if_pos strict_range]
    exact ekr_strict_equality_iff positive strict_range uniform
  · rw [if_neg strict_range]
    have balance : Fintype.card (Fin n) = 2 * k := by
      rw [Fintype.card_fin]
      omega
    simpa only [Fintype.card_fin] using
      (ComplementaryBoundary.maximum_iff_complementary_choice balance positive uniform)

end MathLibrary.Combinatorics.IntersectingFamilies
