import Mathlib.Combinatorics.SetFamily.Compression.UV
import Mathlib.Combinatorics.SetFamily.Intersecting
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Preservation under singleton compression

Mathlib's UV-compression preserves the cardinality of the family and preserves
uniformity for blocks of equal size. The singleton case also preserves intersection.
For ordered labels, an actual change strictly decreases the sum of their weights.
-/

open scoped BigOperators FinsetFamily

namespace MathLibrary.Combinatorics.IntersectingFamilies.ShiftPreservation

variable {α : Type*} [DecidableEq α]

private theorem sup_sdiff_singletons (A : Finset α) {i j : α} (hij : i ≠ j) :
    (A ⊔ {i}) \ {j} = insert i (A.erase j) := by
  change (A ∪ {i}) \ {j} = insert i (A.erase j)
  rw [Finset.union_singleton, Finset.sdiff_singleton_eq_erase, Finset.erase_insert_of_ne hij]

private theorem new_member_not_disjoint {F : Finset (Finset α)} {i j : α}
    (hij : i ≠ j) (hF : (F : Set (Finset α)).Intersecting)
    {A B : Finset α} (hA : A ∈ 𝓒 ({i} : Finset α) {j} F)
    (hANew : A ∉ F) (hB : B ∈ 𝓒 ({i} : Finset α) {j} F) :
    ¬ Disjoint A B := by
  intro hAB
  have hiA : i ∈ A := Finset.singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem hA hANew)
  have hiB : i ∉ B := Finset.disjoint_left.mp hAB hiA
  have hBOriginal : B ∈ F := by
    by_contra h
    exact hiB (Finset.singleton_subset_iff.mp (UV.le_of_mem_compression_of_notMem hB h))
  have hAOriginal : insert j (A.erase i) ∈ F := by
    rw [← sup_sdiff_singletons A (Ne.symm hij)]
    exact UV.sup_sdiff_mem_of_mem_compression_of_notMem hA hANew
  have hEraseB : Disjoint (A.erase i) B :=
    Finset.disjoint_of_subset_left (Finset.erase_subset _ _) hAB
  have hjB : j ∈ B := by
    by_contra hj
    exact hF hAOriginal hBOriginal (Finset.disjoint_insert_left.mpr ⟨hj, hEraseB⟩)
  have hBReplacement : insert i (B.erase j) ∈ F := by
    rw [← sup_sdiff_singletons B hij]
    exact UV.sup_sdiff_mem_of_mem_compression hB (Finset.singleton_subset_iff.mpr hjB)
      (Finset.disjoint_singleton_left.mpr hiB)
  have hDisjoint : Disjoint (insert j (A.erase i)) (insert i (B.erase j)) := by
    rw [Finset.disjoint_insert_left, Finset.disjoint_insert_right]
    exact ⟨by simp [Ne.symm hij], Finset.notMem_erase _ _,
      Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hEraseB⟩
  exact hF hAOriginal hBReplacement hDisjoint

/-- Singleton UV-compression preserves the intersecting-family property. -/
theorem singleton_shift_intersecting {F : Finset (Finset α)} {i j : α}
    (hij : i ≠ j) (hF : (F : Set (Finset α)).Intersecting) :
    (𝓒 ({i} : Finset α) {j} F : Set (Finset α)).Intersecting := by
  intro A hA B hB hAB
  by_cases hAOriginal : A ∈ F
  · by_cases hBOriginal : B ∈ F
    · exact hF hAOriginal hBOriginal hAB
    · exact new_member_not_disjoint hij hF hB hBOriginal hA hAB.symm
  · exact new_member_not_disjoint hij hF hA hAOriginal hB hAB

private theorem compress_of_eligible {i j : α} (hij : i ≠ j) {A : Finset α}
    (hi : i ∉ A) (hj : j ∈ A) : UV.compress ({i} : Finset α) {j} A = insert i (A.erase j) :=
  (UV.compress_of_disjoint_of_le (Finset.disjoint_singleton_left.mpr hi)
    (Finset.singleton_subset_iff.mpr hj)).trans (sup_sdiff_singletons A hij)

private theorem compression_eq_of_targets {F : Finset (Finset α)} {i j : α}
    (h : ∀ A ∈ F, UV.compress ({i} : Finset α) {j} A ∈ F) :
    𝓒 ({i} : Finset α) {j} F = F := by
  apply Finset.eq_of_subset_of_card_le
  · intro A hA
    rcases UV.mem_compression.mp hA with hA | ⟨_, B, hB, rfl⟩
    · exact hA.1
    · exact h B hB
  · rw [UV.card_compression]

variable {n : ℕ}

private def labelSum (A : Finset (Fin n)) : ℕ := ∑ a ∈ A, (a.val + 1)

/-- The sum of the one-based labels over all members of the family. -/
def shiftPotential (F : Finset (Finset (Fin n))) : ℕ := ∑ A ∈ F, labelSum A

private theorem compress_label_sum {i j : Fin n} (hij : i < j) {A : Finset (Fin n)}
    (hi : i ∉ A) (hj : j ∈ A) :
    labelSum (UV.compress ({i} : Finset (Fin n)) {j} A) + (j.val - i.val) = labelSum A := by
  rw [compress_of_eligible (ne_of_lt hij) hi hj]
  unfold labelSum
  rw [Finset.sum_insert (fun h => hi (Finset.mem_of_mem_erase h)), ← Finset.sum_erase_add A _ hj]
  have hval : i.val < j.val := hij
  omega

/-- A singleton shift toward a smaller label strictly decreases the potential if it
actually changes the family. -/
theorem singleton_shift_potential_lt {F : Finset (Finset (Fin n))} {i j : Fin n}
    (hij : i < j) (hne : 𝓒 ({i} : Finset (Fin n)) {j} F ≠ F) :
    shiftPotential (𝓒 ({i} : Finset (Fin n)) {j} F) < shiftPotential F := by
  let C := UV.compress ({i} : Finset (Fin n)) {j}
  let kept := F.filter (fun A => C A ∈ F)
  let moved := F.filter (fun A => C A ∉ F)
  have input : kept ∪ moved = F := Finset.filter_union_filter_not_eq _ _
  have output : 𝓒 ({i} : Finset (Fin n)) {j} F = kept ∪ moved.image C := by
    simp only [UV.compression, Finset.filter_image, kept, moved, C]
  have inputDisjoint : Disjoint kept moved := Finset.disjoint_filter_filter_not _ _ _
  have outputDisjoint : Disjoint kept (moved.image C) := by
    simpa only [Finset.filter_image] using
      UV.compress_disjoint (s := F) (u := ({i} : Finset (Fin n))) (v := {j})
  have hneMoved : moved.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    have heq : kept = F := by simpa only [h, Finset.union_empty] using input
    exact hne (by rw [output, h, Finset.image_empty, Finset.union_empty, heq])
  have movedSum : (∑ A ∈ moved, labelSum (C A)) < ∑ A ∈ moved, labelSum A := by
    apply Finset.sum_lt_sum_of_nonempty hneMoved
    intro A hA
    have hp := Finset.mem_filter.mp hA
    have hCond : Disjoint ({i} : Finset (Fin n)) A ∧ ({j} : Finset (Fin n)) ≤ A := by
      by_contra h
      apply hp.2
      change UV.compress ({i} : Finset (Fin n)) {j} A ∈ F
      rw [UV.compress, if_neg h]
      exact hp.1
    have h := compress_label_sum hij (Finset.disjoint_singleton_left.mp hCond.1)
      (Finset.singleton_subset_iff.mp hCond.2)
    have hval : i.val < j.val := hij
    change labelSum (C A) + (j.val - i.val) = labelSum A at h
    omega
  have imageSum : (∑ A ∈ moved.image C, labelSum A) = ∑ A ∈ moved, labelSum (C A) :=
    Finset.sum_image (UV.compress_injOn (s := F) (u := ({i} : Finset (Fin n))) (v := {j}))
  calc
    shiftPotential (𝓒 ({i} : Finset (Fin n)) {j} F) =
        (∑ A ∈ kept, labelSum A) + (∑ A ∈ moved, labelSum (C A)) := by
      rw [shiftPotential, output, Finset.sum_union outputDisjoint, imageSum]
    _ < (∑ A ∈ kept, labelSum A) + (∑ A ∈ moved, labelSum A) := by omega
    _ = shiftPotential F := by
      rw [← Finset.sum_union inputDisjoint, input, shiftPotential]

/-- A family is shifted when every singleton compression toward a smaller label fixes it. -/
def IsShifted (F : Finset (Finset (Fin n))) : Prop :=
  ∀ i j : Fin n, i < j → 𝓒 ({i} : Finset (Fin n)) {j} F = F

/-- The fixed-family criterion is equivalent to closure under all eligible replacements. -/
theorem shifted_iff_replacement_closed {F : Finset (Finset (Fin n))} :
    IsShifted F ↔
      ∀ i j : Fin n, i < j → ∀ A ∈ F, i ∉ A → j ∈ A → insert i (A.erase j) ∈ F := by
  constructor
  · intro h i j hij A hA hi hj
    have hin : UV.compress ({i} : Finset (Fin n)) {j} A ∈ 𝓒 ({i} : Finset (Fin n)) {j} F :=
      UV.compress_mem_compression hA
    rwa [h i j hij, compress_of_eligible (ne_of_lt hij) hi hj] at hin
  · intro h i j hij
    apply compression_eq_of_targets
    intro A hA
    by_cases hMove : i ∉ A ∧ j ∈ A
    · rw [compress_of_eligible (ne_of_lt hij) hMove.1 hMove.2]
      exact h i j hij A hA hMove.1 hMove.2
    · have hNo : ¬ (Disjoint ({i} : Finset (Fin n)) A ∧ ({j} : Finset (Fin n)) ≤ A) :=
        fun ha => hMove ⟨Finset.disjoint_singleton_left.mp ha.1, Finset.singleton_subset_iff.mp ha.2⟩
      rwa [UV.compress, if_neg hNo]

/-- A proper shift is a singleton compression toward a smaller label that changes the family. -/
def ProperShift (F G : Finset (Finset (Fin n))) : Prop :=
  ∃ i j : Fin n, i < j ∧ G = 𝓒 ({i} : Finset (Fin n)) {j} F ∧ G ≠ F

/-- There is no infinite sequence in the direction of proper shifting. -/
theorem properShift_wellFounded (n : ℕ) :
    WellFounded (fun G F : Finset (Finset (Fin n)) => ProperShift F G) := by
  refine Subrelation.wf ?_ (measure (shiftPotential (n := n))).wf
  rintro G F ⟨i, j, hij, rfl, hne⟩
  exact singleton_shift_potential_lt hij hne

/-- A finite sequence of proper shifts reaches a shifted family and preserves cardinality,
intersection when present, and every uniformity condition. -/
theorem exists_shifted_family (F : Finset (Finset (Fin n))) :
    ∃ G, Relation.ReflTransGen ProperShift F G ∧ IsShifted G ∧ G.card = F.card ∧
      ((F : Set (Finset (Fin n))).Intersecting → (G : Set (Finset (Fin n))).Intersecting) ∧
      (∀ k, (F : Set (Finset (Fin n))).Sized k → (G : Set (Finset (Fin n))).Sized k) := by
  classical
  induction F using (properShift_wellFounded n).induction with
  | h A ih =>
    by_cases hShifted : IsShifted A
    · exact ⟨A, Relation.ReflTransGen.refl, hShifted, rfl, id, fun _ h => h⟩
    · unfold IsShifted at hShifted
      push Not at hShifted
      obtain ⟨i, j, hij, hne⟩ := hShifted
      let B := 𝓒 ({i} : Finset (Fin n)) {j} A
      have step : ProperShift A B := ⟨i, j, hij, rfl, hne⟩
      obtain ⟨G, hPath, hStable, hCard, hInt, hSize⟩ := ih B step
      refine ⟨G, (Relation.ReflTransGen.single step).trans hPath, hStable,
        hCard.trans (UV.card_compression _ _ _),
        fun h => hInt (singleton_shift_intersecting (ne_of_lt hij) h), ?_⟩
      intro k h
      exact hSize k (h.uvCompression (by simp))

end MathLibrary.Combinatorics.IntersectingFamilies.ShiftPreservation
