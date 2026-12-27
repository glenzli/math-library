import MathLibrary.Combinatorics.IntersectingFamilies.EKREquality.Classification

namespace MathLibrary.Combinatorics.IntersectingFamilies.ExtremalExamples

open Finset ReverseShifting
open scoped FinsetFamily

/-! A textbook label `a` is represented by the element with value `a - 1` in `Fin n`. -/

private def boundary_tail : Finset (Fin 6) := {2, 3, 4, 5}

private def boundary_label (D : Finset (Fin 6)) : Fin 6 :=
  if D = {2, 3} ∨ D = {4, 5} then 1 else 0

/-- The middle-layer example combines the triples containing both leading labels with
one completion of each two-element remainder. -/
def boundary_family : Finset (Finset (Fin 6)) :=
  boundary_tail.image (fun a => {0, 1, a}) ∪
    (boundary_tail.powersetCard 2).image (fun D => insert (boundary_label D) D)

theorem boundary_uniform : (boundary_family : Set (Finset (Fin 6))).Sized 3 := by
  intro A hA
  have triples : boundary_family ⊆ (univ : Finset (Fin 6)).powersetCard 3 := by decide
  exact (mem_powersetCard.mp (triples hA)).2

private theorem boundary_label_cases (D : Finset (Fin 6)) :
    boundary_label D = 0 ∨ boundary_label D = 1 := by
  unfold boundary_label
  split <;> simp

private theorem tail_complement_keeps_label {D : Finset (Fin 6)}
    (hD : D ∈ boundary_tail.powersetCard 2) :
    boundary_label (boundary_tail \ D) = boundary_label D := by
  have empty : ((boundary_tail.powersetCard 2).filter
      (fun T => boundary_label (boundary_tail \ T) ≠ boundary_label T)) = ∅ := by decide
  by_contra different
  exact notMem_empty D (empty ▸ mem_filter.mpr ⟨hD, different⟩)

private theorem both_labels_meet_every_member {A C : Finset (Fin 6)}
    (first : 0 ∈ A) (second : 1 ∈ A) (hC : C ∈ boundary_family) :
    ¬ Disjoint A C := by
  intro disjoint
  rcases mem_union.mp hC with h | h
  · obtain ⟨x, _, rfl⟩ := mem_image.mp h
    exact disjoint_left.mp disjoint first (by simp)
  · obtain ⟨D, _, rfl⟩ := mem_image.mp h
    rcases boundary_label_cases D with label | label
    · exact disjoint_left.mp disjoint first (by simp [label])
    · exact disjoint_left.mp disjoint second (by simp [label])

/-- Disjoint two-element remainders would be complementary, so their chosen labels
would coincide and give an intersection of the completed triples. -/
theorem boundary_intersecting :
    (boundary_family : Set (Finset (Fin 6))).Intersecting := by
  intro A hA C hC disjoint
  rcases mem_union.mp hA with double | remainder
  · obtain ⟨x, _, rfl⟩ := mem_image.mp double
    exact both_labels_meet_every_member (by simp) (by simp) hC disjoint
  rcases mem_union.mp hC with double | remainder'
  · obtain ⟨x, _, rfl⟩ := mem_image.mp double
    exact both_labels_meet_every_member (by simp) (by simp) hA disjoint.symm
  obtain ⟨D, hD, rfl⟩ := mem_image.mp remainder
  obtain ⟨E, hE, rfl⟩ := mem_image.mp remainder'
  obtain ⟨dSubset, dCard⟩ := mem_powersetCard.mp hD
  obtain ⟨eSubset, eCard⟩ := mem_powersetCard.mp hE
  have complement : E = boundary_tail \ D := by
    apply eq_of_subset_of_card_le
    · intro x hx
      exact mem_sdiff.mpr ⟨eSubset hx, fun hd =>
        disjoint_left.mp disjoint (mem_insert_of_mem hd) (mem_insert_of_mem hx)⟩
    · rw [card_sdiff_of_subset dSubset, dCard, eCard]
      decide
  have same := (congrArg boundary_label complement).trans (tail_complement_keeps_label hD)
  exact disjoint_left.mp disjoint (mem_insert_self _ _)
    (same ▸ mem_insert_self (boundary_label E) E)

/-- The four members containing both leading labels have exactly those labels in common. -/
theorem boundary_double_label_intersection :
    let both := boundary_family.filter (fun A => 0 ∈ A ∧ 1 ∈ A)
    both.card = 4 ∧ ∀ x : Fin 6, (∀ A ∈ both, x ∈ A) ↔ x = 0 ∨ x = 1 := by
  dsimp only
  refine ⟨by decide, fun x => ⟨?_, ?_⟩⟩
  · intro common
    have h : x ∈ ({0, 1, 2} : Finset (Fin 6)) ∩ {0, 1, 3} :=
      mem_inter.mpr ⟨common _ (by decide), common _ (by decide)⟩
    rw [show ({0, 1, 2} : Finset (Fin 6)) ∩ {0, 1, 3} = {0, 1} by decide] at h
    simpa only [mem_insert, mem_singleton] using h
  · rintro (rfl | rfl) A hA
    · exact (mem_filter.mp hA).2.1
    · exact (mem_filter.mp hA).2.2

/-- The two witnesses omitting the leading labels rule out a common point. -/
theorem boundary_no_common_label :
    ¬ ∃ x : Fin 6, ∀ A ∈ boundary_family, x ∈ A := by
  rintro ⟨x, common⟩
  have leading := (boundary_double_label_intersection.2 x).mp
    (fun A hA => common A (mem_filter.mp hA).1)
  rcases leading with rfl | rfl
  · exact (by decide : (0 : Fin 6) ∉ ({1, 2, 3} : Finset (Fin 6))) (common _ (by decide))
  · exact (by decide : (1 : Fin 6) ∉ ({0, 2, 4} : Finset (Fin 6))) (common _ (by decide))

theorem boundary_not_star (x : Fin 6) : boundary_family ≠ uniform_star 3 x := by
  intro equal
  apply boundary_no_common_label
  refine ⟨x, fun A hA => ?_⟩
  have member : A ∈ uniform_star 3 x := equal ▸ hA
  exact (mem_uniform_star.mp member).2

/-- The singleton compression changes exactly the two members selected with only the
second label, and their targets are absent in the original family. -/
theorem boundary_shift_moves :
    boundary_family.filter (fun A => UV.compress ({0} : Finset (Fin 6)) {1} A ≠ A) =
        {({1, 2, 3} : Finset (Fin 6)), {1, 4, 5}} ∧
      UV.compress ({0} : Finset (Fin 6)) {1} {1, 2, 3} = {0, 2, 3} ∧
      UV.compress ({0} : Finset (Fin 6)) {1} {1, 4, 5} = {0, 4, 5} ∧
      ({0, 2, 3} : Finset (Fin 6)) ∉ boundary_family ∧
      ({0, 4, 5} : Finset (Fin 6)) ∉ boundary_family := by
  decide

/-- Compression of the actual family is the full first-label triple star. -/
theorem boundary_shifts_to_star :
    𝓒 ({0} : Finset (Fin 6)) {1} boundary_family = uniform_star 3 (0 : Fin 6) := by
  decide

theorem boundary_card : boundary_family.card = 10 := by
  rw [← UV.card_compression ({0} : Finset (Fin 6)) {1} boundary_family, boundary_shifts_to_star,
    uniform_star_card (by decide)]
  decide

/-- The prescribed triple on the second, third, and fourth labels. -/
def distinguished_triple : Finset (Fin 8) := {1, 2, 3}

private def touching_star : Finset (Finset (Fin 8)) :=
  (uniform_star 3 (0 : Fin 8)).filter (fun A => ¬ Disjoint A distinguished_triple)

/-- Adjoin the distinguished triple to the star triples that meet it. -/
def nontrivial_family : Finset (Finset (Fin 8)) := insert distinguished_triple touching_star

theorem nontrivial_uniform : (nontrivial_family : Set (Finset (Fin 8))).Sized 3 := by
  intro A hA
  rcases mem_insert.mp hA with rfl | h
  · decide
  · exact (mem_uniform_star.mp (mem_filter.mp h).1).1

/-- Star members meet at their center, and every star member meets the extra triple. -/
theorem nontrivial_intersecting :
    (nontrivial_family : Set (Finset (Fin 8))).Intersecting := by
  intro A hA C hC disjoint
  rcases mem_insert.mp hA with rfl | hA <;> rcases mem_insert.mp hC with rfl | hC
  · exact disjoint_left.mp disjoint (by decide : (1 : Fin 8) ∈ distinguished_triple) (by decide)
  · exact (mem_filter.mp hC).2 disjoint.symm
  · exact (mem_filter.mp hA).2 disjoint
  · exact disjoint_left.mp disjoint
      (mem_uniform_star.mp (mem_filter.mp hA).1).2
      (mem_uniform_star.mp (mem_filter.mp hC).1).2

private theorem center_not_distinguished : (0 : Fin 8) ∉ distinguished_triple := by decide

/-- For every candidate in the distinguished triple, another element of that triple
forms a star member with the center and the fifth label, omitting the candidate. -/
theorem nontrivial_no_common_label :
    ¬ ∃ x : Fin 8, ∀ A ∈ nontrivial_family, x ∈ A := by
  rintro ⟨x, common⟩
  have hx := common distinguished_triple (mem_insert_self _ _)
  have remaining : (distinguished_triple.erase x).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hx]
    decide
  obtain ⟨b, hb⟩ := remaining
  obtain ⟨bx, bTriple⟩ := mem_erase.mp hb
  have fifth_not_distinguished : (4 : Fin 8) ∉ distinguished_triple := by decide
  have b0 : b ≠ 0 := fun e => center_not_distinguished (e ▸ bTriple)
  have b4 : b ≠ 4 := fun e => fifth_not_distinguished (e ▸ bTriple)
  let A : Finset (Fin 8) := {0, b, 4}
  have hA : A ∈ nontrivial_family := by
    apply mem_insert_of_mem
    apply mem_filter.mpr
    refine ⟨mem_uniform_star.mpr ⟨?_, by simp [A]⟩, ?_⟩
    · have fresh : (0 : Fin 8) ∉ insert b ({4} : Finset (Fin 8)) := by simp [Ne.symm b0]
      have fresh' : b ∉ ({4} : Finset (Fin 8)) := mem_singleton.not.mpr b4
      dsimp only [A]
      rw [card_insert_of_notMem fresh, card_insert_of_notMem fresh', card_singleton]
    · intro disjoint
      exact disjoint_left.mp disjoint (by simp [A]) bTriple
  have x0 : x ≠ 0 := fun e => center_not_distinguished (e ▸ hx)
  have x4 : x ≠ 4 := fun e => fifth_not_distinguished (e ▸ hx)
  have absent : x ∉ A := by simp [A, x0, Ne.symm bx, x4]
  exact absent (common A hA)

private def missed_pool : Finset (Fin 8) := univ \ insert 0 distinguished_triple

/-- Erasing the star center from a triple that misses the distinguished triple leaves
a pair in the four-element pool outside the center and the distinguished triple. -/
theorem disjoint_star_count :
    ((uniform_star 3 (0 : Fin 8)).filter (fun A => Disjoint A distinguished_triple)).card =
      (4 : ℕ).choose 2 := by
  have pool_size : missed_pool.card = 4 := by decide
  rw [← pool_size, ← card_powersetCard]
  refine card_bij' (fun A _ => A.erase 0) (fun D _ => insert 0 D) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨star, disjoint⟩ := mem_filter.mp hA
    obtain ⟨size, center⟩ := mem_uniform_star.mp star
    refine mem_powersetCard.mpr ⟨?_, by rw [card_erase_of_mem center, size]⟩
    intro x hx
    obtain ⟨nonzero, inA⟩ := mem_erase.mp hx
    apply mem_sdiff.mpr
    exact ⟨mem_univ _, fun excluded => (mem_insert.mp excluded).elim nonzero
      (disjoint_left.mp disjoint inA)⟩
  · intro D hD
    obtain ⟨subset, size⟩ := mem_powersetCard.mp hD
    have absent : (0 : Fin 8) ∉ D := fun h =>
      (mem_sdiff.mp (subset h)).2 (mem_insert_self _ _)
    refine mem_filter.mpr ⟨mem_uniform_star.mpr ⟨?_, mem_insert_self _ _⟩, ?_⟩
    · rw [card_insert_of_notMem absent, size]
    · refine disjoint_insert_left.mpr ⟨center_not_distinguished, disjoint_left.mpr ?_⟩
      intro x hx hxTriple
      exact (mem_sdiff.mp (subset hx)).2 (mem_insert_of_mem hxTriple)
  · intro A hA
    exact insert_erase (mem_uniform_star.mp (mem_filter.mp hA).1).2
  · intro D hD
    apply erase_insert
    intro h
    exact (mem_sdiff.mp ((mem_powersetCard.mp hD).1 h)).2 (mem_insert_self _ _)

/-- The intersecting triples in the star contribute the full star count less the disjoint
pairs, and the distinguished triple contributes one further member. -/
theorem nontrivial_card :
    nontrivial_family.card = 1 + (7 : ℕ).choose 2 - (4 : ℕ).choose 2 ∧
      nontrivial_family.card = 16 := by
  have no_duplicate : distinguished_triple ∉ touching_star := fun h =>
    center_not_distinguished (mem_uniform_star.mp (mem_filter.mp h).1).2
  have total := uniform_star_card (k := 3) (by decide) (0 : Fin 8)
  have split_count := card_filter_add_card_filter_not
    (s := uniform_star 3 (0 : Fin 8)) (fun A => Disjoint A distinguished_triple)
  rw [disjoint_star_count, total] at split_count
  change 6 + touching_star.card = 21 at split_count
  rw [nontrivial_family, card_insert_of_notMem no_duplicate]
  change touching_star.card + 1 = 1 + 21 - 6 ∧ touching_star.card + 1 = 16
  omega

/-- This concrete family lies strictly below the Erdős–Ko–Rado bound, which is attained
by the full triple star on the same ground set. -/
theorem nontrivial_strict_ekr :
    nontrivial_family.card < (8 - 1 : ℕ).choose (3 - 1) ∧
      (8 - 1 : ℕ).choose (3 - 1) = 21 := by
  rw [nontrivial_card.2]
  decide

end MathLibrary.Combinatorics.IntersectingFamilies.ExtremalExamples
