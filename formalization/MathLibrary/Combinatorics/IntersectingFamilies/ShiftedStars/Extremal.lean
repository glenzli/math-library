import MathLibrary.Combinatorics.IntersectingFamilies.LastLabelSplit.Splitting
import MathLibrary.Combinatorics.IntersectingFamilies.ShiftPreservation.Singleton
import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fintype.Powerset

/-!
# Center propagation in an extremal shifted family

If the branch obtained by erasing the last label contains every appropriate set
through a center, intersection forces that center into the branch without the last label.
-/

open Finset

namespace MathLibrary.Combinatorics.IntersectingFamilies.ShiftedStars

open MathLibrary.Combinatorics.IntersectingFamilies

/-- Full star membership in the erased branch forces the same center into every member
that avoids the last label. -/
theorem center_in_without_last {α : Type*} [Fintype α] [DecidableEq α]
    {F : Finset (Finset α)} {k : ℕ} (hk : 2 ≤ k) (room : 2 * k < Fintype.card α)
    (hSize : (F : Set (Finset α)).Sized k) (hF : (F : Set (Finset α)).Intersecting)
    {last c : α} (hc : c ≠ last)
    (hStar : ∀ D : Finset α, last ∉ D → D.card = k - 1 → c ∈ D → D ∈ erase_last F last) :
    ∀ A ∈ without_last F last, c ∈ A := by
  intro A hA
  obtain ⟨hAF, hLast⟩ := mem_without_last.mp hA
  by_contra hCA
  let excluded := insert last (insert c A)
  have hExcluded : excluded.card = k + 2 := by
    change (insert last (insert c A)).card = k + 2
    rw [card_insert_of_notMem (by simp [Ne.symm hc, hLast]), card_insert_of_notMem hCA,
      hSize hAF]
  have hRoom : k - 2 ≤ (univ \ excluded).card := by
    rw [card_univ_diff, hExcluded]
    omega
  obtain ⟨D, hD, hDSize⟩ := exists_subset_card_eq hRoom
  have avoids {x : α} (hx : x ∈ excluded) : x ∉ D :=
    fun h => (mem_sdiff.mp (hD h)).2 hx
  have hCD : c ∉ D := avoids (mem_insert_of_mem (mem_insert_self _ _))
  have hLastD : last ∉ D := avoids (mem_insert_self _ _)
  have hIn : insert c D ∈ erase_last F last := by
    apply hStar _ (by simp [Ne.symm hc, hLastD]) ?_ (mem_insert_self _ _)
    rw [card_insert_of_notMem hCD, hDSize]
    omega
  have hDis : Disjoint A D := by
    rw [disjoint_left]
    intro x hx
    exact avoids (mem_insert_of_mem (mem_insert_of_mem hx))
  have hSeparate : Disjoint A (insert last (insert c D)) :=
    disjoint_insert_right.mpr ⟨hLast, disjoint_insert_right.mpr ⟨hCA, hDis⟩⟩
  exact hF hAF (mem_erase_last.mp hIn).2 hSeparate

private def up {n : ℕ} (A : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  A.map Fin.castSuccEmb

private theorem mem_up {n : ℕ} {A : Finset (Fin n)} {x : Fin n} :
    x.castSucc ∈ up A ↔ x ∈ A :=
  mem_map' Fin.castSuccEmb

private theorem last_not_up {n : ℕ} (A : Finset (Fin n)) : Fin.last n ∉ up A := by
  intro h
  obtain ⟨x, _, hx⟩ := mem_map.mp h
  exact Fin.castSucc_ne_last x hx

private theorem exists_up {n : ℕ} {A : Finset (Fin (n + 1))} (hA : Fin.last n ∉ A) :
    ∃ B : Finset (Fin n), up B = A := by
  let B := (univ : Finset (Fin n)).filter (fun x => x.castSucc ∈ A)
  refine ⟨B, ?_⟩
  ext x
  refine Fin.lastCases ?_ (fun y => ?_) x
  · exact iff_of_false (last_not_up B) hA
  · simp only [mem_up, B, mem_filter, mem_univ, true_and]

/-- The inverse image of a family along the embedding of subsets of the earlier labels. -/
def pullBack {n : ℕ} (P : Finset (Finset (Fin (n + 1)))) : Finset (Finset (Fin n)) :=
  univ.filter (fun A => up A ∈ P)

private theorem mem_pullBack {n : ℕ} {P : Finset (Finset (Fin (n + 1)))}
    {A : Finset (Fin n)} : A ∈ pullBack P ↔ up A ∈ P := by
  simp [pullBack]

private theorem pullBack_card {n : ℕ} {P : Finset (Finset (Fin (n + 1)))}
    (hP : ∀ A ∈ P, Fin.last n ∉ A) : (pullBack P).card = P.card := by
  have hImage : (pullBack P).image up = P := by
    ext A
    constructor
    · intro hh
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hh
      exact mem_pullBack.mp hB
    · intro hA
      obtain ⟨B, rfl⟩ := exists_up (hP A hA)
      exact mem_image.mpr ⟨B, mem_pullBack.mpr hA, rfl⟩
  exact (card_image_of_injective _ (map_injective Fin.castSuccEmb)).symm.trans
    (congrArg Finset.card hImage)

private theorem pullBack_sized {n k : ℕ} {P : Finset (Finset (Fin (n + 1)))}
    (hP : (P : Set (Finset (Fin (n + 1)))).Sized k) :
    (pullBack P : Set (Finset (Fin n))).Sized k := by
  intro A hA
  simpa only [up, card_map] using hP (mem_pullBack.mp hA)

private theorem pullBack_intersecting {n : ℕ} {P : Finset (Finset (Fin (n + 1)))}
    (hP : (P : Set (Finset (Fin (n + 1)))).Intersecting) :
    (pullBack P : Set (Finset (Fin n))).Intersecting := by
  intro A hA B hB hd
  exact hP (mem_pullBack.mp hA) (mem_pullBack.mp hB) ((disjoint_map Fin.castSuccEmb).mpr hd)

private theorem up_replacement {n : ℕ} (A : Finset (Fin n)) (i j : Fin n) :
    up (insert i (A.erase j)) = insert i.castSucc ((up A).erase j.castSucc) := by
  unfold up
  rw [map_insert, map_erase]
  simp only [Fin.castSuccEmb_apply]

private theorem isShifted_iff_downward {n : ℕ} {F : Finset (Finset (Fin n))} :
    ShiftPreservation.IsShifted F ↔ DownwardShiftClosed F := by
  rw [ShiftPreservation.shifted_iff_replacement_closed]
  constructor
  · intro h i j hij A hA hj hi
    exact h i j hij A hA hi hj
  · intro h i j hij A hA hi hj
    exact h hij A hA hj hi

/-- Both transported branches inherit closure under earlier-label shifts. -/
theorem split_branches_shifted {n : ℕ} {F : Finset (Finset (Fin (n + 1)))}
    (hs : DownwardShiftClosed F) :
    DownwardShiftClosed (pullBack (without_last F (Fin.last n))) ∧
      DownwardShiftClosed (pullBack (erase_last F (Fin.last n))) := by
  constructor
  · intro i j hij A hA hj hi
    have hAF := (mem_without_last.mp (mem_pullBack.mp hA)).1
    have hReplaced := hs (Fin.castSucc_lt_castSucc_iff.mpr hij) (up A) hAF
      (mem_up.mpr hj) (mem_up.not.mpr hi)
    apply mem_pullBack.mpr
    exact mem_without_last.mpr ⟨(up_replacement A i j).symm ▸ hReplaced, last_not_up _⟩
  · intro i j hij A hA hj hi
    have hAF := (mem_erase_last.mp (mem_pullBack.mp hA)).2
    have hReplaced := hs (Fin.castSucc_lt_castSucc_iff.mpr hij) (insert (Fin.last n) (up A)) hAF
      (mem_insert_of_mem (mem_up.mpr hj)) (by simp [Fin.castSucc_ne_last, mem_up, hi])
    apply mem_pullBack.mpr
    refine mem_erase_last.mpr ⟨last_not_up _, ?_⟩
    rw [up_replacement]
    rwa [erase_insert_of_ne (Ne.symm (Fin.castSucc_ne_last j)),
      insert_comm i.castSucc (Fin.last n)] at hReplaced

private theorem star_card {n k : ℕ} (hk : 1 ≤ k) (c : Fin n) :
    (((univ : Finset (Fin n)).powersetCard k).filter (fun A => c ∈ A)).card =
      (n - 1).choose (k - 1) := by
  have hcard : ((univ.erase c).powersetCard (k - 1)).card = (n - 1).choose (k - 1) := by
    rw [card_powersetCard, card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin]
  rw [← hcard]
  refine card_bij' (fun A _ => A.erase c) (fun B _ => insert c B) ?_ ?_ ?_ ?_
  · intro A hA
    have hm := mem_filter.mp hA
    have hs := mem_powersetCard_univ.mp hm.1
    apply mem_powersetCard.mpr
    refine ⟨?_, by rw [card_erase_of_mem hm.2, hs]⟩
    intro x hx
    exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
  · intro B hB
    have hb := mem_powersetCard.mp hB
    have hc : c ∉ B := fun h => notMem_erase _ _ (hb.1 h)
    have hcard' : (insert c B).card = k := by
      rw [card_insert_of_notMem hc, hb.2]
      omega
    exact mem_filter.mpr ⟨mem_powersetCard_univ.mpr hcard', mem_insert_self _ _⟩
  · intro A hA
    exact insert_erase (mem_filter.mp hA).2
  · intro B hB
    exact erase_insert (fun h => notMem_erase _ _ ((mem_powersetCard.mp hB).1 h))

private theorem full_star_of_center {n k : ℕ} {F : Finset (Finset (Fin n))} {c : Fin n}
    (hk : 1 ≤ k) (hSize : (F : Set (Finset (Fin n))).Sized k)
    (hMax : F.card = (n - 1).choose (k - 1)) (hCenter : ∀ A ∈ F, c ∈ A) :
    ∀ A : Finset (Fin n), A ∈ F ↔ A.card = k ∧ c ∈ A := by
  let star := ((univ : Finset (Fin n)).powersetCard k).filter (fun A => c ∈ A)
  have hSub : F ⊆ star := fun A hA => mem_filter.mpr
    ⟨mem_powersetCard_univ.mpr (hSize hA), hCenter A hA⟩
  have heq := eq_of_subset_of_card_le hSub (by
    change (((univ : Finset (Fin n)).powersetCard k).filter (fun A => c ∈ A)).card ≤ F.card
    rw [star_card hk c, hMax])
  intro A
  rw [heq]
  simp only [star, mem_filter, mem_powersetCard_univ]

/-- At strict EKR size, a shifted intersecting family is the full star of a center. -/
theorem shifted_extremal_is_star (n : ℕ) :
    ∀ (k : ℕ) (F : Finset (Finset (Fin n))), 1 ≤ k → 2 * k < n →
      (F : Set (Finset (Fin n))).Sized k → (F : Set (Finset (Fin n))).Intersecting →
      ShiftPreservation.IsShifted F → F.card = (n - 1).choose (k - 1) →
      ∃ c : Fin n, ∀ A : Finset (Fin n), A ∈ F ↔ A.card = k ∧ c ∈ A := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k F hk hRoom hSize hInt hShift hMax
    by_cases hOne : k = 1
    · subst k
      have hCard : F.card = 1 := by simpa using hMax
      obtain ⟨A, hF⟩ := card_eq_one.mp hCard
      have hA : A ∈ F := hF.symm ▸ mem_singleton_self A
      obtain ⟨c, hc⟩ := card_eq_one.mp (hSize hA)
      refine ⟨c, full_star_of_center (by decide) hSize hMax ?_⟩
      intro B hB
      have hBA : B = A := mem_singleton.mp (hF ▸ hB)
      simp [hBA, hc]
    · have hk₂ : 2 ≤ k := by omega
      cases n with
      | zero => omega
      | succ m =>
        let last := Fin.last m
        let F₀ := pullBack (without_last F last)
        let F₁ := pullBack (erase_last F last)
        have hClosed := isShifted_iff_downward.mp hShift
        have hRoomFin : 2 * k < Fintype.card (Fin (m + 1)) := by
          simpa only [Fintype.card_fin] using hRoom
        have hPartsInt := last_label_split_intersecting hSize hk₂ hRoomFin.le hInt hClosed last
          (fun x hx => lt_of_le_of_ne (Fin.le_last x) hx)
        have hPartsSize := last_label_split_sizes hSize last
        have hSize₀ : (F₀ : Set (Finset (Fin m))).Sized k :=
          pullBack_sized (by intro A hA; exact (hPartsSize.1 A hA).2)
        have hSize₁ : (F₁ : Set (Finset (Fin m))).Sized (k - 1) :=
          pullBack_sized (by intro A hA; exact (hPartsSize.2 A hA).2)
        have hInt₀ : (F₀ : Set (Finset (Fin m))).Intersecting := pullBack_intersecting hPartsInt.1
        have hInt₁ : (F₁ : Set (Finset (Fin m))).Intersecting := pullBack_intersecting hPartsInt.2
        have hBound₀ := erdos_ko_rado hInt₀ hSize₀ (show k ≤ m / 2 by omega)
        have hBound₁ := erdos_ko_rado hInt₁ hSize₁ (show k - 1 ≤ m / 2 by omega)
        have hCard₀ : F₀.card = (without_last F last).card :=
          pullBack_card (fun _ h => (mem_without_last.mp h).2)
        have hCard₁ : F₁.card = (erase_last F last).card :=
          pullBack_card (fun _ h => (mem_erase_last.mp h).1)
        have hTotal : F₀.card + F₁.card = m.choose (k - 1) := by
          rw [hCard₀, hCard₁, last_label_split_card, hMax, show m + 1 - 1 = m by omega]
        have hPascal := Nat.choose_succ_succ' (m - 1) (k - 2)
        rw [show m - 1 + 1 = m by omega, show k - 2 + 1 = k - 1 by omega,
          show k - 2 = k - 1 - 1 by omega] at hPascal
        have hEqual : F₀.card = (m - 1).choose (k - 1) ∧
            F₁.card = (m - 1).choose (k - 1 - 1) := by omega
        have hShift₁ : ShiftPreservation.IsShifted F₁ :=
          isShifted_iff_downward.mpr (split_branches_shifted hClosed).2
        obtain ⟨c, hStar⟩ := ih m (by omega) (k - 1) F₁ (by omega) (by omega)
          hSize₁ hInt₁ hShift₁ hEqual.2
        have hAll : ∀ D : Finset (Fin (m + 1)), last ∉ D → D.card = k - 1 →
            c.castSucc ∈ D → D ∈ erase_last F last := by
          intro D hLast hD hcD
          obtain ⟨B, rfl⟩ := exists_up hLast
          have hB : B.card = k - 1 := by simpa only [up, card_map] using hD
          exact mem_pullBack.mp ((hStar B).mpr ⟨hB, mem_up.mp hcD⟩)
        have hTransfer := center_in_without_last hk₂ hRoomFin hSize hInt
          (Fin.castSucc_ne_last c) hAll
        refine ⟨c.castSucc, full_star_of_center hk hSize hMax ?_⟩
        intro A hA
        by_cases hLast : last ∈ A
        · have hD : A.erase last ∈ erase_last F last :=
            mem_erase_last.mpr ⟨notMem_erase _ _, by rwa [insert_erase hLast]⟩
          obtain ⟨B, hB⟩ := exists_up (notMem_erase last A)
          have hBF₁ : B ∈ F₁ := mem_pullBack.mpr (hB.symm ▸ hD)
          have hcB : c ∈ B := ((hStar B).mp hBF₁).2
          have hcD : c.castSucc ∈ A.erase last := hB ▸ mem_up.mpr hcB
          exact mem_of_mem_erase hcD
        · exact hTransfer A (mem_without_last.mpr ⟨hA, hLast⟩)

end MathLibrary.Combinatorics.IntersectingFamilies.ShiftedStars
