import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Antichain
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Dilworth's theorem for finite posets

The proof uses induction on finite subsets. A maximum antichain whose upper
and lower regions are both proper lets the two recursive partitions be glued.
Otherwise a comparable minimal and maximal pair meets every maximum antichain.
-/

namespace MathLibrary.Combinatorics.ChainDecompositions.Dilworth

open scoped Classical

noncomputable section

variable {P : Type*} [PartialOrder P]

/-- The largest cardinality of an antichain contained in the finite poset `S`. -/
def width (S : Finset P) : ℕ :=
  (S.powerset.filter fun A : Finset P => IsAntichain (· ≤ ·) (A : Set P)).sup Finset.card

@[simp] theorem width_empty : width (∅ : Finset P) = 0 := by
  unfold width
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro A hA
  have hsubset := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  rw [Finset.subset_empty] at hsubset
  simp [hsubset]

theorem card_antichain_le_width {S A : Finset P} (hAS : A ⊆ S)
    (hA : IsAntichain (· ≤ ·) (A : Set P)) : A.card ≤ width S := by
  unfold width
  apply Finset.le_sup (f := Finset.card)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAS, hA⟩

theorem width_mono {S T : Finset P} (hST : S ⊆ T) : width S ≤ width T := by
  apply Finset.sup_le
  intro A hA
  obtain ⟨hAS, hanti⟩ := Finset.mem_filter.mp hA
  exact card_antichain_le_width (Finset.mem_powerset.mp hAS |>.trans hST) hanti

theorem exists_width_antichain (S : Finset P) :
    ∃ A : Finset P, A ⊆ S ∧ IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = width S := by
  let antichains := S.powerset.filter fun A : Finset P => IsAntichain (· ≤ ·) (A : Set P)
  have nonempty : antichains.Nonempty := ⟨∅, by simp [antichains]⟩
  obtain ⟨A, hA, hmax⟩ := antichains.exists_max_image Finset.card nonempty
  obtain ⟨hAS, ha⟩ := Finset.mem_filter.mp hA
  refine ⟨A, Finset.mem_powerset.mp hAS, ha, (card_antichain_le_width (Finset.mem_powerset.mp hAS) ha).antisymm ?_⟩
  exact Finset.sup_le fun B hB => hmax B hB

/-- A partition into `n` nonempty chains, represented by their actual fibers. -/
structure ChainPartition (S : Finset P) (n : ℕ) where
  label : S → Fin n
  fiber_chain : ∀ {x y}, label x = label y → x.val ≤ y.val ∨ y.val ≤ x.val
  onto : Function.Surjective label

namespace ChainPartition

variable {S A : Finset P} {n : ℕ} (D : ChainPartition S n)

/-- The actual chain with label `i`. -/
def block (i : Fin n) : Finset P :=
  S.filter fun x => ∃ hx : x ∈ S, D.label ⟨x, hx⟩ = i

theorem mem_block {i : Fin n} {x : P} :
    x ∈ D.block i ↔ ∃ hx : x ∈ S, D.label ⟨x, hx⟩ = i := by
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨hx, hi⟩
    exact Finset.mem_filter.mpr ⟨hx, hx, hi⟩

theorem block_nonempty (i : Fin n) : (D.block i).Nonempty := by
  obtain ⟨x, hx⟩ := D.onto i
  exact ⟨x.val, (D.mem_block).mpr ⟨x.property, hx⟩⟩

theorem block_isChain (i : Fin n) : IsChain (· ≤ ·) (D.block i : Set P) := by
  intro x hx y hy _
  obtain ⟨hx, hi⟩ := D.mem_block.mp hx
  obtain ⟨hy, hj⟩ := D.mem_block.mp hy
  exact D.fiber_chain (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (hi.trans hj.symm)

theorem existsUnique_block {x : P} (hx : x ∈ S) : ∃! i, x ∈ D.block i := by
  refine ⟨D.label ⟨x, hx⟩, D.mem_block.mpr ⟨hx, rfl⟩, ?_⟩
  intro i hi
  obtain ⟨hy, hlabel⟩ := D.mem_block.mp hi
  exact hlabel.symm

/-- Read the chain labels of the original antichain elements. -/
def antichainLabels (hAS : A ⊆ S) (a : A) : Fin n := D.label ⟨a.val, hAS a.property⟩

theorem antichainLabels_injective (hAS : A ⊆ S) (hA : IsAntichain (· ≤ ·) (A : Set P)) :
    Function.Injective (D.antichainLabels hAS) := by
  intro a b h
  apply Subtype.ext
  rcases D.fiber_chain h with hab | hba
  · exact hA.eq a.property b.property hab
  · exact hA.eq' a.property b.property hba

include D in
theorem chain_count_ge_width : width S ≤ n := by
  obtain ⟨A, hAS, hA, hcard⟩ := exists_width_antichain S
  rw [← hcard]
  simpa using Fintype.card_le_of_injective (D.antichainLabels hAS) (D.antichainLabels_injective hAS hA)

/-- An antichain as large as the number of chains bijectively labels those chains. -/
def antichainLabelsEquiv (hAS : A ⊆ S) (hA : IsAntichain (· ≤ ·) (A : Set P))
    (hcard : A.card = n) : A ≃ Fin n :=
  Equiv.ofBijective (D.antichainLabels hAS) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨D.antichainLabels_injective hAS hA, by simpa using hcard⟩)

theorem antichain_intersects_once (hAS : A ⊆ S) (hA : IsAntichain (· ≤ ·) (A : Set P))
    (hcard : A.card = n) (i : Fin n) : ∃! x : P, x ∈ A ∧ x ∈ D.block i := by
  let e := D.antichainLabelsEquiv hAS hA hcard
  let a := e.symm i
  have ha : D.label ⟨a.val, hAS a.property⟩ = i := e.apply_symm_apply i
  refine ⟨a.val, ⟨a.property, D.mem_block.mpr ⟨hAS a.property, ha⟩⟩, ?_⟩
  intro x hx
  obtain ⟨hxS, hxLabel⟩ := D.mem_block.mp hx.2
  have h : e (⟨x, hx.1⟩ : A) = e a := hxLabel.trans ha.symm
  exact congrArg Subtype.val (e.injective h)

end ChainPartition

private def lowerPart (S A : Finset P) : Finset P := S.filter fun x => ∃ a ∈ A, x ≤ a
private def upperPart (S A : Finset P) : Finset P := S.filter fun x => ∃ a ∈ A, a ≤ x

private theorem lower_subset (S A : Finset P) : lowerPart S A ⊆ S := Finset.filter_subset _ _
private theorem upper_subset (S A : Finset P) : upperPart S A ⊆ S := Finset.filter_subset _ _

private theorem subset_lower {S A : Finset P} (hAS : A ⊆ S) : A ⊆ lowerPart S A :=
  fun a ha => Finset.mem_filter.mpr ⟨hAS ha, a, ha, le_rfl⟩

private theorem subset_upper {S A : Finset P} (hAS : A ⊆ S) : A ⊆ upperPart S A :=
  fun a ha => Finset.mem_filter.mpr ⟨hAS ha, a, ha, le_rfl⟩

private theorem lower_width {S A : Finset P} (hAS : A ⊆ S)
    (hA : IsAntichain (· ≤ ·) (A : Set P)) (hcard : A.card = width S) : width (lowerPart S A) = width S :=
  (width_mono (lower_subset S A)).antisymm (hcard ▸ card_antichain_le_width (subset_lower hAS) hA)

private theorem upper_width {S A : Finset P} (hAS : A ⊆ S)
    (hA : IsAntichain (· ≤ ·) (A : Set P)) (hcard : A.card = width S) : width (upperPart S A) = width S :=
  (width_mono (upper_subset S A)).antisymm (hcard ▸ card_antichain_le_width (subset_upper hAS) hA)

private theorem parts_cover {S A : Finset P} (hAS : A ⊆ S)
    (hA : IsAntichain (· ≤ ·) (A : Set P)) (hcard : A.card = width S) {x : P} (hx : x ∈ S) :
    x ∈ lowerPart S A ∨ x ∈ upperPart S A := by
  by_contra h
  have hpair : ∀ a ∈ A, ¬ x ≤ a ∧ ¬ a ≤ x := by
    intro a ha
    exact ⟨fun hxA => h (Or.inl (Finset.mem_filter.mpr ⟨hx, a, ha, hxA⟩)),
      fun hAx => h (Or.inr (Finset.mem_filter.mpr ⟨hx, a, ha, hAx⟩))⟩
  have hxa : x ∉ A := fun hxa => (hpair x hxa).1 le_rfl
  have hins : IsAntichain (· ≤ ·) ((insert x A : Finset P) : Set P) := by
    rw [Finset.coe_insert]
    exact hA.insert (fun a ha _ => (hpair a ha).2) (fun a ha _ => (hpair a ha).1)
  have hbound := card_antichain_le_width (Finset.insert_subset_iff.mpr ⟨hx, hAS⟩) hins
  rw [Finset.card_insert_of_notMem hxa, hcard] at hbound
  omega

private theorem below_pivot {S A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P))
    {x a : P} (hx : x ∈ lowerPart S A) (ha : a ∈ A) (h : x ≤ a ∨ a ≤ x) : x ≤ a := by
  rcases h with h | h
  · exact h
  · obtain ⟨_, b, hb, hxb⟩ := Finset.mem_filter.mp hx
    exact (hA.eq ha hb (h.trans hxb)).symm ▸ hxb

private theorem above_pivot {S A : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P))
    {x a : P} (hx : x ∈ upperPart S A) (ha : a ∈ A) (h : x ≤ a ∨ a ≤ x) : a ≤ x := by
  rcases h with h | h
  · obtain ⟨_, b, hb, hbx⟩ := Finset.mem_filter.mp hx
    exact (hA.eq hb ha (hbx.trans h)) ▸ hbx
  · exact h

/-- Glue the two families of chains through their common antichain labels. -/
private def glue {S A : Finset P} (hAS : A ⊆ S)
    (hA : IsAntichain (· ≤ ·) (A : Set P)) (hcard : A.card = width S)
    (L : ChainPartition (lowerPart S A) (width S))
    (U : ChainPartition (upperPart S A) (width S)) : ChainPartition S (width S) := by
  let eL := L.antichainLabelsEquiv (subset_lower hAS) hA hcard
  let eU := U.antichainLabelsEquiv (subset_upper hAS) hA hcard
  have hU (x : S) (hx : x.val ∉ lowerPart S A) : x.val ∈ upperPart S A :=
    (parts_cover hAS hA hcard x.property).resolve_left hx
  let f (x : S) : Fin (width S) :=
    if hx : x.val ∈ lowerPart S A then L.label ⟨x.val, hx⟩
    else eL (eU.symm (U.label ⟨x.val, hU x hx⟩))
  have cross (x y : S) (hx : x.val ∈ lowerPart S A) (hy : y.val ∉ lowerPart S A)
      (hxy : f x = f y) : x.val ≤ y.val := by
    let pivot := eL.symm (L.label ⟨x.val, hx⟩)
    have leftLabel : L.label ⟨x.val, hx⟩ = L.label ⟨pivot.val, subset_lower hAS pivot.property⟩ :=
      (eL.apply_symm_apply _).symm
    have hl : x.val ≤ pivot.val := below_pivot hA hx pivot.property (L.fiber_chain leftLabel)
    have joint : L.label ⟨x.val, hx⟩ = eL (eU.symm (U.label ⟨y.val, hU y hy⟩)) := by
      simpa only [f, dif_pos hx, dif_neg hy] using hxy
    have rightLabel : U.label ⟨pivot.val, subset_upper hAS pivot.property⟩ = U.label ⟨y.val, hU y hy⟩ := by
      change eU (eL.symm (L.label ⟨x.val, hx⟩)) = _
      rw [joint, eL.symm_apply_apply, eU.apply_symm_apply]
    exact hl.trans (above_pivot hA (hU y hy) pivot.property (U.fiber_chain rightLabel).symm)
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x.val ∈ lowerPart S A <;> by_cases hy : y.val ∈ lowerPart S A
    · apply L.fiber_chain (x := ⟨x.val, hx⟩) (y := ⟨y.val, hy⟩)
      simpa only [f, dif_pos hx, dif_pos hy] using hxy
    · exact Or.inl (cross x y hx hy hxy)
    · exact Or.inr (cross y x hy hx hxy.symm)
    · apply U.fiber_chain (x := ⟨x.val, hU x hx⟩) (y := ⟨y.val, hU y hy⟩)
      apply eU.symm.injective
      apply eL.injective
      simpa only [f, dif_neg hx, dif_neg hy] using hxy
  · intro i
    obtain ⟨x, hi⟩ := L.onto i
    refine ⟨⟨x.val, lower_subset S A x.property⟩, ?_⟩
    simp only [f, dif_pos x.property, hi]

/-- Add one nonempty chain disjoint from all the previous blocks. -/
private def appendBlock {S C : Finset P} {n : ℕ} (hCS : C ⊆ S) (hCN : C.Nonempty)
    (hC : IsChain (· ≤ ·) (C : Set P)) (D : ChainPartition (S \ C) n) : ChainPartition S (n + 1) := by
  let f (x : S) : Fin (n + 1) :=
    if hx : x.val ∈ S \ C then (D.label ⟨x.val, hx⟩).castSucc else Fin.last n
  refine ⟨f, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x.val ∈ S \ C <;> by_cases hy : y.val ∈ S \ C
    · apply D.fiber_chain (x := ⟨x.val, hx⟩) (y := ⟨y.val, hy⟩)
      simpa only [f, dif_pos hx, dif_pos hy, Fin.castSucc_inj] using hxy
    · have h : (D.label ⟨x.val, hx⟩).castSucc = Fin.last n := by
        simpa only [f, dif_pos hx, dif_neg hy] using hxy
      exact ((Fin.castSucc_lt_last _).ne h).elim
    · have h : (D.label ⟨y.val, hy⟩).castSucc = Fin.last n := by
        simpa only [f, dif_neg hx, dif_pos hy] using hxy.symm
      exact ((Fin.castSucc_lt_last _).ne h).elim
    · have hxC : x.val ∈ C := by
        by_contra h
        exact hx (Finset.mem_sdiff.mpr ⟨x.property, h⟩)
      have hyC : y.val ∈ C := by
        by_contra h
        exact hy (Finset.mem_sdiff.mpr ⟨y.property, h⟩)
      rcases eq_or_ne x.val y.val with h | h
      · exact Or.inl h.le
      · exact hC hxC hyC h
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · obtain ⟨x, hx⟩ := hCN
      exact ⟨⟨x, hCS hx⟩, dif_neg fun h => (Finset.mem_sdiff.mp h).2 hx⟩
    · obtain ⟨x, hx⟩ := D.onto j
      refine ⟨⟨x.val, (Finset.mem_sdiff.mp x.property).1⟩, ?_⟩
      simp only [f, dif_pos x.property, hx]

private def emptyPartition : ChainPartition (∅ : Finset P) 0 where
  label x := False.elim (Finset.notMem_empty _ x.property)
  fiber_chain := fun {x} _ _ => False.elim (Finset.notMem_empty _ x.property)
  onto i := Fin.elim0 i

/-- Every finite poset admits a partition with exactly its width many chains. -/
theorem exists_chain_partition (S : Finset P) : Nonempty (ChainPartition S (width S)) := by
  refine S.strongInductionOn ?_
  intro S ih
  by_cases hs : S.Nonempty
  · by_cases split : ∃ A : Finset P, A ⊆ S ∧ IsAntichain (· ≤ ·) (A : Set P) ∧
        A.card = width S ∧ lowerPart S A ⊂ S ∧ upperPart S A ⊂ S
    · obtain ⟨A, hAS, hA, hc, hl, hu⟩ := split
      obtain ⟨L⟩ := ih (lowerPart S A) hl
      obtain ⟨U⟩ := ih (upperPart S A) hu
      exact ⟨glue hAS hA hc ((lower_width hAS hA hc) ▸ L) ((upper_width hAS hA hc) ▸ U)⟩
    · obtain ⟨a, ha⟩ := S.exists_minimal hs
      obtain ⟨b, hab, hb⟩ := S.exists_le_maximal ha.1
      let C : Finset P := {a, b}
      let R := S \ C
      have haC : a ∈ C := by simp [C]
      have hbC : b ∈ C := by simp [C]
      have hCS : C ⊆ S := Finset.insert_subset_iff.mpr ⟨ha.1, Finset.singleton_subset_iff.mpr hb.1⟩
      have hRS : R ⊆ S := Finset.sdiff_subset
      have hR : R ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨hRS, fun h =>
        have haR : a ∈ R := h.symm ▸ ha.1
        (Finset.mem_sdiff.mp haR).2 haC⟩
      have hC : IsChain (· ≤ ·) (C : Set P) := by
        intro x hx y hy _
        change x ∈ C at hx
        change y ∈ C at hy
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        all_goals first | exact Or.inl le_rfl | exact Or.inl hab | exact Or.inr hab
      obtain ⟨A, hAR, hA, hc⟩ := exists_width_antichain R
      have hAS := hAR.trans hRS
      have lowerProper : lowerPart S A ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨lower_subset S A, ?_⟩
        intro heq
        have hbL : b ∈ lowerPart S A := heq.symm ▸ hb.1
        obtain ⟨_, z, hz, hbz⟩ := Finset.mem_filter.mp hbL
        have hzb := hb.eq_of_ge (hAS hz) hbz
        exact (Finset.mem_sdiff.mp (hzb ▸ hAR hz)).2 hbC
      have upperProper : upperPart S A ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨upper_subset S A, ?_⟩
        intro heq
        have haU : a ∈ upperPart S A := heq.symm ▸ ha.1
        obtain ⟨_, z, hz, hza⟩ := Finset.mem_filter.mp haU
        have he := ha.eq_of_le (hAS hz) hza
        exact (Finset.mem_sdiff.mp (he ▸ hAR hz)).2 haC
      have hlt : width R < width S :=
        lt_of_le_of_ne (width_mono hRS) fun h => split ⟨A, hAS, hA, hc.trans h, lowerProper, upperProper⟩
      obtain ⟨D⟩ := ih R hR
      let last := appendBlock hCS ⟨a, haC⟩ hC D
      have hbound : width S ≤ width R + 1 := last.chain_count_ge_width
      have heq : width R + 1 = width S := by omega
      exact ⟨heq ▸ last⟩
  · have heq := Finset.not_nonempty_iff_eq_empty.mp hs
    subst S
    simpa only [width_empty] using (show Nonempty (ChainPartition (∅ : Finset P) 0) from ⟨emptyPartition⟩)

/-- The minimum number of chains is the width. A maximum antichain meets each chain once. -/
theorem dilworth (S : Finset P) :
    IsLeast {n : ℕ | Nonempty (ChainPartition S n)} (width S) ∧
      ∃ (A : Finset P) (D : ChainPartition S (width S)),
        A ⊆ S ∧ IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = width S ∧
          ∀ i, ∃! x : P, x ∈ A ∧ x ∈ D.block i := by
  obtain ⟨D⟩ := exists_chain_partition S
  refine ⟨⟨⟨D⟩, ?_⟩, ?_⟩
  · rintro n ⟨D'⟩
    exact D'.chain_count_ge_width
  · obtain ⟨A, hAS, hA, hc⟩ := exists_width_antichain S
    exact ⟨A, D, hAS, hA, hc, D.antichain_intersects_once hAS hA hc⟩

end

end MathLibrary.Combinatorics.ChainDecompositions.Dilworth
