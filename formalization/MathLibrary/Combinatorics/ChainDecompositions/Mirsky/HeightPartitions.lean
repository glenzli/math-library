import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.Data.Sum.Order
import Mathlib.Order.Antichain
import Mathlib.Order.Cover
import Mathlib.Order.Height

/-!
# Mirsky's theorem for finite partial orders

The length of a chain counts its points. The partition has one nonempty
antichain for each value taken by the longest-ending-chain length.
-/

namespace MathLibrary.Combinatorics.ChainDecompositions.Mirsky

universe u

variable {P : Type u} [PartialOrder P]

/-- An actual finite chain with x as its greatest element. -/
def EndsAt (x : P) (C : Finset P) : Prop :=
  IsChain (· ≤ ·) (C : Set P) ∧ x ∈ C ∧ ∀ y ∈ C, y ≤ x

/-- The largest cardinality of a chain, including the empty chain. -/
noncomputable def height (P : Type u) [PartialOrder P] [Finite P] : ℕ :=
  ((Set.univ : Set P).chainHeight (· ≤ ·)).toNat

/-- The largest cardinality of a chain ending at the specified point. -/
noncomputable def rho [Finite P] (x : P) : ℕ :=
  ((Set.Iic x).chainHeight (· ≤ ·)).toNat

section ChainLengths

variable [Finite P]

private theorem card_le_chainHeight {s : Set P} {C : Finset P}
    (included : (C : Set P) ⊆ s) (chain : IsChain (· ≤ ·) (C : Set P)) :
    C.card ≤ (s.chainHeight (· ≤ ·)).toNat := by
  have estimate := Set.encard_le_chainHeight_of_isChain s (C : Set P) included chain
  rw [Set.encard_coe_eq_coe_finsetCard] at estimate
  simpa only [ENat.toNat_coe] using ENat.toNat_le_toNat estimate
    (Set.chainHeight_ne_top_of_finite s (· ≤ ·) (Set.toFinite s))

private theorem chainHeight_attained (s : Set P) :
    ∃ C : Finset P, (C : Set P) ⊆ s ∧ IsChain (· ≤ ·) (C : Set P) ∧
      C.card = (s.chainHeight (· ≤ ·)).toNat := by
  obtain ⟨t, included, size, chain⟩ :=
    Set.exists_eq_chainHeight_of_finite s (· ≤ ·) (Set.toFinite s)
  let finite := Set.toFinite t
  have card : finite.toFinset.card = (s.chainHeight (· ≤ ·)).toNat := by
    rw [finite.encard_eq_coe_toFinset_card] at size
    simpa only [ENat.toNat_coe] using congrArg ENat.toNat size
  exact ⟨finite.toFinset, by simpa only [finite.coe_toFinset] using included,
    by simpa only [finite.coe_toFinset] using chain, card⟩

theorem card_le_height {C : Finset P} (chain : IsChain (· ≤ ·) (C : Set P)) :
    C.card ≤ height P :=
  card_le_chainHeight (Set.subset_univ _) chain

theorem height_attained : ∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ C.card = height P := by
  obtain ⟨C, _, chain, size⟩ := chainHeight_attained (Set.univ : Set P)
  exact ⟨C, chain, size⟩

theorem card_le_rho {x : P} {C : Finset P} (ends : EndsAt x C) : C.card ≤ rho x :=
  card_le_chainHeight (fun y member => ends.2.2 y member) ends.1

theorem rho_attained (x : P) : ∃ C : Finset P, EndsAt x C ∧ C.card = rho x := by
  classical
  obtain ⟨C, included, chain, largest⟩ := chainHeight_attained (Set.Iic x)
  have ends : EndsAt x (insert x C) := by
    refine ⟨?_, Finset.mem_insert_self x C, ?_⟩
    · rw [Finset.coe_insert]
      exact chain.insert (fun z member _ => Or.inr (included member))
    · intro z member
      rcases Finset.mem_insert.mp member with rfl | member
      · exact le_rfl
      · exact included member
  have reaches : rho x ≤ (insert x C).card := by
    rw [show rho x = C.card from largest.symm]
    exact Finset.card_le_card (Finset.subset_insert _ _)
  exact ⟨insert x C, ends, le_antisymm (card_le_rho ends) reaches⟩

theorem rho_pos (x : P) : 0 < rho x := by
  obtain ⟨C, ends, largest⟩ := rho_attained x
  rw [← largest]
  exact Finset.card_pos.mpr ⟨x, ends.2.1⟩

theorem rho_le_height (x : P) : rho x ≤ height P := by
  obtain ⟨C, ends, largest⟩ := rho_attained x
  rw [← largest]
  exact card_le_height ends.1

omit [Finite P] in
/-- A point strictly above the greatest point of a chain can be appended exactly once. -/
theorem append_to_chain [DecidableEq P] {x y : P} {C : Finset P}
    (ends : EndsAt x C) (before : x < y) :
    EndsAt y (insert y C) ∧ (insert y C).card = C.card + 1 := by
  have absent : y ∉ C := fun member => before.not_ge (ends.2.2 y member)
  refine ⟨⟨?_, Finset.mem_insert_self y C, ?_⟩, Finset.card_insert_of_notMem absent⟩
  · rw [Finset.coe_insert]
    exact ends.1.insert (fun z member _ => Or.inr ((ends.2.2 z member).trans before.le))
  · intro z member
    rcases Finset.mem_insert.mp member with rfl | member
    · exact le_rfl
    · exact (ends.2.2 z member).trans before.le

/-- Strict comparison increases the longest-ending-chain length by at least one. -/
theorem rho_step {x y : P} (before : x < y) : rho x + 1 ≤ rho y := by
  classical
  obtain ⟨C, ends, largest⟩ := rho_attained x
  obtain ⟨newEnds, newCard⟩ := append_to_chain ends before
  rw [← largest, ← newCard]
  exact card_le_rho newEnds

end ChainLengths

/-- A partition into k antichains, with every index used. -/
structure AntichainPartition (P : Type u) [PartialOrder P] (k : ℕ) where
  label : P → Fin k
  usesAll : Function.Surjective label
  antichain : ∀ i, IsAntichain (· ≤ ·) {x | label x = i}

namespace AntichainPartition

variable {k : ℕ} (partition : AntichainPartition P k)

/-- The actual i-th part of the partition. -/
def block (i : Fin k) : Set P := {x | partition.label x = i}

theorem block_nonempty (i : Fin k) : (partition.block i).Nonempty :=
  partition.usesAll i

theorem blocks_disjoint : Pairwise (fun i j => Disjoint (partition.block i) (partition.block j)) := by
  intro i j different
  exact Set.disjoint_left.mpr (fun _ hi hj => different (hi.symm.trans hj))

theorem blocks_cover : (⋃ i, partition.block i) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨partition.label x, rfl⟩

end AntichainPartition

/-- A chain meets each antichain fiber in at most one point. -/
private theorem label_injOn_chain {k : ℕ} (label : P → Fin k)
    (antichain : ∀ i, IsAntichain (· ≤ ·) {x | label x = i})
    {C : Finset P} (chain : IsChain (· ≤ ·) (C : Set P)) :
    Set.InjOn label (C : Set P) := by
  intro x hx y hy equal
  by_contra different
  rcases chain hx hy different with xy | yx
  · exact antichain (label y) equal rfl different xy
  · exact antichain (label y) rfl equal (Ne.symm different) yx

variable [Finite P]

/-- Even an arbitrary cover by k antichains requires at least as many sets as the height. -/
theorem height_le_cover {k : ℕ} (blocks : Fin k → Set P)
    (antichain : ∀ i, IsAntichain (· ≤ ·) (blocks i))
    (covers : (⋃ i, blocks i) = Set.univ) : height P ≤ k := by
  classical
  have membership (x : P) : ∃ i, x ∈ blocks i := by
    apply Set.mem_iUnion.mp
    rw [covers]
    exact Set.mem_univ x
  choose label chosen using membership
  have fiber (i : Fin k) : IsAntichain (· ≤ ·) {x | label x = i} := by
    apply (antichain i).subset
    intro x equal
    change label x = i at equal
    rw [← equal]
    exact chosen x
  obtain ⟨C, chain, largest⟩ := height_attained (P := P)
  have cards := Finset.card_image_of_injOn (label_injOn_chain label fiber chain)
  have bound : (C.image label).card ≤ Fintype.card (Fin k) := Finset.card_le_univ _
  simpa only [cards, largest, Fintype.card_fin] using bound

theorem height_le_partition {k : ℕ} (partition : AntichainPartition P k) : height P ≤ k :=
  height_le_cover partition.block partition.antichain partition.blocks_cover

/-- The zero-based index corresponding to rho(x). -/
noncomputable def layerIndex (x : P) : Fin (height P) :=
  ⟨rho x - 1, by have positive := rho_pos x; have bound := rho_le_height x; omega⟩

theorem layer_antichain (i : Fin (height P)) : IsAntichain (· ≤ ·) {x | layerIndex x = i} := by
  intro x hx y hy different xy
  change layerIndex x = i at hx
  change layerIndex y = i at hy
  have same := congrArg Fin.val (hx.trans hy.symm)
  change rho x - 1 = rho y - 1 at same
  have increase := rho_step (lt_of_le_of_ne xy different)
  have positive := rho_pos x
  omega

theorem layerIndex_surjective : Function.Surjective (layerIndex (P := P)) := by
  classical
  obtain ⟨C, chain, largest⟩ := height_attained (P := P)
  have equalSize : (C.image layerIndex).card = Fintype.card (Fin (height P)) := by
    rw [Finset.card_image_of_injOn (label_injOn_chain layerIndex layer_antichain chain),
      largest, Fintype.card_fin]
  have everyIndex := (C.image layerIndex).eq_univ_of_card equalSize
  intro i
  have member : i ∈ C.image layerIndex := everyIndex.symm ▸ Finset.mem_univ i
  obtain ⟨x, _, label⟩ := Finset.mem_image.mp member
  exact ⟨x, label⟩

/-- The antichain partition whose parts are the exact rho fibers. -/
noncomputable def heightPartition : AntichainPartition P (height P) :=
  ⟨layerIndex, layerIndex_surjective, layer_antichain⟩

theorem heightPartition_block (i : Fin (height P)) :
    (heightPartition (P := P)).block i = {x | rho x = i.val + 1} := by
  ext x
  change layerIndex x = i ↔ rho x = i.val + 1
  have positive := rho_pos x
  constructor
  · intro same
    have equal := congrArg Fin.val same
    change rho x - 1 = i.val at equal
    omega
  · intro same
    apply Fin.ext
    change rho x - 1 = i.val
    omega

/-- Mirsky's theorem: the least number of nonempty antichains equals the height. -/
theorem mirsky : IsLeast {k : ℕ | Nonempty (AntichainPartition P k)} (height P) :=
  ⟨⟨heightPartition⟩, fun _ ⟨partition⟩ => height_le_partition partition⟩

/-- The height is zero when the carrier has no points. -/
theorem height_empty [IsEmpty P] : height P = 0 := by
  simp [height]

theorem empty_mirsky [IsEmpty P] : IsLeast {k : ℕ | Nonempty (AntichainPartition P k)} 0 := by
  rw [← height_empty (P := P)]
  exact mirsky

/-- The arbitrary finite version also records a chain attaining the minimum. -/
theorem mirsky_of_finite (P : Type u) [PartialOrder P] [Finite P] :
    ∃ h : ℕ, (∃ C : Finset P, IsChain (· ≤ ·) (C : Set P) ∧ C.card = h) ∧
      (∀ C : Finset P, IsChain (· ≤ ·) (C : Set P) → C.card ≤ h) ∧
      IsLeast {k : ℕ | Nonempty (AntichainPartition P k)} h :=
  ⟨height P, height_attained, fun _ chain => card_le_height chain, mirsky⟩

/-- The top covers the singleton branch, but its longest chain runs through the other branch. -/
theorem cover_can_skip_level :
    ∃ x y : WithTop (Fin 1 ⊕ Fin 2), x ⋖ y ∧ rho x + 1 < rho y := by
  let x : WithTop (Fin 1 ⊕ Fin 2) := ↑(Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 2)
  let b : WithTop (Fin 1 ⊕ Fin 2) := ↑(Sum.inr (0 : Fin 2) : Fin 1 ⊕ Fin 2)
  let c : WithTop (Fin 1 ⊕ Fin 2) := ↑(Sum.inr (1 : Fin 2) : Fin 1 ⊕ Fin 2)
  have x_top : x < ⊤ := WithTop.coe_lt_top _
  have covered : x ⋖ (⊤ : WithTop (Fin 1 ⊕ Fin 2)) := by
    refine ⟨x_top, ?_⟩
    intro z before after
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp after.ne
    subst z
    have order : (Sum.inl 0 : Fin 1 ⊕ Fin 2) < a := WithTop.coe_lt_coe.mp before
    cases a with
    | inl i =>
      have equal : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact lt_irrefl _ order
    | inr i => exact Sum.not_inl_lt_inr order
  have belowX {z : WithTop (Fin 1 ⊕ Fin 2)} (below : z ≤ x) : z = x := by
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (below.trans_lt x_top).ne
    subst z
    have order : a ≤ (Sum.inl 0 : Fin 1 ⊕ Fin 2) := WithTop.coe_le_coe.mp below
    cases a with
    | inl i =>
      have equal : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      rfl
    | inr i => exact (Sum.not_inr_le_inl order).elim
  obtain ⟨C, ends, size⟩ := rho_attained x
  have included : C ⊆ {x} := fun z member => Finset.mem_singleton.mpr (belowX (ends.2.2 z member))
  have small := Finset.card_le_card included
  rw [size, Finset.card_singleton] at small
  have before : b < c := WithTop.coe_lt_coe.mpr (Sum.inr_lt_inr_iff.mpr (by decide))
  have c_top : c < ⊤ := WithTop.coe_lt_top _
  have start := rho_pos b
  have step₁ := rho_step before
  have step₂ := rho_step c_top
  exact ⟨x, ⊤, covered, by omega⟩

end MathLibrary.Combinatorics.ChainDecompositions.Mirsky
