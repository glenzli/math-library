import MathLibrary.Combinatorics.OrderIdealEnumerators.Forests.Roots

namespace MathLibrary.Combinatorics.OrderIdealEnumerators.Duality

open Finset OrderDual Polynomial
open Forests Forests.GraphRootedTree
open scoped BigOperators Classical

noncomputable section

section Complement

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- The finite complement of a lower set is lower in the reversed order. -/
def complement_to_dual (I : OrderIdeal P) : OrderIdeal Pᵒᵈ :=
  ⟨(I.valᶜ : Finset P), by
    intro x y h hx
    change ofDual x ∈ I.valᶜ at hx
    change ofDual y ∈ I.valᶜ
    exact mem_compl.mpr (fun hy ↦
      (mem_compl.mp hx) (I.property (show ofDual x ≤ ofDual y from h) hy))⟩

/-- Membership after taking the complement is precisely omitted membership
in the original ideal. -/
@[simp]
theorem mem_complement_to_dual (I : OrderIdeal P) (x : Pᵒᵈ) :
    x ∈ (complement_to_dual I).val ↔ ofDual x ∉ I.val := by
  change ofDual x ∈ I.valᶜ ↔ _
  exact mem_compl

/-- Complementing in each order gives inverse maps on actual finite ideals. -/
def complement_ideal_equiv : OrderIdeal P ≃ OrderIdeal Pᵒᵈ where
  toFun := complement_to_dual
  invFun := complement_to_dual (P := Pᵒᵈ)
  left_inv I := Subtype.ext (by
    ext p
    change p ∈ (complement_to_dual (P := Pᵒᵈ) (complement_to_dual I)).val ↔ _
    rw [mem_complement_to_dual, mem_complement_to_dual]
    exact not_not)
  right_inv I := Subtype.ext (by
    ext p
    change p ∈ (complement_to_dual (P := P) (complement_to_dual (P := Pᵒᵈ) I)).val ↔ _
    rw [mem_complement_to_dual]
    have h : ofDual p ∈ (complement_to_dual (P := Pᵒᵈ) I).val ↔ p ∉ I.val :=
      mem_complement_to_dual (P := Pᵒᵈ) I (show Pᵒᵈᵒᵈ from ofDual p)
    exact h.not.trans not_not)

theorem card_complement_to_dual_add (I : OrderIdeal P) :
    (complement_to_dual I).val.card + I.val.card = Fintype.card P :=
  Finset.card_compl_add_card I.val

/-- Restrict the complement map to the two complementary size classes. -/
def complement_sized_equiv {k : ℕ} (hk : k ≤ Fintype.card P) :
    {I : OrderIdeal P // I.val.card = Fintype.card P - k} ≃
      {J : OrderIdeal Pᵒᵈ // J.val.card = k} :=
  (complement_ideal_equiv (P := P)).subtypeEquiv (fun I ↦ by
    have h := card_complement_to_dual_add I
    change (I.val.card = Fintype.card P - k) ↔ (complement_to_dual I).val.card = k
    omega)

/-- The reversed order has as many ideals of size `k` as the original order
has ideals of complementary size. -/
theorem size_coeff_order_dual {k : ℕ} (hk : k ≤ Fintype.card P) :
    (size_polynomial Pᵒᵈ).coeff k = (size_polynomial P).coeff (Fintype.card P - k) := by
  rw [size_polynomial_coeff, size_polynomial_coeff]
  have h := Fintype.card_congr (complement_sized_equiv (P := P) hk)
  rw [Fintype.card_subtype, Fintype.card_subtype] at h
  exact h.symm

end Complement

section Roots

variable {V : Type*} (T : GraphRootedTree V)

/-- The original root, regarded as a point of the reversed ancestry order. -/
def dual_root : T.Ancestryᵒᵈ := toDual T.root_vertex

theorem le_dual_root (v : T.Ancestryᵒᵈ) : v ≤ dual_root T :=
  T.root_le (ofDual v)

theorem dual_root_le_iff {v : T.Ancestryᵒᵈ} :
    dual_root T ≤ v ↔ v = dual_root T :=
  ⟨fun h ↦ le_antisymm (le_dual_root T v) h, fun h ↦ h ▸ le_rfl⟩

/-- The actual child branches in the reversed order with the maximum removed. -/
def reverse_root_parts (c : T.Children) : Set (WithoutUpper (dual_root T)) :=
  fun v ↦ (ofDual v.val).vertex ∈ T.branch_set c

private theorem reverse_part_nonroot (v : WithoutUpper (dual_root T)) :
    (ofDual v.val).vertex ≠ T.root := by
  intro h
  exact v.property (T.le_root_iff.mpr (Ancestry.ext h))

theorem reverse_root_parts_partition (v : WithoutUpper (dual_root T)) :
    ∃! c, v ∈ reverse_root_parts T c :=
  T.unique_child (reverse_part_nonroot T v)

theorem reverse_root_parts_separate {x y : WithoutUpper (dual_root T)} {c d : T.Children}
    (hx : x ∈ reverse_root_parts T c) (hy : y ∈ reverse_root_parts T d) (h : x ≤ y) : c = d := by
  obtain ⟨i, _, unique⟩ := reverse_root_parts_partition T x
  have hd : x ∈ reverse_root_parts T d := T.root_walk_support_subset h hy
  exact (unique c hx).trans (unique d hd).symm

/-- The reversed order within a child branch is the dual of that subtree's
actual ancestry order. -/
def reverse_subtree_iso (c : T.Children) :
    (T.subtree c).Ancestryᵒᵈ ≃o reverse_root_parts T c where
  toFun v :=
    ⟨⟨toDual ⟨(ofDual v).vertex.val⟩, by
      intro h
      have eq := congrArg Ancestry.vertex (T.le_root_iff.mp h)
      change (ofDual v).vertex.val = T.root at eq
      exact T.root_not_in_branch c (eq ▸ (ofDual v).vertex.property)⟩,
      (ofDual v).vertex.property⟩
  invFun v := toDual ⟨⟨(ofDual v.val.val).vertex, v.property⟩⟩
  left_inv v := by cases v; rfl
  right_inv v := by cases v; rfl
  map_rel_iff' := fun {u v} ↦ (T.subtree_ancestry_iff c (ofDual v).vertex (ofDual u).vertex).symm

variable [Fintype V]

theorem card_dual_ancestry : Fintype.card T.Ancestryᵒᵈ = Fintype.card V :=
  Fintype.card_congr
    ⟨fun v ↦ (ofDual v).vertex, fun v ↦ toDual ⟨v⟩, fun v ↦ by cases v; rfl, fun _ ↦ rfl⟩

/-- Removing the maximum in the reversed order leaves the product of the
size polynomials of the actual reversed subtrees. -/
theorem dual_root_removed_polynomial :
    size_polynomial (WithoutUpper (dual_root T)) =
      ∏ c : T.Children, size_polynomial (T.subtree c).Ancestryᵒᵈ := by
  rw [size_polynomial_blocks (reverse_root_parts T) (reverse_root_parts_partition T)
    (fun {_ _ _ _} hx hy h ↦ reverse_root_parts_separate T hx hy h)]
  exact Finset.prod_congr rfl
    (fun c _ ↦ (Forests.size_polynomial_congr (reverse_subtree_iso T c)).symm)

/-- Ideals containing the reversed root select every vertex. Ideals omitting it
are independently chosen from the reversed branches. -/
theorem size_polynomial_dual_root :
    size_polynomial T.Ancestryᵒᵈ =
      X ^ Fintype.card V + ∏ c : T.Children, size_polynomial (T.subtree c).Ancestryᵒᵈ := by
  have hall : lower_cone (dual_root T) = univ := by
    ext v
    simp [le_dual_root T]
  letI : IsEmpty (WithoutLower (dual_root T)) := ⟨fun x ↦ x.property (le_dual_root T x.val)⟩
  rw [size_polynomial_deletion (dual_root T), hall, card_univ, card_dual_ancestry T,
    size_polynomial_empty (P := WithoutLower (dual_root T)), mul_one,
    dual_root_removed_polynomial T, add_comm]

/-- If the root has no child, there is no other vertex. -/
theorem card_vertices_no_children [IsEmpty T.Children] : Fintype.card V = 1 := by
  letI : Unique V :=
    ⟨⟨T.root⟩, fun v ↦ by
      by_contra h
      obtain ⟨c, _, _⟩ := T.unique_child h
      exact isEmptyElim c⟩
  exact Fintype.card_unique

theorem size_polynomial_dual_leaf [IsEmpty T.Children] :
    size_polynomial T.Ancestryᵒᵈ = 1 + X := by
  rw [size_polynomial_dual_root T, card_vertices_no_children T]
  simp [add_comm]

end Roots

end

end MathLibrary.Combinatorics.OrderIdealEnumerators.Duality
