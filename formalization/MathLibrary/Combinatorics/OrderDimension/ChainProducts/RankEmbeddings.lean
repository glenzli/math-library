import MathLibrary.Combinatorics.OrderDimension.CriticalPairs.Realizers
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Extension.Linear

/-!
# Realizers and products of chains

Each extension supplies a position in a finite chain. Conversely, each
coordinate of an order embedding supplies an extension by breaking ties with
one fixed extension of the original order.
-/

namespace MathLibrary.Combinatorics.OrderDimension

universe u v w

variable {P : Type u} [PartialOrder P]

private def ExtensionCarrier (P : Type u) : Type u := P

@[implicit_reducible]
private noncomputable def ExtensionOrder.linearOrder (E : ExtensionOrder P) :
    LinearOrder (ExtensionCarrier P) where
  le := E.rel
  lt x y := E.rel x y ∧ ¬ E.rel y x
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl x := E.extends_le (le_refl (show P from x))
  le_trans _ _ _ := E.trans
  le_antisymm _ _ := E.antisymm
  le_total := E.total
  toDecidableLE := Classical.decRel E.rel

/-- Read the position of a point in an extension, numbering its points from zero. -/
noncomputable def ExtensionOrder.rank [Fintype P] (E : ExtensionOrder P) (x : P) :
    Fin (Fintype.card P) :=
  letI : LinearOrder (ExtensionCarrier P) := E.linearOrder
  letI : Fintype (ExtensionCarrier P) := ‹Fintype P›
  (Fintype.orderIsoFinOfCardEq (ExtensionCarrier P) (rfl : _ = Fintype.card P)).symm x

/-- The extension relation is exactly the comparison of positions in that extension. -/
theorem ExtensionOrder.rank_le_rank_iff [Fintype P] (E : ExtensionOrder P) (x y : P) :
    E.rank x ≤ E.rank y ↔ E.rel x y := by
  letI : LinearOrder (ExtensionCarrier P) := E.linearOrder
  letI : Fintype (ExtensionCarrier P) := ‹Fintype P›
  exact (Fintype.orderIsoFinOfCardEq (ExtensionCarrier P) (rfl : _ = Fintype.card P)).symm.le_iff_le

/-- The ranks in a realizing family give an order embedding into a product of finite chains. -/
noncomputable def rankProductEmbedding [Fintype P] {I : Type v}
    {family : I → ExtensionOrder P} (h : Realizes family) :
    P ↪o (I → Fin (Fintype.card P)) where
  toFun x i := (family i).rank x
  inj' := by
    intro x y equal
    apply le_antisymm
    · exact (h x y).2 fun i => ((family i).rank_le_rank_iff x y).1 (congrFun equal i).le
    · exact (h y x).2 fun i => ((family i).rank_le_rank_iff y x).1 (congrFun equal i).ge
  map_rel_iff' := by
    intro x y
    exact ⟨fun ranks => (h x y).2 fun i => ((family i).rank_le_rank_iff x y).1 (ranks i),
      fun original i => ((family i).rank_le_rank_iff x y).2 ((h x y).1 original i)⟩

/-- Order points by one monotone coordinate, using a fixed extension inside its fibers. -/
def coordinateExtension {C : Type w} [LinearOrder C] (f : P → C) (hf : Monotone f)
    (tie : ExtensionOrder P) : ExtensionOrder P where
  rel x y := f x < f y ∨ f x = f y ∧ tie.rel x y
  extends_le h := (lt_or_eq_of_le (hf h)).imp id (fun e => ⟨e, tie.extends_le h⟩)
  trans := by
    intro x y z h k
    rcases h with strict | ⟨equal, h⟩ <;> rcases k with next | ⟨same, k⟩
    · exact Or.inl (strict.trans next)
    · exact Or.inl (strict.trans_le same.le)
    · exact Or.inl (equal.le.trans_lt next)
    · exact Or.inr ⟨equal.trans same, tie.trans h k⟩
  antisymm := by
    intro x y h k
    rcases h with strict | ⟨equal, h⟩ <;> rcases k with back | ⟨same, k⟩
    · exact (strict.not_ge back.le).elim
    · exact (strict.ne same.symm).elim
    · exact (back.ne equal.symm).elim
    · exact tie.antisymm h k
  total x y := by
    rcases lt_trichotomy (f x) (f y) with less | equal | greater
    · exact Or.inl (Or.inl less)
    · exact (tie.total x y).imp (fun h => Or.inr ⟨equal, h⟩) (fun h => Or.inr ⟨equal.symm, h⟩)
    · exact Or.inr (Or.inl greater)

/-- The coordinates of an embedding into a product of chains yield a realizing family. -/
theorem realizer_of_chain_product_embedding {I : Type v} {C : I → Type w}
    [∀ i, LinearOrder (C i)] (e : P ↪o (∀ i, C i)) :
    ∃ family : I → ExtensionOrder P, Realizes family := by
  obtain ⟨r, hr, preserves⟩ := extend_partialOrder ((· ≤ ·) : P → P → Prop)
  let tie : ExtensionOrder P := {
    rel := r
    extends_le := fun {x y} h => preserves x y h
    trans := fun h k => hr.trans _ _ _ h k
    antisymm := fun h k => hr.antisymm _ _ h k
    total := fun x y => hr.total x y }
  let family (i : I) := coordinateExtension (fun x => e x i) (fun _ _ h => (e.monotone h) i) tie
  refine ⟨family, fun x y => ⟨fun h i => (family i).extends_le h, ?_⟩⟩
  intro agrees
  apply e.le_iff_le.mp
  intro i
  exact (agrees i).elim le_of_lt (fun equal => equal.1.le)

/-- At each choice of the index set, the finite realizer and chain-product criteria agree. -/
theorem realizer_iff_product_of_finite_chains [Fintype P] {I : Type v} :
    (∃ family : I → ExtensionOrder P, Realizes family) ↔
      Nonempty (P ↪o (I → Fin (Fintype.card P))) := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨rankProductEmbedding h⟩
  · rintro ⟨e⟩
    exact realizer_of_chain_product_embedding (C := fun _ => Fin (Fintype.card P)) e

end MathLibrary.Combinatorics.OrderDimension
