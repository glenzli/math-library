import Mathlib.Order.Preorder.Finite

/-!
# Critical pairs in a finite partially ordered set

The two ends of an ordered incomparable pair can be moved outwards to form a
critical pair. Reversing that critical pair in any extension reverses the
original pair as well.
-/

namespace MathLibrary.Combinatorics.OrderDimension

universe u v

/-- A linear order on the original carrier that contains the given partial order. -/
structure ExtensionOrder (P : Type u) [PartialOrder P] where
  rel : P → P → Prop
  extends_le : ∀ {x y}, x ≤ y → rel x y
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  antisymm : ∀ {x y}, rel x y → rel y x → x = y
  total : ∀ x y, rel x y ∨ rel y x

variable {P : Type u} [PartialOrder P]

/-- Both orientations of an incomparable pair are relevant to a realizer. -/
def Incomparable (x y : P) : Prop := ¬ x ≤ y ∧ ¬ y ≤ x

/-- `x` has no additional strict predecessors, and `y` no additional strict successors. -/
def CriticalPair (x y : P) : Prop :=
  Incomparable x y ∧ (∀ ⦃z⦄, z < x → z < y) ∧ (∀ ⦃z⦄, y < z → x < z)

/-- In the extension, `y` is strictly before `x`. -/
def ExtensionOrder.Reverses (E : ExtensionOrder P) (x y : P) : Prop :=
  E.rel y x ∧ ¬ E.rel x y

/-- The intersection of the extension orders is the original partial order. -/
def Realizes {I : Type v} (family : I → ExtensionOrder P) : Prop :=
  ∀ x y, x ≤ y ↔ ∀ i, (family i).rel x y

/-- Start by minimizing the first endpoint, then maximize the second endpoint. -/
theorem critical_pair_below_above [Finite P] {x y : P} (hxy : Incomparable x y) :
    ∃ a b, a ≤ x ∧ y ≤ b ∧ CriticalPair a b := by
  classical
  let left : Set P := {a | a ≤ x ∧ Incomparable a y}
  obtain ⟨a, ha⟩ := left.toFinite.exists_minimal ⟨x, le_rfl, hxy⟩
  obtain ⟨hax, hay⟩ : a ≤ x ∧ Incomparable a y := ha.prop
  have below_y {z : P} (hz : z < a) : z < y := by
    have hynz : ¬ y ≤ z := fun hyz => hxy.2 (hyz.trans (hz.le.trans hax))
    have hzy : z ≤ y := by
      by_contra hnzy
      exact ha.not_lt ⟨hz.le.trans hax, hnzy, hynz⟩ hz
    exact lt_of_le_not_ge hzy hynz
  let right : Set P := {b | y ≤ b ∧ Incomparable a b}
  obtain ⟨b, hb⟩ := right.toFinite.exists_maximal ⟨y, le_rfl, hay⟩
  obtain ⟨hyb, hab⟩ : y ≤ b ∧ Incomparable a b := hb.prop
  refine ⟨a, b, hax, hyb, hab, fun _ hz => (below_y hz).trans_le hyb, ?_⟩
  intro z hz
  have hzna : ¬ z ≤ a := fun hza => hab.2 (hz.le.trans hza)
  have haz : a ≤ z := by
    by_contra hnaz
    exact hb.not_gt ⟨hyb.trans hz.le, hnaz, hzna⟩ hz
  exact lt_of_le_not_ge haz hzna

/-- Reversal is preserved when the enclosed critical pair is replaced by the original pair. -/
theorem ExtensionOrder.reverses_of_bounds (E : ExtensionOrder P) {a b x y : P}
    (hax : a ≤ x) (hyb : y ≤ b) (h : E.Reverses a b) : E.Reverses x y := by
  have hax' := E.extends_le hax
  have hyb' := E.extends_le hyb
  exact ⟨E.trans hyb' (E.trans h.1 hax'), fun hxy => h.2 (E.trans hax' (E.trans hxy hyb'))⟩

/-- Theorem 34.2: a nonempty family realizes the finite poset exactly when it reverses
each critical pair somewhere in the family. -/
theorem realizes_iff_reverses_critical_pairs [Finite P] {I : Type v} [Nonempty I]
    (family : I → ExtensionOrder P) :
    Realizes family ↔ ∀ x y, CriticalPair x y → ∃ i, (family i).Reverses x y := by
  classical
  constructor
  · intro realizes x y hxy
    have notAll : ¬ ∀ i, (family i).rel x y := fun hx => hxy.1.1 ((realizes x y).2 hx)
    obtain ⟨i, hi⟩ := not_forall.mp notAll
    exact ⟨i, ((family i).total x y).resolve_left hi, hi⟩
  · intro reverses x y
    refine ⟨fun h i => (family i).extends_le h, ?_⟩
    intro agrees
    by_contra hnxy
    by_cases hyx : y ≤ x
    · let i : I := Classical.choice inferInstance
      have equal : x = y := (family i).antisymm (agrees i) ((family i).extends_le hyx)
      exact hnxy equal.le
    · obtain ⟨a, b, hax, hyb, hcritical⟩ := critical_pair_below_above ⟨hnxy, hyx⟩
      obtain ⟨i, hi⟩ := reverses a b hcritical
      exact ((family i).reverses_of_bounds hax hyb hi).2 (agrees i)

end MathLibrary.Combinatorics.OrderDimension
