import MathLibrary.CategoryTheory.ExponentialDiagrams
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators

namespace MathLibrary.CategoryTheory.ExponentialDiagrams

section FixedSections

variable {G X Y A : Type*} [Group G]
variable [MulAction G X] [MulAction G Y] [MulAction G A]
variable {f : X →[G] Y} {p : A →[G] X}

private theorem section_value_of_eq {s t : Sections f p} (h : s = t) (x : Fiber f s.1) :
    (s.2 x).val = (t.2 ⟨x.val, x.property.trans (congrArg Sigma.fst h)⟩).val := by
  subst t
  rfl

/-- Over a fixed base point, a section is fixed exactly when it is equivariant on
the positions of that fiber.

Math Workspace anchor: h-ce45feff42399bc6
-/
theorem fixed_iff_equivariant (b : Sections f p) (hy : ∀ g : G, g • b.1 = b.1) :
    b ∈ MulAction.fixedPoints G (Sections f p) ↔
    ∀ (g : G) (x : Fiber f b.1),
      (b.2 ⟨g • x.val, (move f g x).property.trans (hy g)⟩).val = g • (b.2 x).val := by
  rw [MulAction.mem_fixedPoints]
  constructor
  · intro hb g x
    have h := section_value_of_eq (hb g) (move f g x)
    have back_move : back f g (move f g x) = x := Subtype.ext (inv_smul_smul g x.val)
    calc
      (b.2 ⟨g • x.val, (move f g x).property.trans (hy g)⟩).val =
          ((g • b).2 (move f g x)).val := h.symm
      _ = g • (b.2 (back f g (move f g x))).val := rfl
      _ = g • (b.2 x).val :=
        congrArg (fun a : Fiber f b.1 => g • (b.2 a).val) back_move
  · intro hb g
    refine sections_ext (hy g) ?_
    intro x
    have same : (⟨g • (back f g x).val, (move f g (back f g x)).property.trans (hy g)⟩ :
        Fiber f b.1) = ⟨x.val, x.property.trans (hy g)⟩ := Subtype.ext (smul_inv_smul g x.val)
    exact (hb g (back f g x)).symm.trans (congrArg (fun a => (b.2 a).val) same)

end FixedSections

section Swap

/-- The cyclic group of order two, acting regularly on the two positions. -/
abbrev C₂ := Multiplicative (ZMod 2)

scoped instance : MulAction C₂ Unit where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

scoped instance (S : Type*) : MulAction C₂ (C₂ × S) where
  smul g z := (g * z.1, z.2)
  one_smul z := Prod.ext (one_mul z.1) rfl
  mul_smul g h z := Prod.ext (mul_assoc g h z.1) rfl

/-- The unique equivariant map from the two positions to a point. -/
def position_base : C₂ →[C₂] Unit := ⟨fun _ => (), fun _ _ => rfl⟩

/-- The space of labels with trivial action on the second coordinate. -/
def label_projection (S : Type*) : (C₂ × S) →[C₂] C₂ := ⟨Prod.fst, fun _ _ => rfl⟩

private def constant_section {S : Type*} (s : S) :
    Sections position_base (label_projection S) :=
  ⟨(), fun x => ⟨(x.val, s), rfl⟩⟩

/-- Every equivariant section uses the same label at both positions, and each label
gives a unique fixed section.

Math Workspace anchor: h-ce45feff42399bc6
-/
def swap_fixed_sections (S : Type*) :
    ↥(MulAction.fixedPoints C₂ (Sections position_base (label_projection S))) ≃ S where
  toFun b := (b.val.2 ⟨1, Subsingleton.elim _ _⟩).val.2
  invFun s := ⟨constant_section s, (fixed_iff_equivariant _ (fun _ => rfl)).2 (fun _ _ => rfl)⟩
  left_inv b := by
    apply Subtype.ext
    refine sections_ext (Subsingleton.elim _ _) ?_
    intro x
    let w : Fiber position_base b.val.1 := ⟨x.val, Subsingleton.elim _ _⟩
    apply Prod.ext
    · exact (b.val.2 w).property.symm
    · let one : Fiber position_base b.val.1 := ⟨1, Subsingleton.elim _ _⟩
      let moved : Fiber position_base b.val.1 :=
        ⟨x.val • one.val, Subsingleton.elim _ _⟩
      have same : moved = w := Subtype.ext (mul_one x.val)
      have hs := (fixed_iff_equivariant b.val (fun _ => rfl)).1 b.property x.val one
      exact ((congrArg (fun a => (b.val.2 a).val.2) same).symm.trans
        (congrArg Prod.snd hs)).symm
  right_inv _ := rfl

/-- The nonidentity element swaps the two positions. -/
theorem generator_moves_every_position (x : C₂) :
    (Multiplicative.ofAdd (1 : ZMod 2) : C₂) • x ≠ x := by
  intro h
  have gen_ne_one : (Multiplicative.ofAdd (1 : ZMod 2) : C₂) ≠ 1 := by decide
  apply gen_ne_one
  exact mul_right_cancel (h.trans (one_mul x).symm)

private theorem swap_positions_empty : IsEmpty ↥(MulAction.fixedPoints C₂ C₂) :=
  ⟨fun x => generator_moves_every_position x.val
    ((MulAction.mem_fixedPoints.mp x.property) (Multiplicative.ofAdd (1 : ZMod 2)))⟩

/-- There are two positions and no fixed position. If the label set has more than
one element, the empty product over fixed positions gives the wrong count.

Math Workspace anchor: h-ce45feff42399bc6
-/
theorem fixed_position_product_failure (S : Type*) [Finite S] (h : 1 < Nat.card S) :
    Nat.card C₂ = 2 ∧
    IsEmpty ↥(MulAction.fixedPoints C₂ C₂) ∧
    Nat.card ↥(MulAction.fixedPoints C₂ (Sections position_base (label_projection S))) = Nat.card S ∧
    ∃ positions : Fintype ↥(MulAction.fixedPoints C₂ C₂),
      letI := positions
      let predicted := ∏ _ : ↥(MulAction.fixedPoints C₂ C₂), Nat.card S
      predicted = 1 ∧
        predicted ≠ Nat.card ↥(MulAction.fixedPoints C₂ (Sections position_base (label_projection S))) := by
  letI := swap_positions_empty
  letI : Fintype ↥(MulAction.fixedPoints C₂ C₂) := Fintype.ofIsEmpty
  have actual := Nat.card_congr (swap_fixed_sections S)
  refine ⟨?_, swap_positions_empty, actual, inferInstance, ?_, ?_⟩
  · change Nat.card (ZMod 2) = 2
    rw [Nat.card_eq_fintype_card]
    exact ZMod.card 2
  · simp
  · simpa [actual] using (ne_of_lt h)

end Swap

end MathLibrary.CategoryTheory.ExponentialDiagrams
