import MathLibrary.UniversalAlgebra.AffineCongruence
import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Ring.NonZeroDivisors
import Mathlib.Data.Finite.Prod

/-!
# The actual integral operator image of a finite affine quasigroup

Arbitrary finite abelian groups (not just vector spaces over prime fields) are
allowed. The scalar ring is the actual generated endomorphism subring. Its
submodules, for the tautological action, classify all affine congruences.
-/

namespace MathLibrary.UniversalAlgebra

universe u
variable {A : Type u} [AddCommGroup A]

/-- Math Workspace anchor: h-42a417fa01033c92 Actual integral operator image, with composition as multiplication. -/
abbrev finite_affine_operator_ring (S T : A ≃+ A) : Subring (AddMonoid.End A) :=
  Subring.closure ({S.toAddMonoidHom, T.toAddMonoidHom} : Set (AddMonoid.End A))

/-- Math Workspace anchor: h-42a417fa01033c92 The left generator as an element of the actual subring. -/
def finite_operator_left (S T : A ≃+ A) : finite_affine_operator_ring S T :=
  ⟨S.toAddMonoidHom, Subring.subset_closure (Set.mem_insert _ _)⟩

/-- Math Workspace anchor: h-42a417fa01033c92 The right generator as an element of the actual subring. -/
def finite_operator_right (S T : A ≃+ A) : finite_affine_operator_ring S T :=
  ⟨T.toAddMonoidHom, Subring.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩

/-- Math Workspace anchor: h-42a417fa01033c92 Commutativity of the actual subring follows from the two commuting generators. -/
@[implicit_reducible]
def finite_affine_operator_comm_ring (S T : A ≃+ A)
    (hST : ∀ x, S (T x) = T (S x)) : CommRing (finite_affine_operator_ring S T) :=
  Subring.closureCommRingOfComm (by
    let s : AddMonoid.End A := S.toAddMonoidHom
    let t : AddMonoid.End A := T.toAddMonoidHom
    have hc : s * t = t * s := AddMonoidHom.ext hST
    intro a ha b hb
    change a = s ∨ a = t at ha
    change b = s ∨ b = t at hb
    rcases ha with h | h <;> subst a <;> rcases hb with h | h <;> subst b
    · rfl
    · exact hc
    · exact hc.symm
    · rfl)

/-- Math Workspace anchor: h-42a417fa01033c92 Integer scalar endomorphisms are contained in the actual generated ring. -/
theorem finite_operator_int_mem (S T : A ≃+ A) (z : ℤ) :
    (z : AddMonoid.End A) ∈ finite_affine_operator_ring S T :=
  intCast_mem (finite_affine_operator_ring S T) z

/-- Math Workspace anchor: h-42a417fa01033c92 The whole subring is finite when the carrier group is finite. -/
instance finite_operator_ring_finite [Finite A] (S T : A ≃+ A) :
    Finite (finite_affine_operator_ring S T) :=
  Finite.of_injective (fun r : finite_affine_operator_ring S T => (r.val : A → A))
    (fun _ _ h => Subtype.ext (AddMonoidHom.ext (congrFun h)))

/-- Math Workspace anchor: h-42a417fa01033c92 The natural action is literally evaluation, with no auxiliary formal scalar ring. -/
theorem finite_operator_smul_apply (S T : A ≃+ A)
    (r : finite_affine_operator_ring S T) (a : A) : r • a = r.val a := rfl

/-- Math Workspace anchor: h-42a417fa01033c92 Pointwise equality of actions is equality in the actual operator ring. -/
theorem finite_operator_ring_faithful (S T : A ≃+ A) :
    FaithfulSMul (finite_affine_operator_ring S T) A := inferInstance

/-- Math Workspace anchor: h-42a417fa01033c92 Only the zero operator acts as zero at all points. -/
theorem finite_operator_smul_eq_zero_iff (S T : A ≃+ A)
    (r : finite_affine_operator_ring S T) : (∀ a : A, r • a = 0) ↔ r = 0 := by
  constructor
  · intro h
    apply Subtype.ext
    exact AddMonoidHom.ext h
  · rintro rfl a
    exact zero_smul _ _

/-- Math Workspace anchor: h-42a417fa01033c92 The actual operator ring is nonzero on a nontrivial carrier. -/
theorem finite_operator_ring_nontrivial [Nontrivial A] (S T : A ≃+ A) :
    Nontrivial (finite_affine_operator_ring S T) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  refine ⟨⟨1, 0, ?_⟩⟩
  intro h
  have hh : (1 : finite_affine_operator_ring S T) • a = (0 : finite_affine_operator_ring S T) • a :=
    congrArg (fun r => r • a) h
  exact ha (by simpa using hh)

/-- Math Workspace anchor: h-42a417fa01033c92 An injective operator in the finite generated ring is a unit in that ring itself. -/
theorem finite_operator_isUnit_of_injective [Finite A] {S T : A ≃+ A}
    (r : finite_affine_operator_ring S T) (hr : Function.Injective r.val) : IsUnit r := by
  apply IsLeftRegular.isUnit_of_finite
  intro p q hpq
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro a
  apply hr
  exact congrArg (fun s : finite_affine_operator_ring S T => s.val a) hpq

/-- Math Workspace anchor: h-42a417fa01033c92 Both generators are units in the actual finite image ring. -/
theorem finite_operator_generator_units [Finite A] (S T : A ≃+ A) :
    IsUnit (finite_operator_left S T) ∧ IsUnit (finite_operator_right S T) :=
  ⟨finite_operator_isUnit_of_injective _ S.injective,
    finite_operator_isUnit_of_injective _ T.injective⟩

/-- Math Workspace anchor: h-42a417fa01033c92 The inverse automorphism is in the generated ring, not merely in the ambient ring. -/
theorem finite_operator_inverse_mem [Finite A] {S T U : A ≃+ A}
    (hU : U.toAddMonoidHom ∈ finite_affine_operator_ring S T) :
    U.symm.toAddMonoidHom ∈ finite_affine_operator_ring S T := by
  let r : finite_affine_operator_ring S T := ⟨U.toAddMonoidHom, hU⟩
  obtain ⟨u, hu⟩ := finite_operator_isUnit_of_injective r U.injective
  let v : finite_affine_operator_ring S T := ↑u⁻¹
  have hv : r * v = 1 := by rw [← hu]; exact u.val_inv
  have he : v.val = U.symm.toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro a
    apply U.injective
    have ha : U (v.val a) = a :=
      congrArg (fun s : finite_affine_operator_ring S T => s.val a) hv
    change U (v.val a) = U (U.symm a)
    rw [U.apply_symm_apply]
    exact ha
  exact he ▸ v.property

/-- Math Workspace anchor: h-42a417fa01033c92 Both inverse automorphisms lie in the actual generated subring. -/
theorem finite_operator_inverse_generators [Finite A] (S T : A ≃+ A) :
    S.symm.toAddMonoidHom ∈ finite_affine_operator_ring S T ∧
      T.symm.toAddMonoidHom ∈ finite_affine_operator_ring S T :=
  ⟨finite_operator_inverse_mem (finite_operator_left S T).property,
    finite_operator_inverse_mem (finite_operator_right S T).property⟩

/-- Math Workspace anchor: h-42a417fa01033c92 Every actual operator preserves every jointly invariant additive subgroup. -/
theorem finite_operator_preserves_invariant {S T : A ≃+ A}
    (N : invariant_subgroups S T) (r : finite_affine_operator_ring S T)
    {a : A} (ha : a ∈ N.val) : r • a ∈ N.val := by
  have hS := (map_eq_iff_stable S N.val).mp N.property.1
  have hT := (map_eq_iff_stable T N.val).mp N.property.2
  have h (f : AddMonoid.End A) (hf : f ∈ finite_affine_operator_ring S T) :
      ∀ x ∈ N.val, f x ∈ N.val := by
    induction hf using Subring.closure_induction with
    | mem f hf =>
      change f = S.toAddMonoidHom ∨ f = T.toAddMonoidHom at hf
      rcases hf with rfl | rfl
      · exact hS.1
      · exact hT.1
    | zero => exact fun _ _ => N.val.zero_mem
    | one => exact fun _ h => h
    | add f g hf hg ihf ihg => exact fun a ha => N.val.add_mem (ihf a ha) (ihg a ha)
    | neg f hf ih => exact fun a ha => N.val.neg_mem (ih a ha)
    | mul f g hf hg ihf ihg => exact fun a ha => ihf _ (ihg a ha)
  exact h r.val r.property a ha

/-- Math Workspace anchor: h-42a417fa01033c92 Regard the invariant subgroup as a submodule over the actual operator image. -/
def invariant_to_operator_submodule {S T : A ≃+ A} (N : invariant_subgroups S T) :
    Submodule (finite_affine_operator_ring S T) A where
  toAddSubmonoid := N.val.toAddSubmonoid
  smul_mem' r _ ha := finite_operator_preserves_invariant N r ha

/-- Math Workspace anchor: h-42a417fa01033c92 Every submodule is invariant under both generators and their actual inverses. -/
def operator_submodule_to_invariant [Finite A] {S T : A ≃+ A}
    (W : Submodule (finite_affine_operator_ring S T) A) : invariant_subgroups S T := by
  have hInv := finite_operator_inverse_generators S T
  refine ⟨W.toAddSubgroup, (map_eq_iff_stable S _).mpr ⟨?_, ?_⟩,
    (map_eq_iff_stable T _).mpr ⟨?_, ?_⟩⟩
  · exact fun a ha => W.smul_mem (finite_operator_left S T) ha
  · exact fun a ha => W.smul_mem ⟨S.symm.toAddMonoidHom, hInv.1⟩ ha
  · exact fun a ha => W.smul_mem (finite_operator_right S T) ha
  · exact fun a ha => W.smul_mem ⟨T.symm.toAddMonoidHom, hInv.2⟩ ha

/-- Math Workspace anchor: h-42a417fa01033c92 The submodule and invariant subgroup have exactly the same elements. -/
theorem invariant_to_operator_submodule_mem {S T : A ≃+ A}
    (N : invariant_subgroups S T) (a : A) :
    a ∈ invariant_to_operator_submodule N ↔ a ∈ N.val := Iff.rfl

/-- Math Workspace anchor: h-42a417fa01033c92 The invariant subgroup and original submodule have exactly the same elements. -/
theorem operator_submodule_to_invariant_mem [Finite A] {S T : A ≃+ A}
    (W : Submodule (finite_affine_operator_ring S T) A) (a : A) :
    a ∈ (operator_submodule_to_invariant W).val ↔ a ∈ W := Iff.rfl

/-- Math Workspace anchor: h-42a417fa01033c92 Exactly the invariant subgroups of the carrier, ordered by inclusion. -/
def invariant_operator_submodule_order_iso [Finite A] (S T : A ≃+ A) :
    invariant_subgroups S T ≃o Submodule (finite_affine_operator_ring S T) A where
  toFun := invariant_to_operator_submodule
  invFun := operator_submodule_to_invariant
  left_inv _ := Subtype.ext (AddSubgroup.ext (fun _ => Iff.rfl))
  right_inv _ := Submodule.ext (fun _ => Iff.rfl)
  map_rel_iff' := Iff.rfl

/-- Math Workspace anchor: h-42a417fa01033c92 The actual congruence lattice is order-isomorphic to the actual integral
operator submodule lattice. This holds for every finite abelian group. -/
def affine_operator_congruence_order_iso [Finite A] (S T : A ≃+ A) (c : A) :
    AffineCongruence S T c ≃o Submodule (finite_affine_operator_ring S T) A :=
  (AffineCongruence.invariant_subgroup_order_iso S T c).trans
    (invariant_operator_submodule_order_iso S T)

/-- Math Workspace anchor: h-42a417fa01033c92 The congruence is exactly the difference relation for its actual submodule. -/
theorem affine_operator_congruence_rel_iff [Finite A] {S T : A ≃+ A} {c : A}
    (C : AffineCongruence S T c) (a b : A) :
    C.val.r a b ↔ a - b ∈ affine_operator_congruence_order_iso S T c C :=
  C.rel_iff_sub_mem a b

end MathLibrary.UniversalAlgebra
