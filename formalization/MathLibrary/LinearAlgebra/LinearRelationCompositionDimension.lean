import MathLibrary.LinearAlgebra.LinearRelations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Goursat

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra.LinearRelations

open Module

variable {K X Y Z : Type*} [Field K]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]
variable (R : Submodule K (X × Y)) (S : Submodule K (Y × Z))

/-- Subtract the second relation's input from the first relation's output.
Math Workspace anchor: h-7e7a5e6a0224a020 -/
def middleDifference : R × S →ₗ[K] Y :=
  ((LinearMap.snd K X Y).comp R.subtype).coprod (-((LinearMap.fst K Y Z).comp S.subtype))

private theorem middleDifference_apply (p : R × S) :
    middleDifference R S p = p.1.val.2 - p.2.val.1 := by
  simp [middleDifference, LinearMap.coprod_apply, sub_eq_add_neg]

/-- The intermediate coordinate difference spans the sum of the two projected spaces.
Math Workspace anchor: h-7e7a5e6a0224a020 -/
theorem range_middleDifference :
    (middleDifference R S).range =
      R.map (LinearMap.snd K X Y) ⊔ S.map (LinearMap.fst K Y Z) := by
  simp only [middleDifference, LinearMap.range_coprod, LinearMap.range_neg,
    LinearMap.range_comp, Submodule.range_subtype]

/-- The space of triples compatible with both consecutive relations.
Math Workspace anchor: h-7e7a5e6a0224a020 -/
def matchingSpace : Submodule K (X × (Y × Z)) :=
  R.comap ((LinearMap.fst K X (Y × Z)).prod
    ((LinearMap.fst K Y Z).comp (LinearMap.snd K X (Y × Z)))) ⊓
    S.comap (LinearMap.snd K X (Y × Z))

/-- A matching triple belongs to each relation on the corresponding pair of coordinates.
Math Workspace anchor: h-7e7a5e6a0224a020 -/
theorem mem_matchingSpace (x : X) (y : Y) (z : Z) :
    (x, y, z) ∈ matchingSpace R S ↔ (x, y) ∈ R ∧ (y, z) ∈ S :=
  Iff.rfl

private theorem middle_eq_of_mem_ker (t : (middleDifference R S).ker) :
    t.val.1.val.2 = t.val.2.val.1 :=
  sub_eq_zero.mp ((middleDifference_apply R S t.val).symm.trans (LinearMap.mem_ker.mp t.prop))

/-- A pair in the difference kernel has one shared intermediate coordinate, giving a matching triple.
Math Workspace anchor: h-7e7a5e6a0224a020 -/
def matchingKernelEquiv : (middleDifference R S).ker ≃ₗ[K] matchingSpace R S where
  toFun t := ⟨(t.val.1.val.1, t.val.1.val.2, t.val.2.val.2), t.val.1.prop, by
    rw [middle_eq_of_mem_ker R S t]
    exact t.val.2.prop⟩
  invFun t := ⟨(⟨(t.val.1, t.val.2.1), t.prop.1⟩, ⟨t.val.2, t.prop.2⟩),
    LinearMap.mem_ker.mpr (by rw [middleDifference_apply, sub_self])⟩
  left_inv t :=
    Subtype.ext (Prod.ext rfl
      (Subtype.ext (Prod.ext (middle_eq_of_mem_ker R S t) rfl)))
  right_inv t := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Keep the initial and final coordinates of a matching triple.
Math Workspace anchor: h-7e7a5e6a0224a020 -/
def forgetMiddle : matchingSpace R S →ₗ[K] X × Z :=
  ((LinearMap.fst K X (Y × Z)).prod
    ((LinearMap.snd K Y Z).comp (LinearMap.snd K X (Y × Z)))).comp (matchingSpace R S).subtype

/-- The image of the forgetful projection is the composed relation.
Math Workspace anchor: h-7e7a5e6a0224a020 -/
theorem range_forgetMiddle : (forgetMiddle R S).range = compose R S := by
  ext p
  change (∃ t : matchingSpace R S, (t.val.1, t.val.2.2) = p) ↔
    ∃ y : Y, (p.1, y) ∈ R ∧ (y, p.2) ∈ S
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t.val.2.1, t.prop.1, t.prop.2⟩
  · rintro ⟨y, hR, hS⟩
    exact ⟨⟨(p.1, y, p.2), hR, hS⟩, rfl⟩

private theorem mem_middle_axes_iff (y : Y) :
    y ∈ R.goursatSnd ⊓ S.goursatFst ↔ (0, y) ∈ R ∧ (y, 0) ∈ S := by
  change y ∈ R.goursatSnd.toAddSubgroup ∧ y ∈ S.goursatFst.toAddSubgroup ↔
    (0, y) ∈ R.toAddSubgroup ∧ (y, 0) ∈ S.toAddSubgroup
  rw [Submodule.goursatSnd_toAddSubgroup, Submodule.goursatFst_toAddSubgroup,
    AddSubgroup.mem_goursatSnd, AddSubgroup.mem_goursatFst]

private theorem outer_eq_zero_of_mem_ker (t : (forgetMiddle R S).ker) :
    t.val.val.1 = 0 ∧ t.val.val.2.2 = 0 := by
  have h := LinearMap.mem_ker.mp t.prop
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- The kernel consists of the two relations' common intermediate directions with both outer coordinates zero.
Math Workspace anchor: h-7e7a5e6a0224a020 -/
def forgetMiddleKerEquiv : (forgetMiddle R S).ker ≃ₗ[K] ↥(R.goursatSnd ⊓ S.goursatFst) where
  toFun t := ⟨t.val.val.2.1, (mem_middle_axes_iff R S _).mpr (by
    obtain ⟨hx, hz⟩ := outer_eq_zero_of_mem_ker R S t
    exact ⟨hx ▸ t.val.prop.1, hz ▸ t.val.prop.2⟩)⟩
  invFun y := ⟨⟨(0, y.val, 0), (mem_middle_axes_iff R S _).mp y.prop⟩,
    LinearMap.mem_ker.mpr rfl⟩
  left_inv t := by
    obtain ⟨hx, hz⟩ := outer_eq_zero_of_mem_ker R S t
    exact Subtype.ext (Subtype.ext (Prod.ext hx.symm (Prod.ext rfl hz.symm)))
  right_inv y := Subtype.ext rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional K X] [FiniteDimensional K Y] [FiniteDimensional K Z]

/-- The composite dimension and the two middle-coordinate contributions add to the sum of the relation dimensions.
Math Workspace anchor: h-7e7a5e6a0224a020 -/
theorem finrank_compose_add :
    finrank K (compose R S) +
      finrank K ↥(R.map (LinearMap.snd K X Y) ⊔ S.map (LinearMap.fst K Y Z)) +
      finrank K ↥(R.goursatSnd ⊓ S.goursatFst) = finrank K R + finrank K S := by
  have hMatch := (middleDifference R S).finrank_range_add_finrank_ker
  rw [range_middleDifference, (matchingKernelEquiv R S).finrank_eq, Module.finrank_prod] at hMatch
  have hForget := (forgetMiddle R S).finrank_range_add_finrank_ker
  rw [range_forgetMiddle, (forgetMiddleKerEquiv R S).finrank_eq] at hForget
  omega

/-- The composite dimension subtracts the matching constraints and the common forgotten directions.
Math Workspace anchor: h-7e7a5e6a0224a020 -/
theorem finrank_compose :
    finrank K (compose R S) = finrank K R + finrank K S -
      finrank K ↥(R.map (LinearMap.snd K X Y) ⊔ S.map (LinearMap.fst K Y Z)) -
      finrank K ↥(R.goursatSnd ⊓ S.goursatFst) := by
  have h := finrank_compose_add R S
  omega

end MathLibrary.LinearAlgebra.LinearRelations
