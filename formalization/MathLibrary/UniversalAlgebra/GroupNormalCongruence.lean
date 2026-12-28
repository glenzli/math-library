import MathLibrary.UniversalAlgebra.SubdirectIrreducible
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Subgroup.Pointwise

namespace MathLibrary.UniversalAlgebra.GroupNormalCongruence

open FirstOrder
open scoped Pointwise
universe u v

/-- Math Workspace anchor: h-24f91d0b951a2763 GroupSymbol. -/
inductive GroupSymbol : ℕ → Type
  | one : GroupSymbol 0
  | mul : GroupSymbol 2
  | inv : GroupSymbol 1

/-- Math Workspace anchor: h-24f91d0b951a2763 groupLanguage. -/
def groupLanguage : Language where
  Functions := GroupSymbol
  Relations := fun _ => Empty

/-- Math Workspace anchor: h-24f91d0b951a2763 groupStructure. -/
@[reducible] def groupStructure (G : Type u) [Group G] : groupLanguage.Structure G where
  funMap := fun f => match f with
    | .one => fun _ => 1
    | .mul => fun x => x 0 * x 1
    | .inv => fun x => (x 0)⁻¹
  RelMap := fun r => Empty.elim r

attribute [local instance] groupStructure

/-- Math Workspace anchor: h-24f91d0b951a2763 group_language_algebraic. -/
theorem group_language_algebraic : groupLanguage.IsAlgebraic :=
  fun _ => inferInstanceAs (IsEmpty Empty)

local notation "GCon" G => AlgebraCongruence (interpretedFinitaryOperations groupLanguage G)

/-- Math Workspace anchor: h-24f91d0b951a2763 languageCongruenceToCon. -/
def languageCongruenceToCon {G : Type u} [Group G] (C : GCon G) : Con G where
  toSetoid := C.val
  mul' := by
    intro w x y z hw hy
    exact C.property.compatible 2
      (Language.Structure.funMap (L:=groupLanguage) GroupSymbol.mul)
      ⟨GroupSymbol.mul,rfl⟩ ![w,y] ![x,z] (by
        intro i; fin_cases i
        · exact hw
        · exact hy)

/-- Math Workspace anchor: h-24f91d0b951a2763 conToLanguageCongruence. -/
def conToLanguageCongruence {G : Type u} [Group G] (C : Con G) : GCon G :=
  ⟨C.toSetoid,⟨C.toSetoid.iseqv,by
    rintro n f ⟨g,rfl⟩ a b h
    cases g with
    | one => exact C.refl 1
    | mul => exact C.mul (h 0) (h 1)
    | inv => exact C.inv (h 0)⟩⟩

/-- Math Workspace anchor: h-24f91d0b951a2763 groupCongruenceOrderIso. -/
def groupCongruenceOrderIso (G : Type u) [Group G] : (GCon G) ≃o Con G where
  toFun := languageCongruenceToCon
  invFun := conToLanguageCongruence
  left_inv C := Subtype.ext rfl
  right_inv C := Con.ext fun _ _ => Iff.rfl
  map_rel_iff' := by
    intro C D
    rw [Con.le_def,AlgebraCongruence.le_iff]
    exact ⟨fun h _ _ => h,fun h => h _ _⟩

/-- Math Workspace anchor: h-24f91d0b951a2763 groupCongruenceUnitClass. -/
def groupCongruenceUnitClass {G : Type u} [Group G] (C : GCon G) : Subgroup G :=
  (languageCongruenceToCon C).subgroup

/-- Math Workspace anchor: h-24f91d0b951a2763 group_congruence_unit_class_normal. -/
theorem group_congruence_unit_class_normal {G : Type u} [Group G] (C : GCon G) :
    (groupCongruenceUnitClass C).Normal := by unfold groupCongruenceUnitClass; infer_instance

/-- Math Workspace anchor: h-24f91d0b951a2763 group_congruence_unit_class_mem. -/
theorem group_congruence_unit_class_mem {G : Type u} [Group G] (C : GCon G) (x : G) :
    x ∈ groupCongruenceUnitClass C ↔ C.val.r x 1 := Iff.rfl

/-- Math Workspace anchor: h-24f91d0b951a2763 group_congruence_difference. -/
theorem group_congruence_difference {G : Type u} [Group G] (C : GCon G) (a b : G) :
    C.val.r a b ↔ a*b⁻¹ ∈ groupCongruenceUnitClass C := by
  let c := languageCongruenceToCon C
  change c a b ↔ c (a*b⁻¹) 1
  constructor
  · intro h
    simpa using c.mul h (c.refl b⁻¹)
  · intro h
    simpa using c.mul h (c.refl b)

/-- Math Workspace anchor: h-24f91d0b951a2763 normalSubgroupCongruence. -/
def normalSubgroupCongruence {G : Type u} [Group G] (N : Subgroup G) [N.Normal] : GCon G :=
  conToLanguageCongruence (QuotientGroup.con N)

/-- Math Workspace anchor: h-24f91d0b951a2763 groupHomToLanguageHom. -/
def groupHomToLanguageHom {G : Type u} {H : Type v} [Group G] [Group H]
    (f : G →* H) : G →[groupLanguage] H where
  toFun := f
  map_fun' := by
    intro n g x
    cases g with
    | one => exact map_one f
    | mul => exact map_mul f _ _
    | inv => exact map_inv f _
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-24f91d0b951a2763 groupQuotientLanguageHom. -/
def groupQuotientLanguageHom {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
    G →[groupLanguage] G ⧸ N := groupHomToLanguageHom (QuotientGroup.mk' N)

/-- Math Workspace anchor: h-24f91d0b951a2763 normal_congruence_unit_class. -/
theorem normal_congruence_unit_class {G : Type u} [Group G] (N : Subgroup G) [N.Normal] :
    groupCongruenceUnitClass (normalSubgroupCongruence N) = N :=
  Con.subgroup_quotientGroupCon N

/-- Math Workspace anchor: h-24f91d0b951a2763 normal_congruence_rel. -/
theorem normal_congruence_rel {G : Type u} [Group G] (N : Subgroup G) [N.Normal] (a b : G) :
    (normalSubgroupCongruence N).val.r a b ↔ a*b⁻¹ ∈ N := by
  rw [group_congruence_difference,normal_congruence_unit_class]

/-- Math Workspace anchor: h-24f91d0b951a2763 normal_congruence_is_quotient_kernel. -/
theorem normal_congruence_is_quotient_kernel {G : Type u} [Group G]
    (N : Subgroup G) [N.Normal] :
    normalSubgroupCongruence N = languageHomKernel (groupQuotientLanguageHom N) := by
  apply Subtype.ext
  ext a b
  rw [normal_congruence_rel]
  change a*b⁻¹ ∈ N ↔ (a : G ⧸ N) = (b : G ⧸ N)
  simpa only [div_eq_mul_inv] using (QuotientGroup.eq_iff_div_mem (N:=N) (x:=a) (y:=b)).symm

/-- Math Workspace anchor: h-24f91d0b951a2763 normal_congruence_of_unit_class. -/
theorem normal_congruence_of_unit_class {G : Type u} [Group G] (C : GCon G) :
    letI : (groupCongruenceUnitClass C).Normal := group_congruence_unit_class_normal C
    normalSubgroupCongruence (groupCongruenceUnitClass C) = C := by
  letI : (groupCongruenceUnitClass C).Normal := group_congruence_unit_class_normal C
  change conToLanguageCongruence (QuotientGroup.con (languageCongruenceToCon C).subgroup) = C
  rw [QuotientGroup.con_subgroup]
  rfl

/-- Math Workspace anchor: h-24f91d0b951a2763 normalSubgroupLanguageOrderIso. -/
def normalSubgroupLanguageOrderIso (G : Type u) [Group G] :
    {N : Subgroup G // N.Normal} ≃o (GCon G) :=
  Subgroup.orderIsoCon.trans (groupCongruenceOrderIso G).symm

/-- Math Workspace anchor: h-24f91d0b951a2763 normal_congruence_le_iff. -/
theorem normal_congruence_le_iff {G : Type u} [Group G] (N M : Subgroup G)
    [N.Normal] [M.Normal] : normalSubgroupCongruence N ≤ normalSubgroupCongruence M ↔ N ≤ M :=
  (normalSubgroupLanguageOrderIso G).map_rel_iff (a:=⟨N,inferInstance⟩) (b:=⟨M,inferInstance⟩)

/-- Math Workspace anchor: h-24f91d0b951a2763 normal_congruence_inf. -/
theorem normal_congruence_inf {G : Type u} [Group G] (N M : Subgroup G)
    [N.Normal] [M.Normal] :
    normalSubgroupCongruence N ⊓ normalSubgroupCongruence M =
      normalSubgroupCongruence (N ⊓ M) := by
  apply le_antisymm
  · let C := normalSubgroupCongruence N ⊓ normalSubgroupCongruence M
    letI : (groupCongruenceUnitClass C).Normal := group_congruence_unit_class_normal C
    change C ≤ normalSubgroupCongruence (N ⊓ M)
    rw [← normal_congruence_of_unit_class C]
    apply (normal_congruence_le_iff _ _).2
    apply le_inf <;> apply (normal_congruence_le_iff _ _).1 <;>
      rw [normal_congruence_of_unit_class C] <;> first | exact inf_le_left | exact inf_le_right
  · exact le_inf ((normal_congruence_le_iff _ _).2 inf_le_left)
      ((normal_congruence_le_iff _ _).2 inf_le_right)

/-- Math Workspace anchor: h-24f91d0b951a2763 normal_congruence_sup. -/
theorem normal_congruence_sup {G : Type u} [Group G] (N M : Subgroup G)
    [N.Normal] [M.Normal] :
    normalSubgroupCongruence N ⊔ normalSubgroupCongruence M =
      normalSubgroupCongruence (N ⊔ M) := by
  apply le_antisymm
  · exact sup_le ((normal_congruence_le_iff _ _).2 le_sup_left)
      ((normal_congruence_le_iff _ _).2 le_sup_right)
  · let C := normalSubgroupCongruence N ⊔ normalSubgroupCongruence M
    letI : (groupCongruenceUnitClass C).Normal := group_congruence_unit_class_normal C
    change normalSubgroupCongruence (N ⊔ M) ≤ C
    rw [← normal_congruence_of_unit_class C]
    apply (normal_congruence_le_iff _ _).2
    apply sup_le <;> apply (normal_congruence_le_iff _ _).1 <;>
      rw [normal_congruence_of_unit_class C] <;> first | exact le_sup_left | exact le_sup_right

/-- Math Workspace anchor: h-24f91d0b951a2763 normal_congruence_intersection_rel. -/
theorem normal_congruence_intersection_rel {G : Type u} [Group G] (N M : Subgroup G)
    [N.Normal] [M.Normal] (a b : G) :
    (normalSubgroupCongruence N ⊓ normalSubgroupCongruence M).val.r a b ↔
      a*b⁻¹ ∈ N ∧ a*b⁻¹ ∈ M := by
  rw [normal_congruence_inf,normal_congruence_rel]
  rfl

/-- Math Workspace anchor: h-24f91d0b951a2763 normal_subgroup_product_carrier. -/
theorem normal_subgroup_product_carrier {G : Type u} [Group G] (N M : Subgroup G)
    [N.Normal] [M.Normal] :
    (↑(N ⊔ M) : Set G) = (N : Set G) * (M : Set G) :=
  Subgroup.mul_normal N M

/-- Math Workspace anchor: h-24f91d0b951a2763 normal_congruence_product_rel. -/
theorem normal_congruence_product_rel {G : Type u} [Group G] (N M : Subgroup G)
    [N.Normal] [M.Normal] (a b : G) :
    (normalSubgroupCongruence N ⊔ normalSubgroupCongruence M).val.r a b ↔
      ∃ n ∈ N, ∃ m ∈ M, n*m=a*b⁻¹ := by
  rw [normal_congruence_sup,normal_congruence_rel]
  change a*b⁻¹ ∈ (↑(N ⊔ M) : Set G) ↔ _
  rw [normal_subgroup_product_carrier,Set.mem_mul]
  rfl

end MathLibrary.UniversalAlgebra.GroupNormalCongruence
