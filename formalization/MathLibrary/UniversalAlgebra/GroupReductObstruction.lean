import MathLibrary.UniversalAlgebra.GroupNormalCongruence
import MathLibrary.UniversalAlgebra.LeftCancelMonoids
import Mathlib.Algebra.Group.MinimalAxioms

namespace MathLibrary.UniversalAlgebra.GroupReductObstruction

open FirstOrder HSPPreservation BoolJoinIdentities LeftCancelMonoids GroupNormalCongruence
universe u x

/-- Math Workspace anchor: h-bc3260d0d9d683d6 GroupReductLaws. -/
def GroupReductLaws (A : Type u) [joinLanguage.Structure A] : Prop :=
  RawMonoidLaws A ∧ ∀ a : A, ∃ b : A,
    actualJoin b a = actualZero ∧ actualJoin a b = actualZero

/-- Math Workspace anchor: h-bc3260d0d9d683d6 groupReductStructure. -/
@[reducible] def groupReductStructure (A : Type u) [Group A] : joinLanguage.Structure A where
  funMap f := match f with
    | .zero => fun _ => 1
    | .join => fun q => q 0 * q 1
  RelMap r := Empty.elim r

/-- Math Workspace anchor: h-bc3260d0d9d683d6 group_reduct_laws. -/
theorem group_reduct_laws (A : Type u) [Group A] : @GroupReductLaws A (groupReductStructure A) :=
  ⟨⟨mul_assoc,one_mul,mul_one⟩,fun a => ⟨a⁻¹,inv_mul_cancel a,mul_inv_cancel a⟩⟩

/-- Math Workspace anchor: h-bc3260d0d9d683d6 chosenInverse. -/
noncomputable def chosenInverse {A : Type u} [joinLanguage.Structure A]
    (h : GroupReductLaws A) (a : A) : A := Classical.choose (h.2 a)

/-- Math Workspace anchor: h-bc3260d0d9d683d6 chosen_inverse_left. -/
theorem chosen_inverse_left {A : Type u} [joinLanguage.Structure A]
    (h : GroupReductLaws A) (a : A) : actualJoin (chosenInverse h a) a = actualZero :=
  (Classical.choose_spec (h.2 a)).1

/-- Math Workspace anchor: h-bc3260d0d9d683d6 recoveredReductGroup. -/
@[reducible] noncomputable def recoveredReductGroup {A : Type u} [joinLanguage.Structure A]
    (h : GroupReductLaws A) : Group A :=
  letI : Mul A := ⟨actualJoin⟩
  letI : One A := ⟨actualZero⟩
  letI : Inv A := ⟨chosenInverse h⟩
  Group.ofLeftAxioms h.1.1 h.1.2.1 (chosen_inverse_left h)

/-- Math Workspace anchor: h-bc3260d0d9d683d6 recovered_reduct_structure. -/
theorem recovered_reduct_structure {A : Type u} [s : joinLanguage.Structure A]
    (h : GroupReductLaws A) :
    @groupReductStructure A (recoveredReductGroup h) = s := by
  ext n f q
  · cases f with
    | zero =>
      change actualZero = _
      unfold actualZero
      congr 1
      funext i
      exact Fin.elim0 i
    | join =>
      change actualJoin (q 0) (q 1) = _
      unfold actualJoin
      congr 1
      funext i
      fin_cases i <;> rfl
  · exact Empty.elim f

/-- Math Workspace anchor: h-bc3260d0d9d683d6 group_reduct_iff_exists_group. -/
theorem group_reduct_iff_exists_group {A : Type u} [s : joinLanguage.Structure A] :
    GroupReductLaws A ↔ ∃ g : Group A, @groupReductStructure A g = s := by
  constructor
  · intro h; exact ⟨recoveredReductGroup h,recovered_reduct_structure h⟩
  · rintro ⟨g,hg⟩
    rw [← hg]
    exact @group_reduct_laws A g

/-- Math Workspace anchor: h-bc3260d0d9d683d6 groupReductClass. -/
def groupReductClass : AlgebraObject.{0,0,u} joinLanguage → Prop :=
  fun A => GroupReductLaws A.Carrier

/-- Math Workspace anchor: h-bc3260d0d9d683d6 intReductObject. -/
def intReductObject : AlgebraObject.{0,0,0} joinLanguage where
  Carrier := ℤ
  struc := additiveMonoidStructure ℤ
  inhabited := inferInstance

/-- Math Workspace anchor: h-bc3260d0d9d683d6 int_reduct_group. -/
theorem int_reduct_group : groupReductClass intReductObject := by
  change @GroupReductLaws ℤ (additiveMonoidStructure ℤ)
  exact ⟨⟨add_assoc,zero_add,add_zero⟩,fun a => ⟨-a,neg_add_cancel a,add_neg_cancel a⟩⟩

section IntReduct
attribute [local instance] additiveMonoidStructure

/-- Math Workspace anchor: h-bc3260d0d9d683d6 nonnegativeIntegers. -/
def nonnegativeIntegers : joinLanguage.Substructure ℤ where
  carrier := {z | 0 ≤ z}
  fun_mem := by
    intro n f q hq
    cases f with
    | zero => change (0:ℤ) ≤ 0; exact le_rfl
    | join =>
      change (0:ℤ) ≤ q 0+q 1
      exact add_nonneg (hq 0) (hq 1)

/-- Math Workspace anchor: h-bc3260d0d9d683d6 nonnegative_integer_subalgebra_nonempty. -/
theorem nonnegative_integer_subalgebra_nonempty : Nonempty nonnegativeIntegers :=
  ⟨⟨0,by change (0:ℤ) ≤ 0; exact le_rfl⟩⟩

/-- Math Workspace anchor: h-bc3260d0d9d683d6 nonnegative_integer_mem. -/
theorem nonnegative_integer_mem (z : ℤ) : z ∈ nonnegativeIntegers ↔ 0 ≤ z := Iff.rfl

/-- Math Workspace anchor: h-bc3260d0d9d683d6 nonnegative_integer_one_no_inverse. -/
theorem nonnegative_integer_one_no_inverse :
    ¬ ∃ b : nonnegativeIntegers,
      actualJoin b (⟨1,by change (0:ℤ) ≤ 1; decide⟩ : nonnegativeIntegers) = actualZero := by
  rintro ⟨b,h⟩
  have hb : 0 ≤ (b:ℤ) := b.property
  have he : (b:ℤ)+1=0 := congrArg Subtype.val h
  omega

/-- Math Workspace anchor: h-bc3260d0d9d683d6 nonnegative_integer_not_group_reduct. -/
theorem nonnegative_integer_not_group_reduct :
    ¬ GroupReductLaws nonnegativeIntegers := by
  intro h
  obtain ⟨b,hb,_⟩ := h.2 ⟨1,by change (0:ℤ) ≤ 1; decide⟩
  exact nonnegative_integer_one_no_inverse ⟨b,hb⟩

/-- Math Workspace anchor: h-bc3260d0d9d683d6 intNonnegativeObject. -/
def intNonnegativeObject : AlgebraObject.{0,0,0} joinLanguage :=
  algebraObjectSubalgebra intReductObject nonnegativeIntegers nonnegative_integer_subalgebra_nonempty

/-- Math Workspace anchor: h-bc3260d0d9d683d6 group_reduct_class_not_equational. -/
theorem group_reduct_class_not_equational :
    ¬ ∃ E : EquationalTheory joinLanguage, groupReductClass = ModelsClass.{0,0,0} E := by
  rintro ⟨E,hE⟩
  have hB := int_reduct_group
  rw [hE] at hB
  have hS : ModelsClass E intNonnegativeObject :=
    hsp_closed_contains_actual_subalgebra (models_class_hsp_closed E) hB
      nonnegativeIntegers nonnegative_integer_subalgebra_nonempty
  rw [← hE] at hS
  exact nonnegative_integer_not_group_reduct hS

end IntReduct

/-- Math Workspace anchor: h-bc3260d0d9d683d6 groupOneTerm. -/
def groupOneTerm {X : Type x} : groupLanguage.Term X :=
  .func GroupSymbol.one Fin.elim0

/-- Math Workspace anchor: h-bc3260d0d9d683d6 groupMulTerm. -/
def groupMulTerm {X : Type x} (s t : groupLanguage.Term X) : groupLanguage.Term X :=
  .func GroupSymbol.mul ![s,t]

/-- Math Workspace anchor: h-bc3260d0d9d683d6 groupInvTerm. -/
def groupInvTerm {X : Type x} (t : groupLanguage.Term X) : groupLanguage.Term X :=
  .func GroupSymbol.inv ![t]

/-- Math Workspace anchor: h-bc3260d0d9d683d6 rawGroupOne. -/
def rawGroupOne {A : Type u} [groupLanguage.Structure A] : A :=
  Language.Structure.funMap (L:=groupLanguage) GroupSymbol.one Fin.elim0

/-- Math Workspace anchor: h-bc3260d0d9d683d6 rawGroupMul. -/
def rawGroupMul {A : Type u} [groupLanguage.Structure A] (a b : A) : A :=
  Language.Structure.funMap (L:=groupLanguage) GroupSymbol.mul ![a,b]

/-- Math Workspace anchor: h-bc3260d0d9d683d6 rawGroupInv. -/
def rawGroupInv {A : Type u} [groupLanguage.Structure A] (a : A) : A :=
  Language.Structure.funMap (L:=groupLanguage) GroupSymbol.inv ![a]

/-- Math Workspace anchor: h-bc3260d0d9d683d6 group_one_realize. -/
theorem group_one_realize {A : Type u} [groupLanguage.Structure A] {X : Type x} (q : X → A) :
    (groupOneTerm : groupLanguage.Term X).realize q = rawGroupOne := by
  unfold groupOneTerm rawGroupOne
  change Language.Structure.funMap (L:=groupLanguage) GroupSymbol.one
    (fun i => (Fin.elim0 i : groupLanguage.Term X).realize q) = _
  congr 1
  funext i
  exact Fin.elim0 i

/-- Math Workspace anchor: h-bc3260d0d9d683d6 group_mul_realize. -/
theorem group_mul_realize {A : Type u} [groupLanguage.Structure A] {X : Type x}
    (s t : groupLanguage.Term X) (q : X → A) :
    (groupMulTerm s t).realize q = rawGroupMul (s.realize q) (t.realize q) := by
  unfold groupMulTerm rawGroupMul
  change Language.Structure.funMap (L:=groupLanguage) GroupSymbol.mul
    (fun i => (![s,t] i).realize q) = _
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Math Workspace anchor: h-bc3260d0d9d683d6 group_inv_realize. -/
theorem group_inv_realize {A : Type u} [groupLanguage.Structure A] {X : Type x}
    (t : groupLanguage.Term X) (q : X → A) :
    (groupInvTerm t).realize q = rawGroupInv (t.realize q) := by
  unfold groupInvTerm rawGroupInv
  change Language.Structure.funMap (L:=groupLanguage) GroupSymbol.inv
    (fun i => (![t] i).realize q) = _
  congr 1
  funext i
  fin_cases i; rfl

/-- Math Workspace anchor: h-bc3260d0d9d683d6 GroupAxiom. -/
inductive GroupAxiom : (n : ℕ) → groupLanguage.Term (Fin n) → groupLanguage.Term (Fin n) → Prop
  | assoc : GroupAxiom 3
      (groupMulTerm (groupMulTerm (.var 0) (.var 1)) (.var 2))
      (groupMulTerm (.var 0) (groupMulTerm (.var 1) (.var 2)))
  | leftUnit : GroupAxiom 1 (groupMulTerm groupOneTerm (.var 0)) (.var 0)
  | leftInverse : GroupAxiom 1 (groupMulTerm (groupInvTerm (.var 0)) (.var 0)) groupOneTerm

/-- Math Workspace anchor: h-bc3260d0d9d683d6 groupEquations. -/
def groupEquations : EquationalTheory groupLanguage :=
  fun n => {p | GroupAxiom n p.1 p.2}

/-- Math Workspace anchor: h-bc3260d0d9d683d6 RawGroupLaws. -/
def RawGroupLaws (A : Type u) [groupLanguage.Structure A] : Prop :=
  (∀ a b c : A, rawGroupMul (rawGroupMul a b) c = rawGroupMul a (rawGroupMul b c)) ∧
  (∀ a : A, rawGroupMul rawGroupOne a = a) ∧
  (∀ a : A, rawGroupMul (rawGroupInv a) a = rawGroupOne)

/-- Math Workspace anchor: h-bc3260d0d9d683d6 expanded_group_laws_iff_equations. -/
theorem expanded_group_laws_iff_equations {A : Type u} [groupLanguage.Structure A] :
    RawGroupLaws A ↔ SatisfiesEquations groupEquations A := by
  constructor
  · intro h n s t hst q
    change GroupAxiom n s t at hst
    cases hst with
    | assoc =>
      simpa only [group_mul_realize,Language.Term.realize_var] using h.1 (q 0) (q 1) (q 2)
    | leftUnit =>
      simpa only [group_mul_realize,group_one_realize,Language.Term.realize_var] using h.2.1 (q 0)
    | leftInverse =>
      simpa only [group_mul_realize,group_inv_realize,group_one_realize,Language.Term.realize_var] using h.2.2 (q 0)
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro a b c
      have hh := h 3 (groupMulTerm (groupMulTerm (.var 0) (.var 1)) (.var 2))
        (groupMulTerm (.var 0) (groupMulTerm (.var 1) (.var 2))) GroupAxiom.assoc ![a,b,c]
      simpa only [group_mul_realize,Language.Term.realize_var, Matrix.cons_val_zero, Matrix.cons_val_succ] using hh
    · intro a
      have hh := h 1 (groupMulTerm groupOneTerm (.var 0)) (.var 0) GroupAxiom.leftUnit ![a]
      simpa only [group_mul_realize,group_one_realize,Language.Term.realize_var, Matrix.cons_val_zero] using hh
    · intro a
      have hh := h 1 (groupMulTerm (groupInvTerm (.var 0)) (.var 0)) groupOneTerm GroupAxiom.leftInverse ![a]
      simpa only [group_mul_realize,group_inv_realize,group_one_realize,Language.Term.realize_var, Matrix.cons_val_zero] using hh

/-- Math Workspace anchor: h-bc3260d0d9d683d6 recoveredExpandedGroup. -/
@[reducible] def recoveredExpandedGroup {A : Type u} [groupLanguage.Structure A]
    (h : RawGroupLaws A) : Group A :=
  letI : Mul A := ⟨rawGroupMul⟩
  letI : One A := ⟨rawGroupOne⟩
  letI : Inv A := ⟨rawGroupInv⟩
  Group.ofLeftAxioms h.1 h.2.1 h.2.2

/-- Math Workspace anchor: h-bc3260d0d9d683d6 recovered_expanded_structure. -/
theorem recovered_expanded_structure {A : Type u} [s : groupLanguage.Structure A] (h : RawGroupLaws A) :
    @groupStructure A (recoveredExpandedGroup h) = s := by
  ext n f q
  · cases f with
    | one =>
      change rawGroupOne = _
      unfold rawGroupOne
      congr 1
      funext i
      exact Fin.elim0 i
    | mul =>
      change rawGroupMul (q 0) (q 1) = _
      unfold rawGroupMul
      congr 1
      funext i
      fin_cases i <;> rfl
    | inv =>
      change rawGroupInv (q 0) = _
      unfold rawGroupInv
      congr 1
      funext i
      fin_cases i; rfl
  · exact Empty.elim f

/-- Math Workspace anchor: h-bc3260d0d9d683d6 expanded_groups_are_equational. -/
theorem expanded_groups_are_equational {A : Type u} [s : groupLanguage.Structure A] :
    SatisfiesEquations groupEquations A ↔ ∃ g : Group A, @groupStructure A g = s := by
  rw [← expanded_group_laws_iff_equations]
  constructor
  · intro h
    exact ⟨recoveredExpandedGroup h,recovered_expanded_structure h⟩
  · rintro ⟨g,hg⟩
    rw [← hg]
    letI := g
    exact ⟨mul_assoc,one_mul,inv_mul_cancel⟩

/-- Math Workspace anchor: h-bc3260d0d9d683d6 intExpandedStructure. -/
@[reducible] def intExpandedStructure : groupLanguage.Structure ℤ where
  funMap f := match f with
    | .one => fun _ => 0
    | .mul => fun q => q 0+q 1
    | .inv => fun q => -q 0
  RelMap r := Empty.elim r

/-- Math Workspace anchor: h-bc3260d0d9d683d6 expanded_integers_model_group_equations. -/
theorem expanded_integers_model_group_equations :
    @SatisfiesEquations groupLanguage groupEquations ℤ intExpandedStructure := by
  letI := intExpandedStructure
  exact expanded_group_laws_iff_equations.1 ⟨add_assoc,zero_add,neg_add_cancel⟩

/-- Math Workspace anchor: h-bc3260d0d9d683d6 nonnegative_integers_not_expanded_substructure. -/
theorem nonnegative_integers_not_expanded_substructure :
    ¬ ∃ S : @Language.Substructure groupLanguage ℤ intExpandedStructure,
      ∀ z : ℤ, z ∈ S ↔ 0 ≤ z := by
  letI : groupLanguage.Structure ℤ := intExpandedStructure
  rintro ⟨S,hS⟩
  have hneg := S.fun_mem GroupSymbol.inv ![(1:ℤ)] (by
    intro i; fin_cases i; exact (hS 1).2 (by decide))
  change (-1:ℤ) ∈ S at hneg
  exact (by decide : ¬ (0:ℤ) ≤ -1) ((hS (-1)).1 hneg)

end MathLibrary.UniversalAlgebra.GroupReductObstruction
