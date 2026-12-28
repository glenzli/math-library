import MathLibrary.UniversalAlgebra.FreeJoinSubsets

namespace MathLibrary.UniversalAlgebra.LeftCancelMonoids

open FirstOrder HSPPreservation BoolJoinIdentities FreeJoinSubsets
universe u v i
attribute [local instance] coordinate_structure

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 additiveMonoidStructure. -/
@[reducible] def additiveMonoidStructure (A : Type u) [AddMonoid A] :
    joinLanguage.Structure A where
  funMap f := match f with
    | .zero => fun _ => 0
    | .join => fun q => q 0 + q 1
  RelMap r := Empty.elim r

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 RawMonoidLaws. -/
def RawMonoidLaws (A : Type u) [joinLanguage.Structure A] : Prop :=
  (∀ a b c : A, actualJoin (actualJoin a b) c = actualJoin a (actualJoin b c)) ∧
  (∀ a : A, actualJoin actualZero a = a) ∧
  (∀ a : A, actualJoin a actualZero = a)

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 LeftCancelLaws. -/
def LeftCancelLaws (A : Type u) [joinLanguage.Structure A] : Prop :=
  RawMonoidLaws A ∧ ∀ a b c : A, actualJoin a b = actualJoin a c → b=c

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 left_cancel_quasi_identity. -/
theorem left_cancel_quasi_identity {A : Type u} [joinLanguage.Structure A] :
    (∀ a b c : A, actualJoin a b = actualJoin a c → b=c) ↔
    (∀ q : Fin 3 → A,
      (joinTerm (.var 0) (.var 1)).realize q = (joinTerm (.var 0) (.var 2)).realize q →
      (Language.Term.var (L:=joinLanguage) (1 : Fin 3)).realize q =
        (Language.Term.var (L:=joinLanguage) (2 : Fin 3)).realize q) := by
  constructor
  · intro h q he
    simp only [actual_join_term_realize,Language.Term.realize_var] at he ⊢
    exact h _ _ _ he
  · intro h a b c he
    have hh := h ![a,b,c]
    simpa [actual_join_term_realize] using hh (by simpa [actual_join_term_realize] using he)

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 left_cancel_injective_pullback. -/
theorem left_cancel_injective_pullback {A : Type u} {B : Type v}
    [joinLanguage.Structure A] [joinLanguage.Structure B]
    (f : A →[joinLanguage] B) (hf : Function.Injective f)
    (hB : LeftCancelLaws B) : LeftCancelLaws A := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro a b c
    apply hf
    simp only [map_join]
    exact hB.1.1 _ _ _
  · intro a
    apply hf
    rw [map_join,FreeJoinSubsets.map_zero]
    exact hB.1.2.1 _
  · intro a
    apply hf
    rw [map_join,FreeJoinSubsets.map_zero]
    exact hB.1.2.2 _
  · intro a b c he
    apply hf
    apply hB.2 (f a)
    simpa only [map_join] using congrArg f he

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 left_cancel_substructure. -/
theorem left_cancel_substructure {A : Type u} [joinLanguage.Structure A]
    (S : joinLanguage.Substructure A) (hA : LeftCancelLaws A) : LeftCancelLaws S :=
  left_cancel_injective_pullback S.subtype.toHom S.subtype.injective hA

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 actual_join_coordinate. -/
theorem actual_join_coordinate {I : Type i} (A : I → Type u)
    [∀ j, joinLanguage.Structure (A j)] (a b : ∀ j,A j) (j : I) :
    actualJoin a b j = actualJoin (a j) (b j) := by
  unfold actualJoin
  change Language.Structure.funMap (L:=joinLanguage) JoinSymbol.join
      (fun k => (![a,b] k) j) = _
  congr 1
  funext k
  fin_cases k <;> rfl

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 actual_zero_coordinate. -/
theorem actual_zero_coordinate {I : Type i} (A : I → Type u)
    [∀ j, joinLanguage.Structure (A j)] (j : I) :
    (actualZero : ∀ j,A j) j = actualZero := by
  unfold actualZero
  change Language.Structure.funMap (L:=joinLanguage) JoinSymbol.zero
    (fun k => (Fin.elim0 k : ∀ j,A j) j) = _
  congr 1
  funext k
  exact Fin.elim0 k

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 left_cancel_coordinate_product. -/
theorem left_cancel_coordinate_product {I : Type i} (A : I → Type u)
    [∀ j,joinLanguage.Structure (A j)] (hA : ∀ j, LeftCancelLaws (A j)) :
    LeftCancelLaws (∀ j,A j) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro a b c; funext j
    simp only [actual_join_coordinate]
    exact (hA j).1.1 _ _ _
  · intro a; funext j
    rw [actual_join_coordinate,actual_zero_coordinate]
    exact (hA j).1.2.1 _
  · intro a; funext j
    rw [actual_join_coordinate,actual_zero_coordinate]
    exact (hA j).1.2.2 _
  · intro a b c h; funext j
    apply (hA j).2 (a j)
    simpa only [actual_join_coordinate] using congrFun h j

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 LeftCancelClass. -/
def LeftCancelClass : AlgebraObject.{0,0,u} joinLanguage → Prop :=
  fun A => LeftCancelLaws A.Carrier

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 left_cancel_class_s_closed. -/
theorem left_cancel_class_s_closed {A B : AlgebraObject.{0,0,u} joinLanguage}
    (hB : LeftCancelClass B) (f : A.Carrier ↪[joinLanguage] B.Carrier) :
    LeftCancelClass A :=
  left_cancel_injective_pullback f.toHom f.injective hB

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 left_cancel_class_p_closed. -/
theorem left_cancel_class_p_closed {I : Type u} (A : I → AlgebraObject.{0,0,u} joinLanguage)
    (hA : ∀ j,LeftCancelClass (A j)) : LeftCancelClass (algebraObjectProduct A) :=
  left_cancel_coordinate_product (fun j => (A j).Carrier) hA

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 natAdditiveObject. -/
@[reducible] def natAdditiveObject : AlgebraObject.{0,0,0} joinLanguage where
  Carrier := ℕ
  struc := additiveMonoidStructure ℕ
  inhabited := inferInstance

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 boolMaxObject. -/
@[reducible] noncomputable def boolMaxObject : AlgebraObject.{0,0,0} joinLanguage where
  Carrier := Bool
  struc := joinStructure Bool
  inhabited := inferInstance

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 nat_additive_left_cancel. -/
theorem nat_additive_left_cancel : LeftCancelClass natAdditiveObject := by
  change @LeftCancelLaws ℕ (additiveMonoidStructure ℕ)
  refine ⟨⟨Nat.add_assoc, Nat.zero_add, Nat.add_zero⟩,?_⟩
  intro a b c h
  exact Nat.add_left_cancel h

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 bool_max_is_monoid. -/
theorem bool_max_is_monoid : @RawMonoidLaws Bool (joinStructure Bool) :=
  ⟨fun a b c => sup_assoc a b c,fun a => bot_sup_eq a,fun a => sup_bot_eq a⟩

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 positiveFlag. -/
def positiveFlag (n : ℕ) : Bool := decide (n ≠ 0)

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 positive_flag_zero. -/
theorem positive_flag_zero : positiveFlag 0 = false := rfl

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 positive_flag_one. -/
theorem positive_flag_one : positiveFlag 1 = true := rfl

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 positive_flag_iff. -/
theorem positive_flag_iff (n : ℕ) : positiveFlag n = true ↔ 0 < n := by
  simp [positiveFlag,Nat.pos_iff_ne_zero]

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 positive_flag_add. -/
theorem positive_flag_add (a b : ℕ) : positiveFlag (a+b) = max (positiveFlag a) (positiveFlag b) := by
  cases a <;> cases b <;> simp [positiveFlag,Nat.succ_add]

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 positiveFlagHom. -/
noncomputable def positiveFlagHom : @Language.Hom joinLanguage ℕ Bool
    natAdditiveObject.struc boolMaxObject.struc := by
  letI : joinLanguage.Structure ℕ := natAdditiveObject.struc
  letI : joinLanguage.Structure Bool := boolMaxObject.struc
  refine { toFun := positiveFlag, map_fun' := ?_, map_rel' := ?_ }
  · intro n f q
    cases f with
    | zero => exact positive_flag_zero
    | join => exact positive_flag_add _ _
  · exact fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 positive_flag_surjective. -/
theorem positive_flag_surjective : Function.Surjective positiveFlagHom := by
  intro b
  cases b
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 positive_flag_kernel. -/
theorem positive_flag_kernel (a b : ℕ) :
    positiveFlagHom a = positiveFlagHom b ↔ (a=0 ↔ b=0) := by
  change decide (a ≠ 0) = decide (b ≠ 0) ↔ _
  simp

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 bool_max_not_left_cancel. -/
theorem bool_max_not_left_cancel : ¬ LeftCancelClass boolMaxObject := by
  intro h
  have he := h.2 true false true rfl
  exact Bool.noConfusion he

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 left_cancel_class_not_h_closed. -/
theorem left_cancel_class_not_h_closed :
    ¬ (∀ (A B : AlgebraObject.{0,0,0} joinLanguage), LeftCancelClass A →
      ∀ f : A.Carrier →[joinLanguage] B.Carrier, Function.Surjective f → LeftCancelClass B) := by
  intro h
  exact bool_max_not_left_cancel (h _ _ nat_additive_left_cancel positiveFlagHom positive_flag_surjective)

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 left_cancel_class_not_equational. -/
theorem left_cancel_class_not_equational :
    ¬ ∃ E : EquationalTheory joinLanguage, LeftCancelClass = ModelsClass.{0,0,0} E := by
  rintro ⟨E,hE⟩
  apply left_cancel_class_not_h_closed
  rw [hE]
  exact (models_class_hsp_closed E).H

/-- Math Workspace anchor: h-1d2ed4de0de5edb8 premise_becomes_true_in_image. -/
theorem premise_becomes_true_in_image :
    positiveFlagHom (1+0) = positiveFlagHom (1+1) ∧ (1+0 : ℕ) ≠ 1+1 ∧
    positiveFlagHom 0 ≠ positiveFlagHom 1 := by
  change positiveFlag (1+0) = positiveFlag (1+1) ∧ (1+0 : ℕ) ≠ 1+1 ∧ positiveFlag 0 ≠ positiveFlag 1
  decide

end MathLibrary.UniversalAlgebra.LeftCancelMonoids
