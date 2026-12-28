import MathLibrary.UniversalAlgebra.SyntacticFreeQuotient
import MathLibrary.UniversalAlgebra.FreeJoinSubsets
import Mathlib.Data.Finite.Card

namespace MathLibrary.UniversalAlgebra.FourJoinSyntacticQuotient

open FirstOrder HSPPreservation SyntacticFreeQuotient SemanticFreeQuotient
open BoolJoinIdentities FreeJoinSubsets
attribute [local instance] termAlgebraStructure languageQuotientStructure joinStructure
universe a

local notation "YTerm" => joinLanguage.Term (Fin 3)
local notation "uT" => (Language.Term.var 0 : YTerm)
local notation "vT" => (Language.Term.var 1 : YTerm)
local notation "wT" => (Language.Term.var 2 : YTerm)

/-- Math Workspace anchor: h-a71b9d40a744e5b9 fourJoinEquations. -/
def fourJoinEquations : FixedEquations joinLanguage (Fin 3) :=
  {(joinTerm (joinTerm uT vT) wT, joinTerm uT (joinTerm vT wT)),
   (joinTerm uT vT, joinTerm vT uT),
   (joinTerm uT uT, uT),
   (joinTerm zeroTerm uT, uT)}

/-- Math Workspace anchor: h-a71b9d40a744e5b9 join_language_algebraic. -/
theorem join_language_algebraic : joinLanguage.IsAlgebraic :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Math Workspace anchor: h-a71b9d40a744e5b9 four_join_models_iff_laws. -/
theorem four_join_models_iff_laws (A : Type a) [joinLanguage.Structure A] :
    ModelsFixedEquations fourJoinEquations A ↔ JoinSemilatticeLaws A := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · intro x y z
      have h' := h _ _ (show (joinTerm (joinTerm uT vT) wT,
        joinTerm uT (joinTerm vT wT)) ∈ fourJoinEquations by simp [fourJoinEquations]) ![x,y,z]
      simpa only [actual_join_term_realize,Language.Term.realize_var,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] using h'
    · intro x y
      have h' := h _ _ (show (joinTerm uT vT,joinTerm vT uT) ∈ fourJoinEquations by
        simp [fourJoinEquations]) ![x,y,x]
      simpa only [actual_join_term_realize,Language.Term.realize_var,
        Matrix.cons_val_zero,Matrix.cons_val_one] using h'
    · intro x
      have h' := h _ _ (show (joinTerm uT uT,uT) ∈ fourJoinEquations by
        simp [fourJoinEquations]) ![x,x,x]
      simpa only [actual_join_term_realize,Language.Term.realize_var,Matrix.cons_val_zero] using h'
    · intro x
      have h' := h _ _ (show (joinTerm zeroTerm uT,uT) ∈ fourJoinEquations by
        simp [fourJoinEquations]) ![x,x,x]
      simpa only [actual_join_term_realize,actual_zero_term_realize,
        Language.Term.realize_var,Matrix.cons_val_zero] using h'
  · rintro ⟨ha,hc,hi,hz⟩ s t hst q
    simp only [fourJoinEquations,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq] at hst
    rcases hst with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simpa only [actual_join_term_realize,Language.Term.realize_var] using ha (q 0) (q 1) (q 2)
    · simpa only [actual_join_term_realize,Language.Term.realize_var] using hc (q 0) (q 1)
    · simpa only [actual_join_term_realize,Language.Term.realize_var] using hi (q 0)
    · simpa only [actual_join_term_realize,actual_zero_term_realize,Language.Term.realize_var] using hz (q 0)

/-- Math Workspace anchor: h-a71b9d40a744e5b9 FourJoinQuotient. -/
abbrev FourJoinQuotient := SyntacticFree fourJoinEquations Bool

/-- Math Workspace anchor: h-a71b9d40a744e5b9 quotient_satisfies_four_laws. -/
theorem quotient_satisfies_four_laws : JoinSemilatticeLaws FourJoinQuotient :=
  (four_join_models_iff_laws _).1 (syntactic_quotient_models fourJoinEquations join_language_algebraic Bool)

/-- Math Workspace anchor: h-a71b9d40a744e5b9 powerset_satisfies_four_equations. -/
theorem powerset_satisfies_four_equations : ModelsFixedEquations fourJoinEquations (Finset Bool) :=
  (four_join_models_iff_laws _).2 (bool_theory_models_join_laws finite_subset_models_bool_theory)

/-- Math Workspace anchor: h-a71b9d40a744e5b9 quotientClass. -/
def quotientClass (t : joinLanguage.Term Bool) : FourJoinQuotient :=
  Quotient.mk _ t

/-- Math Workspace anchor: h-a71b9d40a744e5b9 quotient_class_zero. -/
theorem quotient_class_zero : quotientClass zeroTerm = actualZero := by
  exact (FreeJoinSubsets.map_zero (syntacticProjection fourJoinEquations join_language_algebraic Bool))

/-- Math Workspace anchor: h-a71b9d40a744e5b9 quotient_class_join. -/
theorem quotient_class_join (s t : joinLanguage.Term Bool) :
    quotientClass (joinTerm s t) = actualJoin (quotientClass s) (quotientClass t) := by
  exact FreeJoinSubsets.map_join (syntacticProjection fourJoinEquations join_language_algebraic Bool) s t

/-- Math Workspace anchor: h-a71b9d40a744e5b9 quotientPowersetHom. -/
noncomputable def quotientPowersetHom : FourJoinQuotient →[joinLanguage] Finset Bool :=
  syntacticExtension fourJoinEquations powerset_satisfies_four_equations (fun j => {j})

/-- Math Workspace anchor: h-a71b9d40a744e5b9 finite_sup_singletons. -/
theorem finite_sup_singletons (F : Finset Bool) :
    F.sup (fun i => ({i} : Finset Bool)) = F := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert i F hi ih =>
    rw [Finset.sup_insert,ih]
    change {i} ∪ F = insert i F
    simp

/-- Math Workspace anchor: h-a71b9d40a744e5b9 quotient_powerset_hom_on_class. -/
theorem quotient_powerset_hom_on_class (t : joinLanguage.Term Bool) :
    quotientPowersetHom (quotientClass t) = t.varFinset := by
  rw [show quotientPowersetHom (quotientClass t) =
      t.realize (fun j => ({j} : Finset Bool)) from rfl,
    join_term_realize_support,finite_sup_singletons]

/-- Math Workspace anchor: h-a71b9d40a744e5b9 quotient_powerset_hom_injective. -/
theorem quotient_powerset_hom_injective : Function.Injective quotientPowersetHom := by
  intro z w h
  obtain ⟨s,rfl⟩ := Quotient.exists_rep z
  obtain ⟨t,rfl⟩ := Quotient.exists_rep w
  change quotientPowersetHom (quotientClass s) = quotientPowersetHom (quotientClass t) at h
  rw [quotient_powerset_hom_on_class,quotient_powerset_hom_on_class] at h
  apply Quotient.sound
  haveI : Nonempty (joinLanguage.Term Bool) := ⟨zeroTerm⟩
  apply syntactic_congruence_complete fourJoinEquations join_language_algebraic s t
  intro A iA nA hA
  exact join_laws_support_identity ((four_join_models_iff_laws A).1 hA) s t h

/-- Math Workspace anchor: h-a71b9d40a744e5b9 oClass. -/
def oClass : FourJoinQuotient := quotientClass zeroTerm

/-- Math Workspace anchor: h-a71b9d40a744e5b9 aClass. -/
def aClass : FourJoinQuotient := quotientClass (.var false)

/-- Math Workspace anchor: h-a71b9d40a744e5b9 bClass. -/
def bClass : FourJoinQuotient := quotientClass (.var true)

/-- Math Workspace anchor: h-a71b9d40a744e5b9 cClass. -/
def cClass : FourJoinQuotient := quotientClass (joinTerm (.var false) (.var true))

/-- Math Workspace anchor: h-a71b9d40a744e5b9 four_class_images. -/
theorem four_class_images :
    quotientPowersetHom oClass = ∅ ∧ quotientPowersetHom aClass = {false} ∧
    quotientPowersetHom bClass = {true} ∧ quotientPowersetHom cClass = {false,true} := by
  simp only [oClass,aClass,bClass,cClass,quotient_powerset_hom_on_class]
  constructor
  · simp [zeroTerm,Language.Term.varFinset]
  constructor
  · rfl
  constructor
  · rfl
  · simp [joinTerm,Language.Term.varFinset,Finset.univ_fin2]

/-- Math Workspace anchor: h-a71b9d40a744e5b9 finite_bool_subsets. -/
theorem finite_bool_subsets (F : Finset Bool) :
    F = ∅ ∨ F = {false} ∨ F = {true} ∨ F = {false,true} := by
  by_cases hf : false ∈ F <;> by_cases ht : true ∈ F
  · right;right;right
    ext x; cases x <;> simp [hf,ht]
  · right;left
    ext x; cases x <;> simp [hf,ht]
  · right;right;left
    ext x; cases x <;> simp [hf,ht]
  · left
    ext x; cases x <;> simp [hf,ht]

/-- Math Workspace anchor: h-a71b9d40a744e5b9 quotient_powerset_hom_surjective. -/
theorem quotient_powerset_hom_surjective : Function.Surjective quotientPowersetHom := by
  intro F
  rcases finite_bool_subsets F with rfl | rfl | rfl | rfl
  · exact ⟨oClass,four_class_images.1⟩
  · exact ⟨aClass,four_class_images.2.1⟩
  · exact ⟨bClass,four_class_images.2.2.1⟩
  · exact ⟨cClass,four_class_images.2.2.2⟩

/-- Math Workspace anchor: h-a71b9d40a744e5b9 fourJoinPowersetEquiv. -/
noncomputable def fourJoinPowersetEquiv : FourJoinQuotient ≃[joinLanguage] Finset Bool :=
  algebraHomEquivOfBijective join_language_algebraic quotientPowersetHom
    ⟨quotient_powerset_hom_injective,quotient_powerset_hom_surjective⟩

/-- Math Workspace anchor: h-a71b9d40a744e5b9 four_join_all_classes. -/
theorem four_join_all_classes (z : FourJoinQuotient) :
    z = oClass ∨ z = aClass ∨ z = bClass ∨ z = cClass := by
  obtain h | h | h | h := finite_bool_subsets (quotientPowersetHom z)
  · exact Or.inl (quotient_powerset_hom_injective (h.trans four_class_images.1.symm))
  · exact Or.inr (Or.inl (quotient_powerset_hom_injective (h.trans four_class_images.2.1.symm)))
  · exact Or.inr (Or.inr (Or.inl (quotient_powerset_hom_injective (h.trans four_class_images.2.2.1.symm))))
  · exact Or.inr (Or.inr (Or.inr (quotient_powerset_hom_injective (h.trans four_class_images.2.2.2.symm))))

/-- Math Workspace anchor: h-a71b9d40a744e5b9 four_join_distinct. -/
theorem four_join_distinct :
    oClass ≠ aClass ∧ oClass ≠ bClass ∧ oClass ≠ cClass ∧
    aClass ≠ bClass ∧ aClass ≠ cClass ∧ bClass ≠ cClass := by
  obtain ⟨ho,ha,hb,hc⟩ := four_class_images
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    intro h <;> have h' := congrArg (fun z => quotientPowersetHom z) h <;>
    simp only [ho,ha,hb,hc] at h'
  · exact (by decide : (∅ : Finset Bool) ≠ {false}) h'
  · exact (by decide : (∅ : Finset Bool) ≠ {true}) h'
  · exact (by decide : (∅ : Finset Bool) ≠ {false,true}) h'
  · exact (by decide : ({false} : Finset Bool) ≠ {true}) h'
  · exact (by decide : ({false} : Finset Bool) ≠ {false,true}) h'
  · exact (by decide : ({true} : Finset Bool) ≠ {false,true}) h'

/-- Math Workspace anchor: h-a71b9d40a744e5b9 quotient_union. -/
theorem quotient_union (z w : FourJoinQuotient) :
    fourJoinPowersetEquiv (actualJoin z w) =
      fourJoinPowersetEquiv z ∪ fourJoinPowersetEquiv w := by
  change quotientPowersetHom (actualJoin z w) =
    quotientPowersetHom z ∪ quotientPowersetHom w
  rw [FreeJoinSubsets.map_join,finite_subset_join]

/-- Math Workspace anchor: h-a71b9d40a744e5b9 quotient_zero. -/
theorem quotient_zero : fourJoinPowersetEquiv actualZero = ∅ := by
  change quotientPowersetHom actualZero = ∅
  rw [FreeJoinSubsets.map_zero,finite_subset_zero]

/-- Math Workspace anchor: h-a71b9d40a744e5b9 quotient_three_nontrivial_pairs. -/
theorem quotient_three_nontrivial_pairs :
    actualJoin aClass bClass = cClass ∧
      actualJoin aClass cClass = cClass ∧ actualJoin bClass cClass = cClass := by
  have hab : actualJoin aClass bClass = cClass :=
    (quotient_class_join (.var false) (.var true)).symm
  obtain ⟨ha,hc,hi,_⟩ := quotient_satisfies_four_laws
  refine ⟨hab,?_,?_⟩
  · calc
      actualJoin aClass cClass = actualJoin aClass (actualJoin aClass bClass) :=
        congrArg (actualJoin aClass) hab.symm
      _ = actualJoin (actualJoin aClass aClass) bClass := (ha _ _ _).symm
      _ = cClass := by rw [hi aClass,hab]
  · have hba : actualJoin bClass aClass = cClass := (hc _ _).trans hab
    calc
      actualJoin bClass cClass = actualJoin bClass (actualJoin bClass aClass) :=
        congrArg (actualJoin bClass) hba.symm
      _ = actualJoin (actualJoin bClass bClass) aClass := (ha _ _ _).symm
      _ = cClass := by rw [hi bClass,hba]

/-- Math Workspace anchor: h-a71b9d40a744e5b9 quotient_long_and_short_terms. -/
theorem quotient_long_and_short_terms :
    quotientClass (joinTerm (joinTerm (joinTerm (.var false) zeroTerm) (.var true)) (.var false)) =
      cClass ∧ quotientClass (joinTerm (.var true) (.var false)) = cClass := by
  constructor <;> apply quotient_powerset_hom_injective <;>
    simp [cClass,quotient_powerset_hom_on_class,joinTerm,zeroTerm,Language.Term.varFinset,
      Finset.univ_fin2,Finset.union_comm]

/-- Math Workspace anchor: h-a71b9d40a744e5b9 raw_two_variable_terms_infinite. -/
theorem raw_two_variable_terms_infinite : Infinite (joinLanguage.Term Bool) :=
  raw_terms_infinite

/-- Math Workspace anchor: h-a71b9d40a744e5b9 quotient_card_four. -/
theorem quotient_card_four : Nat.card FourJoinQuotient = 4 := by
  rw [Nat.card_congr fourJoinPowersetEquiv.toEquiv]
  rw [Nat.card_eq_fintype_card,finite_generator_card]
  decide

end MathLibrary.UniversalAlgebra.FourJoinSyntacticQuotient
