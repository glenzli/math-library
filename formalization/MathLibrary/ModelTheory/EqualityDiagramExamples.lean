import MathLibrary.ModelTheory.ExistentialDiagrams

/-!
# Equality and repeated distinguished elements

An embedding cannot split two occurrences of a single old element. An
atomic equality, or the same equality with a common existential witness,
detects the incompatible tuple.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language

namespace MathLibrary.ModelTheory

private local instance : Language.empty.Structure Unit := emptyStructure
private local instance : Language.empty.Structure (Fin 2) := emptyStructure

/-- Equality of the two designated parameters is already existential with an empty block. -/
def parametersEqualFormula : Language.empty.Formula (Fin 2) :=
  (Term.var 0).equal (Term.var 1)

/-- A positive-length existential block can test equality by a common witness. -/
def oneWitnessForBothParameters : Language.empty.Formula (Fin 2) :=
  let witness : Language.empty.Term (Fin 2 ⊕ Fin 1) := .var (Sum.inr 0)
  let left : Language.empty.Term (Fin 2 ⊕ Fin 1) := .var (Sum.inl 0)
  let right : Language.empty.Term (Fin 2 ⊕ Fin 1) := .var (Sum.inl 1)
  ((BoundedFormula.equal witness left) ⊓ (BoundedFormula.equal witness right)).ex

private theorem realize_common_equality_witness {M : Type}
    [Language.empty.Structure M] (a : Fin 2 → M) :
    oneWitnessForBothParameters.Realize a ↔ a 0 = a 1 := by
  simp only [oneWitnessForBothParameters, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf]
  change (∃ x : M, x = a 0 ∧ x = a 1) ↔ a 0 = a 1
  exact ⟨fun ⟨_,hx,hy⟩ => hx.symm.trans hy, fun equal => ⟨a 0,rfl,equal⟩⟩

/-- Math Workspace anchor: h-d586c2279334014b (Existential tests for parameter equality).
The repeated tuple fails both existential tests at a pair of distinct target points. -/
theorem repeated_parameters_obstruct_existential_fact_inclusion :
    parametersEqualFormula.IsExistential ∧
      parametersEqualFormula.Realize (fun _ => ()) ∧
      ¬ parametersEqualFormula.Realize (id : Fin 2 → Fin 2) ∧
      oneWitnessForBothParameters.IsExistential ∧
      oneWitnessForBothParameters.Realize (fun _ => ()) ∧
      ¬ oneWitnessForBothParameters.Realize (id : Fin 2 → Fin 2) ∧
      ¬ ExistentialFactsIncluded (L := Language.empty) (fun _ : Fin 2 => ()) id := by
  have atomic : parametersEqualFormula.IsExistential := (BoundedFormula.IsAtomic.equal _ _).isExistential
  have common : oneWitnessForBothParameters.IsExistential := BoundedFormula.IsExistential.ex
    ((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF).isExistential
  have truth : parametersEqualFormula.Realize (fun _ => ()) := rfl
  have falsehood : ¬ parametersEqualFormula.Realize (id : Fin 2 → Fin 2) := by
    change ¬ (0 : Fin 2) = 1
    decide
  exact ⟨atomic,truth,falsehood,common,(realize_common_equality_witness _).mpr rfl,
    fun h => (by decide : (0 : Fin 2) ≠ 1) ((realize_common_equality_witness _).mp h),
    fun h => falsehood (h _ atomic truth)⟩

/-- Math Workspace anchor: h-d586c2279334014b (The direct matching embedding).
When the target tuple repeats its first point, the singleton already embeds
into the chosen target, using the target itself as the elementary extension. -/
theorem repeated_target_tuple_admits_embedding :
    ∃ (e : Unit ↪[Language.empty] Fin 2) (j : Fin 2 ↪ₑ[Language.empty] Fin 2),
      (∀ i : Fin 2, e ((fun _ : Fin 2 => ()) i) = j ((fun _ : Fin 2 => 0) i)) ∧ ∀ x : Fin 2, j x = x := by
  let e : Unit ↪[Language.empty] Fin 2 :=
    { toFun := fun _ => 0
      inj' := fun _ _ _ => Subsingleton.elim _ _
      map_fun' := fun {_} f => Empty.elim f
      map_rel' := fun {_} r => Empty.elim r }
  exact ⟨e, ElementaryEmbedding.refl Language.empty (Fin 2), fun _ => rfl, fun _ => rfl⟩

end MathLibrary.ModelTheory
