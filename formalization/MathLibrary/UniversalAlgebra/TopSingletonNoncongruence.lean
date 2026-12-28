import MathLibrary.UniversalAlgebra.QuotientStructureUniversal
import Mathlib.Data.Bool.Basic
import Mathlib.Order.Lattice

namespace MathLibrary.UniversalAlgebra.TopSingletonNoncongruence

open FirstOrder QuotientStructureUniversal
universe c a

/-- Math Workspace anchor: h-447ea737d8dda5e1 LatticeConstantSymbol. -/
inductive LatticeConstantSymbol (C : Type c) : ℕ → Type c
  | meet : LatticeConstantSymbol C 2
  | join : LatticeConstantSymbol C 2
  | constant : C → LatticeConstantSymbol C 0

/-- Math Workspace anchor: h-447ea737d8dda5e1 latticeConstantLanguage. -/
def latticeConstantLanguage (C : Type c) : Language where
  Functions := LatticeConstantSymbol C
  Relations := fun _ => Empty

/-- Math Workspace anchor: h-447ea737d8dda5e1 lattice_constant_language_algebraic. -/
theorem lattice_constant_language_algebraic (C : Type c) : (latticeConstantLanguage C).IsAlgebraic :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- Math Workspace anchor: h-447ea737d8dda5e1 latticeConstantStructure. -/
@[reducible] def latticeConstantStructure (C : Type c) (A : Type a) [Lattice A] (constants : C → A) :
    (latticeConstantLanguage C).Structure A where
  funMap f := match f with
    | .meet => fun x => x 0 ⊓ x 1
    | .join => fun x => x 0 ⊔ x 1
    | .constant k => fun _ => constants k
  RelMap r := Empty.elim r

/-- Math Workspace anchor: h-447ea737d8dda5e1 Square. -/
abbrev Square := Bool × Bool
/-- Math Workspace anchor: h-447ea737d8dda5e1 topLatticeLanguage. -/
abbrev topLatticeLanguage := latticeConstantLanguage Unit

/-- Math Workspace anchor: h-447ea737d8dda5e1 squareTopStructure. -/
@[reducible] noncomputable def squareTopStructure : topLatticeLanguage.Structure Square :=
  latticeConstantStructure Unit Square (fun _ => (true,true))

attribute [local instance] squareTopStructure

/-- Math Workspace anchor: h-447ea737d8dda5e1 topFlag. -/
def topFlag (x : Square) : Bool := decide (x=(true,true))

/-- Math Workspace anchor: h-447ea737d8dda5e1 topSingletonRelation. -/
def topSingletonRelation : Setoid Square := Setoid.ker topFlag

/-- Math Workspace anchor: h-447ea737d8dda5e1 top_flag_true_iff. -/
theorem top_flag_true_iff (x : Square) : topFlag x=true ↔ x=(true,true) := by
  simp [topFlag]

/-- Math Workspace anchor: h-447ea737d8dda5e1 top_flag_false_iff. -/
theorem top_flag_false_iff (x : Square) : topFlag x=false ↔ x≠(true,true) := by
  simp [topFlag]

/-- Math Workspace anchor: h-447ea737d8dda5e1 top_singleton_relation_classes. -/
theorem top_singleton_relation_classes (x y : Square) :
    topSingletonRelation.r x y ↔ (x=(true,true) ∧ y=(true,true)) ∨
      (x≠(true,true) ∧ y≠(true,true)) := by
  change topFlag x = topFlag y ↔ _
  by_cases hx : x=(true,true) <;> by_cases hy : y=(true,true) <;> simp [topFlag,hx,hy]

/-- Math Workspace anchor: h-447ea737d8dda5e1 top_flag_meet. -/
theorem top_flag_meet (x y : Square) :
    topFlag (x ⊓ y) = (topFlag x && topFlag y) := by decide +revert

/-- Math Workspace anchor: h-447ea737d8dda5e1 top_singleton_meet_compatible. -/
theorem top_singleton_meet_compatible (x y : Fin 2 → Square)
    (h : ∀ j, topSingletonRelation.r (x j) (y j)) :
    topSingletonRelation.r
      (Language.Structure.funMap (L:=topLatticeLanguage) LatticeConstantSymbol.meet x)
      (Language.Structure.funMap (L:=topLatticeLanguage) LatticeConstantSymbol.meet y) := by
  change topFlag (x 0 ⊓ x 1) = topFlag (y 0 ⊓ y 1)
  have h0 : topFlag (x 0) = topFlag (y 0) := h 0
  have h1 : topFlag (x 1) = topFlag (y 1) := h 1
  rw [top_flag_meet,top_flag_meet,h0,h1]

/-- Math Workspace anchor: h-447ea737d8dda5e1 top_singleton_constant_compatible. -/
theorem top_singleton_constant_compatible (x y : Fin 0 → Square) :
    topSingletonRelation.r
      (Language.Structure.funMap (L:=topLatticeLanguage) (LatticeConstantSymbol.constant ()) x)
      (Language.Structure.funMap (L:=topLatticeLanguage) (LatticeConstantSymbol.constant ()) y) := rfl

/-- Math Workspace anchor: h-447ea737d8dda5e1 joinLeft. -/
def joinLeft : Fin 2 → Square := ![(true,false),(false,true)]

/-- Math Workspace anchor: h-447ea737d8dda5e1 joinRight. -/
def joinRight : Fin 2 → Square := ![(false,false),(false,true)]

/-- Math Workspace anchor: h-447ea737d8dda5e1 top_singleton_join_inputs_related. -/
theorem top_singleton_join_inputs_related :
    ∀ j,topSingletonRelation.r (joinLeft j) (joinRight j) := by
  intro j
  change topFlag (joinLeft j) = topFlag (joinRight j)
  decide +revert

/-- Math Workspace anchor: h-447ea737d8dda5e1 join_left_value. -/
theorem join_left_value :
    Language.Structure.funMap (L:=topLatticeLanguage) LatticeConstantSymbol.join joinLeft =
      (true,true) := rfl

/-- Math Workspace anchor: h-447ea737d8dda5e1 join_right_value. -/
theorem join_right_value :
    Language.Structure.funMap (L:=topLatticeLanguage) LatticeConstantSymbol.join joinRight =
      (false,true) := rfl

/-- Math Workspace anchor: h-447ea737d8dda5e1 top_singleton_join_outputs_not_related. -/
theorem top_singleton_join_outputs_not_related :
    ¬ topSingletonRelation.r
      (Language.Structure.funMap (L:=topLatticeLanguage) LatticeConstantSymbol.join joinLeft)
      (Language.Structure.funMap (L:=topLatticeLanguage) LatticeConstantSymbol.join joinRight) := by
  rw [join_left_value,join_right_value]
  change topFlag (true,true) ≠ topFlag (false,true)
  decide

/-- Math Workspace anchor: h-447ea737d8dda5e1 top_singleton_not_congruence. -/
theorem top_singleton_not_congruence : ¬ IsLanguageCongruence topLatticeLanguage topSingletonRelation := by
  intro h
  exact top_singleton_join_outputs_not_related
    (h.compatible 2 (Language.Structure.funMap (L:=topLatticeLanguage) LatticeConstantSymbol.join)
      ⟨LatticeConstantSymbol.join,rfl⟩ joinLeft joinRight top_singleton_join_inputs_related)

/-- Math Workspace anchor: h-447ea737d8dda5e1 top_singleton_no_natural_quotient. -/
theorem top_singleton_no_natural_quotient :
    ¬ ∃ S : topLatticeLanguage.Structure (Quotient topSingletonRelation),
      NaturalProjectionHom topSingletonRelation S := by
  rw [quotient_structure_exists_iff_congruence (lattice_constant_language_algebraic Unit)]
  exact top_singleton_not_congruence

end MathLibrary.UniversalAlgebra.TopSingletonNoncongruence
