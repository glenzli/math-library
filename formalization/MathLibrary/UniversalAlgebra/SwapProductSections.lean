import MathLibrary.UniversalAlgebra.UnaryInvolutionInitial
import Mathlib.ModelTheory.LanguageMap

namespace MathLibrary.UniversalAlgebra.SwapProductSections

open FirstOrder UnaryCongruenceInstances UnaryInvolutionInitial
attribute [local instance] boolFlipModel algebraProductStructure

/-- Math Workspace anchor: h-d716d7f431475c28 Label. -/
inductive Label
  | u | v

/-- Math Workspace anchor: h-d716d7f431475c28 swapLabel. -/
def swapLabel : Label → Label
  | .u => .v
  | .v => .u

/-- Math Workspace anchor: h-d716d7f431475c28 labelStructure. -/
@[reducible] def labelStructure : unaryLanguage.Structure Label :=
  unaryStructure Label .u swapLabel

attribute [local instance] labelStructure
local notation "P" => Bool × Label

/-- Math Workspace anchor: h-d716d7f431475c28 product_constant. -/
theorem product_constant : (actualE : P) = (false,Label.u) := rfl

/-- Math Workspace anchor: h-d716d7f431475c28 product_swap. -/
theorem product_swap (x : Bool) (b : Label) :
    actualStep (x,b) = (!x,swapLabel b) := rfl

/-- Math Workspace anchor: h-d716d7f431475c28 product_swap_pairs. -/
theorem product_swap_pairs :
    actualStep (false,Label.u)=(true,Label.v) ∧ actualStep (true,Label.v)=(false,Label.u) ∧
    actualStep (false,Label.v)=(true,Label.u) ∧ actualStep (true,Label.u)=(false,Label.v) :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Math Workspace anchor: h-d716d7f431475c28 fullSecondProjection. -/
def fullSecondProjection : P →[unaryLanguage] Label where
  toFun := Prod.snd
  map_fun' := by intro n f xs; cases f <;> rfl
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-d716d7f431475c28 fullSection. -/
def fullSection : Label →[unaryLanguage] P where
  toFun b := match b with
    | .u => (false,.u)
    | .v => (true,.v)
  map_fun' := by
    intro n f xs
    cases f with
    | constant => rfl
    | step =>
      change (match swapLabel (xs 0) with
        | Label.u => ((false,Label.u) : P)
        | Label.v => (true,Label.v)) =
        actualStep (match xs 0 with
          | Label.u => ((false,Label.u) : P)
          | Label.v => (true,Label.v))
      cases xs 0 <;> rfl
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-d716d7f431475c28 full_section_values. -/
theorem full_section_values : fullSection Label.u = (false,Label.u) ∧
    fullSection Label.v = (true,Label.v) := ⟨rfl,rfl⟩

/-- Math Workspace anchor: h-d716d7f431475c28 full_section_projection. -/
theorem full_section_projection : fullSecondProjection.comp fullSection =
    Language.Hom.id unaryLanguage Label := by
  ext b
  cases b <;> rfl

/-- Math Workspace anchor: h-d716d7f431475c28 full_section_unique. -/
theorem full_section_unique (h : Label →[unaryLanguage] P) : h = fullSection := by
  have h0 : h Label.u = (false,Label.u) := h.map_fun' UnarySymbol.constant Fin.elim0
  have hv : h Label.v = actualStep (h Label.u) := h.map_fun' UnarySymbol.step ![Label.u]
  rw [h0] at hv
  apply Language.Hom.ext
  intro b
  cases b
  · exact h0
  · exact hv

/-- Math Workspace anchor: h-d716d7f431475c28 full_section_exists_unique. -/
theorem full_section_exists_unique : ∃! h : Label →[unaryLanguage] P,
    fullSecondProjection.comp h = Language.Hom.id unaryLanguage Label :=
  ⟨fullSection,full_section_projection,fun h _ => full_section_unique h⟩

/-- Math Workspace anchor: h-d716d7f431475c28 StepOnlySymbol. -/
inductive StepOnlySymbol : ℕ → Type
  | step : StepOnlySymbol 1

/-- Math Workspace anchor: h-d716d7f431475c28 stepOnlyLanguage. -/
def stepOnlyLanguage : Language where
  Functions := StepOnlySymbol
  Relations := fun _ => Empty

/-- Math Workspace anchor: h-d716d7f431475c28 stepOnlyInclusion. -/
def stepOnlyInclusion : stepOnlyLanguage →ᴸ unaryLanguage where
  onFunction := fun {_} f => match f with
    | .step => UnarySymbol.step
  onRelation := fun {_} r => Empty.elim r

/-- Math Workspace anchor: h-d716d7f431475c28 stepOnlyReduct. -/
@[reducible] def stepOnlyReduct (A : Type) [unaryLanguage.Structure A] :
    stepOnlyLanguage.Structure A := stepOnlyInclusion.reduct A

attribute [local instance] stepOnlyReduct

/-- Math Workspace anchor: h-d716d7f431475c28 reductSecondProjection. -/
def reductSecondProjection : P →[stepOnlyLanguage] Label where
  toFun := Prod.snd
  map_fun' := by intro n f xs; cases f; rfl
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-d716d7f431475c28 sectionChoiceFunction. -/
@[reducible] def sectionChoiceFunction (a : Bool) : Label → P
  | .u => (a,.u)
  | .v => (!a,.v)

/-- Math Workspace anchor: h-d716d7f431475c28 reductSection. -/
def reductSection (a : Bool) : Label →[stepOnlyLanguage] P where
  toFun := sectionChoiceFunction a
  map_fun' := by
    intro n f xs
    cases f
    change sectionChoiceFunction a (swapLabel (xs 0)) =
      actualStep (sectionChoiceFunction a (xs 0))
    cases xs 0 <;> cases a <;> rfl
  map_rel' := fun r _ _ => Empty.elim r

/-- Math Workspace anchor: h-d716d7f431475c28 reduct_section_values. -/
theorem reduct_section_values (a : Bool) :
    reductSection a Label.u = (a,Label.u) ∧
      reductSection a Label.v = (!a,Label.v) := ⟨rfl,rfl⟩

/-- Math Workspace anchor: h-d716d7f431475c28 reduct_section_projection. -/
theorem reduct_section_projection (a : Bool) : reductSecondProjection.comp (reductSection a) =
    Language.Hom.id stepOnlyLanguage Label := by
  ext b
  cases b <;> rfl

/-- Math Workspace anchor: h-d716d7f431475c28 reduct_section_classification. -/
theorem reduct_section_classification (h : Label →[stepOnlyLanguage] P)
    (hh : reductSecondProjection.comp h = Language.Hom.id stepOnlyLanguage Label) :
    h = reductSection (h Label.u).1 := by
  have hs (b : Label) : (h b).2 = b :=
    congrArg (fun g : Label →[stepOnlyLanguage] Label => g b) hh
  have hu : h Label.u = ((h Label.u).1,Label.u) := Prod.ext rfl (hs Label.u)
  have hv : h Label.v = actualStep (h Label.u) := h.map_fun' StepOnlySymbol.step ![Label.u]
  have hv' : h Label.v = (!(h Label.u).1,Label.v) := by rw [hv,hu]; rfl
  apply Language.Hom.ext
  intro b
  cases b
  · exact hu
  · exact hv'

/-- Math Workspace anchor: h-d716d7f431475c28 reduct_sections_exactly_two. -/
theorem reduct_sections_exactly_two (h : Label →[stepOnlyLanguage] P) :
    reductSecondProjection.comp h = Language.Hom.id stepOnlyLanguage Label ↔
      h = reductSection false ∨ h = reductSection true := by
  constructor
  · intro hh
    have hk := reduct_section_classification h hh
    cases he : (h Label.u).1
    · exact Or.inl (by simpa only [he] using hk)
    · exact Or.inr (by simpa only [he] using hk)
  · rintro (rfl|rfl)
    · exact reduct_section_projection false
    · exact reduct_section_projection true

/-- Math Workspace anchor: h-d716d7f431475c28 reduct_sections_distinct. -/
theorem reduct_sections_distinct : reductSection false ≠ reductSection true := by
  intro h
  have h' := congrArg (fun g : Label →[stepOnlyLanguage] P => (g Label.u).1) h
  exact Bool.noConfusion h'

/-- Math Workspace anchor: h-d716d7f431475c28 reduct_section_false_agrees_full. -/
theorem reduct_section_false_agrees_full (b : Label) : reductSection false b = fullSection b := by
  cases b <;> rfl

end MathLibrary.UniversalAlgebra.SwapProductSections
