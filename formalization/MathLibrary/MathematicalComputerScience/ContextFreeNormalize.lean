import MathLibrary.MathematicalComputerScience.ContextFreeBinarization
import MathLibrary.MathematicalComputerScience.ContextFreeFreshStart
import Mathlib.Data.Fintype.Option

/-! The full finite Chomsky normal form construction. -/

set_option autoImplicit false
set_option synthInstance.maxSize 256

namespace MathLibrary.MathematicalComputerScience.ContextFree

variable {T : Type} {g : ContextFreeGrammar T}
variable [DecidableEq T] [DecidableEq g.NT] [Fintype g.NT]

abbrev cnfEmptyStage (g : ContextFreeGrammar T) [DecidableEq g.NT] [Fintype g.NT] :
    ContextFreeGrammar T where
  NT := Option g.NT
  initial := none
  rules := (withoutEpsilon (withFreshStart g)).rules

abbrev cnfUnitStage (g : ContextFreeGrammar T) [DecidableEq g.NT] [Fintype g.NT] :
    ContextFreeGrammar T where
  NT := Option g.NT
  initial := none
  rules := unitFreeRules (cnfEmptyStage g)

abbrev cnfTerminalStage (g : ContextFreeGrammar T) [DecidableEq g.NT] [Fintype g.NT] :
    ContextFreeGrammar T where
  NT := Option g.NT ⊕ T
  initial := .inl none
  rules := (isolateTerminals (cnfUnitStage g)).rules

def normalizeToCNF (g : ContextFreeGrammar T) [DecidableEq g.NT] [Fintype g.NT] : ContextFreeGrammar T :=
  binarizeGrammar (cnfTerminalStage g)

/-- Math Workspace anchor: h-e820099afaebc7ad (normalizeToCNF_language). -/
theorem normalizeToCNF_language : (normalizeToCNF g).language = g.language :=
  (binarize_language (g := cnfTerminalStage g)).trans
    ((isolate_terminals_language (g := cnfUnitStage g)).trans
      ((withoutUnit_language (g := cnfEmptyStage g)).trans
        ((withoutEpsilon_language (g := withFreshStart g)).trans
          (withFreshStart_language (g := g)))))

/-- Math Workspace anchor: h-e820099afaebc7ad (normalizeToCNF_normal). -/
theorem normalizeToCNF_normal :
    InChomskyNormalForm (normalizeToCNF g) := by
  have freshEmpty : FreshStart (cnfEmptyStage g) :=
    withoutEpsilon_fresh (withFreshStart_fresh (g := g))
  have freshUnit : FreshStart (cnfUnitStage g) := withoutUnit_fresh freshEmpty
  have onlyEmpty : OnlyInitialEmpty (cnfEmptyStage g) := withoutEpsilon_onlyInitial (g := withFreshStart g)
  have onlyUnit : OnlyInitialEmpty (cnfUnitStage g) := withoutUnit_onlyInitial freshEmpty onlyEmpty
  have hasNoUnits : ∀ r ∈ (cnfUnitStage g).rules, ¬ IsUnitProduction (g := cnfUnitStage g) r :=
    fun _ member => withoutUnit_has_no_unit_rule (g := cnfEmptyStage g) member
  exact binarize_normal (g := cnfTerminalStage g)
    (isolate_fresh freshUnit) (isolate_onlyInitial onlyUnit)
    (fun _ mem => isolate_has_no_unit hasNoUnits mem)
    (fun _ mem length _ used => isolate_long_rhs_only_variables mem length used)

theorem normalizeToCNF_finite [Finite T] : Finite (normalizeToCNF g).NT :=
  binarize_finite_nonterminals (g := cnfTerminalStage g)

/-- Math Workspace anchor: h-e820099afaebc7ad (normalizeToCNF_empty_iff). -/
theorem normalizeToCNF_empty_iff :
    emptyProduction (normalizeToCNF g) (normalizeToCNF g).initial ∈ (normalizeToCNF g).rules ↔
      ([] : List T) ∈ g.language := by
  rw [← normalizeToCNF_language (g := g)]
  exact (cnf_empty_word_iff_initial_rule (g := normalizeToCNF g) normalizeToCNF_normal).symm

end MathLibrary.MathematicalComputerScience.ContextFree
