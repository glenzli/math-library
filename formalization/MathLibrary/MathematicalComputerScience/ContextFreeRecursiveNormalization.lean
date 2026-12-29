import MathLibrary.MathematicalComputerScience.ContextFreeRecursiveExample
import MathLibrary.MathematicalComputerScience.ContextFreeNormalize

/-! Exact rules at each step of the recursive example's normal-form conversion. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

namespace MathLibrary.MathematicalComputerScience.ContextFree

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_fresh_rules). -/
theorem recursive_example_fresh_rules :
    (withFreshStart recursiveExampleGrammar).rules =
      {⟨none,[.nonterminal (some 0)]⟩,⟨some 0,[.terminal 0,.nonterminal (some 0),.nonterminal (some 2)]⟩,
       ⟨some 0,[.nonterminal (some 1)]⟩,⟨some 1,[.terminal 1]⟩,⟨some 1,[]⟩,⟨some 2,[.terminal 2]⟩} := by
  decide

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_nullable_stages). -/
theorem recursive_example_nullable_stages :
    marks (withFreshStart recursiveExampleGrammar) false 1 = {some 1} ∧
      marks (withFreshStart recursiveExampleGrammar) false 2 = {some 1,some 0} ∧
      marks (withFreshStart recursiveExampleGrammar) false 3 = {some 1,some 0,none} ∧
      marks (withFreshStart recursiveExampleGrammar) false 4 = {some 1,some 0,none} := by
  decide

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_epsilon_stage). -/
theorem recursive_example_epsilon_stage :
    (cnfEmptyStage recursiveExampleGrammar).rules =
      {⟨none,[.nonterminal (some 0)]⟩,⟨none,[]⟩,
       ⟨some 0,[.terminal 0,.nonterminal (some 0),.nonterminal (some 2)]⟩,
       ⟨some 0,[.terminal 0,.nonterminal (some 2)]⟩,⟨some 0,[.nonterminal (some 1)]⟩,
       ⟨some 1,[.terminal 1]⟩,⟨some 2,[.terminal 2]⟩} := by
  decide

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_unit_chain). -/
theorem recursive_example_unit_chain : UnitPath (cnfEmptyStage recursiveExampleGrammar) none (some 1) := by
  have first : UnitEdge (cnfEmptyStage recursiveExampleGrammar) none (some 0) := by
    unfold UnitEdge
    decide
  have second : UnitEdge (cnfEmptyStage recursiveExampleGrammar) (some 0) (some 1) := by
    unfold UnitEdge
    decide
  exact (Relation.ReflTransGen.single first).tail second

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_unit_stage). -/
theorem recursive_example_unit_stage :
    (cnfUnitStage recursiveExampleGrammar).rules =
      {⟨none,[.terminal 0,.nonterminal (some 0),.nonterminal (some 2)]⟩,
       ⟨none,[.terminal 0,.nonterminal (some 2)]⟩,⟨none,[.terminal 1]⟩,⟨none,[]⟩,
       ⟨some 0,[.terminal 0,.nonterminal (some 0),.nonterminal (some 2)]⟩,
       ⟨some 0,[.terminal 0,.nonterminal (some 2)]⟩,⟨some 0,[.terminal 1]⟩,
       ⟨some 1,[.terminal 1]⟩,⟨some 2,[.terminal 2]⟩} := by
  decide

private abbrev Pre := cnfTerminalStage recursiveExampleGrammar
private abbrev startLabel : Pre.NT := .inl none
private abbrev coreLabel : Pre.NT := .inl (some 0)
private abbrev bLabel : Pre.NT := .inl (some 1)
private abbrev cLabel : Pre.NT := .inl (some 2)
private abbrev aAlias : Pre.NT := .inr 0

private def startLong : ContextFreeRule (Fin 3) Pre.NT :=
  ⟨startLabel,[.nonterminal aAlias,.nonterminal coreLabel,.nonterminal cLabel]⟩

private def coreLong : ContextFreeRule (Fin 3) Pre.NT :=
  ⟨coreLabel,[.nonterminal aAlias,.nonterminal coreLabel,.nonterminal cLabel]⟩

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_terminal_stage). -/
theorem recursive_example_terminal_stage :
    Pre.rules =
      {startLong,⟨startLabel,[.nonterminal aAlias,.nonterminal cLabel]⟩,
       ⟨startLabel,[.terminal 1]⟩,⟨startLabel,[]⟩,
       coreLong,⟨coreLabel,[.nonterminal aAlias,.nonterminal cLabel]⟩,
       ⟨coreLabel,[.terminal 1]⟩,⟨bLabel,[.terminal 1]⟩,⟨cLabel,[.terminal 2]⟩,
       ⟨aAlias,[.terminal 0]⟩} := by
  decide

private def dZero : BinarySuffix Pre :=
  ⟨(startLong,[.nonterminal coreLabel,.nonterminal cLabel]),by decide⟩

private def dOne : BinarySuffix Pre :=
  ⟨(coreLong,[.nonterminal coreLabel,.nonterminal cLabel]),by decide⟩

abbrev recursiveExampleCNF := normalizeToCNF recursiveExampleGrammar

private instance : DecidableEq recursiveExampleCNF.NT :=
  @instDecidableEqSum _ _
    (inferInstance : DecidableEq (Option (Fin 3) ⊕ Fin 3))
    (@Subtype.instDecidableEq
      (ContextFreeRule (Fin 3) (Option (Fin 3) ⊕ Fin 3) × List (Symbol (Fin 3) (Option (Fin 3) ⊕ Fin 3)))
      (fun pair => pair ∈ binarySuffixes Pre) inferInstance)

private abbrev startCNF : recursiveExampleCNF.NT := .inl startLabel
private abbrev coreCNF : recursiveExampleCNF.NT := .inl coreLabel
private abbrev bCNF : recursiveExampleCNF.NT := .inl cLabel
private abbrev aCNF : recursiveExampleCNF.NT := .inl bLabel
private abbrev terminalCNF : recursiveExampleCNF.NT := .inl aAlias
private abbrev dZeroCNF : recursiveExampleCNF.NT := .inr dZero
private abbrev dOneCNF : recursiveExampleCNF.NT := .inr dOne

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_cnf_rules). -/
theorem recursive_example_cnf_rules :
    recursiveExampleCNF.rules =
      {⟨startCNF,[.nonterminal terminalCNF,.nonterminal dZeroCNF]⟩,
       ⟨startCNF,[.nonterminal terminalCNF,.nonterminal bCNF]⟩,
       ⟨startCNF,[.terminal 1]⟩,⟨startCNF,[]⟩,
       ⟨coreCNF,[.nonterminal terminalCNF,.nonterminal dOneCNF]⟩,
       ⟨coreCNF,[.nonterminal terminalCNF,.nonterminal bCNF]⟩,⟨coreCNF,[.terminal 1]⟩,
       ⟨dZeroCNF,[.nonterminal coreCNF,.nonterminal bCNF]⟩,
       ⟨dOneCNF,[.nonterminal coreCNF,.nonterminal bCNF]⟩,
       ⟨terminalCNF,[.terminal 0]⟩,⟨aCNF,[.terminal 1]⟩,⟨bCNF,[.terminal 2]⟩} := by
  decide

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_distinct_suffixes). -/
theorem recursive_example_distinct_suffixes : dZeroCNF ≠ dOneCNF := by
  decide

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_cnf_normal). -/
theorem recursive_example_cnf_normal : InChomskyNormalForm recursiveExampleCNF :=
  normalizeToCNF_normal (g := recursiveExampleGrammar)

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_cnf_language). -/
theorem recursive_example_cnf_language :
    recursiveExampleCNF.language = {word | ∃ layers withB, word = recursiveExampleWord layers withB} :=
  (normalizeToCNF_language (g := recursiveExampleGrammar)).trans recursive_example_language

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_ac_conversion). -/
theorem recursive_example_ac_conversion :
    recursiveExampleCNF.Derives [.nonterminal startCNF] [.terminal 0,.terminal 2] := by
  have first : recursiveExampleCNF.Produces [.nonterminal startCNF]
      [.nonterminal terminalCNF,.nonterminal bCNF] :=
    ⟨⟨startCNF,[.nonterminal terminalCNF,.nonterminal bCNF]⟩,by decide,.head []⟩
  have second : recursiveExampleCNF.Produces [.nonterminal terminalCNF,.nonterminal bCNF]
      [.terminal 0,.nonterminal bCNF] :=
    ⟨⟨terminalCNF,[.terminal 0]⟩,by decide,.head [.nonterminal bCNF]⟩
  have third : recursiveExampleCNF.Produces [.terminal 0,.nonterminal bCNF] [.terminal 0,.terminal 2] :=
    ⟨⟨bCNF,[.terminal 2]⟩,by decide,.cons (.terminal 0) (.head [])⟩
  exact first.trans_derives (second.trans_derives (Relation.ReflTransGen.single third))

/-- Math Workspace anchor: h-adb892ea48bce3ad (recursive_example_empty_conversion). -/
theorem recursive_example_empty_conversion :
    recursiveExampleCNF.Produces [.nonterminal startCNF] [] :=
  ⟨⟨startCNF,[]⟩,by decide,.head []⟩

end MathLibrary.MathematicalComputerScience.ContextFree
