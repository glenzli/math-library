import MathLibrary.MathematicalComputerScience.ContextFreeNormalize
import MathLibrary.MathematicalComputerScience.ContextFreeRewriteTrace

/-! The explicit four-stage normalization and abcbc derivation of Exercise 6.4. -/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 2048

namespace MathLibrary.MathematicalComputerScience.ContextFree

abbrev recursiveAbcGrammar : ContextFreeGrammar (Fin 3) where
  NT := Bool
  initial := false
  rules := {⟨false,[.terminal 0,.nonterminal false,.terminal 1,.terminal 2]⟩,
    ⟨false,[.terminal 1,.nonterminal true]⟩,⟨true,[.terminal 2]⟩,⟨true,[]⟩}

theorem recursiveAbc_start_rules :
    (withFreshStart recursiveAbcGrammar).rules =
      {⟨none,[.nonterminal (some false)]⟩,
        ⟨some false,[.terminal 0,.nonterminal (some false),.terminal 1,.terminal 2]⟩,
        ⟨some false,[.terminal 1,.nonterminal (some true)]⟩,⟨some true,[.terminal 2]⟩,
        ⟨some true,[]⟩} := by decide

theorem recursiveAbc_nullable :
    nullableSymbols (withFreshStart recursiveAbcGrammar) = {some true} := by decide

theorem recursiveAbc_no_empty_rules :
    (cnfEmptyStage recursiveAbcGrammar).rules =
      {⟨none,[.nonterminal (some false)]⟩,
        ⟨some false,[.terminal 0,.nonterminal (some false),.terminal 1,.terminal 2]⟩,
        ⟨some false,[.terminal 1,.nonterminal (some true)]⟩,⟨some false,[.terminal 1]⟩,
        ⟨some true,[.terminal 2]⟩} := by decide

theorem recursiveAbc_no_unit_rules :
    (cnfUnitStage recursiveAbcGrammar).rules =
      {⟨none,[.terminal 0,.nonterminal (some false),.terminal 1,.terminal 2]⟩,
        ⟨none,[.terminal 1,.nonterminal (some true)]⟩,⟨none,[.terminal 1]⟩,
        ⟨some false,[.terminal 0,.nonterminal (some false),.terminal 1,.terminal 2]⟩,
        ⟨some false,[.terminal 1,.nonterminal (some true)]⟩,⟨some false,[.terminal 1]⟩,
        ⟨some true,[.terminal 2]⟩} := by decide

abbrev AbcIsolatedName := (cnfTerminalStage recursiveAbcGrammar).NT
abbrev AbcNormalizedName := BinaryName (cnfTerminalStage recursiveAbcGrammar)

def recursiveAbc_long (newStart : Bool) : ContextFreeRule (Fin 3) AbcIsolatedName :=
  ⟨.inl (if newStart then none else some false),
    [.nonterminal (.inr 0),.nonterminal (.inl (some false)),
      .nonterminal (.inr 1),.nonterminal (.inr 2)]⟩

theorem recursiveAbc_isolated_rules :
    (cnfTerminalStage recursiveAbcGrammar).rules =
      {recursiveAbc_long true,recursiveAbc_long false,
        ⟨.inl none,[.nonterminal (.inr 1),.nonterminal (.inl (some true))]⟩,
        ⟨.inl (some false),[.nonterminal (.inr 1),.nonterminal (.inl (some true))]⟩,
        ⟨.inl none,[.terminal 1]⟩,⟨.inl (some false),[.terminal 1]⟩,
        ⟨.inr 0,[.terminal 0]⟩,⟨.inr 1,[.terminal 1]⟩,
        ⟨.inr 2,[.terminal 2]⟩,⟨.inl (some true),[.terminal 2]⟩} := by decide

theorem recursiveAbc_long_present (newStart : Bool) :
    recursiveAbc_long newStart ∈ (cnfTerminalStage recursiveAbcGrammar).rules := by
  cases newStart <;> decide

abbrev recursiveAbc_D (newStart : Bool) : AbcNormalizedName :=
  .inr (nextBinarySuffix (recursiveAbc_long newStart) (recursiveAbc_long_present newStart)
    (.nonterminal (.inr 0))
    [.nonterminal (.inl (some false)),.nonterminal (.inr 1),.nonterminal (.inr 2)]
    (by exact ⟨[],rfl⟩) (by simp))

abbrev recursiveAbc_E (newStart : Bool) : AbcNormalizedName :=
  .inr (nextBinarySuffix (recursiveAbc_long newStart) (recursiveAbc_long_present newStart)
    (.nonterminal (.inl (some false))) [.nonterminal (.inr 1),.nonterminal (.inr 2)]
    (by exact ⟨[.nonterminal (.inr 0)],rfl⟩) (by simp))

abbrev recursiveAbc_cnf : ContextFreeGrammar (Fin 3) where
  NT := AbcNormalizedName
  initial := .inl (.inl none)
  rules := (normalizeToCNF recursiveAbcGrammar).rules

def recursiveAbc_root (newStart : Bool) : AbcNormalizedName := .inl (.inl (if newStart then none else some false))
abbrev recursiveAbc_A : AbcNormalizedName := .inl (.inl (some true))
abbrev recursiveAbc_terminal (a : Fin 3) : AbcNormalizedName := .inl (.inr a)

/-- Math Workspace anchor: h-0c0ecbd70c3147a4 (recursiveAbc_cnf_rules). -/
theorem recursiveAbc_cnf_rules :
    recursiveAbc_cnf.rules =
      {⟨recursiveAbc_root true,[.nonterminal (recursiveAbc_terminal 0),.nonterminal (recursiveAbc_D true)]⟩,
        ⟨recursiveAbc_root false,[.nonterminal (recursiveAbc_terminal 0),.nonterminal (recursiveAbc_D false)]⟩,
        ⟨recursiveAbc_root true,[.nonterminal (recursiveAbc_terminal 1),.nonterminal recursiveAbc_A]⟩,
        ⟨recursiveAbc_root false,[.nonterminal (recursiveAbc_terminal 1),.nonterminal recursiveAbc_A]⟩,
        ⟨recursiveAbc_root true,[.terminal 1]⟩,⟨recursiveAbc_root false,[.terminal 1]⟩,
        ⟨recursiveAbc_D true,[.nonterminal (recursiveAbc_root false),.nonterminal (recursiveAbc_E true)]⟩,
        ⟨recursiveAbc_D false,[.nonterminal (recursiveAbc_root false),.nonterminal (recursiveAbc_E false)]⟩,
        ⟨recursiveAbc_E true,[.nonterminal (recursiveAbc_terminal 1),.nonterminal (recursiveAbc_terminal 2)]⟩,
        ⟨recursiveAbc_E false,[.nonterminal (recursiveAbc_terminal 1),.nonterminal (recursiveAbc_terminal 2)]⟩,
        ⟨recursiveAbc_terminal 0,[.terminal 0]⟩,⟨recursiveAbc_terminal 1,[.terminal 1]⟩,
        ⟨recursiveAbc_terminal 2,[.terminal 2]⟩,⟨recursiveAbc_A,[.terminal 2]⟩} := by decide

abbrev abcRule (a : AbcNormalizedName) (rhs : List (Symbol (Fin 3) AbcNormalizedName)) :
    ContextFreeRule (Fin 3) AbcNormalizedName := ⟨a,rhs⟩

def abcbcRules : List (ContextFreeRule (Fin 3) AbcNormalizedName) :=
  [abcRule (recursiveAbc_root true)
      [.nonterminal (recursiveAbc_terminal 0),.nonterminal (recursiveAbc_D true)],
    abcRule (recursiveAbc_terminal 0) [.terminal 0],
    abcRule (recursiveAbc_D true) [.nonterminal (recursiveAbc_root false),.nonterminal (recursiveAbc_E true)],
    abcRule (recursiveAbc_root false) [.nonterminal (recursiveAbc_terminal 1),.nonterminal recursiveAbc_A],
    abcRule (recursiveAbc_terminal 1) [.terminal 1],
    abcRule recursiveAbc_A [.terminal 2],
    abcRule (recursiveAbc_E true) [.nonterminal (recursiveAbc_terminal 1),.nonterminal (recursiveAbc_terminal 2)],
    abcRule (recursiveAbc_terminal 1) [.terminal 1],
    abcRule (recursiveAbc_terminal 2) [.terminal 2]]

/-- Math Workspace anchor: h-0c0ecbd70c3147a4 (abcbc_actual_normal_form_trace). -/
theorem abcbc_actual_normal_form_trace :
    RewriteTrace recursiveAbc_cnf [.nonterminal (recursiveAbc_root true)] abcbcRules
      [.terminal 0,.terminal 1,.terminal 2,.terminal 1,.terminal 2] := by
  unfold abcbcRules
  refine .step (by decide) (.head []) ?_
  refine .step (by decide) (.head _) ?_
  refine .step (by decide) (.cons (.terminal 0) (.head _)) ?_
  refine .step (by decide) (.cons (.terminal 0) (.head _)) ?_
  refine .step (by decide) (.cons (.terminal 0) (.head _)) ?_
  refine .step (by decide) (.cons (.terminal 0) (.cons (.terminal 1) (.head _))) ?_
  refine .step (by decide) (.cons (.terminal 0) (.cons (.terminal 1) (.cons (.terminal 2) (.head _)))) ?_
  refine .step (by decide) (.cons (.terminal 0) (.cons (.terminal 1) (.cons (.terminal 2) (.head _)))) ?_
  exact .step (by decide)
    (.cons (.terminal 0) (.cons (.terminal 1) (.cons (.terminal 2) (.cons (.terminal 1) (.head [])))))
    (.stop _)

theorem recursiveAbc_cnf_normal : InChomskyNormalForm recursiveAbc_cnf :=
  normalizeToCNF_normal (g := recursiveAbcGrammar)

end MathLibrary.MathematicalComputerScience.ContextFree
