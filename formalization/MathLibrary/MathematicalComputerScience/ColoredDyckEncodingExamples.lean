import MathLibrary.MathematicalComputerScience.ColoredDyckRepresentation

/-! The one-state accepting example and the two-state regular-control counterexample. -/

set_option autoImplicit false
set_option synthInstance.maxSize 256

namespace MathLibrary.MathematicalComputerScience.ContextFree

def codePushA : PushdownRule Bool Unit Bool := ⟨(),some false,false,(),[true,false]⟩
def codePopA : PushdownRule Bool Unit Bool := ⟨(),some true,true,(),[]⟩
def codePopZ : PushdownRule Bool Unit Bool := ⟨(),none,false,(),[]⟩

def threeBlockMachine : PushdownMachine Bool Unit Bool :=
  ⟨(),false,{codePushA,codePopA,codePopZ}⟩

def pushARecord : RecordedRule threeBlockMachine := ⟨codePushA,by decide⟩
def popARecord : RecordedRule threeBlockMachine := ⟨codePopA,by decide⟩
def popZRecord : RecordedRule threeBlockMachine := ⟨codePopZ,by decide⟩

def abCode : List (BlockLetter threeBlockMachine) :=
  [.opening (.inl false),
    .opening (.inr pushARecord),.closing (.inr pushARecord),.closing (.inl false),
    .opening (.inl false),.opening (.inl true),
    .opening (.inr popARecord),.closing (.inr popARecord),.closing (.inl true),
    .opening (.inr popZRecord),.closing (.inr popZRecord),.closing (.inl false)]

/-- Math Workspace anchor: h-352d0c6a15a4f513 (ab_exact_dyck_encoding). -/
theorem ab_exact_dyck_encoding :
    abCode = recordedStackCode threeBlockMachine [pushARecord,popARecord,popZRecord] ∧
      readColored abCode [] = some [] ∧
      abCode ∈ (blockControlDFA threeBlockMachine).accepts ∧
      abCode.flatMap (blockInput threeBlockMachine) = [false,true] ∧
      [false,true] ∈ threeBlockMachine.emptyStackLanguage := by
  have code : abCode = recordedStackCode threeBlockMachine [pushARecord,popARecord,popZRecord] := rfl
  have scan : readColored abCode [] = some [] := by decide
  have regular : abCode ∈ (blockControlDFA threeBlockMachine).accepts :=
    (accepted_stack_codes_iff threeBlockMachine _).mpr
      ⟨[pushARecord,popARecord,popZRecord],(),
        .cons pushARecord rfl (.cons popARecord rfl (.cons popZRecord rfl (.nil ()))),code⟩
  have input : abCode.flatMap (blockInput threeBlockMachine) = [false,true] := rfl
  exact ⟨code,scan,regular,input,
    (empty_stack_language_via_blocks threeBlockMachine _).mpr ⟨abCode,regular,scan,input⟩⟩

def isolatedPopRule : PushdownRule Unit Bool Unit := ⟨true,some (),(),true,[]⟩
def isolatedPopMachine : PushdownMachine Unit Bool Unit := ⟨false,(),{isolatedPopRule}⟩
def isolatedPopRecord : RecordedRule isolatedPopMachine := ⟨isolatedPopRule,by decide⟩

def disconnectedCode : List (BlockLetter isolatedPopMachine) :=
  [.opening (.inl ()),.opening (.inr isolatedPopRecord),.closing (.inr isolatedPopRecord),.closing (.inl ())]

/-- Math Workspace anchor: h-d8c61c00d6fa6fed (isolated_pop_machine_rejects_all). -/
theorem isolated_pop_machine_rejects_all (word : List Unit) : word ∉ isolatedPopMachine.emptyStackLanguage := by
  intro accepts
  obtain ⟨code,regular,scan,_⟩ := (empty_stack_language_via_blocks isolatedPopMachine word).mp accepts
  obtain ⟨records,finish,linked,rfl⟩ := (accepted_stack_codes_iff isolatedPopMachine code).mp regular
  cases linked with
  | nil => contradiction
  | cons transition linked _ =>
    have same : transition.val = isolatedPopRule := Finset.mem_singleton.mp transition.property
    rw [same] at linked
    contradiction

/-- Math Workspace anchor: h-d8c61c00d6fa6fed (disconnected_dyck_code). -/
theorem disconnected_dyck_code :
    disconnectedCode = recordedStackCode isolatedPopMachine [isolatedPopRecord] ∧
      readColored disconnectedCode [] = some [] ∧
      disconnectedCode.flatMap (blockInput isolatedPopMachine) = [()] ∧
      disconnectedCode ∉ (blockControlDFA isolatedPopMachine).accepts ∧
      ∀ word, word ∉ isolatedPopMachine.emptyStackLanguage := by
  refine ⟨rfl,by decide,rfl,?_,isolated_pop_machine_rejects_all⟩
  change isBlockBoundary isolatedPopMachine ((blockControlDFA isolatedPopMachine).eval disconnectedCode) ≠ true
  decide

end MathLibrary.MathematicalComputerScience.ContextFree
