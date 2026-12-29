import MathLibrary.MathematicalComputerScience.PushdownAcceptanceEquivalence

/-! The one-state growing stack recognizes all unary words by state alone. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

def unaryGrowRule (top : Bool) : PushdownRule Unit Unit Bool := ⟨(),some (),top,(),[true,top]⟩

def unaryGrowingStack : PushdownMachine Unit Unit Bool :=
  ⟨(),false,{unaryGrowRule false,unaryGrowRule true}⟩

private theorem unary_growing_reads (word : List Unit) (top : Bool) (tail : List Bool) :
    ∃ finish, unaryGrowingStack.Run ⟨(),word,top::tail⟩ ⟨(),[],finish⟩ := by
  induction word generalizing top tail with
  | nil => exact ⟨_,.refl⟩
  | cons head rest ih =>
    cases head
    obtain ⟨finish,continuation⟩ := ih true (top::tail)
    have member : unaryGrowRule top ∈ unaryGrowingStack.rules := by cases top <;> decide
    have move : unaryGrowingStack.Step ⟨(),() :: rest,top::tail⟩ ⟨(),rest,true::top::tail⟩ :=
      ⟨unaryGrowRule top,member,rest,tail,rfl,rfl⟩
    exact ⟨finish,(Relation.ReflTransGen.single move).trans continuation⟩

/-- Math Workspace anchor: h-f0af687b26ec654b (unary_growing_final_accepts_all). -/
theorem unary_growing_final_accepts_all (word : List Unit) :
    word ∈ unaryGrowingStack.finalStateLanguage ({()} : Set Unit) := by
  obtain ⟨stack,run⟩ := unary_growing_reads word false []
  exact ⟨(),rfl,stack,run⟩

private theorem unary_growing_step_increases {source target : PushdownConfig Unit Unit Bool}
    (step : unaryGrowingStack.Step source target) : source.stack.length < target.stack.length := by
  obtain ⟨rule,member,_,tail,rfl,rfl⟩ := step
  have ruleLength : ∀ r ∈ unaryGrowingStack.rules, r.push.length = 2 := by decide
  simp only [List.length_cons,List.length_append,ruleLength rule member]
  omega

/-- Math Workspace anchor: h-f0af687b26ec654b (unary_growing_empty_rejects_all). -/
theorem unary_growing_empty_rejects_all (word : List Unit) : word ∉ unaryGrowingStack.emptyStackLanguage := by
  rintro ⟨state,run⟩
  have grows {source target : PushdownConfig Unit Unit Bool} (path : unaryGrowingStack.Run source target) :
      source.stack.length ≤ target.stack.length := by
    induction path with
    | refl => exact le_rfl
    | tail _ move ih => exact ih.trans (unary_growing_step_increases move).le
  have impossible := grows run
  simp at impossible

/-- Math Workspace anchor: h-f0af687b26ec654b (unary_growing_sweep_accepts_all). -/
theorem unary_growing_sweep_accepts_all (word : List Unit) :
    word ∈ (finalAcceptanceAsEmpty unaryGrowingStack {()}).emptyStackLanguage := by
  rw [final_state_to_empty_stack_language]
  simpa only [Finset.coe_singleton] using unary_growing_final_accepts_all word

end MathLibrary.MathematicalComputerScience.ContextFree
