import MathLibrary.MathematicalComputerScience.PushdownFromContextFree
import Mathlib.Computability.EpsilonNFA
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Prod

/-! Bounded pushdown runs as paths in the finite graph of states and stacks. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u v w
variable {T : Type u} {Q : Type v} {Γ : Type w}

abbrev BoundedStack (Γ : Type w) (depth : ℕ) := {stack : List Γ // stack.length ≤ depth}
abbrev BoundedPushdownState (Q : Type v) (Γ : Type w) (depth : ℕ) := Q × BoundedStack Γ depth

theorem boundedStack_finite [Finite Γ] (depth : ℕ) : Finite (BoundedStack Γ depth) := by
  let encode (stack : BoundedStack Γ depth) : Σ n : Fin (depth+1), Fin n.val → Γ :=
    ⟨⟨stack.val.length,Nat.lt_succ_of_le stack.property⟩,fun i => stack.val[i.val]⟩
  have decode (stack : BoundedStack Γ depth) : List.ofFn (encode stack).2 = stack.val := List.ofFn_getElem
  apply Finite.of_injective encode
  intro first second same
  exact Subtype.ext ((decode first).symm.trans ((congrArg (fun value => List.ofFn value.2) same).trans (decode second)))

inductive PushdownMachine.DepthBoundedRun (p : PushdownMachine T Q Γ) (depth : ℕ) :
    PushdownConfig T Q Γ → PushdownConfig T Q Γ → Prop
  | nil (source : PushdownConfig T Q Γ) (within : source.stack.length ≤ depth) :
      DepthBoundedRun p depth source source
  | step {source intermediate finish : PushdownConfig T Q Γ} (within : source.stack.length ≤ depth)
      (advance : p.Step source intermediate) (tail : DepthBoundedRun p depth intermediate finish) :
      DepthBoundedRun p depth source finish

variable (p : PushdownMachine T Q Γ)

theorem PushdownMachine.DepthBoundedRun.toRun {depth : ℕ} {source finish : PushdownConfig T Q Γ}
    (run : p.DepthBoundedRun depth source finish) : p.Run source finish := by
  induction run with
  | nil => exact .refl
  | step _ advance _ ih => exact (Relation.ReflTransGen.single advance).trans ih

def PushdownMachine.depthBoundedLanguage (depth : ℕ) : Language T :=
  {word | ∃ q, p.DepthBoundedRun depth ⟨p.initial,word,[p.initialSymbol]⟩ ⟨q,[],[]⟩}

def boundedConfig {depth : ℕ} (state : BoundedPushdownState Q Γ depth) (unread : List T) :
    PushdownConfig T Q Γ :=
  ⟨state.1,unread,state.2.val⟩

/-- Math Workspace anchor: h-6c0ad6ad35a24cdb (boundedPushdownENFA). -/
def boundedPushdownENFA (depth : ℕ) : εNFA T (BoundedPushdownState Q Γ depth) where
  step source letter := {target | ∃ rule ∈ p.rules, rule.input = letter ∧ ∃ tail : List Γ,
    source.1 = rule.sourceState ∧ source.2.val = rule.top :: tail ∧
      target.1 = rule.nextState ∧ target.2.val = rule.push ++ tail}
  start := {source | source.1 = p.initial ∧ source.2.val = [p.initialSymbol]}
  accept := {target | target.2.val = []}

theorem bounded_run_to_path {depth : ℕ} {source finish : PushdownConfig T Q Γ}
    (run : p.DepthBoundedRun depth source finish) :
    ∃ (start last : BoundedPushdownState Q Γ depth) (labels : List (Option T)),
      boundedConfig start source.unread = source ∧ boundedConfig last finish.unread = finish ∧
      source.unread = labels.reduceOption ++ finish.unread ∧
      (boundedPushdownENFA p depth).IsPath start last labels := by
  induction run with
  | nil start fits => exact ⟨⟨start.state,⟨start.stack,fits⟩⟩,_,[],rfl,rfl,rfl,.nil _⟩
  | step fits move _ ih =>
    obtain ⟨rule,present,pending,tail,rfl,rfl⟩ := move
    obtain ⟨mid,last,labels,midConfig,lastConfig,unread,path⟩ := ih
    let start : BoundedPushdownState Q Γ depth := ⟨rule.sourceState,⟨rule.top :: tail,fits⟩⟩
    refine ⟨start,last,rule.input :: labels,rfl,lastConfig,?_,.cons mid start last rule.input labels ?_ path⟩
    · change rule.input.toList ++ pending = (rule.input :: labels).reduceOption ++ _
      change pending = labels.reduceOption ++ _ at unread
      rw [unread]
      cases rule.input <;> rfl
    · exact ⟨rule,present,rfl,tail,rfl,rfl,congrArg PushdownConfig.state midConfig,congrArg PushdownConfig.stack midConfig⟩

theorem bounded_path_to_run {depth : ℕ} {start finish : BoundedPushdownState Q Γ depth}
    {labels : List (Option T)} (path : (boundedPushdownENFA p depth).IsPath start finish labels)
    (unread : List T) :
    p.DepthBoundedRun depth (boundedConfig start (labels.reduceOption ++ unread)) (boundedConfig finish unread) := by
  induction path with
  | nil state => exact .nil _ state.2.property
  | cons middle source finish letter labels edge _ ih =>
    obtain ⟨rule,present,reads,tail,stateBefore,stackBefore,stateAfter,stackAfter⟩ := edge
    subst letter
    refine .step source.2.property ⟨rule,present,labels.reduceOption ++ unread,tail,?_,?_⟩ ih
    · unfold boundedConfig
      rw [stateBefore,stackBefore]
      cases rule.input <;> rfl
    · unfold boundedConfig
      rw [stateAfter,stackAfter]

/-- Math Workspace anchor: h-6c0ad6ad35a24cdb (bounded_pushdown_enfa_language). -/
theorem bounded_pushdown_enfa_language (depth : ℕ) :
    (boundedPushdownENFA p depth).accepts = p.depthBoundedLanguage depth := by
  ext word
  rw [εNFA.mem_accepts_iff_exists_path]
  constructor
  · rintro ⟨first,last,labels,firstValid,lastValid,reads,path⟩
    change first.1 = p.initial ∧ first.2.val = [p.initialSymbol] at firstValid
    change last.2.val = [] at lastValid
    refine ⟨last.1,?_⟩
    simpa only [boundedConfig,reads,List.append_nil,firstValid.1,firstValid.2,lastValid] using
      bounded_path_to_run p path []
  · rintro ⟨q,run⟩
    obtain ⟨first,last,labels,firstConfig,lastConfig,reads,path⟩ := bounded_run_to_path p run
    exact ⟨first,last,labels,
      ⟨congrArg PushdownConfig.state firstConfig,congrArg PushdownConfig.stack firstConfig⟩,
      congrArg PushdownConfig.stack lastConfig,by simpa using reads.symm,path⟩

theorem depth_bounded_language_is_regular [Finite Q] [Finite Γ] (depth : ℕ) :
    (p.depthBoundedLanguage depth).IsRegular := by
  letI : Finite (BoundedStack Γ depth) := boundedStack_finite depth
  letI : Fintype (BoundedPushdownState Q Γ depth) := Fintype.ofFinite _
  let M := boundedPushdownENFA p depth
  refine Language.isRegular_iff.mpr ⟨_,inferInstance,M.toNFA.toDFA,?_⟩
  simpa only [NFA.toDFA_correct,εNFA.toNFA_correct] using bounded_pushdown_enfa_language p depth

theorem PushdownMachine.DepthBoundedRun.initial_within {depth : ℕ}
    {source finish : PushdownConfig T Q Γ} (run : p.DepthBoundedRun depth source finish) :
    source.stack.length ≤ depth := by
  cases run <;> assumption

/-- Math Workspace anchor: h-6c0ad6ad35a24cdb (depth_bounded_zero). -/
theorem depth_bounded_zero (word : List T) : word ∉ p.depthBoundedLanguage 0 := by
  rintro ⟨_,run⟩
  have impossible := run.initial_within p
  simp at impossible

/-- Math Workspace anchor: h-6c0ad6ad35a24cdb (regular_of_exists_shallow_accepting_run). -/
theorem regular_of_exists_shallow_accepting_run [Finite Q] [Finite Γ] (depth : ℕ)
    (shallow : ∀ word ∈ p.emptyStackLanguage, word ∈ p.depthBoundedLanguage depth) :
    p.emptyStackLanguage.IsRegular := by
  have equal : p.emptyStackLanguage = p.depthBoundedLanguage depth := by
    ext word
    exact ⟨shallow word,fun ⟨q,run⟩ => ⟨q,run.toRun p⟩⟩
  rw [equal]
  exact depth_bounded_language_is_regular p depth

end MathLibrary.MathematicalComputerScience.ContextFree
