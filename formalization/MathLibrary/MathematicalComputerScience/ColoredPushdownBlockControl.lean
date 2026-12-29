import MathLibrary.MathematicalComputerScience.PushdownStackDecomposition
import MathLibrary.MathematicalComputerScience.ColoredDyckWords
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option

/-! A finite DFA that reads complete recorded transition blocks in state order. -/

set_option autoImplicit false
set_option synthInstance.maxSize 256

namespace MathLibrary.MathematicalComputerScience.ContextFree

variable {T Q Γ : Type} (p : PushdownMachine T Q Γ)

abbrev RecordedRule := {r : PushdownRule T Q Γ // r ∈ p.rules}
abbrev BlockColors := Γ ⊕ RecordedRule p
abbrev BlockLetter := ColoredBracket (BlockColors p)

def blockTail (e : RecordedRule p) : List (BlockLetter p) :=
  [.closing (.inr e),.closing (.inl e.val.top)] ++ e.val.push.reverse.map (fun a => .opening (.inl a))

/-- Math Workspace anchor: h-dff6850bb73e9be2 (transitionBlock). -/
def transitionBlock (e : RecordedRule p) : List (BlockLetter p) := .opening (.inr e) :: blockTail p e

abbrev BlockCursor := Σ e : RecordedRule p, Fin (blockTail p e).length

abbrev BlockControlState := Option (Option (Q ⊕ BlockCursor p))

abbrev blockDead : BlockControlState p := none
abbrev blockInitial : BlockControlState p := some none
abbrev blockAt (q : Q) : BlockControlState p := some (some (.inl q))
abbrev blockWithin (e : RecordedRule p) (i : Fin (blockTail p e).length) : BlockControlState p :=
  some (some (.inr ⟨e,i⟩))

abbrev firstBlockCursor (e : RecordedRule p) : Fin (blockTail p e).length :=
  ⟨0,by simp [blockTail]⟩

def blockControlStep [DecidableEq Γ] [DecidableEq Q] [DecidableEq T] :
    BlockControlState p → BlockLetter p → BlockControlState p
  | none, _ => blockDead p
  | some none, letter =>
    if letter = .opening (.inl p.initialSymbol) then blockAt p p.initial else blockDead p
  | some (some (.inl q)), .opening (.inr e) =>
    if q = e.val.sourceState then blockWithin p e (firstBlockCursor p e) else blockDead p
  | some (some (.inl _)), _ => blockDead p
  | some (some (.inr ⟨e,i⟩)), letter =>
    if letter = (blockTail p e).get i then
      if next : i.val + 1 < (blockTail p e).length then blockWithin p e ⟨i.val+1,next⟩
      else blockAt p e.val.nextState
    else blockDead p

def isBlockBoundary : BlockControlState p → Bool
  | some (some (.inl _)) => true
  | _ => false

/-- Math Workspace anchor: h-dff6850bb73e9be2 (blockControlDFA). -/
def blockControlDFA [DecidableEq Γ] [DecidableEq Q] [DecidableEq T] :
    DFA (BlockLetter p) (BlockControlState p) :=
  ⟨blockControlStep p,blockInitial p,{state | isBlockBoundary p state = true}⟩

inductive LinkedBlocks : Q → List (RecordedRule p) → Q → Prop where
  | nil (q : Q) : LinkedBlocks q [] q
  | cons {start finish : Q} (e : RecordedRule p) {rest : List (RecordedRule p)}
      (linked : start = e.val.sourceState) (tail : LinkedBlocks e.val.nextState rest finish) :
    LinkedBlocks start (e :: rest) finish

def recordedBlocks (records : List (RecordedRule p)) : List (BlockLetter p) :=
  records.flatMap (transitionBlock p)

def recordedStackCode (records : List (RecordedRule p)) : List (BlockLetter p) :=
  .opening (.inl p.initialSymbol) :: recordedBlocks p records

variable [DecidableEq Γ] [DecidableEq Q] [DecidableEq T]

theorem block_dead_stays (word : List (BlockLetter p)) :
    (blockControlDFA p).evalFrom (blockDead p) word = blockDead p := by
  induction word with
  | nil => rfl
  | cons _ rest ih => exact ih

theorem block_dead_rejects (word : List (BlockLetter p)) :
    word ∉ (blockControlDFA p).acceptsFrom (blockDead p) := by
  rw [DFA.mem_acceptsFrom,block_dead_stays]
  exact Bool.false_ne_true

theorem block_cursor_accepts_iff (input : List (BlockLetter p)) (e : RecordedRule p)
    (i : Fin (blockTail p e).length) :
    input ∈ (blockControlDFA p).acceptsFrom (blockWithin p e i) ↔
      ∃ rest, input = (blockTail p e).drop i.val ++ rest ∧
        rest ∈ (blockControlDFA p).acceptsFrom (blockAt p e.val.nextState) := by
  induction input generalizing i with
  | nil =>
    constructor
    · intro invalid
      exact (Bool.false_ne_true invalid).elim
    · rintro ⟨rest,eq,_⟩
      rw [List.drop_eq_getElem_cons i.isLt,List.cons_append] at eq
      cases eq
  | cons letter input ih =>
    have suffixEq : (blockTail p e).drop i.val =
        (blockTail p e).get i :: (blockTail p e).drop (i.val+1) :=
      List.drop_eq_getElem_cons i.isLt
    constructor
    · intro accepts
      by_cases exactLetter : letter = (blockTail p e).get i
      · by_cases more : i.val+1 < (blockTail p e).length
        · have remaining : input ∈ (blockControlDFA p).acceptsFrom (blockWithin p e ⟨i.val+1,more⟩) := by
            change (blockControlDFA p).evalFrom (blockControlStep p (blockWithin p e i) letter) input ∈
              (blockControlDFA p).accept at accepts
            simpa only [blockControlStep,if_pos exactLetter,dif_pos more] using accepts
          obtain ⟨rest,eq,good⟩ := (ih ⟨i.val+1,more⟩).mp remaining
          exact ⟨rest,by rw [suffixEq,List.cons_append,← eq,exactLetter],good⟩
        · have length : i.val+1 = (blockTail p e).length := by omega
          refine ⟨input,by rw [suffixEq,length,List.drop_length,List.singleton_append,exactLetter],?_⟩
          change (blockControlDFA p).evalFrom (blockControlStep p (blockWithin p e i) letter) input ∈
            (blockControlDFA p).accept at accepts
          simpa only [blockControlStep,if_pos exactLetter,dif_neg more] using accepts
      · have impossible : input ∈ (blockControlDFA p).acceptsFrom (blockDead p) := by
          change (blockControlDFA p).evalFrom (blockControlStep p (blockWithin p e i) letter) input ∈
            (blockControlDFA p).accept at accepts
          simpa only [blockControlStep,if_neg exactLetter] using accepts
        exact (block_dead_rejects p input impossible).elim
    · rintro ⟨rest,eq,good⟩
      rw [suffixEq,List.cons_append] at eq
      obtain ⟨exactLetter,tailEq⟩ := List.cons.inj eq
      change (blockControlDFA p).evalFrom (blockControlStep p (blockWithin p e i) letter) input ∈
        (blockControlDFA p).accept
      by_cases more : i.val+1 < (blockTail p e).length
      · simp only [blockControlStep,if_pos exactLetter,dif_pos more]
        exact (ih ⟨i.val+1,more⟩).mpr ⟨rest,tailEq,good⟩
      · have length : i.val+1 = (blockTail p e).length := by omega
        rw [length,List.drop_length,List.nil_append] at tailEq
        rw [blockControlStep,if_pos exactLetter,dif_neg more,tailEq]
        exact good

theorem linked_blocks_accept {start finish : Q} {records : List (RecordedRule p)}
    (linked : LinkedBlocks p start records finish) :
    recordedBlocks p records ∈ (blockControlDFA p).acceptsFrom (blockAt p start) := by
  induction linked with
  | nil => rfl
  | cons e linked _ ih =>
    change (blockControlDFA p).evalFrom
      (blockControlStep p (blockAt p _) (.opening (.inr e))) (blockTail p e ++ recordedBlocks p _) ∈
      (blockControlDFA p).accept
    simp only [blockControlStep,if_pos linked]
    exact (block_cursor_accepts_iff p _ e (firstBlockCursor p e)).mpr ⟨_,rfl,ih⟩

theorem accepted_blocks_linked (start : Q) (word : List (BlockLetter p))
    (accepts : word ∈ (blockControlDFA p).acceptsFrom (blockAt p start)) :
    ∃ records finish, LinkedBlocks p start records finish ∧ word = recordedBlocks p records := by
  have bySize (budget : ℕ) : ∀ (start : Q) (word : List (BlockLetter p)), word.length ≤ budget →
      word ∈ (blockControlDFA p).acceptsFrom (blockAt p start) →
        ∃ records finish, LinkedBlocks p start records finish ∧ word = recordedBlocks p records := by
    induction budget using Nat.strong_induction_on with
    | h budget smaller =>
      intro start word bound accepted
      cases word with
      | nil => exact ⟨[],start,.nil _,rfl⟩
      | cons head tail =>
        change (blockControlDFA p).evalFrom (blockControlStep p (blockAt p start) head) tail ∈
          (blockControlDFA p).accept at accepted
        cases head with
        | closing color => exact (block_dead_rejects p tail accepted).elim
        | opening color =>
          cases color with
          | inl realStackSymbol => exact (block_dead_rejects p tail accepted).elim
          | inr e =>
            by_cases linked : start = e.val.sourceState
            · have remaining : tail ∈ (blockControlDFA p).acceptsFrom (blockWithin p e (firstBlockCursor p e)) := by
                simpa only [blockControlStep,if_pos linked] using accepted
              obtain ⟨rest,rfl,valid⟩ := (block_cursor_accepts_iff p _ e (firstBlockCursor p e)).mp remaining
              simp only [List.drop_zero,List.length_cons,List.length_append] at bound
              obtain ⟨records,finish,path,rfl⟩ := smaller rest.length (by omega) e.val.nextState rest le_rfl valid
              exact ⟨e :: records,finish,.cons e linked path,rfl⟩
            · have impossible : tail ∈ (blockControlDFA p).acceptsFrom (blockDead p) := by
                simpa only [blockControlStep,if_neg linked] using accepted
              exact (block_dead_rejects p tail impossible).elim
  exact bySize word.length start word le_rfl accepts

/-- Math Workspace anchor: h-dff6850bb73e9be2 (accepted_stack_codes_iff). -/
theorem accepted_stack_codes_iff (word : List (BlockLetter p)) :
    word ∈ (blockControlDFA p).accepts ↔
      ∃ records finish, LinkedBlocks p p.initial records finish ∧ word = recordedStackCode p records := by
  cases word with
  | nil =>
    constructor
    · intro bad
      exact (Bool.false_ne_true bad).elim
    · rintro ⟨records,finish,_,eq⟩
      cases eq
  | cons letter rest =>
    constructor
    · intro accepts
      change (blockControlDFA p).evalFrom (blockControlStep p (blockInitial p) letter) rest ∈
        (blockControlDFA p).accept at accepts
      by_cases opening : letter = .opening (.inl p.initialSymbol)
      · have valid : rest ∈ (blockControlDFA p).acceptsFrom (blockAt p p.initial) := by
          simpa only [blockControlStep,if_pos opening] using accepts
        obtain ⟨records,finish,linked,rfl⟩ := accepted_blocks_linked p p.initial rest valid
        exact ⟨records,finish,linked,congrArg (fun b => b :: recordedBlocks p records) opening⟩
      · have reject : rest ∈ (blockControlDFA p).acceptsFrom (blockDead p) := by
          simpa only [blockControlStep,if_neg opening] using accepts
        exact (block_dead_rejects p rest reject).elim
    · rintro ⟨records,finish,path,eq⟩
      have split : letter = .opening (.inl p.initialSymbol) ∧ rest = recordedBlocks p records := List.cons.inj eq
      obtain ⟨rfl,rfl⟩ := split
      have accepts := linked_blocks_accept p path
      change (blockControlDFA p).evalFrom
        (blockControlStep p (blockInitial p) (.opening (.inl p.initialSymbol))) (recordedBlocks p records) ∈
        (blockControlDFA p).accept
      simpa only [blockControlStep,if_pos rfl] using accepts

omit [DecidableEq Γ] [DecidableEq Q] [DecidableEq T] in
theorem block_control_finite [Finite Q] : Finite (BlockControlState p) := by
  classical
  letI : Fintype Q := Fintype.ofFinite _
  infer_instance

theorem block_control_regular [Finite Q] : (blockControlDFA p).accepts.IsRegular := by
  letI : Finite (BlockControlState p) := block_control_finite p
  exact ⟨_,Fintype.ofFinite _,blockControlDFA p,rfl⟩

end MathLibrary.MathematicalComputerScience.ContextFree
