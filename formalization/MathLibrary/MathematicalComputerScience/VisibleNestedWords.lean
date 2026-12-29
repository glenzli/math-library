import MathLibrary.MathematicalComputerScience.VisibleWordHeights

/-! A canonical nested decomposition, recovered by a stack of open calls. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.VisiblyPushdown

universe u v w

/-- Math Workspace anchor: h-ad9a6f3f8a5dd823 (NestedWord). -/
inductive NestedWord (C : Type u) (R : Type v) (I : Type w) where
  | nil
  | internal (letter : I) (rest : NestedWord C R I)
  | wrap (call : C) (inside : NestedWord C R I) (ret : R) (rest : NestedWord C R I)

variable {C : Type u} {R : Type v} {I : Type w}

namespace NestedWord

/-- Math Workspace anchor: h-ad9a6f3f8a5dd823 (word). -/
def word : NestedWord C R I → List (Letter C R I)
  | .nil => []
  | .internal a rest => .internal a :: rest.word
  | .wrap c inside r rest => .call c :: (inside.word ++ .ret r :: rest.word)

def append : NestedWord C R I → NestedWord C R I → NestedWord C R I
  | .nil, right => right
  | .internal a rest, right => .internal a (rest.append right)
  | .wrap c inside r rest, right => .wrap c inside r (rest.append right)

@[simp] theorem append_nil (left : NestedWord C R I) : left.append .nil = left := by
  induction left <;> simp [append, *]

theorem append_assoc (left middle right : NestedWord C R I) :
    (left.append middle).append right = left.append (middle.append right) := by
  induction left <;> simp [append, *]

theorem word_append (left right : NestedWord C R I) :
    (left.append right).word = left.word ++ right.word := by
  induction left <;> simp [append,word,List.append_assoc, *]

end NestedWord

structure WordParser (C : Type u) (R : Type v) (I : Type w) where
  openCalls : List (NestedWord C R I × C)
  current : NestedWord C R I

namespace WordParser

def initial : WordParser C R I := ⟨[],.nil⟩

def step (state : WordParser C R I) : Letter C R I → Option (WordParser C R I)
  | .internal a => some ⟨state.openCalls,state.current.append (.internal a .nil)⟩
  | .call c => some ⟨(state.current,c) :: state.openCalls,.nil⟩
  | .ret r =>
    match state.openCalls with
    | [] => none
    | (outer,c) :: calls => some ⟨calls,outer.append (.wrap c state.current r .nil)⟩

abbrev run (state : WordParser C R I) (word : List (Letter C R I)) :=
  word.foldlM step state

theorem run_append (state : WordParser C R I) (left right : List (Letter C R I)) :
    state.run (left ++ right) = (state.run left >>= fun next => next.run right) :=
  List.foldlM_append

def pendingPrefix : List (NestedWord C R I × C) → List (Letter C R I)
  | [] => []
  | (outer,c) :: calls => pendingPrefix calls ++ outer.word ++ [.call c]

def history (state : WordParser C R I) : List (Letter C R I) :=
  pendingPrefix state.openCalls ++ state.current.word

private theorem step_depth (state : WordParser C R I) (letter : Letter C R I) :
    (state.step letter).map (fun next => next.openCalls.length) = heightStep state.openCalls.length letter := by
  rcases state with ⟨calls,current⟩
  cases letter with
  | call c => rfl
  | internal a => rfl
  | ret r =>
    cases calls with
    | nil => rfl
    | cons frame calls =>
      cases frame
      rfl

/-- Math Workspace anchor: h-ad9a6f3f8a5dd823 (run_depth). -/
theorem run_depth (state : WordParser C R I) (word : List (Letter C R I)) :
    (state.run word).map (fun next => next.openCalls.length) = readHeight state.openCalls.length word := by
  exact map_optional_run step heightStep (fun next => next.openCalls.length) step_depth state word

private theorem step_history {state next : WordParser C R I} {letter : Letter C R I}
    (moved : state.step letter = some next) :
    next.history = state.history ++ [letter] := by
  rcases state with ⟨calls,current⟩
  cases letter with
  | call c =>
    simp only [step,Option.some.injEq] at moved
    subst next
    simp [history,pendingPrefix,NestedWord.word]
  | internal a =>
    simp only [step,Option.some.injEq] at moved
    subst next
    simp [history,NestedWord.word_append,NestedWord.word,List.append_assoc]
  | ret r =>
    cases calls with
    | nil => simp [step] at moved
    | cons frame calls =>
      rcases frame with ⟨outer,c⟩
      simp only [step,Option.some.injEq] at moved
      subst next
      simp [history,pendingPrefix,NestedWord.word_append,NestedWord.word,List.append_assoc]

/-- Math Workspace anchor: h-ad9a6f3f8a5dd823 (run_history). -/
theorem run_history {state next : WordParser C R I} {word : List (Letter C R I)}
    (reads : state.run word = some next) :
    next.history = state.history ++ word := by
  induction word generalizing state with
  | nil =>
    change some state = some next at reads
    cases Option.some.inj reads
    simp
  | cons letter rest ih =>
    change (state.step letter >>= fun next => next.run rest) = some next at reads
    cases first : state.step letter with
    | none => simp [first] at reads
    | some intermediate =>
      have tail : intermediate.run rest = some next := by simpa [first] using reads
      rw [ih tail,step_history first,List.append_assoc]
      rfl

/-- Math Workspace anchor: h-ad9a6f3f8a5dd823 (run_nested). -/
theorem run_nested (state : WordParser C R I) (nested : NestedWord C R I) :
    state.run nested.word = some ⟨state.openCalls,state.current.append nested⟩ := by
  induction nested generalizing state with
  | nil =>
    cases state
    simp [NestedWord.word]
  | internal a rest ih =>
    change (WordParser.mk state.openCalls (state.current.append (.internal a .nil))).run rest.word = _
    rw [ih,NestedWord.append_assoc]
    rfl
  | wrap c inside r rest insideIH restIH =>
    let innerState : WordParser C R I := ⟨(state.current,c) :: state.openCalls,.nil⟩
    change innerState.run (inside.word ++ .ret r :: rest.word) = _
    rw [run_append,insideIH]
    change (WordParser.mk state.openCalls (state.current.append (.wrap c inside r .nil))).run rest.word = _
    rw [restIH,NestedWord.append_assoc]
    rfl

end WordParser

/-- Math Workspace anchor: h-ad9a6f3f8a5dd823 (nested_word_well_matched). -/
theorem nested_word_well_matched (nested : NestedWord C R I) : WellMatched nested.word := by
  apply well_matched_iff_height.mpr
  have depth := WordParser.run_depth WordParser.initial nested.word
  rw [WordParser.run_nested] at depth
  exact depth.symm

theorem well_matched_has_nesting {word : List (Letter C R I)} (balanced : WellMatched word) :
    ∃ nested : NestedWord C R I, nested.word = word := by
  have depth := WordParser.run_depth WordParser.initial word
  change (WordParser.initial.run word).map (fun next => next.openCalls.length) = readHeight 0 word at depth
  rw [well_matched_iff_height.mp balanced] at depth
  cases reads : (WordParser.initial : WordParser C R I).run word with
  | none => simp [reads] at depth
  | some state =>
    have noCalls : state.openCalls = [] :=
      List.length_eq_zero_iff.mp (Option.some.inj (by simpa only [reads,Option.map_some] using depth))
    have history := WordParser.run_history reads
    refine ⟨state.current,?_⟩
    simpa [WordParser.history,WordParser.initial,WordParser.pendingPrefix,noCalls,NestedWord.word] using history

theorem nested_word_injective : Function.Injective (NestedWord.word (C := C) (R := R) (I := I)) := by
  intro left right same
  have parsed := congrArg (WordParser.run WordParser.initial) same
  rw [WordParser.run_nested,WordParser.run_nested] at parsed
  exact congrArg WordParser.current (Option.some.inj parsed)

/-- Math Workspace anchor: h-ad9a6f3f8a5dd823 (well_matched_unique_nesting). -/
theorem well_matched_unique_nesting {word : List (Letter C R I)} :
    WellMatched word ↔ ∃! nested : NestedWord C R I, nested.word = word := by
  constructor
  · intro balanced
    obtain ⟨nested,reads⟩ := well_matched_has_nesting balanced
    exact ⟨nested,reads,fun _ eq => nested_word_injective (eq.trans reads.symm)⟩
  · rintro ⟨nested,rfl,_⟩
    exact nested_word_well_matched nested

/-- Math Workspace anchor: h-ad9a6f3f8a5dd823 (first_return_of_wrap). -/
theorem first_return_of_wrap (c : C) (inner : NestedWord C R I) (r : R) :
    readHeight 0 (.call c :: (inner.word ++ [.ret r])) = some 0 ∧
      ∀ prefixWord remainder, inner.word = prefixWord ++ remainder →
        ∃ height : ℕ, 0 < height ∧ readHeight 0 (.call c :: prefixWord) = some height := by
  have innerReads := well_matched_iff_height.mp (nested_word_well_matched inner)
  constructor
  · change readHeight 1 (inner.word ++ [.ret r]) = _
    rw [read_height_append,height_scan_raise_start innerReads 1]
    rfl
  · intro prefixWord remainder split
    have parts := innerReads
    rw [split,read_height_append] at parts
    cases prefixReads : readHeight 0 prefixWord with
    | none => simp [prefixReads] at parts
    | some h =>
      refine ⟨h+1,by omega,?_⟩
      change readHeight 1 prefixWord = _
      exact height_scan_raise_start prefixReads 1

end MathLibrary.MathematicalComputerScience.VisiblyPushdown
