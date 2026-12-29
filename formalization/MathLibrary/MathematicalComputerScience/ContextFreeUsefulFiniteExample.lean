import MathLibrary.MathematicalComputerScience.ContextFreeUsefulLengths

/-! Exact finite words and maximum yields of the acyclic grammar in Exercise 11.3. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T} [DecidableEq T]

def finiteSentenceWords (meaning : SententialSymbol g → Finset (List T)) :
    List (SententialSymbol g) → Finset (List T)
  | [] => {[]}
  | first :: rest =>
    (meaning first).biUnion fun left => (finiteSentenceWords meaning rest).image fun right => left ++ right

theorem finiteSentenceWords_cons {meaning : SententialSymbol g → Finset (List T)}
    {first : SententialSymbol g} {rest : List (SententialSymbol g)} {word : List T} :
    word ∈ finiteSentenceWords meaning (first :: rest) ↔
      ∃ left ∈ meaning first, ∃ right ∈ finiteSentenceWords meaning rest, word = left ++ right := by
  rw [finiteSentenceWords,Finset.mem_biUnion]
  constructor
  · rintro ⟨left,inside,wordMem⟩
    obtain ⟨right,remaining,eq⟩ := Finset.mem_image.mp wordMem
    exact ⟨left,inside,right,remaining,eq.symm⟩
  · rintro ⟨left,inside,right,remaining,rfl⟩
    exact ⟨left,inside,Finset.mem_image.mpr ⟨right,remaining,rfl⟩⟩

theorem finiteSentenceWords_append {meaning : SententialSymbol g → Finset (List T)}
    (left right : List (SententialSymbol g)) {word : List T} :
    word ∈ finiteSentenceWords meaning (left ++ right) ↔
      ∃ l ∈ finiteSentenceWords meaning left, ∃ r ∈ finiteSentenceWords meaning right, word = l ++ r := by
  induction left generalizing word with
  | nil =>
    exact ⟨fun member => ⟨[],Finset.mem_singleton_self _,word,member,rfl⟩,
      fun ⟨l,lmem,r,h,eq⟩ => by obtain rfl := Finset.mem_singleton.mp lmem; exact eq.symm ▸ h⟩
  | cons first rest ih =>
    constructor
    · intro member
      obtain ⟨head,h,body,b,rfl⟩ := finiteSentenceWords_cons.mp member
      obtain ⟨l,lmem,r,rmem,rfl⟩ := ih.mp b
      exact ⟨head ++ l,finiteSentenceWords_cons.mpr ⟨head,h,l,lmem,rfl⟩,
        r,rmem,(List.append_assoc _ _ _).symm⟩
    · rintro ⟨l,lmem,r,rmem,rfl⟩
      obtain ⟨head,h,tail,t,rfl⟩ := finiteSentenceWords_cons.mp lmem
      exact finiteSentenceWords_cons.mpr ⟨head,h,tail ++ r,ih.mpr ⟨tail,t,r,rmem,rfl⟩,List.append_assoc _ _ _⟩

theorem finite_sentence_derives_subset {meaning : SententialSymbol g → Finset (List T)}
    (valid : ∀ r ∈ g.rules, finiteSentenceWords meaning r.output ⊆ meaning (.nonterminal r.input))
    {source target : List (SententialSymbol g)} (derives : g.Derives source target) :
    finiteSentenceWords meaning target ⊆ finiteSentenceWords meaning source := by
  induction derives with
  | refl => exact fun _ h => h
  | tail _ step ih =>
    obtain ⟨r,present,rewrites⟩ := step
    obtain ⟨left,right,rfl,rfl⟩ := rewrites.exists_parts
    intro word member
    obtain ⟨start,haveStart,stop,haveStop,rfl⟩ := (finiteSentenceWords_append (left ++ r.output) right).mp member
    obtain ⟨first,haveFirst,changed,haveChanged,rfl⟩ := (finiteSentenceWords_append left r.output).mp haveStart
    have single : changed ∈ finiteSentenceWords meaning [.nonterminal r.input] :=
      finiteSentenceWords_cons.mpr ⟨changed,valid r present haveChanged,[],Finset.mem_singleton_self _,
        (List.append_nil _).symm⟩
    apply ih
    exact (finiteSentenceWords_append (left ++ [.nonterminal r.input]) right).mpr
      ⟨first ++ changed,(finiteSentenceWords_append left [.nonterminal r.input]).mpr
        ⟨first,haveFirst,changed,single,rfl⟩,stop,haveStop,rfl⟩

abbrev finiteUsefulExample : ContextFreeGrammar (Fin 5) where
  NT := Fin 6
  initial := 0
  rules := {⟨0,[.nonterminal 1,.nonterminal 2]⟩,⟨0,[.terminal 1]⟩,
    ⟨1,[.nonterminal 3,.nonterminal 3]⟩,⟨1,[.terminal 0]⟩,
    ⟨2,[.nonterminal 4,.nonterminal 5]⟩,⟨3,[.terminal 2]⟩,
    ⟨4,[.terminal 3]⟩,⟨5,[.terminal 4]⟩}

def finiteUsefulWords (a : Fin 6) : Finset (List (Fin 5)) :=
  match a.val with
  | 0 => {[1],[0,3,4],[2,2,3,4]}
  | 1 => {[0],[2,2]}
  | 2 => {[3,4]}
  | 3 => {[2]}
  | 4 => {[3]}
  | _ => {[4]}

def finiteUsefulMeaning : SententialSymbol finiteUsefulExample → Finset (List (Fin 5))
  | .terminal a => {[a]}
  | .nonterminal a => finiteUsefulWords a

theorem finiteUsefulExample_interpretation :
    ∀ r ∈ finiteUsefulExample.rules,
      finiteSentenceWords finiteUsefulMeaning r.output ⊆ finiteUsefulMeaning (.nonterminal r.input) := by
  decide

theorem finiteUseful_tree_mem {a : Fin 6} (tree : ParseTree finiteUsefulExample (.nonterminal a)) :
    tree.yield ∈ finiteUsefulWords a := by
  have terminals (w : List (Fin 5)) : w ∈ finiteSentenceWords finiteUsefulMeaning (w.map Symbol.terminal) := by
    induction w with
    | nil => exact Finset.mem_singleton_self _
    | cons first rest ih =>
      exact finiteSentenceWords_cons.mpr ⟨[first],Finset.mem_singleton_self _,rest,ih,rfl⟩
  have allowed := finite_sentence_derives_subset finiteUsefulExample_interpretation tree.derives (terminals tree.yield)
  obtain ⟨left,h,right,body,eq⟩ := finiteSentenceWords_cons.mp allowed
  have rightEmpty : right = [] := Finset.mem_singleton.mp body
  simpa [eq,rightEmpty,finiteUsefulMeaning] using h

abbrev finiteUsefulA_a : ParseTree finiteUsefulExample (.nonterminal 1) :=
  lexicalTree (letter := 0) (by decide)

abbrev finiteUsefulC : ParseTree finiteUsefulExample (.nonterminal 3) := lexicalTree (letter := 2) (by decide)
abbrev finiteUsefulD : ParseTree finiteUsefulExample (.nonterminal 4) := lexicalTree (letter := 3) (by decide)
abbrev finiteUsefulE : ParseTree finiteUsefulExample (.nonterminal 5) := lexicalTree (letter := 4) (by decide)

abbrev finiteUsefulA_cc : ParseTree finiteUsefulExample (.nonterminal 1) :=
  binaryTree (by decide) finiteUsefulC finiteUsefulC

abbrev finiteUsefulB : ParseTree finiteUsefulExample (.nonterminal 2) :=
  binaryTree (by decide) finiteUsefulD finiteUsefulE

abbrev finiteUsefulS_b : ParseTree finiteUsefulExample (.nonterminal 0) :=
  lexicalTree (letter := 1) (by decide)

abbrev finiteUsefulS_ade : ParseTree finiteUsefulExample (.nonterminal 0) :=
  binaryTree (by decide) finiteUsefulA_a finiteUsefulB

abbrev finiteUsefulS_ccde : ParseTree finiteUsefulExample (.nonterminal 0) :=
  binaryTree (by decide) finiteUsefulA_cc finiteUsefulB

/-- Math Workspace anchor: h-e4448c2710b793b5 (finiteUsefulExample_language). -/
theorem finiteUsefulExample_language (word : List (Fin 5)) :
    word ∈ finiteUsefulExample.language ↔ word = [1] ∨ word = [0,3,4] ∨ word = [2,2,3,4] := by
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,rfl⟩
    simpa [finiteUsefulWords] using finiteUseful_tree_mem tree
  · rintro (rfl | rfl | rfl)
    · exact ⟨finiteUsefulS_b,rfl⟩
    · exact ⟨finiteUsefulS_ade,rfl⟩
    · exact ⟨finiteUsefulS_ccde,rfl⟩

def finiteUsefulExpectedLength (a : Fin 6) : ℕ :=
  match a.val with | 0 => 4 | 1 | 2 => 2 | _ => 1

theorem finiteUseful_example_bound (a : Fin 6) (tree : ParseTree finiteUsefulExample (.nonterminal a)) :
    tree.yield.length ≤ finiteUsefulExpectedLength a := by
  have each : ∀ a : Fin 6, ∀ w ∈ finiteUsefulWords a, w.length ≤ finiteUsefulExpectedLength a := by decide
  exact each a tree.yield (finiteUseful_tree_mem tree)

/-- Math Workspace anchor: h-e4448c2710b793b5 (finiteUseful_example_maxima). -/
theorem finiteUseful_example_maxima :
    RealizedYieldLength finiteUsefulExample 0 4 ∧ RealizedYieldLength finiteUsefulExample 1 2 ∧
      RealizedYieldLength finiteUsefulExample 2 2 ∧ RealizedYieldLength finiteUsefulExample 3 1 ∧
      RealizedYieldLength finiteUsefulExample 4 1 ∧ RealizedYieldLength finiteUsefulExample 5 1 :=
  ⟨⟨finiteUsefulS_ccde,rfl⟩,⟨finiteUsefulA_cc,rfl⟩,⟨finiteUsefulB,rfl⟩,
    ⟨finiteUsefulC,rfl⟩,⟨finiteUsefulD,rfl⟩,⟨finiteUsefulE,rfl⟩⟩

end MathLibrary.MathematicalComputerScience.ContextFree
