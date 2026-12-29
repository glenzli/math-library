import MathLibrary.MathematicalComputerScience.CYKBacktracking

/-!
# Concrete interval tables and the empty-word boundary

The examples use false for a and true for b. Nonterminal numbers are the
indices printed in the table; each row lists all cells of a fixed length.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

abbrev abaGrammar : ContextFreeGrammar Bool where
  NT := Fin 4
  initial := 0
  rules := {⟨0,[.nonterminal 1,.nonterminal 2]⟩, ⟨0,[.nonterminal 2,.nonterminal 1]⟩,
    ⟨0,[.nonterminal 1,.nonterminal 3]⟩, ⟨1,[.terminal false]⟩,
    ⟨2,[.terminal true]⟩, ⟨3,[.nonterminal 2,.nonterminal 1]⟩}

abbrev baabaGrammar : ContextFreeGrammar Bool where
  NT := Fin 4
  initial := 0
  rules := {⟨0,[.nonterminal 1,.nonterminal 2]⟩, ⟨0,[.nonterminal 2,.nonterminal 3]⟩,
    ⟨1,[.nonterminal 2,.nonterminal 1]⟩, ⟨1,[.terminal false]⟩,
    ⟨2,[.nonterminal 3,.nonterminal 3]⟩, ⟨2,[.terminal true]⟩,
    ⟨3,[.nonterminal 1,.nonterminal 2]⟩, ⟨3,[.terminal false]⟩}

def chartRows (g : ContextFreeGrammar Bool) [Fintype g.NT] [DecidableEq g.NT]
    (symbols : List g.NT) (word : List Bool) : List (List (List g.NT)) :=
  (List.range word.length).map (fun d => (List.range (word.length-d)).map (fun i =>
    symbols.filter (cykFill word word.length i (d+1))))

theorem aba_grammar_normal : InChomskyNormalForm abaGrammar := by
  constructor
  · unfold FreshStart
    decide
  · decide

theorem baaba_grammar_normal : InChomskyNormalForm baabaGrammar := by
  constructor
  · unfold FreshStart
    decide
  · decide

/-- Math Workspace anchor: h-81b3afe3c491be9f (aba chart). -/
theorem aba_chart :
    chartRows abaGrammar [0,1,2,3] [false,true,false] =
      [[[1],[2],[1]], [[0],[0,3]], [[0]]] := by decide

def abaWitness : ParseTree abaGrammar (.nonterminal 0) :=
  binaryTree (g := abaGrammar) (a := 0) (b := 1) (c := 3) (by decide)
    (lexicalTree (g := abaGrammar) (a := 1) (letter := false) (by decide))
    (binaryTree (g := abaGrammar) (a := 3) (b := 2) (c := 1) (by decide)
      (lexicalTree (g := abaGrammar) (a := 2) (letter := true) (by decide))
      (lexicalTree (g := abaGrammar) (a := 1) (letter := false) (by decide)))

/-- Math Workspace anchor: h-81b3afe3c491be9f (aba witness exact). -/
theorem aba_witness_exact :
    abaWitness.yield = [false,true,false] ∧
    abaWitness.rules = [binaryProduction abaGrammar 0 1 3, lexicalProduction abaGrammar 1 false,
      binaryProduction abaGrammar 3 2 1, lexicalProduction abaGrammar 2 true, lexicalProduction abaGrammar 1 false] :=
  ⟨rfl,rfl⟩

/-- Math Workspace anchor: h-c8d3eaaf8ec6838f (baaba chart). -/
theorem baaba_chart :
    chartRows baabaGrammar [0,1,2,3] [true,false,false,true,false] =
      [[[2],[1,3],[1,3],[2],[1,3]],
        [[0,1],[2],[0,3],[0,1]],
        [[],[2],[2]],
        [[],[0,1,3]],
        [[0,1,3]]] := by decide

def baabaWitness : ParseTree baabaGrammar (.nonterminal 0) :=
  binaryTree (g := baabaGrammar) (a := 0) (b := 1) (c := 2) (by decide)
    (binaryTree (g := baabaGrammar) (a := 1) (b := 2) (c := 1) (by decide)
      (lexicalTree (g := baabaGrammar) (a := 2) (letter := true) (by decide))
      (lexicalTree (g := baabaGrammar) (a := 1) (letter := false) (by decide)))
    (binaryTree (g := baabaGrammar) (a := 2) (b := 3) (c := 3) (by decide)
      (binaryTree (g := baabaGrammar) (a := 3) (b := 1) (c := 2) (by decide)
        (lexicalTree (g := baabaGrammar) (a := 1) (letter := false) (by decide))
        (lexicalTree (g := baabaGrammar) (a := 2) (letter := true) (by decide)))
      (lexicalTree (g := baabaGrammar) (a := 3) (letter := false) (by decide)))

/-- Math Workspace anchor: h-c8d3eaaf8ec6838f (baaba witness exact). -/
theorem baaba_witness_exact :
    baabaWitness.yield = [true,false,false,true,false] ∧
    baabaWitness.rules = [binaryProduction baabaGrammar 0 1 2, binaryProduction baabaGrammar 1 2 1,
      lexicalProduction baabaGrammar 2 true, lexicalProduction baabaGrammar 1 false,
      binaryProduction baabaGrammar 2 3 3, binaryProduction baabaGrammar 3 1 2,
      lexicalProduction baabaGrammar 1 false, lexicalProduction baabaGrammar 2 true,
      lexicalProduction baabaGrammar 3 false] :=
  ⟨rfl,rfl⟩

def baabaRootPointer : CellBackpointer baabaGrammar [true,false,false,true,false] 0 5 0 :=
  .binary 2 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)

def baabaRightPointer : CellBackpointer baabaGrammar [true,false,false,true,false] 2 3 2 :=
  .binary 2 3 3 (by decide) (by decide) (by decide) (by decide) (by decide)

def abaRootPointer : CellBackpointer abaGrammar [false,true,false] 0 3 0 :=
  .binary 1 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)

abbrev nullableABGrammar : ContextFreeGrammar Bool where
  NT := Fin 3
  initial := 0
  rules := {⟨0,[]⟩, ⟨0,[.nonterminal 1,.nonterminal 2]⟩,
    ⟨1,[.terminal false]⟩, ⟨2,[.terminal true]⟩}

abbrev invalidNullableGrammar : ContextFreeGrammar Bool where
  NT := Fin 3
  initial := 0
  rules := {⟨0,[]⟩, ⟨0,[.nonterminal 1,.nonterminal 0]⟩, ⟨1,[.terminal false]⟩}

theorem nullableAB_grammar_normal : InChomskyNormalForm nullableABGrammar := by
  constructor
  · unfold FreshStart
    decide
  · decide

/-- Math Workspace anchor: h-99fb4d23f08160e5 (nullableAB five membership checks). -/
theorem nullableAB_five_membership_checks :
    ([[],[false],[true],[false,true],[true,false]].map (cykRecognizes nullableABGrammar)) =
      [true,false,false,true,false] := by decide

theorem invalid_nullable_grammar_not_CNF : ¬ InChomskyNormalForm invalidNullableGrammar := by
  intro normal
  have invalid := normal.fresh (binaryProduction invalidNullableGrammar 0 1 0) (by decide)
  exact invalid (by decide)

/-- Math Workspace anchor: h-99fb4d23f08160e5 (invalid nullable chart misses a). -/
theorem invalid_nullable_chart_misses_a :
    cykRecognizes invalidNullableGrammar [false] = false ∧ [false] ∈ invalidNullableGrammar.language := by
  refine ⟨by decide, (language_iff_parse_tree [false]).mpr ?_⟩
  exact ⟨binaryTree (g := invalidNullableGrammar) (a := 0) (b := 1) (c := 0) (by decide)
    (lexicalTree (g := invalidNullableGrammar) (a := 1) (letter := false) (by decide))
    (emptyTree (g := invalidNullableGrammar) (a := 0) (by decide)),rfl⟩

end MathLibrary.MathematicalComputerScience.ContextFree
