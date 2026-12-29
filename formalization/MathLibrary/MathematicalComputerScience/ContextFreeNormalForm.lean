import MathLibrary.MathematicalComputerScience.ContextFreeDerivationTrees

/-!
# Chomsky normal form and its complete trees

The grammar is Mathlib's grammar. The normal form is a property of its
actual productions, with an optional empty rule only for the fresh
initial symbol. This gives precise inversion at the root of a parse.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

/-- Math Workspace anchor: h-7ee27a6b7df5fea3 (IsEmptyProduction). -/
def IsEmptyProduction (r : ContextFreeRule T g.NT) : Prop := r.output = []

/-- Math Workspace anchor: h-7ee27a6b7df5fea3 (IsUnitProduction). -/
def IsUnitProduction (r : ContextFreeRule T g.NT) : Prop := ∃ b, r.output = [.nonterminal b]

def FreshStart (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, Symbol.nonterminal g.initial ∉ r.output

def OnlyInitialEmpty (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, r.output = [] → r.input = g.initial

/-- Math Workspace anchor: h-e21dd692e9912aa8 (InChomskyNormalForm). -/
structure InChomskyNormalForm (g : ContextFreeGrammar T) : Prop where
  fresh : FreshStart g
  shapes : ∀ r ∈ g.rules, (r.input = g.initial ∧ r.output = []) ∨
    (∃ a : T, r.output = [.terminal a]) ∨
    (∃ b c : g.NT, r.output = [.nonterminal b, .nonterminal c])

abbrev emptyProduction (g : ContextFreeGrammar T) (a : g.NT) : ContextFreeRule T g.NT :=
  ⟨a, []⟩

abbrev lexicalProduction (g : ContextFreeGrammar T) (a : g.NT) (letter : T) : ContextFreeRule T g.NT :=
  ⟨a, [.terminal letter]⟩

abbrev binaryProduction (g : ContextFreeGrammar T) (a b c : g.NT) : ContextFreeRule T g.NT :=
  ⟨a, [.nonterminal b, .nonterminal c]⟩

theorem InChomskyNormalForm.onlyInitialEmpty (cnf : InChomskyNormalForm g) : OnlyInitialEmpty g := by
  intro r present empty
  rcases cnf.shapes r present with ⟨initial, _⟩ | ⟨a, rhs⟩ | ⟨b,c,rhs⟩
  · exact initial
  · rw [empty] at rhs
    contradiction
  · rw [empty] at rhs
    contradiction

def emptyTree {a : g.NT} (present : emptyProduction g a ∈ g.rules) :
    ParseTree g (.nonterminal a) :=
  .production a [] present .nil

def lexicalTree {a : g.NT} {letter : T} (present : lexicalProduction g a letter ∈ g.rules) :
    ParseTree g (.nonterminal a) :=
  .production a [.terminal letter] present (.cons (.terminal letter) .nil)

def binaryTree {a b c : g.NT} (present : binaryProduction g a b c ∈ g.rules)
    (left : ParseTree g (.nonterminal b)) (right : ParseTree g (.nonterminal c)) :
    ParseTree g (.nonterminal a) :=
  .production a [.nonterminal b, .nonterminal c] present (.cons left (.cons right .nil))

@[simp] theorem emptyTree_yield {a : g.NT} (present : emptyProduction g a ∈ g.rules) :
    (emptyTree present).yield = [] := rfl

@[simp] theorem lexicalTree_yield {a : g.NT} {letter : T} (present : lexicalProduction g a letter ∈ g.rules) :
    (lexicalTree present).yield = [letter] := rfl

@[simp] theorem binaryTree_yield {a b c : g.NT} (present : binaryProduction g a b c ∈ g.rules)
    (left : ParseTree g (.nonterminal b)) (right : ParseTree g (.nonterminal c)) :
    (binaryTree present left right).yield = left.yield ++ right.yield := by
  change left.yield ++ (right.yield ++ []) = _
  rw [List.append_nil]

@[simp] theorem binaryTree_rules {a b c : g.NT} (present : binaryProduction g a b c ∈ g.rules)
    (left : ParseTree g (.nonterminal b)) (right : ParseTree g (.nonterminal c)) :
    (binaryTree present left right).rules = binaryProduction g a b c :: (left.rules ++ right.rules) := by
  change _ :: (left.rules ++ (right.rules ++ [])) = _
  rw [List.append_nil]

/-- Math Workspace anchor: h-e21dd692e9912aa8 (cnf tree cases). -/
theorem cnf_tree_cases (normal : InChomskyNormalForm g) {a : g.NT} (tree : ParseTree g (.nonterminal a)) :
    (a = g.initial ∧ ∃ present : emptyProduction g a ∈ g.rules, tree = emptyTree present) ∨
    (∃ (letter : T) (present : lexicalProduction g a letter ∈ g.rules), tree = lexicalTree present) ∨
    (∃ (b c : g.NT) (present : binaryProduction g a b c ∈ g.rules)
      (left : ParseTree g (.nonterminal b)) (right : ParseTree g (.nonterminal c)),
      tree = binaryTree present left right) := by
  cases tree with
  | production _ rhs present children =>
    have shape := normal.shapes ⟨a,rhs⟩ present
    rcases shape with ⟨initial, empty⟩ | ⟨letter, lexical⟩ | ⟨b,c,binary⟩
    · change rhs = [] at empty
      subst rhs
      cases children
      exact Or.inl ⟨initial, present, rfl⟩
    · change rhs = [.terminal letter] at lexical
      subst rhs
      cases children with
      | cons tree remaining =>
        cases tree
        cases remaining
        exact Or.inr (Or.inl ⟨letter, present, rfl⟩)
    · change rhs = [.nonterminal b, .nonterminal c] at binary
      subst rhs
      cases children with
      | cons left remaining =>
        cases remaining with
        | cons right rest =>
          cases rest
          exact Or.inr (Or.inr ⟨b,c,present,left,right,rfl⟩)

theorem cnf_empty_yield_only_initial (normal : InChomskyNormalForm g) {a : g.NT}
    (tree : ParseTree g (.nonterminal a)) (empty : tree.yield = []) :
    a = g.initial ∧ ∃ present : emptyProduction g a ∈ g.rules, tree = emptyTree present := by
  have bySize (size : ℕ) : ∀ {b : g.NT} (t : ParseTree g (.nonterminal b)),
      t.rules.length ≤ size → t.yield = [] →
      b = g.initial ∧ ∃ present : emptyProduction g b ∈ g.rules, t = emptyTree present := by
    induction size using Nat.strong_induction_on with
    | h size smaller =>
      intro b t bounded givesEmpty
      rcases cnf_tree_cases normal t with direct | ⟨letter,present,rfl⟩ | ⟨leftRoot,rightRoot,present,left,right,rfl⟩
      · exact direct
      · rw [lexicalTree_yield] at givesEmpty
        contradiction
      · have firstEmpty : left.yield = [] := (List.append_eq_nil_iff.mp
          ((binaryTree_yield present left right).symm.trans givesEmpty)).1
        rw [binaryTree_rules, List.length_cons, List.length_append] at bounded
        have becameInitial := (smaller left.rules.length (by omega) left le_rfl firstEmpty).1
        exact (normal.fresh _ present (by simp [becameInitial])).elim
  exact bySize tree.rules.length tree le_rfl empty

theorem cnf_child_nonempty (normal : InChomskyNormalForm g) {a b c : g.NT}
    (present : binaryProduction g a b c ∈ g.rules)
    (left : ParseTree g (.nonterminal b)) (right : ParseTree g (.nonterminal c)) :
    left.yield ≠ [] ∧ right.yield ≠ [] := by
  constructor
  · intro empty
    have root := (cnf_empty_yield_only_initial normal left empty).1
    exact normal.fresh _ present (by simp [root])
  · intro empty
    have root := (cnf_empty_yield_only_initial normal right empty).1
    exact normal.fresh _ present (by simp [root])

theorem cnf_empty_word_iff_initial_rule (normal : InChomskyNormalForm g) :
    ([] : List T) ∈ g.language ↔ emptyProduction g g.initial ∈ g.rules := by
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,empty⟩
    exact ((cnf_empty_yield_only_initial normal tree empty).2).choose
  · exact fun present => ⟨emptyTree present,rfl⟩

end MathLibrary.MathematicalComputerScience.ContextFree
