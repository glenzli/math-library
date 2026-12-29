import Mathlib.Computability.ContextFreeGrammar

/-!
# Ordered derivation trees for Mathlib context-free grammars

The child forest has exactly the symbols of the chosen production's right
side. Its terminal yield distinguishes an empty production from an
unexpanded nonterminal. Reversing a rewrite folds the affected segment
of a complete forest back under a single new node.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u}

abbrev SententialSymbol (g : ContextFreeGrammar T) := Symbol T g.NT

mutual
  inductive ParseTree (g : ContextFreeGrammar T) : SententialSymbol g → Type u
    | terminal (letter : T) : ParseTree g (.terminal letter)
    | production (input : g.NT) (output : List (SententialSymbol g))
        (present : (⟨input, output⟩ : ContextFreeRule T g.NT) ∈ g.rules)
        (children : ParseForest g output) : ParseTree g (.nonterminal input)

  inductive ParseForest (g : ContextFreeGrammar T) : List (SententialSymbol g) → Type u
    | nil : ParseForest g []
    | cons {symbol : SententialSymbol g} {rest : List (SententialSymbol g)}
        (tree : ParseTree g symbol) (trees : ParseForest g rest) : ParseForest g (symbol :: rest)
end

variable {g : ContextFreeGrammar T}

mutual
  def ParseTree.yield : {symbol : SententialSymbol g} → ParseTree g symbol → List T
    | _, .terminal a => [a]
    | _, .production _ _ _ f => f.yield

  def ParseForest.yield : {symbols : List (SententialSymbol g)} → ParseForest g symbols → List T
    | _, .nil => []
    | _, .cons t ts => t.yield ++ ts.yield
end

mutual
  def ParseTree.rules : {symbol : SententialSymbol g} → ParseTree g symbol → List (ContextFreeRule T g.NT)
    | _, .terminal _ => []
    | _, .production a rhs _ f => ⟨a, rhs⟩ :: f.rules

  def ParseForest.rules : {symbols : List (SententialSymbol g)} →
      ParseForest g symbols → List (ContextFreeRule T g.NT)
    | _, .nil => []
    | _, .cons t ts => t.rules ++ ts.rules
end

def ParseForest.terminals (g : ContextFreeGrammar T) :
    (word : List T) → ParseForest g (word.map Symbol.terminal)
  | [] => .nil
  | a :: rest => .cons (.terminal a) (terminals g rest)

@[simp] theorem ParseForest.terminals_yield (word : List T) :
    (ParseForest.terminals g word).yield = word := by
  induction word with
  | nil => rfl
  | cons a rest ih => exact congrArg (List.cons a) ih

def ParseForest.append : {xs ys : List (SententialSymbol g)} →
    ParseForest g xs → ParseForest g ys → ParseForest g (xs ++ ys)
  | _, _, .nil, right => right
  | _, _, .cons head tail, right => .cons head (tail.append right)

def ParseForest.split : {xs ys : List (SententialSymbol g)} →
    ParseForest g (xs ++ ys) → ParseForest g xs × ParseForest g ys
  | [], _, trees => (.nil, trees)
  | _ :: _, _, .cons head tail =>
    let halves := tail.split
    (.cons head halves.1, halves.2)

@[simp] theorem ParseForest.split_append {xs ys : List (SententialSymbol g)}
    (left : ParseForest g xs) (right : ParseForest g ys) :
    (left.append right).split = (left, right) := by
  cases left with
  | nil => rfl
  | cons head tail =>
    change (ParseForest.cons head (tail.append right).split.1, (tail.append right).split.2) =
      (ParseForest.cons head tail, right)
    rw [ParseForest.split_append tail right]

@[simp] theorem ParseForest.append_split {xs ys : List (SententialSymbol g)}
    (trees : ParseForest g (xs ++ ys)) : trees.split.1.append trees.split.2 = trees := by
  induction xs with
  | nil => rfl
  | cons first rest ih =>
    cases trees with
    | cons head tail =>
      change ParseForest.cons head (tail.split.1.append tail.split.2) = ParseForest.cons head tail
      rw [ih]

@[simp] theorem ParseForest.append_yield {xs ys : List (SententialSymbol g)}
    (left : ParseForest g xs) (right : ParseForest g ys) :
    (left.append right).yield = left.yield ++ right.yield := by
  cases left with
  | nil => rfl
  | cons head tail =>
    change head.yield ++ (tail.append right).yield = (head.yield ++ tail.yield) ++ right.yield
    rw [ParseForest.append_yield tail right, List.append_assoc]

@[simp] theorem ParseForest.append_rules {xs ys : List (SententialSymbol g)}
    (left : ParseForest g xs) (right : ParseForest g ys) :
    (left.append right).rules = left.rules ++ right.rules := by
  cases left with
  | nil => rfl
  | cons head tail =>
    change head.rules ++ (tail.append right).rules = (head.rules ++ tail.rules) ++ right.rules
    rw [ParseForest.append_rules tail right, List.append_assoc]

mutual
  theorem ParseTree.derives {symbol : SententialSymbol g} (tree : ParseTree g symbol) :
      g.Derives [symbol] (tree.yield.map Symbol.terminal) := by
    cases tree with
    | terminal letter => exact .refl _
    | production input output present children =>
      have step : g.Produces [.nonterminal input] output :=
        ⟨⟨input, output⟩, present, ContextFreeRule.Rewrites.input_output⟩
      exact step.trans_derives children.derives

  theorem ParseForest.derives {symbols : List (SententialSymbol g)} (trees : ParseForest g symbols) :
      g.Derives symbols (trees.yield.map Symbol.terminal) := by
    cases trees with
    | nil => exact .refl _
    | @cons first rest head tail =>
      have combined := (head.derives.append_right rest).trans
        (tail.derives.append_left (head.yield.map Symbol.terminal))
      simpa only [ParseForest.yield, List.map_append, List.singleton_append] using combined
end

end MathLibrary.MathematicalComputerScience.ContextFree

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

theorem ParseForest.fold_production {u v : List (SententialSymbol g)} (step : g.Produces u v)
    (trees : ParseForest g v) : ∃ before : ParseForest g u, before.yield = trees.yield := by
  obtain ⟨⟨input, output⟩, present, replaces⟩ := step
  obtain ⟨prefixWord, suffixWord, rfl, rfl⟩ := replaces.exists_parts
  let cut := trees.split (xs := prefixWord ++ output) (ys := suffixWord)
  let left := cut.1.split (xs := prefixWord) (ys := output)
  let newTree : ParseTree g (.nonterminal input) := .production input output present left.2
  let before := (left.1.append (.cons newTree .nil)).append cut.2
  refine ⟨before, ?_⟩
  have sameLeft := congrArg ParseForest.yield (ParseForest.append_split cut.1)
  have sameAll := congrArg ParseForest.yield (ParseForest.append_split trees)
  change (left.1.append left.2).yield = cut.1.yield at sameLeft
  change (cut.1.append cut.2).yield = trees.yield at sameAll
  rw [ParseForest.append_yield] at sameLeft sameAll
  change ((left.1.append (.cons newTree .nil)).append cut.2).yield = trees.yield
  rw [ParseForest.append_yield, ParseForest.append_yield]
  change (left.1.yield ++ (left.2.yield ++ [])) ++ cut.2.yield = trees.yield
  rw [List.append_nil, sameLeft, sameAll]

/-- Math Workspace anchor: h-f64b7471e352b3de (Complete forest and its ordered terminal yield). -/
theorem derives_iff_parse_forest (form : List (SententialSymbol g)) (word : List T) :
    g.Derives form (word.map Symbol.terminal) ↔ ∃ f : ParseForest g form, f.yield = word := by
  constructor
  · intro path
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨ParseForest.terminals g word, ParseForest.terminals_yield word⟩
    | head step _ ih =>
      obtain ⟨after, reads⟩ := ih
      obtain ⟨before, yields⟩ := ParseForest.fold_production step after
      exact ⟨before, yields.trans reads⟩
  · rintro ⟨f, rfl⟩
    exact f.derives

/-- Math Workspace anchor: h-01047f9ab83aff26 (derives iff parse tree). -/
theorem derives_iff_parse_tree (a : g.NT) (word : List T) :
    g.Derives [.nonterminal a] (word.map Symbol.terminal) ↔
      ∃ t : ParseTree g (.nonterminal a), t.yield = word := by
  rw [derives_iff_parse_forest]
  constructor
  · rintro ⟨f, reads⟩
    cases f with
    | cons head tail =>
      cases tail
      exact ⟨head, (List.append_nil _).symm.trans reads⟩
  · rintro ⟨t, rfl⟩
    exact ⟨.cons t .nil, List.append_nil _⟩

theorem language_iff_parse_tree (word : List T) :
    word ∈ g.language ↔ ∃ t : ParseTree g (.nonterminal g.initial), t.yield = word :=
  derives_iff_parse_tree g.initial word

def Unambiguous (g : ContextFreeGrammar T) : Prop :=
  ∀ u v : ParseTree g (.nonterminal g.initial), u.yield = v.yield → u = v

/-- Math Workspace anchor: h-302f13214f7c33d9 (ambiguous iff distinct parse trees). -/
theorem ambiguous_iff_distinct_parse_trees :
    ¬ Unambiguous g ↔
      ∃ (u v : ParseTree g (.nonterminal g.initial)), u.yield = v.yield ∧ u ≠ v := by
  classical
  unfold Unambiguous
  push Not
  rfl

end MathLibrary.MathematicalComputerScience.ContextFree
