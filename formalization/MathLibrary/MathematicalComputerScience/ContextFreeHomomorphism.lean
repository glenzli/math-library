import MathLibrary.MathematicalComputerScience.ContextFreeDerivationTrees
import Mathlib.Data.Finset.Image

/-!
# Homomorphic images of context-free grammars

A terminal can be replaced by any fixed word, including the empty word.
The new rule substitutes only terminal children. For the reverse inclusion,
each such group of new terminal children is restored to the corresponding
old terminal, while child nonterminals keep their identical order.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u v
variable {T : Type u} {U : Type v} {g : ContextFreeGrammar T}

def homoSymbol (g : ContextFreeGrammar T) (m : T → List U) :
    SententialSymbol g → List (Symbol U g.NT)
  | .terminal symbol => (m symbol).map Symbol.terminal
  | .nonterminal a => [.nonterminal a]

def homoRule (g : ContextFreeGrammar T) (m : T → List U) (r : ContextFreeRule T g.NT) :
    ContextFreeRule U g.NT := ⟨r.input,r.output.flatMap (homoSymbol g m)⟩

variable [DecidableEq U] [DecidableEq g.NT]

def homomorphicGrammar (g : ContextFreeGrammar T) [DecidableEq g.NT] (m : T → List U) : ContextFreeGrammar U where
  NT := g.NT
  initial := g.initial
  rules := g.rules.image (homoRule g m)

theorem homomorphic_lifts_derives (m : T → List U)
    {source target : List (SententialSymbol g)} (derives : g.Derives source target) :
    (homomorphicGrammar g m).Derives (source.flatMap (homoSymbol g m)) (target.flatMap (homoSymbol g m)) := by
  induction derives with
  | refl => exact .refl _
  | tail _ last ih =>
    obtain ⟨r,present,rewrites⟩ := last
    obtain ⟨left,right,rfl,rfl⟩ := rewrites.exists_parts
    have one : (homomorphicGrammar g m).Produces [.nonterminal r.input] (r.output.flatMap (homoSymbol g m)) :=
      ⟨homoRule g m r,by
        change homoRule g m r ∈ g.rules.image (homoRule g m)
        exact Finset.mem_image.mpr ⟨r,present,rfl⟩,ContextFreeRule.Rewrites.input_output⟩
    apply ih.trans
    simpa only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,homoSymbol]
      using ((one.single).append_right (right.flatMap (homoSymbol g m))).append_left (left.flatMap (homoSymbol g m))

omit [DecidableEq U] [DecidableEq g.NT] in
theorem homo_symbols_terminal_word (m : T → List U) (word : List T) :
    (word.map Symbol.terminal).flatMap (homoSymbol g m) = (word.flatMap m).map Symbol.terminal := by
  induction word with
  | nil => rfl
  | cons head rest ih =>
    rw [List.map_cons,List.flatMap_cons,homoSymbol,ih,List.flatMap_cons,List.map_append]

omit [DecidableEq U] in
private theorem hom_tail_one {h : ContextFreeGrammar U} {symbol : SententialSymbol h} (f : ParseForest h [symbol]) :
    ∃ t, f = .cons t .nil := by
  cases f with
  | cons t rest => cases rest; exact ⟨t,rfl⟩

omit [DecidableEq U] in
private theorem hom_terminal_forest_yield {h : ContextFreeGrammar U} (letters : List U)
    (f : ParseForest h (letters.map Symbol.terminal)) : f.yield = letters := by
  induction letters with
  | nil => cases f; rfl
  | cons letter rest ih =>
    cases f with
    | cons first tail =>
      cases first
      exact congrArg (List.cons letter) (ih tail)

private theorem hom_expand_back_forest (m : T → List U) (rhs : List (SententialSymbol g))
    (forest : ParseForest (homomorphicGrammar g m) (rhs.flatMap (homoSymbol g m)))
    (restore : ∀ {a : g.NT} (t : ParseTree (homomorphicGrammar g m) (.nonterminal a)),
      t.rules.length ≤ forest.rules.length →
      ∃ old : ParseTree g (.nonterminal a), old.yield.flatMap m = t.yield) :
    ∃ old : ParseForest g rhs, old.yield.flatMap m = forest.yield := by
  induction rhs with
  | nil =>
    have empty : forest = .nil := by cases forest; rfl
    rw [empty]
    exact ⟨.nil,rfl⟩
  | cons symbol rest ih =>
    let first : ParseForest (homomorphicGrammar g m) (homoSymbol g m symbol) :=
      (ParseForest.split (g := homomorphicGrammar g m) (xs := homoSymbol g m symbol)
        (ys := rest.flatMap (homoSymbol g m)) forest).1
    let tail : ParseForest (homomorphicGrammar g m) (rest.flatMap (homoSymbol g m)) :=
      (ParseForest.split (g := homomorphicGrammar g m) (xs := homoSymbol g m symbol)
        (ys := rest.flatMap (homoSymbol g m)) forest).2
    have merged : first.append tail = forest := ParseForest.append_split forest
    have size : forest.rules.length = first.rules.length + tail.rules.length := by
      calc
        _ = (first.append tail).rules.length := congrArg (fun f => (ParseForest.rules (g := homomorphicGrammar g m) f).length) merged.symm
        _ = _ := by rw [ParseForest.append_rules,List.length_append]
    obtain ⟨oldTail,tailReads⟩ := ih tail (fun child bound =>
      restore child (bound.trans (by rw [size]; exact Nat.le_add_left _ _)))
    have rendered : forest.yield = first.yield ++ tail.yield := by
      calc
        _ = (first.append tail).yield := congrArg ParseForest.yield merged.symm
        _ = _ := ParseForest.append_yield first tail
    cases symbol with
    | terminal a =>
      have firstReads := hom_terminal_forest_yield (m a) first
      refine ⟨.cons (.terminal a) oldTail,?_⟩
      rw [rendered]
      change m a ++ oldTail.yield.flatMap m = first.yield ++ tail.yield
      exact congrArg₂ List.append firstReads.symm tailReads
    | nonterminal a =>
      obtain ⟨head,one⟩ := hom_tail_one first
      have small : head.rules.length ≤ forest.rules.length := by
        rw [size,one]
        simp only [ParseForest.rules,List.append_nil]
        exact Nat.le_add_right _ _
      obtain ⟨oldHead,headReads⟩ := restore head small
      refine ⟨.cons oldHead oldTail,?_⟩
      change (oldHead.yield ++ oldTail.yield).flatMap m = forest.yield
      rw [List.flatMap_append,headReads,tailReads,rendered]
      have firstEq : first.yield = head.yield := by
        calc
          _ = (ParseForest.cons head .nil).yield := congrArg ParseForest.yield one
          _ = _ := List.append_nil _
      exact congrArg (· ++ tail.yield) firstEq.symm

theorem homomorphic_tree_restores (m : T → List U) {a : g.NT}
    (tree : ParseTree (homomorphicGrammar g m) (.nonterminal a)) :
    ∃ old : ParseTree g (.nonterminal a), old.yield.flatMap m = tree.yield := by
  have bySize (budget : ℕ) : ∀ {a : g.NT} (t : ParseTree (homomorphicGrammar g m) (.nonterminal a)),
      t.rules.length ≤ budget → ∃ old : ParseTree g (.nonterminal a), old.yield.flatMap m = t.yield := by
    induction budget using Nat.strong_induction_on with
    | h budget ih =>
      intro a t size
      cases t with
      | production _ rhs present children =>
        obtain ⟨rule,member,same⟩ := Finset.mem_image.mp
          (show (⟨a,rhs⟩ : ContextFreeRule U g.NT) ∈ g.rules.image (homoRule g m) from present)
        have root : rule.input = a := congrArg ContextFreeRule.input same
        have outputs : rule.output.flatMap (homoSymbol g m) = rhs := congrArg ContextFreeRule.output same
        subst rhs
        subst a
        change children.rules.length + 1 ≤ budget at size
        obtain ⟨old,reads⟩ := hom_expand_back_forest m rule.output children (fun child bound =>
          ih child.rules.length (lt_of_le_of_lt bound (Nat.lt_of_succ_le size)) child le_rfl)
        exact ⟨.production _ _ member old,reads⟩
  exact bySize tree.rules.length tree le_rfl

/-- Math Workspace anchor: h-46c65be1bf18f758 (homomorphic_language). -/
theorem homomorphic_language (m : T → List U) :
    ((homomorphicGrammar g m).language : Set (List U)) = (fun w => w.flatMap m) '' (g.language : Set (List T)) := by
  ext word
  constructor
  · intro present
    obtain ⟨tree,reads⟩ := (language_iff_parse_tree _).mp present
    obtain ⟨old,homReads⟩ := homomorphic_tree_restores m tree
    exact ⟨old.yield,(language_iff_parse_tree _).mpr ⟨old,rfl⟩,homReads.trans reads⟩
  · rintro ⟨old,belongs,rfl⟩
    have mapped := homomorphic_lifts_derives m ((g.mem_language_iff old).mp belongs)
    exact Eq.mp (congrArg ((homomorphicGrammar g m).Derives [.nonterminal g.initial])
      (homo_symbols_terminal_word (g := g) m old)) mapped

end MathLibrary.MathematicalComputerScience.ContextFree
