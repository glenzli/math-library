import MathLibrary.MathematicalComputerScience.ContextFreeMarking
import MathLibrary.MathematicalComputerScience.ContextFreeNormalForm
import Mathlib.Data.Finset.Union

/-!
# Epsilon removal by pruning nullable positions

The output collection is a finite set of strings. Different position
choices can produce the same string, in which case the rule appears once.
An empty output is retained only at the initial symbol if it is nullable.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

inductive NullablePruning (known : Finset g.NT) :
    List (SententialSymbol g) → List (SententialSymbol g) → Prop
  | nil : NullablePruning known [] []
  | keep (s : SententialSymbol g) {original retained : List (SententialSymbol g)}
      (tail : NullablePruning known original retained) : NullablePruning known (s :: original) (s :: retained)
  | skip (a : g.NT) {original retained : List (SententialSymbol g)}
      (allowed : a ∈ known) (tail : NullablePruning known original retained) :
      NullablePruning known (.nonterminal a :: original) retained

theorem NullablePruning.sublist {known : Finset g.NT} {original retained : List (SententialSymbol g)}
    (pruned : NullablePruning known original retained) : retained.Sublist original := by
  induction pruned with
  | nil => exact .slnil
  | keep s _ ih => exact .cons_cons s ih
  | skip a _ _ ih => exact .cons (.nonterminal a) ih

variable [DecidableEq T] [DecidableEq g.NT]

def prunedOutputs (known : Finset g.NT) : List (SententialSymbol g) → Finset (List (SententialSymbol g))
  | [] => {[]}
  | s :: tail =>
    let shorter := prunedOutputs known tail
    let kept := shorter.image (List.cons s)
    match s with
    | .terminal _ => kept
    | .nonterminal a => if a ∈ known then kept ∪ shorter else kept

theorem mem_prunedOutputs {known : Finset g.NT} {original retained : List (SententialSymbol g)} :
    retained ∈ prunedOutputs known original ↔ NullablePruning known original retained := by
  induction original generalizing retained with
  | nil =>
    constructor
    · intro member
      obtain rfl : retained = [] := Finset.mem_singleton.mp member
      exact .nil
    · intro prunes
      cases prunes
      exact Finset.mem_singleton_self _
  | cons first rest ih =>
    have kept :
        retained ∈ (prunedOutputs known rest).image (List.cons first) ↔
          ∃ suffixWord, NullablePruning known rest suffixWord ∧ retained = first :: suffixWord := by
      rw [Finset.mem_image]
      constructor
      · rintro ⟨t,member,rfl⟩
        exact ⟨t,ih.mp member,rfl⟩
      · rintro ⟨t,pruned,rfl⟩
        exact ⟨t,ih.mpr pruned,rfl⟩
    cases first with
    | terminal a =>
      change retained ∈ (prunedOutputs known rest).image (List.cons (.terminal a)) ↔ _
      rw [kept]
      constructor
      · rintro ⟨t,witness,rfl⟩
        exact .keep _ witness
      · intro pruning
        cases pruning with
        | keep _ tail => exact ⟨_,tail,rfl⟩
    | nonterminal a =>
      by_cases allowed : a ∈ known
      · simp only [prunedOutputs, if_pos allowed, Finset.mem_union, kept]
        constructor
        · rintro (⟨t,witness,rfl⟩ | witness)
          · exact .keep _ witness
          · exact .skip a allowed (ih.mp witness)
        · intro pruning
          cases pruning with
          | keep _ tail => exact Or.inl ⟨_,tail,rfl⟩
          | skip _ _ tail => exact Or.inr (ih.mpr tail)
      · simp only [prunedOutputs, if_neg allowed, kept]
        constructor
        · rintro ⟨t,witness,rfl⟩
          exact .keep _ witness
        · intro pruning
          cases pruning with
          | keep _ tail => exact ⟨_,tail,rfl⟩
          | skip _ permitted _ => exact (allowed permitted).elim

variable [Fintype g.NT]

abbrev nullableSymbols (g : ContextFreeGrammar T) [DecidableEq g.NT] [Fintype g.NT] : Finset g.NT :=
  marks g false (Fintype.card g.NT)

def prunedNonemptyRules (g : ContextFreeGrammar T) [DecidableEq T] [DecidableEq g.NT] [Fintype g.NT] :
    Finset (ContextFreeRule T g.NT) :=
  g.rules.biUnion (fun rule =>
    ((prunedOutputs (nullableSymbols g) rule.output).filter (fun rhs => rhs ≠ [])).image
      (ContextFreeRule.mk rule.input))

abbrev withoutEpsilon (g : ContextFreeGrammar T) [DecidableEq T] [DecidableEq g.NT] [Fintype g.NT] :
    ContextFreeGrammar T where
  NT := g.NT
  initial := g.initial
  rules := if g.initial ∈ nullableSymbols g
    then insert (emptyProduction g g.initial) (prunedNonemptyRules g)
    else prunedNonemptyRules g

theorem mem_pruned_nonempty {a : g.NT} {rhs : List (SententialSymbol g)} :
    (⟨a,rhs⟩ : ContextFreeRule T g.NT) ∈ prunedNonemptyRules g ↔ rhs ≠ [] ∧
      ∃ original, (⟨a,original⟩ : ContextFreeRule T g.NT) ∈ g.rules ∧
        NullablePruning (nullableSymbols g) original rhs := by
  rw [prunedNonemptyRules, Finset.mem_biUnion]
  constructor
  · rintro ⟨rule,present,member⟩
    obtain ⟨retained,allowed,equal⟩ := Finset.mem_image.mp member
    obtain ⟨pruned,nonempty⟩ := Finset.mem_filter.mp allowed
    have atA : rule.input = a := congrArg ContextFreeRule.input equal
    have reads : retained = rhs := congrArg ContextFreeRule.output equal
    exact ⟨reads ▸ nonempty, rule.output, atA ▸ present, reads ▸ mem_prunedOutputs.mp pruned⟩
  · rintro ⟨nonempty,original,present,pruned⟩
    exact ⟨⟨a,original⟩,present, Finset.mem_image.mpr
      ⟨rhs, Finset.mem_filter.mpr ⟨mem_prunedOutputs.mpr pruned,nonempty⟩,rfl⟩⟩

/-- Math Workspace anchor: h-4c04b1db1d091a52 (mem_withoutEpsilon). -/
theorem mem_withoutEpsilon {a : g.NT} {rhs : List (SententialSymbol g)} :
    (⟨a,rhs⟩ : ContextFreeRule T g.NT) ∈ (withoutEpsilon g).rules ↔
      (a = g.initial ∧ rhs = [] ∧ g.initial ∈ nullableSymbols g) ∨
      (rhs ≠ [] ∧ ∃ original, (⟨a,original⟩ : ContextFreeRule T g.NT) ∈ g.rules ∧
        NullablePruning (nullableSymbols g) original rhs) := by
  change (⟨a,rhs⟩ : ContextFreeRule T g.NT) ∈
    (if g.initial ∈ nullableSymbols g then insert (emptyProduction g g.initial) (prunedNonemptyRules g)
      else prunedNonemptyRules g) ↔ _
  by_cases initial : g.initial ∈ nullableSymbols g
  · rw [if_pos initial,Finset.mem_insert,mem_pruned_nonempty]
    simp only [ContextFreeRule.mk.injEq,initial,and_true]
  · rw [if_neg initial,mem_pruned_nonempty]
    simp [initial]

theorem withoutEpsilon_fresh (fresh : FreshStart g) : FreshStart (withoutEpsilon g) := by
  rintro ⟨a,rhs⟩ present contains
  rcases mem_withoutEpsilon.mp present with ⟨_,rfl,_⟩ | ⟨_,original,old,prunes⟩
  · exact List.not_mem_nil contains
  · exact fresh _ old (prunes.sublist.subset contains)

theorem withoutEpsilon_onlyInitial : OnlyInitialEmpty (withoutEpsilon g) := by
  rintro ⟨a,rhs⟩ present empty
  change rhs = [] at empty
  subst rhs
  rcases mem_withoutEpsilon.mp present with ⟨initial,_,_⟩ | ⟨absurd,_⟩
  · exact initial
  · exact (absurd rfl).elim

omit [DecidableEq T] in
private theorem empty_tree_of_nullable {a : g.NT} (nullable : a ∈ nullableSymbols g) :
    ∃ tree : ParseTree g (.nonterminal a), tree.yield = [] := by
  obtain ⟨tree,allowed⟩ := (fixed_marks_exact (g := g) false a).mp nullable
  exact ⟨tree,allowed.resolve_left Bool.false_ne_true⟩

omit [DecidableEq T] in
private theorem restore_nullable_children {original retained : List (SententialSymbol g)}
    (pruning : NullablePruning (nullableSymbols g) original retained) (kept : ParseForest g retained) :
    ∃ old : ParseForest g original, old.yield = kept.yield := by
  induction pruning with
  | nil =>
    cases kept
    exact ⟨.nil,rfl⟩
  | keep symbol _ ih =>
    cases kept with
    | cons head tail =>
      obtain ⟨rest,reads⟩ := ih tail
      exact ⟨.cons head rest,congrArg (List.append head.yield) reads⟩
  | skip a allowed _ ih =>
    obtain ⟨tree,empty⟩ := empty_tree_of_nullable allowed
    obtain ⟨old,reads⟩ := ih kept
    refine ⟨.cons tree old,?_⟩
    change tree.yield ++ old.yield = kept.yield
    rw [empty,List.nil_append,reads]

omit [DecidableEq T] in
private theorem empty_index_forest_yield {grammar : ContextFreeGrammar T}
    {form : List (SententialSymbol grammar)} (forest : ParseForest grammar form)
    (empty : form = []) : forest.yield = [] := by
  subst form
  cases forest
  rfl

mutual
  theorem remove_empty_keep_tree {symbol : SententialSymbol g} (tree : ParseTree g symbol)
      (nonempty : tree.yield ≠ []) :
      ∃ copy : ParseTree (withoutEpsilon g) symbol, copy.yield = tree.yield := by
    cases tree with
    | terminal letter => exact ⟨.terminal letter,rfl⟩
    | production a rhs present children =>
      obtain ⟨retained,pruning,forest,reads⟩ := remove_empty_keep_forest children
      have retainedNonempty : retained ≠ [] := by
        intro empty
        exact nonempty (reads.symm.trans (empty_index_forest_yield forest empty))
      have newRule := (mem_withoutEpsilon (g := g) (a := a) (rhs := retained)).mpr
        (Or.inr ⟨retainedNonempty, rhs,present,pruning⟩)
      exact ⟨ParseTree.production (g := withoutEpsilon g) a retained newRule forest,reads⟩

  theorem remove_empty_keep_forest {form : List (SententialSymbol g)} (forest : ParseForest g form) :
      ∃ retained, NullablePruning (nullableSymbols g) form retained ∧
        ∃ copy : ParseForest (withoutEpsilon g) retained, copy.yield = forest.yield := by
    cases forest with
    | nil => exact ⟨[],.nil,.nil,rfl⟩
    | @cons symbol tail head rest =>
      obtain ⟨retained,pruning,others,reads⟩ := remove_empty_keep_forest rest
      by_cases headEmpty : head.yield = []
      · cases symbol with
        | terminal letter =>
          cases head
          contradiction
        | nonterminal a =>
          have nullable := (nullable_marks_exact a).mpr (by
            simpa only [headEmpty,List.map_nil] using head.derives)
          refine ⟨retained,.skip a nullable pruning,others,?_⟩
          change others.yield = head.yield ++ rest.yield
          rw [headEmpty,List.nil_append,reads]
      · obtain ⟨first,firstReads⟩ := remove_empty_keep_tree head headEmpty
        exact ⟨symbol :: retained,.keep symbol pruning,.cons first others,
          congrArg₂ List.append firstReads reads⟩
end

omit [DecidableEq T] in
private theorem forest_nil_form {grammar : ContextFreeGrammar T} (f : ParseForest grammar []) :
    f = .nil := by cases f; rfl

omit [DecidableEq T] in
private theorem forest_cons_form {grammar : ContextFreeGrammar T} {s : SententialSymbol grammar}
    {tail : List (SententialSymbol grammar)} (f : ParseForest grammar (s :: tail)) :
    ∃ head rest, f = ParseForest.cons head rest := by
  cases f with
  | cons head rest => exact ⟨head,rest,rfl⟩

omit [DecidableEq T] in
private theorem terminal_tree_form {grammar : ContextFreeGrammar T} {a : T}
    (t : ParseTree grammar (.terminal a)) : t = .terminal a := by cases t; rfl

omit [DecidableEq T] in
private theorem production_tree_form {grammar : ContextFreeGrammar T} {a : grammar.NT}
    (t : ParseTree grammar (.nonterminal a)) :
    ∃ rhs present children, t = ParseTree.production a rhs present children := by
  cases t with
  | production _ rhs present children => exact ⟨rhs,present,children,rfl⟩

private theorem restore_removed_forest_bounded (budget : ℕ) :
    ∀ {symbols : List (SententialSymbol g)} (forest : ParseForest (withoutEpsilon g) symbols),
      forest.rules.length ≤ budget → ∃ old : ParseForest g symbols, old.yield = forest.yield := by
  induction budget using Nat.strong_induction_on with
  | h budget fewerRules =>
    have widths (width : ℕ) :
        ∀ {symbols : List (SententialSymbol g)}, symbols.length ≤ width →
          ∀ forest : ParseForest (withoutEpsilon g) symbols, forest.rules.length ≤ budget →
            ∃ old : ParseForest g symbols, old.yield = forest.yield := by
      induction width using Nat.strong_induction_on with
      | h width fewerSymbols =>
        intro symbols widthBound forest bounded
        cases symbols with
        | nil =>
          rw [forest_nil_form (grammar := withoutEpsilon g) forest]
          exact ⟨.nil,rfl⟩
        | cons symbol suffixWord =>
          obtain ⟨head,tail,rfl⟩ := forest_cons_form (grammar := withoutEpsilon g) forest
          cases symbol with
          | terminal a =>
            have pattern := terminal_tree_form (grammar := withoutEpsilon g) head
            subst head
            have shorter : suffixWord.length < width := by
              simp only [List.length_cons] at widthBound
              omega
            obtain ⟨oldTail,reads⟩ := fewerSymbols _ shorter le_rfl tail bounded
            exact ⟨.cons (.terminal a) oldTail, congrArg (List.cons a) reads⟩
          | nonterminal a =>
            obtain ⟨rhs,present,children,rfl⟩ := production_tree_form (grammar := withoutEpsilon g) head
            change (⟨a,rhs⟩ :: (children.rules ++ tail.rules) :
              List (ContextFreeRule T g.NT)).length ≤ budget at bounded
            simp only [List.length_cons,List.length_append] at bounded
            obtain ⟨oldTail,tailReads⟩ := fewerRules tail.rules.length (by omega) tail le_rfl
            rcases mem_withoutEpsilon.mp present with ⟨rfl,empty,nullable⟩ | ⟨_,original,oldRule,pruning⟩
            · obtain ⟨oldHead,headReads⟩ := empty_tree_of_nullable nullable
              have newEmpty := empty_index_forest_yield children empty
              exact ⟨.cons oldHead oldTail,congrArg₂ List.append (headReads.trans newEmpty.symm) tailReads⟩
            · obtain ⟨restored,reads⟩ := fewerRules children.rules.length (by omega) children le_rfl
              obtain ⟨oldChildren,childReads⟩ := restore_nullable_children pruning restored
              exact ⟨.cons (.production a original oldRule oldChildren) oldTail,
                congrArg₂ List.append (childReads.trans reads) tailReads⟩
    intro symbols forest bound
    exact widths symbols.length le_rfl forest bound

theorem restore_removed_empty_tree {symbol : SententialSymbol g}
    (tree : ParseTree (withoutEpsilon g) symbol) : ∃ old : ParseTree g symbol, old.yield = tree.yield := by
  let singleton := ParseForest.cons tree .nil
  obtain ⟨old,reads⟩ := restore_removed_forest_bounded singleton.rules.length singleton le_rfl
  obtain ⟨oldTree,tail,rfl⟩ := forest_cons_form (grammar := g) old
  rw [forest_nil_form (grammar := g) tail] at reads
  exact ⟨oldTree,by simpa only [singleton,ParseForest.yield,List.append_nil] using reads⟩

end MathLibrary.MathematicalComputerScience.ContextFree

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T} [DecidableEq T] [DecidableEq g.NT] [Fintype g.NT]

/-- Math Workspace anchor: h-4c04b1db1d091a52 (withoutEpsilon_language). -/
theorem withoutEpsilon_language : (withoutEpsilon g).language = g.language := by
  ext word
  rw [language_iff_parse_tree,language_iff_parse_tree]
  constructor
  · rintro ⟨newTree, reads⟩
    obtain ⟨old,same⟩ := restore_removed_empty_tree newTree
    exact ⟨old,same.trans reads⟩
  · rintro ⟨old,rfl⟩
    by_cases empty : old.yield = []
    · have nullable := (nullable_marks_exact g.initial).mpr (by
        simpa only [empty,List.map_nil] using old.derives)
      have present := (mem_withoutEpsilon (g := g) (a := g.initial) (rhs := [])).mpr
        (Or.inl ⟨rfl,rfl,nullable⟩)
      exact ⟨emptyTree present,empty.symm⟩
    · exact remove_empty_keep_tree old empty

end MathLibrary.MathematicalComputerScience.ContextFree
