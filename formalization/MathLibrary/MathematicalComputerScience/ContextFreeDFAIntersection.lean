import MathLibrary.MathematicalComputerScience.ContextFreeNormalize
import Mathlib.Computability.DFA
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Option

/-!
# State-labelled context-free grammars

The labelled variable (r, A, s) describes an actual parse from A whose
yield makes the specified DFA walk from r to s. Production choices use
the actual finite DFA states, and the new start chooses an accept state.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 256

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {Q : Type} {g : ContextFreeGrammar T}

abbrev DFAProductName (g : ContextFreeGrammar T) (Q : Type) := Option (Q × g.NT × Q)

def dfaTag (g : ContextFreeGrammar T) (r : Q) (a : g.NT) (s : Q) : Symbol T (DFAProductName g Q) :=
  .nonterminal (some (r,a,s))

def dfaEntry (g : ContextFreeGrammar T) (d : DFA T Q) (finish : Q) : ContextFreeRule T (DFAProductName g Q) :=
  ⟨none,[dfaTag g d.start g.initial finish]⟩

def dfaLexical (g : ContextFreeGrammar T) (d : DFA T Q) (a : g.NT) (letter : T) (start : Q) :
    ContextFreeRule T (DFAProductName g Q) :=
  ⟨some (start,a,d.step start letter),[.terminal letter]⟩

def dfaEmpty (g : ContextFreeGrammar T) (a : g.NT) (start : Q) : ContextFreeRule T (DFAProductName g Q) :=
  ⟨some (start,a,start),[]⟩

def dfaBinary (g : ContextFreeGrammar T) (a b c : g.NT) (start middle finish : Q) :
    ContextFreeRule T (DFAProductName g Q) :=
  ⟨some (start,a,finish),[dfaTag g start b middle,dfaTag g middle c finish]⟩

inductive DFAProductRule (g : ContextFreeGrammar T) (d : DFA T Q) :
    ContextFreeRule T (DFAProductName g Q) → Prop where
  | entry (finish : Q) (accepts : finish ∈ d.accept) : DFAProductRule g d (dfaEntry g d finish)
  | empty {a : g.NT} (start : Q) (present : emptyProduction g a ∈ g.rules) :
      DFAProductRule g d (dfaEmpty g a start)
  | lexical {a : g.NT} {letter : T} (start : Q) (present : lexicalProduction g a letter ∈ g.rules) :
      DFAProductRule g d (dfaLexical g d a letter start)
  | binary {a b c : g.NT} (start middle finish : Q) (present : binaryProduction g a b c ∈ g.rules) :
      DFAProductRule g d (dfaBinary g a b c start middle finish)

variable [Fintype Q] [DecidableEq Q] [DecidableEq T] [DecidableEq g.NT]
variable {d : DFA T Q} [DecidablePred (fun q => q ∈ d.accept)]

def labelledProductions (d : DFA T Q) (r : ContextFreeRule T g.NT) :
    Finset (ContextFreeRule T (DFAProductName g Q)) :=
  match r.output with
  | [] => Finset.univ.image (dfaEmpty g r.input)
  | [.terminal a] => Finset.univ.image (dfaLexical g d r.input a)
  | [.nonterminal b,.nonterminal c] =>
    (Finset.univ : Finset (Q × Q × Q)).image fun (start,middle,finish) =>
      dfaBinary g r.input b c start middle finish
  | _ => ∅

def dfaProductGrammar (g : ContextFreeGrammar T) [DecidableEq g.NT] (d : DFA T Q)
    [DecidablePred (fun q => q ∈ d.accept)] : ContextFreeGrammar T where
  NT := DFAProductName g Q
  initial := none
  rules := g.rules.biUnion (labelledProductions d) ∪
    (Finset.univ.filter fun q => q ∈ d.accept).image (dfaEntry g d)

theorem dfaProduct_rule_mem {r : ContextFreeRule T (DFAProductName g Q)}
    (rule : DFAProductRule g d r) : r ∈ (dfaProductGrammar g d).rules := by
  cases rule with
  | entry finish accepts =>
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨finish,Finset.mem_filter.mpr ⟨Finset.mem_univ _,accepts⟩,rfl⟩)
  | empty start present =>
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨_,present,Finset.mem_image.mpr ⟨start,Finset.mem_univ _,rfl⟩⟩)
  | lexical start present =>
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨_,present,Finset.mem_image.mpr ⟨start,Finset.mem_univ _,rfl⟩⟩)
  | binary start middle finish present =>
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨_,present,Finset.mem_image.mpr ⟨(start,middle,finish),Finset.mem_univ _,rfl⟩⟩)

theorem dfaProduct_rule_view (normal : InChomskyNormalForm g)
    {r : ContextFreeRule T (DFAProductName g Q)} (member : r ∈ (dfaProductGrammar g d).rules) :
    DFAProductRule g d r := by
  rcases Finset.mem_union.mp member with localRule | atStart
  · obtain ⟨⟨a,rhs⟩,present,localRule⟩ := Finset.mem_biUnion.mp localRule
    rcases normal.shapes ⟨a,rhs⟩ present with ⟨_,empty⟩ | ⟨letter,terminal⟩ | ⟨b,c,binary⟩
    · change rhs = [] at empty
      subst rhs
      obtain ⟨start,_,rfl⟩ := Finset.mem_image.mp (show r ∈ Finset.univ.image (dfaEmpty g a) from localRule)
      exact .empty start present
    · change rhs = [.terminal letter] at terminal
      subst rhs
      obtain ⟨start,_,rfl⟩ := Finset.mem_image.mp
        (show r ∈ Finset.univ.image (dfaLexical g d a letter) from localRule)
      exact .lexical start present
    · change rhs = [.nonterminal b,.nonterminal c] at binary
      subst rhs
      obtain ⟨⟨start,middle,finish⟩,_,rfl⟩ := Finset.mem_image.mp (show r ∈
        (Finset.univ : Finset (Q×Q×Q)).image (fun (p,m,q) => dfaBinary g a b c p m q) from localRule)
      exact .binary start middle finish present
  · obtain ⟨finish,accepts,rfl⟩ := Finset.mem_image.mp atStart
    exact .entry finish (Finset.mem_filter.mp accepts).2

omit [DecidableEq T] in
private theorem product_forest_nil {h : ContextFreeGrammar T} (f : ParseForest h []) : f = .nil := by
  cases f
  rfl

omit [DecidableEq T] in
private theorem product_forest_one {h : ContextFreeGrammar T} {a : SententialSymbol h} (f : ParseForest h [a]) :
    ∃ tree, f = .cons tree .nil := by
  cases f with
  | cons head tail =>
    cases tail
    exact ⟨head,rfl⟩

omit [DecidableEq T] in
private theorem product_forest_two {h : ContextFreeGrammar T} {a b : SententialSymbol h} (f : ParseForest h [a,b]) :
    ∃ first second, f = .cons first (.cons second .nil) := by
  cases f with
  | cons first rest =>
    obtain ⟨second,rfl⟩ := product_forest_one rest
    exact ⟨first,second,rfl⟩

omit [DecidableEq T] in
private theorem product_terminal_yield {h : ContextFreeGrammar T} {a : T} (t : ParseTree h (.terminal a)) :
    t.yield = [a] := by cases t; rfl

theorem dfaProduct_label_tree (normal : InChomskyNormalForm g) {a : g.NT}
    (tree : ParseTree g (.nonterminal a)) (start : Q) :
    ∃ tagged : ParseTree (dfaProductGrammar g d) (dfaTag g start a (d.evalFrom start tree.yield)),
      tagged.yield = tree.yield := by
  have bySize (size : ℕ) : ∀ {a : g.NT} (t : ParseTree g (.nonterminal a)) (start : Q),
      t.rules.length ≤ size →
    ∃ tagged : ParseTree (dfaProductGrammar g d) (dfaTag g start a (d.evalFrom start t.yield)),
      tagged.yield = t.yield := by
    induction size using Nat.strong_induction_on with
    | h size smaller =>
      intro a t start bound
      rcases cnf_tree_cases normal t with ⟨_,present,rfl⟩ | ⟨letter,present,rfl⟩ |
        ⟨b,c,present,first,second,rfl⟩
      · exact ⟨.production _ _ (dfaProduct_rule_mem (.empty start present)) .nil,rfl⟩
      · exact ⟨.production _ _ (dfaProduct_rule_mem (.lexical start present)) (.cons (.terminal letter) .nil),rfl⟩
      · rw [binaryTree_rules,List.length_cons,List.length_append] at bound
        let middle := d.evalFrom start first.yield
        let finish := d.evalFrom middle second.yield
        obtain ⟨taggedFirst,readsFirst⟩ := smaller first.rules.length (by omega) first start le_rfl
        obtain ⟨taggedSecond,readsSecond⟩ := smaller second.rules.length (by omega) second middle le_rfl
        rw [binaryTree_yield,DFA.evalFrom_of_append]
        refine ⟨.production _ _ (dfaProduct_rule_mem (.binary start middle finish present))
          (.cons taggedFirst (.cons taggedSecond .nil)),?_⟩
        simp only [ParseTree.yield,ParseForest.yield,List.append_nil,readsFirst,readsSecond]
  exact bySize tree.rules.length tree start le_rfl

omit [DecidableEq T] in
private theorem product_nonterminal_form {h : ContextFreeGrammar T} {a : h.NT}
    (tree : ParseTree h (.nonterminal a)) :
    ∃ rhs presents children, tree = .production a rhs presents children := by
  cases tree
  exact ⟨_,_,_,rfl⟩

theorem dfaProduct_erase_tree (normal : InChomskyNormalForm g) {a : g.NT} {start finish : Q}
    (tagged : ParseTree (dfaProductGrammar g d) (dfaTag g start a finish)) :
    (∃ old : ParseTree g (.nonterminal a), old.yield = tagged.yield) ∧ d.evalFrom start tagged.yield = finish := by
  have bySize (size : ℕ) : ∀ {a : g.NT} {start finish : Q}
      (t : ParseTree (dfaProductGrammar g d) (dfaTag g start a finish)), t.rules.length ≤ size →
        (∃ old : ParseTree g (.nonterminal a), old.yield = t.yield) ∧ d.evalFrom start t.yield = finish := by
    induction size using Nat.strong_induction_on with
    | h size smaller =>
      intro a start finish t bound
      obtain ⟨rhs,present,children,rfl⟩ := product_nonterminal_form t
      have rule := dfaProduct_rule_view normal present
      cases rule with
      | empty start oldRule =>
        rw [product_forest_nil children]
        exact ⟨⟨emptyTree oldRule,rfl⟩,rfl⟩
      | lexical start oldRule =>
        obtain ⟨head,rfl⟩ := product_forest_one children
        simp only [ParseTree.yield,ParseForest.yield,List.append_nil]
        exact ⟨⟨lexicalTree oldRule,(product_terminal_yield head).symm⟩,
          (congrArg (d.evalFrom start) (product_terminal_yield head)).trans rfl⟩
      | binary start middle finish oldRule =>
        obtain ⟨first,second,rfl⟩ := product_forest_two children
        simp only [ParseTree.rules,ParseForest.rules,List.append_nil,List.length_cons,List.length_append] at bound
        obtain ⟨⟨oldFirst,readFirst⟩,stateFirst⟩ := smaller first.rules.length (by omega) first le_rfl
        obtain ⟨⟨oldSecond,readSecond⟩,stateSecond⟩ := smaller second.rules.length (by omega) second le_rfl
        simp only [ParseTree.yield,ParseForest.yield,List.append_nil,DFA.evalFrom_of_append,stateFirst,stateSecond]
        exact ⟨⟨binaryTree oldRule oldFirst oldSecond,
          (binaryTree_yield oldRule oldFirst oldSecond).trans (congrArg₂ List.append readFirst readSecond)⟩,True.intro⟩
  exact bySize tagged.rules.length tagged le_rfl

/-- Math Workspace anchor: h-18c40ec3580ae2f2 (dfaProduct_tagged_semantics). -/
theorem dfaProduct_tagged_semantics (normal : InChomskyNormalForm g) {a : g.NT} {start finish : Q}
    {word : List T} :
    (∃ tree : ParseTree (dfaProductGrammar g d) (dfaTag g start a finish), tree.yield = word) ↔
      g.Derives [.nonterminal a] (word.map Symbol.terminal) ∧ d.evalFrom start word = finish := by
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨trees,state⟩ := dfaProduct_erase_tree normal t
    exact ⟨(derives_iff_parse_tree a _).mpr trees,state⟩
  · rintro ⟨derives,state⟩
    obtain ⟨tree,rfl⟩ := (derives_iff_parse_tree a _).mp derives
    obtain ⟨tagged,reads⟩ := dfaProduct_label_tree (d := d) normal tree start
    exact ⟨state ▸ tagged,by cases state; exact reads⟩

/-- Math Workspace anchor: h-18c40ec3580ae2f2 (dfaProduct_language). -/
theorem dfaProduct_language (normal : InChomskyNormalForm g) :
    (dfaProductGrammar g d).language = g.language ⊓ d.accepts := by
  ext word
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,rfl⟩
    cases tree with
    | production _ rhs present children =>
      have rule := dfaProduct_rule_view normal present
      cases rule with
      | entry finish accepts =>
        obtain ⟨child,rfl⟩ := product_forest_one children
        obtain ⟨⟨old,reads⟩,state⟩ := dfaProduct_erase_tree normal child
        change (child.yield ++ []) ∈ g.language ∧ d.evalFrom d.start (child.yield ++ []) ∈ d.accept
        simp only [List.append_nil,state]
        exact ⟨(language_iff_parse_tree _).mpr ⟨old,reads⟩,accepts⟩
  · rintro ⟨original,accepts⟩
    obtain ⟨tree,rfl⟩ := (language_iff_parse_tree _).mp original
    obtain ⟨tagged,reads⟩ := dfaProduct_label_tree (d := d) normal tree d.start
    exact ⟨.production _ _ (dfaProduct_rule_mem (.entry _ accepts)) (.cons tagged .nil),by
      simpa only [ParseTree.yield,ParseForest.yield,List.append_nil] using reads⟩


theorem dfa_product_finite_nonterminals [Finite g.NT] : Finite (dfaProductGrammar g d).NT := by
  change Finite (DFAProductName g Q)
  infer_instance

theorem finite_grammar_intersection_dfa {A S : Type} [Finite A] [Finite S]
    (grammar : ContextFreeGrammar A) [Finite grammar.NT] (automaton : DFA A S) :
    ∃ product : ContextFreeGrammar A, Finite product.NT ∧
      product.language = grammar.language ⊓ automaton.accepts := by
  classical
  letI : Fintype grammar.NT := Fintype.ofFinite _
  letI : Fintype S := Fintype.ofFinite _
  let normal := normalizeToCNF grammar
  letI : Finite normal.NT := normalizeToCNF_finite (g := grammar)
  refine ⟨dfaProductGrammar normal automaton,dfa_product_finite_nonterminals,?_⟩
  rw [dfaProduct_language (g := normal) (d := automaton) (normalizeToCNF_normal (g := grammar))]
  exact congrArg (fun L => L ⊓ automaton.accepts) (normalizeToCNF_language (g := grammar))


/-- Math Workspace anchor: h-18c40ec3580ae2f2 (finite_grammar_intersection_regular). -/
theorem finite_grammar_intersection_regular {A : Type} [Finite A]
    (grammar : ContextFreeGrammar A) [Finite grammar.NT] {R : Language A} (regular : R.IsRegular) :
    ∃ product : ContextFreeGrammar A, Finite product.NT ∧ product.language = grammar.language ⊓ R := by
  obtain ⟨S,finite,automaton,language⟩ := regular
  letI := finite
  rw [← language]
  exact finite_grammar_intersection_dfa grammar automaton

end MathLibrary.MathematicalComputerScience.ContextFree
