import MathLibrary.MathematicalComputerScience.CYKIntervalTable
import Mathlib.Data.Fintype.Sigma

/-! Decomposing actual ordered CNF parse trees by the root and the split. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

abbrev CompleteParses (g : ContextFreeGrammar T) (a : g.NT) (word : List T) :=
  {tree : ParseTree g (.nonterminal a) // tree.yield = word}

noncomputable def emptyParseEquiv (normal : InChomskyNormalForm g) (a : g.NT) :
    CompleteParses g a [] ≃ PLift (emptyProduction g a ∈ g.rules) where
  toFun tree := ⟨(cnf_empty_yield_only_initial normal tree.val tree.property).2.choose⟩
  invFun present := ⟨emptyTree present.down,rfl⟩
  left_inv tree := Subtype.ext (cnf_empty_yield_only_initial normal tree.val tree.property).2.choose_spec.symm
  right_inv _ := Subsingleton.elim _ _

theorem singleton_parse_is_lexical (normal : InChomskyNormalForm g) {a : g.NT} {x : T}
    (tree : CompleteParses g a [x]) :
    ∃ present : lexicalProduction g a x ∈ g.rules, tree.val = lexicalTree present := by
  obtain ⟨tree,reads⟩ := tree
  rcases cnf_tree_cases normal tree with ⟨_,present,rfl⟩ | ⟨letter,present,rfl⟩ |
    ⟨b,c,present,left,right,rfl⟩
  · rw [emptyTree_yield] at reads
    contradiction
  · rw [lexicalTree_yield] at reads
    cases (List.cons.inj reads).1
    exact ⟨present,rfl⟩
  · rw [binaryTree_yield] at reads
    have size := congrArg List.length reads
    have nonempty := cnf_child_nonempty normal present left right
    have leftSize := List.length_pos_of_ne_nil nonempty.1
    have rightSize := List.length_pos_of_ne_nil nonempty.2
    simp only [List.length_append,List.length_singleton] at size
    omega

noncomputable def singletonParseEquiv (normal : InChomskyNormalForm g) (a : g.NT) (x : T) :
    CompleteParses g a [x] ≃ PLift (lexicalProduction g a x ∈ g.rules) where
  toFun tree := ⟨(singleton_parse_is_lexical normal tree).choose⟩
  invFun present := ⟨lexicalTree present.down,rfl⟩
  left_inv tree := Subtype.ext (singleton_parse_is_lexical normal tree).choose_spec.symm
  right_inv _ := Subsingleton.elim _ _

def cykCutSet (length : ℕ) : Finset ℕ := (cutOffsets length).toFinset

@[simp] theorem mem_cykCutSet {length cut : ℕ} :
    cut ∈ cykCutSet length ↔ 0 < cut ∧ cut < length := by simp [cykCutSet]

section
variable [Fintype g.NT] [DecidableEq g.NT] [DecidableEq T]

abbrev ParseSplitPieces (a : g.NT) (word : List T) :=
  Σ pair : {bc // bc ∈ binaryChoices g a}, Σ cut : {k // k ∈ cykCutSet word.length},
    CompleteParses g pair.val.1 (word.take cut.val) × CompleteParses g pair.val.2 (word.drop cut.val)

def assembleParse {a : g.NT} {word : List T} :
    ParseSplitPieces a word → CompleteParses g a word
  | ⟨⟨(b,c),row⟩,⟨k,_⟩,⟨left,readsLeft⟩,⟨right,readsRight⟩⟩ =>
    ⟨binaryTree ((mem_binaryChoices a b c).mp row) left right,
      by rw [binaryTree_yield,readsLeft,readsRight,List.take_append_drop]⟩

theorem assembleParse_injective (a : g.NT) (word : List T) :
    Function.Injective (assembleParse (a := a) (word := word)) := by
  rintro ⟨⟨⟨b,c⟩,row⟩,⟨cut,within⟩,⟨left,readsLeft⟩,⟨right,readsRight⟩⟩
    ⟨⟨⟨b',c'⟩,row'⟩,⟨cut',within'⟩,⟨left',readsLeft'⟩,⟨right',readsRight'⟩⟩ same
  have sameTree := congrArg Subtype.val same
  change binaryTree ((mem_binaryChoices a b c).mp row) left right =
    binaryTree ((mem_binaryChoices a b' c').mp row') left' right' at sameTree
  unfold binaryTree at sameTree
  have outputs := (ParseTree.production.inj sameTree).1
  have sameLeftLabel : b = b' := Symbol.nonterminal.inj (List.cons.inj outputs).1
  have sameRightLabel : c = c' := Symbol.nonterminal.inj (List.cons.inj (List.cons.inj outputs).2).1
  subst b'
  subst c'
  have sameForest := eq_of_heq (ParseTree.production.inj sameTree).2
  have sameLeft := (ParseForest.cons.inj sameForest).1
  have sameRight := (ParseForest.cons.inj (ParseForest.cons.inj sameForest).2).1
  subst left'
  subst right'
  have size : left.yield.length = cut := by
    rw [readsLeft,List.length_take,Nat.min_eq_left (mem_cykCutSet.mp within).2.le]
  have size' : left.yield.length = cut' := by
    rw [readsLeft',List.length_take,Nat.min_eq_left (mem_cykCutSet.mp within').2.le]
  obtain rfl := size.symm.trans size'
  rfl

theorem assembleParse_surjective (normal : InChomskyNormalForm g) (a : g.NT) (word : List T)
    (long : 2 ≤ word.length) : Function.Surjective (assembleParse (a := a) (word := word)) := by
  rintro ⟨tree,reads⟩
  rcases cnf_tree_cases normal tree with ⟨_,present,rfl⟩ | ⟨x,present,rfl⟩ |
    ⟨b,c,present,left,right,rfl⟩
  · rw [emptyTree_yield] at reads
    subst word
    simp at long
  · rw [lexicalTree_yield] at reads
    subst word
    simp at long
  · rw [binaryTree_yield] at reads
    have nonempty := cnf_child_nonempty normal present left right
    have rightSize := List.length_pos_of_ne_nil nonempty.2
    have fits : left.yield.length ∈ cykCutSet word.length := by
      refine mem_cykCutSet.mpr ⟨List.length_pos_of_ne_nil nonempty.1,?_⟩
      rw [← reads,List.length_append]
      omega
    refine ⟨⟨⟨(b,c),(mem_binaryChoices a b c).mpr present⟩,⟨left.yield.length,fits⟩,
      ⟨left,?_⟩,⟨right,?_⟩⟩,Subtype.ext rfl⟩
    · change left.yield = word.take left.yield.length
      rw [← reads,List.take_left]
    · change right.yield = word.drop left.yield.length
      rw [← reads,List.drop_left]

/-- Math Workspace anchor: h-ee4dce619dd27252 (cnfParseSplitEquiv). -/
noncomputable def cnfParseSplitEquiv (normal : InChomskyNormalForm g) (a : g.NT)
    (word : List T) (long : 2 ≤ word.length) : CompleteParses g a word ≃ ParseSplitPieces a word :=
  (Equiv.ofBijective assembleParse ⟨assembleParse_injective a word,assembleParse_surjective normal a word long⟩).symm

end
end MathLibrary.MathematicalComputerScience.ContextFree
