import MathLibrary.MathematicalComputerScience.ContextFreeNormalForm
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Catalan coefficients of actual unary grammar trees

A binary tree's empty shape represents a lexical leaf. Each internal
binary node represents a binary grammar production. Thus a grammar
tree with n+1 letters corresponds to a standard Mathlib binary tree
with n nodes.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

open Tree

abbrev catalanGrammar : ContextFreeGrammar Unit where
  NT := Bool
  initial := false
  rules := {lexicalProduction (⟨Bool,false,∅⟩ : ContextFreeGrammar Unit) false (),
    binaryProduction (⟨Bool,false,∅⟩ : ContextFreeGrammar Unit) false true true,
    lexicalProduction (⟨Bool,false,∅⟩ : ContextFreeGrammar Unit) true (),
    binaryProduction (⟨Bool,false,∅⟩ : ContextFreeGrammar Unit) true true true}

theorem catalan_grammar_normal : InChomskyNormalForm catalanGrammar := by
  constructor
  · unfold FreshStart; decide
  · decide

theorem catalanLexRule (a : Bool) : lexicalProduction catalanGrammar a () ∈ catalanGrammar.rules := by
  cases a <;> decide

theorem catalanBinaryRule (a : Bool) : binaryProduction catalanGrammar a true true ∈ catalanGrammar.rules := by
  cases a <;> decide

def unaryCatalanTree : (a : Bool) → Tree Unit → ParseTree catalanGrammar (.nonterminal a)
  | a, .nil => lexicalTree (catalanLexRule a)
  | a, .node _ l r => binaryTree (catalanBinaryRule a) (unaryCatalanTree true l) (unaryCatalanTree true r)

def ParseTree.binaryShape {T : Type*} {g : ContextFreeGrammar T} {symbol : SententialSymbol g}
    (tree : ParseTree g symbol) : Tree Unit :=
  match tree with
  | .production _ _ _ (.cons left (.cons right .nil)) => .node () left.binaryShape right.binaryShape
  | _ => .nil
termination_by structural tree

theorem unaryCatalanTree_shape (a : Bool) (tree : Tree Unit) :
    (unaryCatalanTree a tree).binaryShape = tree := by
  induction tree generalizing a with
  | nil => rfl
  | node atom l r ihL ihR =>
    cases atom
    change Tree.node () (unaryCatalanTree true l).binaryShape (unaryCatalanTree true r).binaryShape = _
    rw [ihL, ihR]

theorem unaryCatalanTree_yield (a : Bool) (tree : Tree Unit) :
    (unaryCatalanTree a tree).yield = List.replicate (tree.numNodes + 1) () := by
  induction tree generalizing a with
  | nil => rfl
  | node atom l r ihL ihR =>
    rw [unaryCatalanTree,binaryTree_yield,ihL,ihR,← List.replicate_add]
    congr 1
    simp only [Tree.numNodes]
    omega

theorem unaryCatalanTree_surjective (a : Bool) : Function.Surjective (unaryCatalanTree a) := by
  have byBudget (budget : ℕ) : ∀ a (p : ParseTree catalanGrammar (.nonterminal a)),
      p.rules.length ≤ budget → ∃ shape, unaryCatalanTree a shape = p := by
    induction budget using Nat.strong_induction_on with
    | h budget smaller =>
      intro root p bound
      rcases cnf_tree_cases catalan_grammar_normal p with ⟨_,present,_⟩ | ⟨letter,present,rfl⟩ |
          ⟨b,c,present,l,r,rfl⟩
      · cases root <;> exact ((by decide : ¬ (_ ∈ catalanGrammar.rules)) present).elim
      · cases letter
        exact ⟨.nil,rfl⟩
      · have roots : b = true ∧ c = true := by
          cases root <;>
            simpa [catalanGrammar,binaryProduction,lexicalProduction,Finset.mem_insert,Finset.mem_singleton,
              ContextFreeRule.mk.injEq] using present
        obtain ⟨rfl,rfl⟩ := roots
        rw [binaryTree_rules,List.length_cons,List.length_append] at bound
        obtain ⟨lt,rfl⟩ := smaller l.rules.length (by omega) true l le_rfl
        obtain ⟨rt,rfl⟩ := smaller r.rules.length (by omega) true r le_rfl
        exact ⟨.node () lt rt,rfl⟩
  exact fun tree => byBudget tree.rules.length a tree le_rfl

def unaryRightComb : ℕ → Tree Unit
  | 0 => .nil
  | n+1 => .node () .nil (unaryRightComb n)

theorem unaryRightComb_nodes (n : ℕ) : (unaryRightComb n).numNodes = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unaryRightComb,Tree.numNodes,ih]

theorem unary_catalan_language (word : List Unit) :
    word ∈ catalanGrammar.language ↔ ∃ n : ℕ, word = List.replicate (n+1) () := by
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,rfl⟩
    obtain ⟨binary,rfl⟩ := unaryCatalanTree_surjective false tree
    exact ⟨_,unaryCatalanTree_yield _ _⟩
  · rintro ⟨n,rfl⟩
    refine ⟨unaryCatalanTree false (unaryRightComb n),?_⟩
    rw [unaryCatalanTree_yield,unaryRightComb_nodes]

noncomputable def catalanParseFibre (a : Bool) (n : ℕ) :
    ↑(treesOfNumNodesEq n) ≃
      {p : ParseTree catalanGrammar (.nonterminal a) // p.yield = List.replicate (n+1) ()} :=
  Equiv.ofBijective (fun tree =>
    ⟨unaryCatalanTree a tree.val, by rw [unaryCatalanTree_yield, mem_treesOfNumNodesEq.mp tree.property]⟩) (by
    constructor
    · intro first second equal
      apply Subtype.ext
      have same := congrArg ParseTree.binaryShape (congrArg Subtype.val equal)
      simpa only [unaryCatalanTree_shape] using same
    · intro parsed
      obtain ⟨binary,found⟩ := unaryCatalanTree_surjective a parsed.val
      have length := congrArg List.length ((unaryCatalanTree_yield a binary).symm.trans
        ((congrArg ParseTree.yield found).trans parsed.property))
      rw [List.length_replicate,List.length_replicate] at length
      exact ⟨⟨binary,mem_treesOfNumNodesEq.mpr (Nat.add_right_cancel length)⟩,Subtype.ext found⟩)

theorem unary_catalan_parse_count (a : Bool) (n : ℕ) :
    Nat.card {p : ParseTree catalanGrammar (.nonterminal a) // p.yield = List.replicate (n+1) ()} =
      catalan n := by
  rw [← Nat.card_congr (catalanParseFibre a n),Nat.card_eq_fintype_card,Fintype.card_coe,
    treesOfNumNodesEq_card_eq_catalan]

noncomputable def unaryTreeSeries (a : Bool) : PowerSeries ℕ :=
  PowerSeries.mk (fun n => Nat.card {p : ParseTree catalanGrammar (.nonterminal a) //
    p.yield = List.replicate n ()})

theorem unary_tree_series_eq_shifted_catalan (a : Bool) :
    unaryTreeSeries a = PowerSeries.catalanSeries * PowerSeries.X := by
  ext n
  cases n with
  | zero =>
    rw [unaryTreeSeries, PowerSeries.coeff_mk]
    have empty (p : {p : ParseTree catalanGrammar (.nonterminal a) // p.yield = List.replicate 0 ()}) :
        False := by
      obtain ⟨present,_⟩ := (cnf_empty_yield_only_initial catalan_grammar_normal p.val p.property).2
      cases a <;> exact (by decide : ¬ (_ ∈ catalanGrammar.rules)) present
    haveI : IsEmpty {p : ParseTree catalanGrammar (.nonterminal a) // p.yield = List.replicate 0 ()} := ⟨empty⟩
    rw [Nat.card_of_isEmpty]
    simp
  | succ n =>
    rw [unaryTreeSeries,PowerSeries.coeff_mk,unary_catalan_parse_count,
      PowerSeries.coeff_succ_mul_X,PowerSeries.catalanSeries_coeff]

/-- Math Workspace anchor: h-2d11aaa78d9670f7 (unary_tree_series_recursion). -/
theorem unary_tree_series_recursion (a : Bool) :
    unaryTreeSeries a = PowerSeries.X + unaryTreeSeries a ^ 2 := by
  rw [unary_tree_series_eq_shifted_catalan]
  calc
    _ = (PowerSeries.catalanSeries ^ 2 * PowerSeries.X + 1) * PowerSeries.X :=
      congrArg (· * (PowerSeries.X : PowerSeries ℕ)) PowerSeries.catalanSeries_sq_mul_X_add_one.symm
    _ = _ := by ring

/-- Math Workspace anchor: h-61c77a56eafcb298 (unary_tree_series_coefficients). -/
theorem unary_tree_series_coefficients (a : Bool) :
    (List.range 5).map (fun n => PowerSeries.coeff (n+1) (unaryTreeSeries a)) = [1,1,2,5,14] := by
  simp only [unary_tree_series_eq_shifted_catalan, PowerSeries.coeff_succ_mul_X,
    PowerSeries.catalanSeries_coeff]
  change [catalan 0,catalan 1,catalan 2,catalan 3,catalan 4] = _
  have four : catalan 4 = 14 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, catalan_succ]
    norm_num [Fin.sum_univ_succ,catalan_zero,catalan_one,catalan_two,catalan_three]
  rw [catalan_zero,catalan_one,catalan_two,catalan_three,four]

/-- Math Workspace anchor: h-61c77a56eafcb298 (unary_three_shapes). -/
theorem unary_three_shapes :
    ∃ (l r : ParseTree catalanGrammar (.nonterminal false)),
      l.yield = [(),(),()] ∧ r.yield = [(),(),()] ∧ l ≠ r := by
  let left := Tree.node () (Tree.node () Tree.nil Tree.nil) Tree.nil
  let right := Tree.node () Tree.nil (Tree.node () Tree.nil Tree.nil)
  refine ⟨unaryCatalanTree false left,unaryCatalanTree false right,rfl,rfl,?_⟩
  intro equal
  have shapes := congrArg ParseTree.binaryShape equal
  rw [unaryCatalanTree_shape,unaryCatalanTree_shape] at shapes
  exact (by decide : left ≠ right) shapes

end MathLibrary.MathematicalComputerScience.ContextFree
