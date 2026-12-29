import MathLibrary.MathematicalComputerScience.ContextFreeNormalForm
import MathLibrary.MathematicalComputerScience.PumpingLemma

/-!
# Nonterminal height and the context-free pumping condition

Height counts nonterminal vertices along a longest branch. Independent
of any normalization theorem, the language of equal a and b blocks
satisfies the stated two-sided pumping condition at two, with a sharp
counterexample at one.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

mutual
  def ParseTree.nonterminalHeight : {s : SententialSymbol g} → ParseTree g s → ℕ
    | _, .terminal _ => 0
    | _, .production _ _ _ children => children.nonterminalHeight + 1

  def ParseForest.nonterminalHeight : {ss : List (SententialSymbol g)} → ParseForest g ss → ℕ
    | _, .nil => 0
    | _, .cons head tail => max head.nonterminalHeight tail.nonterminalHeight
end

end MathLibrary.MathematicalComputerScience.ContextFree

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

theorem nonterminal_height_pos {a : g.NT} (tree : ParseTree g (.nonterminal a)) :
    0 < tree.nonterminalHeight := by
  cases tree
  exact Nat.zero_lt_succ _

/-- Math Workspace anchor: h-70bc912aa39f0456 (cnf_height_bound). -/
theorem cnf_height_bound (normal : InChomskyNormalForm g) {a : g.NT}
    (tree : ParseTree g (.nonterminal a)) (nonempty : tree.yield ≠ []) :
    tree.yield.length ≤ 2 ^ (tree.nonterminalHeight - 1) := by
  have byNodes (budget : ℕ) : ∀ {root : g.NT} (t : ParseTree g (.nonterminal root)),
      t.rules.length ≤ budget → t.yield ≠ [] →
      t.yield.length ≤ 2 ^ (t.nonterminalHeight - 1) := by
    induction budget using Nat.strong_induction_on with
    | h budget smaller =>
      intro root t bounded reads
      rcases cnf_tree_cases normal t with ⟨_,present,rfl⟩ | ⟨letter,present,rfl⟩ |
        ⟨b,c,present,left,right,rfl⟩
      · exact (reads rfl).elim
      · exact le_rfl
      · rw [binaryTree_rules,List.length_cons,List.length_append] at bounded
        have children := cnf_child_nonempty normal present left right
        have boundL := smaller left.rules.length (by omega) left le_rfl children.1
        have boundR := smaller right.rules.length (by omega) right le_rfl children.2
        let h := max left.nonterminalHeight right.nonterminalHeight
        have height : (binaryTree present left right).nonterminalHeight = h + 1 := by
          change max left.nonterminalHeight (max right.nonterminalHeight 0) + 1 = h + 1
          dsimp only [h]
          omega
        have positive : 0 < h := (nonterminal_height_pos left).trans_le (le_max_left _ _)
        have commonL := boundL.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
          (Nat.sub_le_sub_right (le_max_left left.nonterminalHeight right.nonterminalHeight) 1))
        have commonR := boundR.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
          (Nat.sub_le_sub_right (le_max_right left.nonterminalHeight right.nonterminalHeight) 1))
        rw [binaryTree_yield,List.length_append,height,Nat.add_sub_cancel]
        change left.yield.length + right.yield.length ≤ 2^h
        calc
          _ ≤ 2^(h-1)+2^(h-1) := Nat.add_le_add commonL commonR
          _ = 2^((h-1)+1) := by rw [pow_succ]; omega
          _ = _ := by rw [Nat.sub_add_cancel (Nat.succ_le_of_lt positive)]
  exact byNodes tree.rules.length tree le_rfl nonempty

end MathLibrary.MathematicalComputerScience.ContextFree

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u

structure CFLPumpCut {T : Type u} (p : ℕ) (word u v x y z : List T) : Prop where
  splits : word = u ++ v ++ x ++ y ++ z
  localBound : (v ++ x ++ y).length ≤ p
  positiveRemoved : 0 < (v ++ y).length

def CFLPumpsAt {T : Type u} (L : Language T) (p : ℕ) : Prop :=
  0 < p ∧ ∀ word ∈ L, p ≤ word.length →
    ∃ u v x y z, CFLPumpCut p word u v x y z ∧ ∀ k, u ++ word_power v k ++ x ++ word_power y k ++ z ∈ L

def equalBlocks : Language Bool :=
  {word | ∃ n : ℕ, word = List.replicate n false ++ List.replicate n true}

/-- Math Workspace anchor: h-0d4155373ee83cb4 (equalBlocks_pump_at_two). -/
theorem equalBlocks_pump_at_two : CFLPumpsAt equalBlocks 2 := by
  refine ⟨by decide, ?_⟩
  intro word accepted long
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, word = List.replicate n false ++ List.replicate n true := accepted
  simp only [List.length_append,List.length_replicate] at long
  have one : 1 ≤ n := by omega
  refine ⟨List.replicate (n-1) false,[false],[],[true],List.replicate (n-1) true,⟨?_,by decide,by decide⟩,?_⟩
  · have addBack : n-1+1=n := Nat.sub_add_cancel one
    have addFront : 1+(n-1)=n := by omega
    calc
      _ = List.replicate (n-1+1) false ++ List.replicate (1+(n-1)) true := by rw [addBack,addFront]
      _ = _ := by
        rw [List.replicate_add,List.replicate_add]
        simp only [List.append_assoc,List.append_nil]
        rfl
  · intro k
    refine ⟨n-1+k,?_⟩
    change List.replicate (n-1) false ++ word_power (List.replicate 1 false) k ++ [] ++
      word_power (List.replicate 1 true) k ++ List.replicate (n-1) true = _
    simp only [word_power_replicate,Nat.mul_one,List.append_nil]
    rw [
      ← List.replicate_add,List.append_assoc,← List.replicate_add,Nat.add_comm k (n-1)]

/-- Math Workspace anchor: h-0d4155373ee83cb4 (equalBlocks_cannot_pump_at_one). -/
theorem equalBlocks_cannot_pump_at_one : ¬ CFLPumpsAt equalBlocks 1 := by
  intro ability
  have accepted : [false,true] ∈ equalBlocks := ⟨1,rfl⟩
  obtain ⟨u,v,x,y,z,cut,all⟩ := ability.2 [false,true] accepted (by decide)
  obtain ⟨n,after⟩ : ∃ n : ℕ, u ++ word_power v 0 ++ x ++ word_power y 0 ++ z =
      List.replicate n false ++ List.replicate n true := all 0
  have originalLength := congrArg List.length cut.splits
  have remainingLength := congrArg List.length after
  have localBound := cut.localBound
  have removed := cut.positiveRemoved
  simp only [List.length_append,List.length_replicate,word_power_zero,List.length_nil,Nat.add_zero] at originalLength remainingLength localBound removed
  change 2 = _ at originalLength
  omega

end MathLibrary.MathematicalComputerScience.ContextFree
