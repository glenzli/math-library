import MathLibrary.MathematicalComputerScience.ContextFreeUsefulCycles
import MathLibrary.MathematicalComputerScience.ContextFreeNormalize
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Find

/-! Finiteness and exact maximal yield lengths on the useful dependency graph. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

theorem bounded_word_length_finite [Finite T] (cap : ℕ) :
    {word : List T | word.length ≤ cap}.Finite := by
  classical
  letI : Fintype T := Fintype.ofFinite T
  let encode (word : {word : List T // word.length ≤ cap}) : Σ n : Fin (cap+1), (Fin n.val → T) :=
    ⟨⟨word.val.length,Nat.lt_succ_of_le word.property⟩,word.val.get⟩
  let decode (data : Σ n : Fin (cap+1), (Fin n.val → T)) : List T := List.ofFn data.2
  have restored (word : {word : List T // word.length ≤ cap}) : decode (encode word) = word.val :=
    List.ofFn_get _
  have injective : Function.Injective encode := by
    intro left right same
    exact Subtype.ext (by simpa only [restored] using congrArg decode same)
  letI : Finite ↥({word : List T | word.length ≤ cap} : Set (List T)) := Finite.of_injective encode injective
  exact Set.toFinite _

theorem useful_acyclic_language_finite [Finite T] [Fintype g.NT] (normal : InChomskyNormalForm g)
    (acyclic : ¬ UsefulCNFCycle g) : Set.Finite (g.language : Set (List T)) := by
  refine (bounded_word_length_finite (T := T) (2^((usefulVariables g).card-1))).subset ?_
  intro word present
  obtain ⟨tree,rfl⟩ := (language_iff_parse_tree _).mp present
  exact useful_acyclic_length_bound normal acyclic ⟨⟨tree⟩,.refl⟩ tree

theorem useful_cycle_iff_infinite [Finite T] [Fintype g.NT] (normal : InChomskyNormalForm g) :
    UsefulCNFCycle g ↔ Set.Infinite (g.language : Set (List T)) := by
  refine ⟨useful_cycle_infinite normal,?_⟩
  intro infinite
  by_contra noCycle
  exact infinite (useful_acyclic_language_finite normal noCycle)

def RealizedYieldLength (g : ContextFreeGrammar T) (a : g.NT) (n : ℕ) : Prop :=
  ∃ tree : ParseTree g (.nonterminal a), tree.yield.length = n

noncomputable def longestCNFYield (g : ContextFreeGrammar T) [Fintype g.NT] (a : g.NT) : ℕ := by
  classical
  exact Nat.findGreatest (RealizedYieldLength g a) (2^((usefulVariables g).card-1))

theorem longest_cnf_yield_spec [Fintype g.NT] (normal : InChomskyNormalForm g)
    (acyclic : ¬ UsefulCNFCycle g) {a : g.NT} (useful : UsefulCNFVariable g a) :
    RealizedYieldLength g a (longestCNFYield g a) ∧
      ∀ t : ParseTree g (.nonterminal a), t.yield.length ≤ longestCNFYield g a := by
  classical
  obtain ⟨someTree⟩ := useful.1
  refine ⟨?_,fun tree => ?_⟩
  · apply Nat.findGreatest_spec (m := someTree.yield.length)
    · exact useful_acyclic_length_bound normal acyclic useful someTree
    · exact ⟨someTree,rfl⟩
  · exact Nat.le_findGreatest (useful_acyclic_length_bound normal acyclic useful tree) ⟨tree,rfl⟩

noncomputable def usefulProductionsAt (g : ContextFreeGrammar T) (a : g.NT) : Finset (ContextFreeRule T g.NT) := by
  classical
  exact g.rules.filter fun r => r.input = a ∧
    ∀ b : g.NT, .nonterminal b ∈ r.output → Nonempty (ParseTree g (.nonterminal b))

theorem mem_usefulProductionsAt {a : g.NT} {r : ContextFreeRule T g.NT} :
    r ∈ usefulProductionsAt g a ↔ r ∈ g.rules ∧ r.input = a ∧
      ∀ b : g.NT, .nonterminal b ∈ r.output → Nonempty (ParseTree g (.nonterminal b)) := by
  classical
  exact Finset.mem_filter

def ruleLongestContribution (maxChild : g.NT → ℕ) (r : ContextFreeRule T g.NT) : ℕ :=
  match r.output with
  | [.terminal _] => 1
  | [.nonterminal b,.nonterminal c] => maxChild b + maxChild c
  | _ => 0

/-- Math Workspace anchor: h-d59b3a439c867183 (longest_cnf_yield_recurrence). -/
theorem longest_cnf_yield_recurrence [Fintype g.NT] (normal : InChomskyNormalForm g)
    (acyclic : ¬ UsefulCNFCycle g) {a : g.NT} (useful : UsefulCNFVariable g a) :
    longestCNFYield g a = (usefulProductionsAt g a).sup (ruleLongestContribution (longestCNFYield g)) := by
  classical
  obtain ⟨⟨big,bigLength⟩,bound⟩ := longest_cnf_yield_spec normal acyclic useful
  apply le_antisymm
  · rw [← bigLength]
    rcases cnf_tree_cases normal big with ⟨_,present,rfl⟩ | ⟨letter,present,rfl⟩ |
      ⟨b,c,present,left,right,rfl⟩
    · exact Nat.zero_le _
    · have mem : lexicalProduction g a letter ∈ usefulProductionsAt g a :=
        mem_usefulProductionsAt.mpr ⟨present,rfl,fun b bad => by
          change (Symbol.nonterminal b : SententialSymbol g) ∈ [.terminal letter] at bad
          cases List.mem_singleton.mp bad⟩
      exact Finset.le_sup (f := ruleLongestContribution (longestCNFYield g)) mem
    · have mem : binaryProduction g a b c ∈ usefulProductionsAt g a :=
        mem_usefulProductionsAt.mpr ⟨present,rfl,fun node has => by
          change (Symbol.nonterminal node : SententialSymbol g) ∈ [.nonterminal b,.nonterminal c] at has
          simp only [List.mem_cons,List.not_mem_nil,or_false,Symbol.nonterminal.injEq] at has
          rcases has with rfl | rfl
          · exact ⟨left⟩
          · exact ⟨right⟩⟩
      have firstUseful := UsefulCNFEdge.finish (show UsefulCNFEdge g a b from ⟨useful,.left present left right⟩)
      have secondUseful := UsefulCNFEdge.finish (show UsefulCNFEdge g a c from ⟨useful,.right present left right⟩)
      have firstBound := (longest_cnf_yield_spec normal acyclic firstUseful).2 left
      have secondBound := (longest_cnf_yield_spec normal acyclic secondUseful).2 right
      rw [binaryTree_yield,List.length_append]
      exact (Nat.add_le_add firstBound secondBound).trans
        (Finset.le_sup (f := ruleLongestContribution (longestCNFYield g)) mem)
  · apply Finset.sup_le
    rintro ⟨source,rhs⟩ member
    obtain ⟨present,atA, productive⟩ := mem_usefulProductionsAt.mp member
    change source = a at atA
    subst source
    rcases normal.shapes ⟨a,rhs⟩ present with ⟨_,empty⟩ | ⟨letter,terminal⟩ | ⟨b,c,binary⟩
    · change rhs = [] at empty
      subst rhs
      exact Nat.zero_le _
    · change rhs = [.terminal letter] at terminal
      subst rhs
      exact bound (lexicalTree present)
    · change rhs = [.nonterminal b,.nonterminal c] at binary
      subst rhs
      obtain ⟨left⟩ := productive b (by simp)
      obtain ⟨right⟩ := productive c (by simp)
      have firstUseful := UsefulCNFEdge.finish (show UsefulCNFEdge g a b from ⟨useful,.left present left right⟩)
      have secondUseful := UsefulCNFEdge.finish (show UsefulCNFEdge g a c from ⟨useful,.right present left right⟩)
      obtain ⟨bestLeft,readsLeft⟩ := (longest_cnf_yield_spec normal acyclic firstUseful).1
      obtain ⟨bestRight,readsRight⟩ := (longest_cnf_yield_spec normal acyclic secondUseful).1
      have optimal := bound (binaryTree present bestLeft bestRight)
      rw [binaryTree_yield,List.length_append,readsLeft,readsRight] at optimal
      exact optimal

theorem longest_cnf_yield_decreases [Fintype g.NT] (normal : InChomskyNormalForm g)
    (acyclic : ¬ UsefulCNFCycle g) {a b : g.NT} (edge : UsefulCNFEdge g a b) :
    longestCNFYield g b < longestCNFYield g a := by
  obtain ⟨context,depth⟩ := edge.2.context
  obtain ⟨inside,reads⟩ := (longest_cnf_yield_spec normal acyclic edge.finish).1
  have maximum := (longest_cnf_yield_spec normal acyclic edge.1).2 (context.plug inside)
  have positive := context.flanks_positive normal inside (by rw [depth]; decide)
  rw [CnfTreeContext.plug_yield,List.length_append,List.length_append,reads] at maximum
  rw [List.length_append] at positive
  omega


/-- Math Workspace anchor: h-d59b3a439c867183 (normalized_useful_cycle_iff_infinite). -/
theorem normalized_useful_cycle_iff_infinite {A : Type} [Finite A] [DecidableEq A]
    (grammar : ContextFreeGrammar A) [DecidableEq grammar.NT] [Fintype grammar.NT] :
    UsefulCNFCycle (normalizeToCNF grammar) ↔ Set.Infinite (grammar.language : Set (List A)) := by
  letI : Finite (normalizeToCNF grammar).NT := normalizeToCNF_finite
  letI : Fintype (normalizeToCNF grammar).NT := Fintype.ofFinite _
  rw [← normalizeToCNF_language (g := grammar)]
  exact useful_cycle_iff_infinite normalizeToCNF_normal

end MathLibrary.MathematicalComputerScience.ContextFree
