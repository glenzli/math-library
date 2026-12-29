import MathLibrary.MathematicalComputerScience.ContextFreeCNFPumping
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Set.Finite.Basic

/-! Productive paths and useful cycles for Chomsky-normal-form grammars. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

inductive ProductiveBinaryEdge (g : ContextFreeGrammar T) : g.NT → g.NT → Prop where
  | left {a b c : g.NT} (rule : binaryProduction g a b c ∈ g.rules)
      (first : ParseTree g (.nonterminal b)) (second : ParseTree g (.nonterminal c)) :
      ProductiveBinaryEdge g a b
  | right {a b c : g.NT} (rule : binaryProduction g a b c ∈ g.rules)
      (first : ParseTree g (.nonterminal b)) (second : ParseTree g (.nonterminal c)) :
      ProductiveBinaryEdge g a c

def UsefulCNFVariable (g : ContextFreeGrammar T) (a : g.NT) : Prop :=
  Nonempty (ParseTree g (.nonterminal a)) ∧ Relation.ReflTransGen (ProductiveBinaryEdge g) g.initial a

def UsefulCNFEdge (g : ContextFreeGrammar T) (a b : g.NT) : Prop :=
  UsefulCNFVariable g a ∧ ProductiveBinaryEdge g a b

def UsefulCNFCycle (g : ContextFreeGrammar T) : Prop :=
  ∃ a : g.NT, Relation.TransGen (UsefulCNFEdge g) a a

theorem UsefulCNFEdge.finish {a b : g.NT} (edge : UsefulCNFEdge g a b) : UsefulCNFVariable g b := by
  refine ⟨?_,.tail edge.1.2 edge.2⟩
  cases edge.2 with
  | left rule first second => exact ⟨first⟩
  | right rule first second => exact ⟨second⟩

/-- Math Workspace anchor: h-d59b3a439c867183 (useful_edge_iff_retained_rule). -/
theorem useful_edge_iff_retained_rule {a b : g.NT} :
    UsefulCNFEdge g a b ↔ UsefulCNFVariable g a ∧ UsefulCNFVariable g b ∧
      ∃ c : g.NT, UsefulCNFVariable g c ∧
        (binaryProduction g a b c ∈ g.rules ∨ binaryProduction g a c b ∈ g.rules) := by
  constructor
  · intro edge
    refine ⟨edge.1,edge.finish,?_⟩
    cases edge.2 with
    | left rule first second =>
      exact ⟨_,UsefulCNFEdge.finish ⟨edge.1,.right rule first second⟩,Or.inl rule⟩
    | right rule first second =>
      exact ⟨_,UsefulCNFEdge.finish ⟨edge.1,.left rule first second⟩,Or.inr rule⟩
  · rintro ⟨parent,⟨⟨child⟩,_⟩,sibling,⟨⟨siblingTree⟩,_⟩,rule⟩
    rcases rule with left | right
    · exact ⟨parent,.left left child siblingTree⟩
    · exact ⟨parent,.right right siblingTree child⟩

theorem ProductiveBinaryEdge.context {a b : g.NT} (edge : ProductiveBinaryEdge g a b) :
    ∃ c : CnfTreeContext g a b, c.depth = 1 := by
  cases edge with
  | left rule first second => exact ⟨.left rule (.hole _) second,rfl⟩
  | right rule first second => exact ⟨.right rule first (.hole _),rfl⟩

namespace CnfTreeContext

def compose {a b c : g.NT} (first : CnfTreeContext g a b) (second : CnfTreeContext g b c) :
    CnfTreeContext g a c :=
  match first with
  | .hole _ => second
  | .left rule inner sibling => .left rule (inner.compose second) sibling
  | .right rule sibling inner => .right rule sibling (inner.compose second)

theorem depth_compose {a b c : g.NT} (first : CnfTreeContext g a b) (second : CnfTreeContext g b c) :
    (first.compose second).depth = first.depth + second.depth := by
  induction first with
  | hole => exact (Nat.zero_add _).symm
  | left _ _ _ ih => simp [compose,depth,ih,Nat.add_assoc,Nat.add_comm]
  | right _ _ _ ih => simp [compose,depth,ih,Nat.add_assoc,Nat.add_comm]

theorem usefulPath {a b : g.NT} (context : CnfTreeContext g a b)
    (inside : ParseTree g (.nonterminal b)) (start : UsefulCNFVariable g a) :
    Relation.ReflTransGen (UsefulCNFEdge g) a b := by
  induction context with
  | hole => exact .refl
  | left rule inner sibling ih =>
    have edge : UsefulCNFEdge g _ _ := ⟨start,.left rule (inner.plug inside) sibling⟩
    exact (Relation.ReflTransGen.single edge).trans (ih inside edge.finish)
  | right rule sibling inner ih =>
    have edge : UsefulCNFEdge g _ _ := ⟨start,.right rule sibling (inner.plug inside)⟩
    exact (Relation.ReflTransGen.single edge).trans (ih inside edge.finish)

private theorem head_of_useful_path {a b c : g.NT} (first : UsefulCNFEdge g a b)
    (rest : Relation.ReflTransGen (UsefulCNFEdge g) b c) : Relation.TransGen (UsefulCNFEdge g) a c := by
  induction rest with
  | refl => exact .single first
  | tail _ last ih => exact .tail ih last

theorem usefulPositivePath {a b : g.NT} (context : CnfTreeContext g a b)
    (inside : ParseTree g (.nonterminal b)) (start : UsefulCNFVariable g a)
    (positive : 0 < context.depth) : Relation.TransGen (UsefulCNFEdge g) a b := by
  cases context with
  | hole => exact (Nat.lt_irrefl 0 positive).elim
  | left rule inner sibling =>
    have edge : UsefulCNFEdge g _ _ := ⟨start,.left rule (inner.plug inside) sibling⟩
    exact head_of_useful_path edge (inner.usefulPath inside edge.finish)
  | right rule sibling inner =>
    have edge : UsefulCNFEdge g _ _ := ⟨start,.right rule sibling (inner.plug inside)⟩
    exact head_of_useful_path edge (inner.usefulPath inside edge.finish)

end CnfTreeContext

theorem productive_path_context {a b : g.NT} (path : Relation.ReflTransGen (ProductiveBinaryEdge g) a b) :
    Nonempty (CnfTreeContext g a b) := by
  induction path with
  | refl => exact ⟨.hole _⟩
  | tail _ last ih =>
    obtain ⟨before⟩ := ih
    obtain ⟨after,_⟩ := last.context
    exact ⟨before.compose after⟩

theorem useful_path_positive_context {a b : g.NT} (path : Relation.TransGen (UsefulCNFEdge g) a b) :
    ∃ context : CnfTreeContext g a b, 0 < context.depth := by
  induction path with
  | single edge =>
    obtain ⟨context,pos⟩ := edge.2.context
    exact ⟨context,by rw [pos]; decide⟩
  | tail _ last ih =>
    obtain ⟨before,pos⟩ := ih
    obtain ⟨after,one⟩ := last.2.context
    exact ⟨before.compose after,by rw [CnfTreeContext.depth_compose,one]; omega⟩

theorem useful_cnf_iff_complete_occurrence (a : g.NT) :
    UsefulCNFVariable g a ↔
      Nonempty (CnfTreeContext g g.initial a × ParseTree g (.nonterminal a)) := by
  constructor
  · rintro ⟨⟨tree⟩,reach⟩
    obtain ⟨context⟩ := productive_path_context reach
    exact ⟨context,tree⟩
  · rintro ⟨context,tree⟩
    have initialUseful : UsefulCNFVariable g g.initial := ⟨⟨context.plug tree⟩,.refl⟩
    have path := context.usefulPath tree initialUseful
    exact ⟨⟨tree⟩, Relation.ReflTransGen.mono (fun _ _ edge => edge.2) path⟩

private theorem word_power_length (w : List T) (n : ℕ) : (word_power w n).length = n*w.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [word_power_succ,List.length_append,ih,Nat.succ_mul]

theorem useful_source_of_path {a b : g.NT} (path : Relation.TransGen (UsefulCNFEdge g) a b) :
    UsefulCNFVariable g a := by
  induction path with
  | single edge => exact edge.1
  | tail _ _ ih => exact ih

theorem useful_cycle_infinite (normal : InChomskyNormalForm g) (cycle : UsefulCNFCycle g) :
    Set.Infinite (g.language : Set (List T)) := by
  obtain ⟨a,cycle⟩ := cycle
  obtain ⟨loop,positive⟩ := useful_path_positive_context cycle
  have useful : UsefulCNFVariable g a := useful_source_of_path cycle
  obtain ⟨outside,inside⟩ := (useful_cnf_iff_complete_occurrence a).mp useful
  let word (k : ℕ) := (outside.plug (loop.iterate inside k)).yield
  have members (k : ℕ) : word k ∈ g.language :=
    (language_iff_parse_tree _).mpr ⟨outside.plug (loop.iterate inside k),rfl⟩
  have growth (k : ℕ) : (word k).length =
      outside.before.length + inside.yield.length + outside.after.length +
        k*(loop.before.length+loop.after.length) := by
    dsimp only [word]
    rw [CnfTreeContext.plug_yield,CnfTreeContext.iterate_yield]
    simp only [List.length_append,word_power_length,Nat.mul_add]
    omega
  have grow : 0 < loop.before.length + loop.after.length := by
    simpa only [List.length_append] using loop.flanks_positive normal inside positive
  have injective : Function.Injective word := by
    intro k l eq
    have equalLength := congrArg List.length eq
    rw [growth,growth] at equalLength
    exact Nat.eq_of_mul_eq_mul_right grow (Nat.add_left_cancel equalLength)
  exact Set.infinite_of_injective_forall_mem injective members

noncomputable def usefulVariables (g : ContextFreeGrammar T) [Fintype g.NT] : Finset g.NT := by
  classical
  exact Finset.univ.filter (UsefulCNFVariable g)

theorem mem_usefulVariables [Fintype g.NT] {a : g.NT} :
    a ∈ usefulVariables g ↔ UsefulCNFVariable g a := by
  classical
  simp [usefulVariables]

private theorem repeated_useful_labels {A : Type*} (labels : List A) (repeatFound : ¬ labels.Nodup) :
    ∃ lead a middle tail, labels = lead ++ a :: (middle ++ a :: tail) := by
  classical
  induction labels with
  | nil => exact (repeatFound List.nodup_nil).elim
  | cons a rest ih =>
    by_cases here : a ∈ rest
    · obtain ⟨middle,tail,rfl⟩ := List.append_of_mem here
      exact ⟨[],a,middle,tail,rfl⟩
    · obtain ⟨lead,b,middle,tail,rfl⟩ := ih (fun h => repeatFound (List.nodup_cons.mpr ⟨here,h⟩))
      exact ⟨a :: lead,b,middle,tail,rfl⟩

theorem CnfLongestSpine.useful_nodup {a : g.NT} {tree : ParseTree g (.nonterminal a)}
    {labels : List g.NT} (spine : CnfLongestSpine g tree labels) (useful : UsefulCNFVariable g a)
    (acyclic : ¬ UsefulCNFCycle g) : labels.Nodup := by
  by_contra! repeatFound
  obtain ⟨lead,b,middle,endLabels,parts⟩ := repeated_useful_labels labels repeatFound
  obtain ⟨outside,outer,_,_,found⟩ := spine.cut parts
  obtain ⟨loop,inner,_,positive,_⟩ := found.cut
    (leading := b :: middle) (rest := endLabels) (b := b) (by rfl)
  have path := outside.usefulPath outer useful
  have endpoint : UsefulCNFVariable g b := by
    induction path with
    | refl => exact useful
    | tail _ last _ => exact last.finish
  exact acyclic ⟨b,loop.usefulPositivePath inner endpoint (by rw [positive]; simp)⟩

theorem useful_member_of_spine {a b : g.NT} {tree : ParseTree g (.nonterminal a)} {labels : List g.NT}
    (useful : UsefulCNFVariable g a) (spine : CnfLongestSpine g tree labels) (onBranch : b ∈ labels) :
    UsefulCNFVariable g b := by
  obtain ⟨lead,tail,parts⟩ := List.append_of_mem onBranch
  obtain ⟨outside,inside,_,_,_⟩ := spine.cut parts
  have path := outside.usefulPath inside useful
  induction path with
  | refl => exact useful
  | tail _ last _ => exact last.finish

theorem useful_acyclic_length_bound [Fintype g.NT] (normal : InChomskyNormalForm g)
    (acyclic : ¬ UsefulCNFCycle g) {a : g.NT} (useful : UsefulCNFVariable g a)
    (tree : ParseTree g (.nonterminal a)) : tree.yield.length ≤ 2^((usefulVariables g).card-1) := by
  classical
  by_cases empty : tree.yield = []
  · rw [empty]; exact Nat.zero_le _
  · obtain ⟨labels,spine⟩ := cnf_longest_spine normal tree empty
    have subset : labels.toFinset ⊆ usefulVariables g := by
      intro b member
      exact mem_usefulVariables.mpr (useful_member_of_spine useful spine (List.mem_toFinset.mp member))
    have cap := Finset.card_le_card subset
    rw [List.toFinset_card_of_nodup (spine.useful_nodup useful acyclic),spine.length] at cap
    exact (cnf_height_bound normal tree empty).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (Nat.sub_le_sub_right cap 1))

end MathLibrary.MathematicalComputerScience.ContextFree
