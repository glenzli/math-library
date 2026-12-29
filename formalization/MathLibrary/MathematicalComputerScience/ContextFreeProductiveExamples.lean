import MathLibrary.MathematicalComputerScience.ContextFreeMarking
import MathLibrary.MathematicalComputerScience.ContextFreeNormalForm

/-!
# Productive marking, reachability, and an empty side branch

The first example exposes a false edge before pruning unproductive rules.
The second has a reachable cycle and a side branch generating the empty
word, so the cycle does not increase the length of any terminal output.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

/-- Math Workspace anchor: h-197be4da2b562c98 (first productive mark uses earlier). -/
theorem first_productive_mark_uses_earlier [DecidableEq g.NT] {n : ℕ} {a : g.NT}
    (new : a ∈ marks g true (n + 1)) (notBefore : a ∉ marks g true n) :
    ∃ rhs, (⟨a,rhs⟩ : ContextFreeRule T g.NT) ∈ g.rules ∧
      rhs.all (enabled true (marks g true n)) = true :=
  (mem_markStep.mp new).resolve_left notBefore

def retainProductiveRules (g : ContextFreeGrammar T) [DecidableEq g.NT] [Fintype g.NT] :
    Finset (ContextFreeRule T g.NT) :=
  let known := marks g true (Fintype.card g.NT)
  g.rules.filter (fun rule => rule.input ∈ known ∧ rule.output.all (enabled true known) = true)

def RuleDependency {N : Type} (productions : Finset (ContextFreeRule T N)) (a b : N) : Prop :=
  ∃ rule ∈ productions, rule.input = a ∧ Symbol.nonterminal b ∈ rule.output

abbrev firstMarkGrammar : ContextFreeGrammar (Fin 3) where
  NT := Fin 4
  initial := 0
  rules := {⟨0,[.nonterminal 1,.nonterminal 2]⟩,⟨0,[.terminal 0]⟩,⟨1,[.terminal 1]⟩,
    ⟨2,[.nonterminal 2,.nonterminal 3]⟩,⟨3,[.terminal 2]⟩}

theorem firstMark_grammar_normal : InChomskyNormalForm firstMarkGrammar := by
  constructor
  · unfold FreshStart; decide
  · decide

/-- Math Workspace anchor: h-7790d7e0cd05ec12 (firstMark round and stable). -/
theorem firstMark_round_and_stable :
    marks firstMarkGrammar true 1 = {0,1,3} ∧
      marks firstMarkGrammar true 4 = {0,1,3} := by decide

theorem firstMark_b_never_productive :
    ¬ ∃ word : List (Fin 3), firstMarkGrammar.Derives [.nonterminal 2] (word.map Symbol.terminal) := by
  rw [← productive_marks_exact (g := firstMarkGrammar) 2]
  decide

theorem firstMark_filtered_rules :
    retainProductiveRules firstMarkGrammar =
      {lexicalProduction firstMarkGrammar 0 0, lexicalProduction firstMarkGrammar 1 1,
        lexicalProduction firstMarkGrammar 3 2} := by decide

theorem firstMark_before_pruning_c_reachable :
    Relation.ReflTransGen (RuleDependency firstMarkGrammar.rules) (0 : Fin 4) 3 := by
  have first : RuleDependency firstMarkGrammar.rules (0 : Fin 4) 2 :=
    ⟨binaryProduction firstMarkGrammar 0 1 2,by decide,rfl,by decide⟩
  have second : RuleDependency firstMarkGrammar.rules (2 : Fin 4) 3 :=
    ⟨binaryProduction firstMarkGrammar 2 2 3,by decide,rfl,by decide⟩
  exact (Relation.ReflTransGen.single first).tail second

/-- Math Workspace anchor: h-7790d7e0cd05ec12 (firstMark after pruning reachable). -/
theorem firstMark_after_pruning_reachable (a : Fin 4) :
    Relation.ReflTransGen (RuleDependency (retainProductiveRules firstMarkGrammar)) (0 : Fin 4) a ↔ a = 0 := by
  have noEdges (p q : Fin 4) : ¬ RuleDependency (retainProductiveRules firstMarkGrammar) p q := by
    rintro ⟨rule,member,_,contains⟩
    rw [firstMark_filtered_rules] at member
    rcases Finset.mem_insert.mp member with rfl | rest
    · cases (List.mem_singleton.mp contains)
    rcases Finset.mem_insert.mp rest with rfl | last
    · cases (List.mem_singleton.mp contains)
    have equals := Finset.mem_singleton.mp last
    subst rule
    cases (List.mem_singleton.mp contains)
  constructor
  · intro path
    cases path with
    | refl => rfl
    | tail _ edge => exact (noEdges _ _ edge).elim
  · rintro rfl
    exact .refl

/-- Math Workspace anchor: h-7790d7e0cd05ec12 (firstMark language exact). -/
theorem firstMark_language_exact : firstMarkGrammar.language = ({[0]} : Language (Fin 3)) := by
  ext word
  rw [language_iff_parse_tree]
  constructor
  · rintro ⟨tree,rfl⟩
    rcases cnf_tree_cases firstMark_grammar_normal tree with ⟨_,present,_⟩ | ⟨letter,present,rfl⟩ |
        ⟨b,c,present,left,right,rfl⟩
    · exact (by decide : emptyProduction firstMarkGrammar 0 ∉ firstMarkGrammar.rules) present |>.elim
    · have symbol : letter = 0 := by
        simpa [firstMarkGrammar, lexicalProduction, Finset.mem_insert, Finset.mem_singleton,
          ContextFreeRule.mk.injEq] using present
      rw [lexicalTree_yield, symbol]
      rfl
    · have children : b = 1 ∧ c = 2 := by
        simpa [firstMarkGrammar, binaryProduction, Finset.mem_insert, Finset.mem_singleton,
          ContextFreeRule.mk.injEq] using present
      obtain ⟨rfl,rfl⟩ := children
      exact (firstMark_b_never_productive ⟨right.yield,right.derives⟩).elim
  · intro member
    obtain rfl : word = [0] := member
    exact ⟨lexicalTree (g := firstMarkGrammar) (a := 0) (letter := 0) (by decide),rfl⟩

def symbolMeaning (value : g.NT → List T) : SententialSymbol g → List T
  | .terminal t => [t]
  | .nonterminal a => value a

theorem derives_preserves_meaning (value : g.NT → List T)
    (rule_sound : ∀ r ∈ g.rules, value r.input = r.output.flatMap (symbolMeaning (g := g) value))
    {source target : List (SententialSymbol g)} (path : g.Derives source target) :
    source.flatMap (symbolMeaning (g := g) value) = target.flatMap (symbolMeaning (g := g) value) := by
  induction path with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨r,present,rewrites⟩ := step
    obtain ⟨p,q,rfl,rfl⟩ := rewrites.exists_parts
    exact ih.trans (by simp only [List.flatMap_append, List.flatMap_singleton, symbolMeaning, rule_sound r present])

abbrev emptyFlankGrammar : ContextFreeGrammar Unit where
  NT := Fin 3
  initial := 0
  rules := {⟨0,[.nonterminal 1]⟩,⟨1,[.nonterminal 1,.nonterminal 2]⟩,
    ⟨1,[.terminal ()]⟩,⟨2,[]⟩}

def emptyFlankMeaning (a : Fin 3) : List Unit := if a = 2 then [] else [()]

theorem emptyFlank_meaning_preserved (r : ContextFreeRule Unit (Fin 3)) (member : r ∈ emptyFlankGrammar.rules) :
    emptyFlankMeaning r.input = r.output.flatMap (symbolMeaning (g := emptyFlankGrammar) emptyFlankMeaning) := by
  change r ∈ ({⟨0,[.nonterminal 1]⟩,⟨1,[.nonterminal 1,.nonterminal 2]⟩,
    ⟨1,[.terminal ()]⟩,⟨2,[]⟩} : Finset (ContextFreeRule Unit (Fin 3))) at member
  simp only [Finset.mem_insert,Finset.mem_singleton] at member
  rcases member with rfl | rfl | rfl | rfl <;> rfl

def emptyFlankLeaf : ParseTree emptyFlankGrammar (.nonterminal 2) :=
  emptyTree (g := emptyFlankGrammar) (a := 2) (by decide)

def emptyFlankWitness : ParseTree emptyFlankGrammar (.nonterminal 0) :=
  ParseTree.production (g := emptyFlankGrammar) 0 [.nonterminal 1] (by decide)
    (.cons
      (binaryTree (g := emptyFlankGrammar) (a := 1) (b := 1) (c := 2) (by decide)
        (lexicalTree (g := emptyFlankGrammar) (a := 1) (letter := ()) (by decide))
        emptyFlankLeaf) .nil)

theorem flatmap_terminal_meaning (value : g.NT → List T) (word : List T) :
    (word.map Symbol.terminal).flatMap (symbolMeaning (g := g) value) = word := by
  induction word with
  | nil => rfl
  | cons t tail ih => exact congrArg (List.cons t) ih

/-- Math Workspace anchor: h-01c2f2937a1ada5e (emptyFlank singleton language). -/
theorem emptyFlank_singleton_language : emptyFlankGrammar.language = ({[()]} : Language Unit) := by
  ext word
  constructor
  · intro member
    have preserves := derives_preserves_meaning emptyFlankMeaning emptyFlank_meaning_preserved
      ((emptyFlankGrammar.mem_language_iff word).mp member)
    rw [flatmap_terminal_meaning] at preserves
    exact preserves.symm
  · intro member
    obtain rfl : word = [()] := member
    exact (language_iff_parse_tree [()]).mpr ⟨emptyFlankWitness,rfl⟩

/-- Math Workspace anchor: h-01c2f2937a1ada5e (emptyFlank cycle is useful). -/
theorem emptyFlank_cycle_is_useful :
    (∀ a : Fin 3, a ∈ marks emptyFlankGrammar true 3) ∧
      RuleDependency (retainProductiveRules emptyFlankGrammar) (0 : Fin 3) 1 ∧
      RuleDependency (retainProductiveRules emptyFlankGrammar) (1 : Fin 3) 1 ∧
      RuleDependency (retainProductiveRules emptyFlankGrammar) (1 : Fin 3) 2 := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · exact ⟨⟨0,[.nonterminal 1]⟩,by decide,rfl,by decide⟩
  · exact ⟨binaryProduction emptyFlankGrammar 1 1 2,by decide,rfl,by decide⟩
  · exact ⟨binaryProduction emptyFlankGrammar 1 1 2,by decide,rfl,by decide⟩

/-- Math Workspace anchor: h-01c2f2937a1ada5e (emptyFlank leaf only empty). -/
theorem emptyFlank_leaf_only_empty (tree : ParseTree emptyFlankGrammar (.nonterminal 2)) :
    tree.yield = [] := by
  have preserves := derives_preserves_meaning emptyFlankMeaning emptyFlank_meaning_preserved tree.derives
  rw [flatmap_terminal_meaning] at preserves
  exact preserves.symm

theorem emptyFlank_start_is_unit :
    IsUnitProduction (g := emptyFlankGrammar) ⟨0,[.nonterminal 1]⟩ :=
  ⟨1,rfl⟩

theorem emptyFlank_not_initial_empty : ¬ OnlyInitialEmpty emptyFlankGrammar := by
  intro only
  have impossible : (2 : Fin 3) = 0 :=
    only (emptyProduction emptyFlankGrammar 2) (by decide) rfl
  exact (by decide : (2 : Fin 3) ≠ 0) impossible

end MathLibrary.MathematicalComputerScience.ContextFree
