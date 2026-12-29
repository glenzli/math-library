import MathLibrary.MathematicalComputerScience.ContextFreePumpingBounds
import Mathlib.Data.Fintype.Card

/-!
# Pumping a repeated variable on a longest Chomsky-normal-form branch

A one-hole context records the real binary rules and the complete sibling
trees. Its depth and two yields track precisely the part that can be repeated.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u

variable {T : Type u} {g : ContextFreeGrammar T}

inductive CnfTreeContext (g : ContextFreeGrammar T) : g.NT → g.NT → Type u where
  | hole (a : g.NT) : CnfTreeContext g a a
  | left {a b c h : g.NT} (r : binaryProduction g a b c ∈ g.rules)
      (inner : CnfTreeContext g b h) (right : ParseTree g (.nonterminal c)) : CnfTreeContext g a h
  | right {a b c h : g.NT} (r : binaryProduction g a b c ∈ g.rules)
      (left : ParseTree g (.nonterminal b)) (inner : CnfTreeContext g c h) : CnfTreeContext g a h

namespace CnfTreeContext

def plug {a h : g.NT} (context : CnfTreeContext g a h) (tree : ParseTree g (.nonterminal h)) :
    ParseTree g (.nonterminal a) :=
  match context with
  | .hole _ => tree
  | .left rule inside sibling => binaryTree rule (inside.plug tree) sibling
  | .right rule sibling inside => binaryTree rule sibling (inside.plug tree)

def depth {a h : g.NT} : CnfTreeContext g a h → ℕ
  | .hole _ => 0
  | .left _ inside _ | .right _ _ inside => inside.depth + 1

def before {a h : g.NT} : CnfTreeContext g a h → List T
  | .hole _ => []
  | .left _ inside _ => inside.before
  | .right _ sibling inside => sibling.yield ++ inside.before

def after {a h : g.NT} : CnfTreeContext g a h → List T
  | .hole _ => []
  | .left _ inside sibling => inside.after ++ sibling.yield
  | .right _ _ inside => inside.after

theorem plug_yield {a h : g.NT} (context : CnfTreeContext g a h) (tree : ParseTree g (.nonterminal h)) :
    (context.plug tree).yield = context.before ++ tree.yield ++ context.after := by
  induction context with
  | hole => simp [plug,before,after]
  | left _ _ _ ih => simp [plug,before,after,binaryTree_yield,ih,List.append_assoc]
  | right _ _ _ ih => simp [plug,before,after,binaryTree_yield,ih,List.append_assoc]

theorem flanks_positive (normal : InChomskyNormalForm g) {a h : g.NT}
    (context : CnfTreeContext g a h) (tree : ParseTree g (.nonterminal h))
    (positive : 0 < context.depth) : 0 < (context.before ++ context.after).length := by
  cases context with
  | hole => exact (Nat.lt_irrefl 0 positive).elim
  | left rule inside right =>
    have sibling := (cnf_child_nonempty normal rule (inside.plug tree) right).2
    have siblingLength := List.length_pos_iff.mpr sibling
    simp only [before,after,List.length_append]
    omega
  | right rule left inside =>
    have sibling := (cnf_child_nonempty normal rule left (inside.plug tree)).1
    have siblingLength := List.length_pos_iff.mpr sibling
    simp only [before,after,List.length_append]
    omega

def iterate {a : g.NT} (context : CnfTreeContext g a a) (tree : ParseTree g (.nonterminal a)) :
    ℕ → ParseTree g (.nonterminal a)
  | 0 => tree
  | n+1 => context.plug (context.iterate tree n)

theorem iterate_yield {a : g.NT} (context : CnfTreeContext g a a) (tree : ParseTree g (.nonterminal a))
    (n : ℕ) : (context.iterate tree n).yield = word_power context.before n ++ tree.yield ++ word_power context.after n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    rw [iterate,plug_yield,ih,word_power_succ_left context.before,word_power_succ context.after]
    simp only [List.append_assoc]

end CnfTreeContext

theorem binary_nonterminal_height {a b c : g.NT} (present : binaryProduction g a b c ∈ g.rules)
    (left : ParseTree g (.nonterminal b)) (right : ParseTree g (.nonterminal c)) :
    (binaryTree present left right).nonterminalHeight = max left.nonterminalHeight right.nonterminalHeight + 1 := by
  change max left.nonterminalHeight (max right.nonterminalHeight 0) + 1 = _
  rw [Nat.max_zero]

inductive CnfLongestSpine (g : ContextFreeGrammar T) :
    {a : g.NT} → ParseTree g (.nonterminal a) → List g.NT → Prop where
  | lexical {a : g.NT} {letter : T} (present : lexicalProduction g a letter ∈ g.rules) :
      CnfLongestSpine g (lexicalTree present) [a]
  | left {a b c : g.NT} {labels : List g.NT} (present : binaryProduction g a b c ∈ g.rules)
      {first : ParseTree g (.nonterminal b)} (second : ParseTree g (.nonterminal c))
      (higher : second.nonterminalHeight ≤ first.nonterminalHeight) (spine : CnfLongestSpine g first labels) :
      CnfLongestSpine g (binaryTree present first second) (a :: labels)
  | right {a b c : g.NT} {labels : List g.NT} (present : binaryProduction g a b c ∈ g.rules)
      (first : ParseTree g (.nonterminal b)) {second : ParseTree g (.nonterminal c)}
      (higher : first.nonterminalHeight ≤ second.nonterminalHeight) (spine : CnfLongestSpine g second labels) :
      CnfLongestSpine g (binaryTree present first second) (a :: labels)

theorem CnfLongestSpine.length {a : g.NT} {tree : ParseTree g (.nonterminal a)} {labels : List g.NT}
    (spine : CnfLongestSpine g tree labels) : labels.length = tree.nonterminalHeight := by
  induction spine with
  | lexical => rfl
  | left present _ higher _ ih => simpa only [List.length_cons,binary_nonterminal_height present,max_eq_left higher] using congrArg (· + 1) ih
  | right present _ higher _ ih => simpa only [List.length_cons,binary_nonterminal_height present,max_eq_right higher] using congrArg (· + 1) ih

theorem CnfLongestSpine.nonempty_yield {a : g.NT} {tree : ParseTree g (.nonterminal a)} {labels : List g.NT}
    (spine : CnfLongestSpine g tree labels) : tree.yield ≠ [] := by
  induction spine with
  | lexical => exact List.cons_ne_nil _ _
  | left present _ _ _ ih =>
    rw [binaryTree_yield present]
    exact fun empty => ih (List.append_eq_nil_iff.mp empty).1
  | right present _ _ _ ih =>
    rw [binaryTree_yield present]
    exact fun empty => ih (List.append_eq_nil_iff.mp empty).2

theorem cnf_longest_spine (normal : InChomskyNormalForm g) {a : g.NT}
    (tree : ParseTree g (.nonterminal a)) (reads : tree.yield ≠ []) :
    ∃ labels, CnfLongestSpine g tree labels := by
  have existence (budget : ℕ) : ∀ {b : g.NT} (t : ParseTree g (.nonterminal b)),
      t.rules.length ≤ budget → t.yield ≠ [] → ∃ labels, CnfLongestSpine g t labels := by
    induction budget using Nat.strong_induction_on with
    | h budget smaller =>
      intro root t size nonempty
      rcases cnf_tree_cases normal t with ⟨_,present,rfl⟩ | ⟨letter,present,rfl⟩ |
        ⟨b,c,present,left,right,rfl⟩
      · exact (nonempty rfl).elim
      · exact ⟨[root],.lexical present⟩
      · rw [binaryTree_rules,List.length_cons,List.length_append] at size
        have children := cnf_child_nonempty normal present left right
        rcases le_total left.nonterminalHeight right.nonterminalHeight with higher | higher
        · obtain ⟨labels,path⟩ := smaller right.rules.length (by omega) right le_rfl children.2
          exact ⟨root :: labels,.right present left higher path⟩
        · obtain ⟨labels,path⟩ := smaller left.rules.length (by omega) left le_rfl children.1
          exact ⟨root :: labels,.left present right higher path⟩
  exact existence tree.rules.length tree le_rfl reads

theorem CnfLongestSpine.cut {a : g.NT} {tree : ParseTree g (.nonterminal a)} {labels : List g.NT}
    (spine : CnfLongestSpine g tree labels) {leading rest : List g.NT} {b : g.NT}
    (split : labels = leading ++ b :: rest) :
    ∃ (outside : CnfTreeContext g a b) (inside : ParseTree g (.nonterminal b)),
      outside.plug inside = tree ∧ outside.depth = leading.length ∧ CnfLongestSpine g inside (b :: rest) := by
  induction spine generalizing leading with
  | @lexical root letter present =>
    cases leading with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj split
      exact ⟨.hole _,_,rfl,rfl,.lexical present⟩
    | cons first tail =>
      have eq := (List.cons.inj split).2
      have length := congrArg List.length eq
      simp at length
  | @left root first second labels present t sibling high path ih =>
    cases leading with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj split
      exact ⟨.hole _,_,rfl,rfl,.left present sibling high path⟩
    | cons first tail =>
      obtain ⟨outside,inside,eq,depth,spine⟩ := ih (List.cons.inj split).2
      exact ⟨.left present outside sibling,inside,congrArg (fun tree => binaryTree present tree sibling) eq,
        congrArg (· + 1) depth,spine⟩
  | @right root first second labels present sibling t high path ih =>
    cases leading with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj split
      exact ⟨.hole _,_,rfl,rfl,.right present sibling high path⟩
    | cons first tail =>
      obtain ⟨outside,inside,eq,depth,spine⟩ := ih (List.cons.inj split).2
      exact ⟨.right present sibling outside,inside,congrArg (fun tree => binaryTree present sibling tree) eq,
        congrArg (· + 1) depth,spine⟩

private theorem repeated_labels {A : Type*} (labels : List A) (hasRepeat : ¬ labels.Nodup) :
    ∃ lead a middle tail, labels = lead ++ a :: middle ++ a :: tail := by
  classical
  induction labels with
  | nil => exact (hasRepeat List.nodup_nil).elim
  | cons a rest ih =>
    by_cases here : a ∈ rest
    · obtain ⟨middle,tail,rfl⟩ := List.append_of_mem here
      exact ⟨[],a,middle,tail,rfl⟩
    · have remaining : ¬ rest.Nodup := fun h => hasRepeat (List.nodup_cons.mpr ⟨here,h⟩)
      obtain ⟨lead,b,middle,tail,rfl⟩ := ih remaining
      exact ⟨a :: lead,b,middle,tail,rfl⟩

/-- Math Workspace anchor: h-6fa159c6fa72727b (cnf_context_free_pumps). -/
theorem cnf_context_free_pumps [Fintype g.NT] (normal : InChomskyNormalForm g) :
    CFLPumpsAt g.language (2 ^ Fintype.card g.NT) := by
  classical
  let m := Fintype.card g.NT
  have powPositive : 0 < 2^m := Nat.two_pow_pos _
  refine ⟨powPositive,?_⟩
  intro word good long
  obtain ⟨tree,rfl⟩ := (language_iff_parse_tree (g := g) word).mp good
  have reads : tree.yield ≠ [] := by
    intro empty
    rw [empty] at long
    exact (Nat.not_le_of_lt powPositive) long
  obtain ⟨labels,spine⟩ := cnf_longest_spine normal tree reads
  have many : m+1 ≤ labels.length := by
    by_contra! few
    have less : tree.nonterminalHeight-1 < m := by
      have height := spine.length
      have pos := nonterminal_height_pos tree
      omega
    exact (Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < (2:ℕ)) less))
      (long.trans (cnf_height_bound normal tree reads))
  let k := labels.length - (m+1)
  have bottomLength : (labels.drop k).length = m+1 := by
    rw [List.length_drop]
    dsimp [k]
    omega
  cases bottom : labels.drop k with
  | nil => rw [bottom] at bottomLength; simp at bottomLength
  | cons root tail =>
    have split : labels = labels.take k ++ root :: tail := by rw [← bottom,List.take_append_drop]
    obtain ⟨above,small,plugSmall,_,smallSpine⟩ := spine.cut split
    have smallHeight : small.nonterminalHeight = m+1 := by
      rw [← smallSpine.length,← bottom,bottomLength]
    have hasRepeat : ¬ (root :: tail).Nodup := by
      intro nodup
      have bound := Finset.card_le_univ (root :: tail).toFinset
      rw [List.toFinset_card_of_nodup nodup,← bottom,bottomLength] at bound
      omega
    obtain ⟨lead,a,middle,trail,decomp⟩ := repeated_labels (root :: tail) hasRepeat
    have splitFirst : root :: tail = lead ++ a :: (middle ++ a :: trail) := by
      simpa only [List.append_assoc,List.cons_append] using decomp
    obtain ⟨aboveRepeat,outer,plugOuter,_,outerSpine⟩ := smallSpine.cut splitFirst
    have splitSecond : a :: (middle ++ a :: trail) = (a :: middle) ++ a :: trail := rfl
    obtain ⟨loop,inner,plugInner,depth,_⟩ := outerSpine.cut splitSecond
    let u := above.before ++ aboveRepeat.before
    let z := aboveRepeat.after ++ above.after
    refine ⟨u,loop.before,inner.yield,loop.after,z,⟨?_,?_,?_⟩,?_⟩
    · rw [← plugSmall,CnfTreeContext.plug_yield,← plugOuter,CnfTreeContext.plug_yield,
        ← plugInner,CnfTreeContext.plug_yield]
      simp only [u,z,List.append_assoc]
    · rw [← CnfTreeContext.plug_yield,plugInner]
      have smaller : outer.yield.length ≤ small.yield.length := by
        rw [← plugOuter,CnfTreeContext.plug_yield,List.length_append,List.length_append]
        omega
      have bound := cnf_height_bound normal small smallSpine.nonempty_yield
      rw [smallHeight,Nat.add_sub_cancel] at bound
      exact smaller.trans bound
    · exact loop.flanks_positive normal inner (by rw [depth]; simp)
    · intro n
      apply (language_iff_parse_tree (g := g) _).mpr
      refine ⟨above.plug (aboveRepeat.plug (loop.iterate inner n)),?_⟩
      rw [CnfTreeContext.plug_yield,CnfTreeContext.plug_yield,CnfTreeContext.iterate_yield]
      simp only [u,z,List.append_assoc]

end MathLibrary.MathematicalComputerScience.ContextFree
