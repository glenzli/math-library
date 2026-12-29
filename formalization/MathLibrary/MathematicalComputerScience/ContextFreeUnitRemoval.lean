import MathLibrary.MathematicalComputerScience.ContextFreeEpsilonRemoval

/-!
# Eliminating unit productions by finite graph reachability

A finite marking search follows the actual single-variable productions.
Each original non-unit production is copied to the predecessors of its left
variable. Parse trees collapse unit chains, and old runs restore the chains.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u

variable {T : Type u} {g : ContextFreeGrammar T}

def unitTarget : List (SententialSymbol g) → Option g.NT
  | [.nonterminal b] => some b
  | _ => none

theorem unitTarget_some_iff {rhs : List (SententialSymbol g)} {b : g.NT} :
    unitTarget rhs = some b ↔ rhs = [.nonterminal b] := by
  cases rhs with
  | nil => simp [unitTarget]
  | cons head tail =>
    cases tail <;> cases head <;> simp [unitTarget]

theorem notUnit_iff_target_none {r : ContextFreeRule T g.NT} :
    ¬ IsUnitProduction r ↔ unitTarget r.output = none := by
  constructor
  · intro no
    cases found : unitTarget r.output with
    | none => rfl
    | some b => exact (no ⟨b,unitTarget_some_iff.mp found⟩).elim
  · rintro none ⟨b,isUnit⟩
    have someTarget := unitTarget_some_iff.mpr isUnit
    rw [none] at someTarget
    contradiction

def UnitEdge (g : ContextFreeGrammar T) (a b : g.NT) : Prop :=
  (⟨a,[.nonterminal b]⟩ : ContextFreeRule T g.NT) ∈ g.rules

abbrev UnitPath (g : ContextFreeGrammar T) := Relation.ReflTransGen (UnitEdge g)

variable [DecidableEq T] [DecidableEq g.NT]

def reversedUnitRule (r : ContextFreeRule T g.NT) : Finset (ContextFreeRule T g.NT) :=
  match unitTarget r.output with
  | none => ∅
  | some target => {⟨target,[.nonterminal r.input]⟩}

abbrev unitSearchGrammar (g : ContextFreeGrammar T) [DecidableEq g.NT] (a : g.NT) : ContextFreeGrammar T where
  NT := g.NT
  initial := a
  rules := insert (emptyProduction g a) (g.rules.biUnion reversedUnitRule)

theorem unitSearchGrammar_rules {a b : g.NT} {rhs : List (SententialSymbol g)} :
    (⟨b,rhs⟩ : ContextFreeRule T g.NT) ∈ (unitSearchGrammar g a).rules ↔
      (b = a ∧ rhs = []) ∨ ∃ c : g.NT, UnitEdge g c b ∧ rhs = [.nonterminal c] := by
  rw [show (unitSearchGrammar g a).rules =
    insert (emptyProduction g a) (g.rules.biUnion reversedUnitRule) from rfl,
    Finset.mem_insert,ContextFreeRule.mk.injEq]
  apply or_congr_right
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨old,rhsOld⟩,present,member⟩
    rw [reversedUnitRule] at member
    cases found : unitTarget rhsOld with
    | none => simp only [found,Finset.notMem_empty] at member
    | some target =>
      simp only [found,Finset.mem_singleton] at member
      have sameInput : b = target := congrArg ContextFreeRule.input member
      have reads : rhs = [.nonterminal old] := congrArg ContextFreeRule.output member
      subst b
      obtain rfl := unitTarget_some_iff.mp found
      exact ⟨old,present,reads⟩
  · rintro ⟨c,h,rfl⟩
    exact ⟨⟨c,[.nonterminal b]⟩,h,by simp [reversedUnitRule,unitTarget]⟩

theorem unitMarksSound (a : g.NT) (round : ℕ) :
    ∀ b ∈ marks (unitSearchGrammar g a) false round, UnitPath g a b := by
  induction round with
  | zero => intro b member; exact (Finset.notMem_empty b member).elim
  | succ round ih =>
    intro b member
    rcases mem_markStep.mp member with known | ⟨rhs,present,allowed⟩
    · exact ih b known
    · rcases (unitSearchGrammar_rules (g := g) (a := a) (b := b) (rhs := rhs)).mp present with
        ⟨same,_⟩ | ⟨c,edge,one⟩
      · rw [same]
      · rw [one] at allowed
        have active : c ∈ marks (unitSearchGrammar g a) false round := by
          simpa [enabled] using allowed
        exact .tail (ih c active) edge

variable [Fintype g.NT]

def unitReachable (g : ContextFreeGrammar T) [DecidableEq g.NT] [Fintype g.NT] (a : g.NT) : Finset g.NT :=
  marks (unitSearchGrammar g a) false (Fintype.card g.NT)

/-- Math Workspace anchor: h-d4b99f85e94fc1e2 (unitReachable_exact). -/
theorem unitReachable_exact (a b : g.NT) : b ∈ unitReachable g a ↔ UnitPath g a b := by
  constructor
  · exact unitMarksSound a (Fintype.card g.NT) b
  · intro path
    have stable : markStep (unitSearchGrammar g a) false (unitReachable g a) = unitReachable g a :=
      (marks_stable_at_card (g := unitSearchGrammar g a) false).symm
    induction path with
    | refl =>
      rw [← stable]
      exact mem_markStep.mpr (Or.inr ⟨[],unitSearchGrammar_rules.mpr (Or.inl ⟨rfl,rfl⟩),rfl⟩)
    | @tail c b _ edge ih =>
      rw [← stable]
      refine mem_markStep.mpr (Or.inr ⟨[.nonterminal c],unitSearchGrammar_rules.mpr
        (Or.inr ⟨c,edge,rfl⟩),?_⟩)
      simpa [enabled] using ih

def unitFreeRules (g : ContextFreeGrammar T) [DecidableEq g.NT] [Fintype g.NT] :
    Finset (ContextFreeRule T g.NT) :=
  (g.rules.filter fun r => (unitTarget r.output).isNone).biUnion fun r =>
    (Finset.univ.filter fun a => r.input ∈ unitReachable g a).image fun a => ⟨a,r.output⟩

def withoutUnit (g : ContextFreeGrammar T) [DecidableEq g.NT] [Fintype g.NT] : ContextFreeGrammar T where
  NT := g.NT
  initial := g.initial
  rules := unitFreeRules g

set_option maxHeartbeats 800000 in
theorem mem_withoutUnit {a : g.NT} {rhs : List (SententialSymbol g)} :
    (⟨a,rhs⟩ : ContextFreeRule T g.NT) ∈ (withoutUnit g).rules ↔
      unitTarget rhs = none ∧ ∃ b, UnitPath g a b ∧ (⟨b,rhs⟩ : ContextFreeRule T g.NT) ∈ g.rules := by
  change (⟨a,rhs⟩ : ContextFreeRule T g.NT) ∈ unitFreeRules g ↔ _
  rw [unitFreeRules,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨b,old⟩,filtered,member⟩
    obtain ⟨xb,reach,eq⟩ := Finset.mem_image.mp member
    have sameInput : xb = a := congrArg ContextFreeRule.input eq
    have sameOutput : old = rhs := congrArg ContextFreeRule.output eq
    subst xb
    subst old
    have accepted := (Finset.mem_filter.mp filtered).2
    cases found : unitTarget rhs with
    | none => exact ⟨rfl,b,(unitReachable_exact a b).mp (Finset.mem_filter.mp reach).2,
        (Finset.mem_filter.mp filtered).1⟩
    | some target => simp [found] at accepted
  · rintro ⟨none,b,path,old⟩
    exact ⟨⟨b,rhs⟩,Finset.mem_filter.mpr ⟨old,by simp [none]⟩,
      Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (unitReachable_exact a b).mpr path⟩,rfl⟩⟩

theorem withoutUnit_has_no_unit_rule {r : ContextFreeRule T g.NT} (mem : r ∈ (withoutUnit g).rules) :
    ¬ IsUnitProduction r := by
  cases r
  exact notUnit_iff_target_none.mpr (mem_withoutUnit.mp mem).1

theorem withoutUnit_fresh (fresh : FreshStart g) : FreshStart (withoutUnit g) := by
  rintro ⟨a,rhs⟩ present
  obtain ⟨_,b,_,old⟩ := mem_withoutUnit.mp present
  exact fresh ⟨b,rhs⟩ old

omit [DecidableEq T] [DecidableEq g.NT] [Fintype g.NT] in
theorem unitPath_to_fresh_start (fresh : FreshStart g) {a : g.NT} (path : UnitPath g a g.initial) :
    a = g.initial := by
  cases path with
  | refl => rfl
  | @tail b _ _ edge => exact (fresh ⟨b,[.nonterminal g.initial]⟩ edge (by simp)).elim

theorem withoutUnit_onlyInitial (fresh : FreshStart g) (only : OnlyInitialEmpty g) :
    OnlyInitialEmpty (withoutUnit g) := by
  rintro ⟨a,rhs⟩ present empty
  obtain ⟨_,b,path,old⟩ := mem_withoutUnit.mp present
  have initial := only ⟨b,rhs⟩ old empty
  exact unitPath_to_fresh_start fresh (initial ▸ path)

omit [DecidableEq T] [DecidableEq g.NT] [Fintype g.NT] in
theorem UnitPath.derives {a b : g.NT} (path : UnitPath g a b) :
    g.Derives [.nonterminal a] [.nonterminal b] := by
  induction path with
  | refl => exact .refl _
  | @tail b c _ edge ih =>
    exact ih.trans_produces ⟨⟨b,[.nonterminal c]⟩,edge,ContextFreeRule.Rewrites.input_output⟩

theorem withoutUnit_derives_old {initial terminal : List (SententialSymbol g)}
    (derives : (withoutUnit g).Derives initial terminal) : g.Derives initial terminal := by
  induction derives with
  | refl => exact .refl _
  | tail _ last ih =>
    obtain ⟨⟨a,rhs⟩,present,rewrites⟩ := last
    obtain ⟨_,b,path,old⟩ := mem_withoutUnit.mp present
    obtain ⟨left,right,rfl,rfl⟩ := rewrites.exists_parts
    have replaces : g.Derives [.nonterminal a] rhs := path.derives.trans_produces
      ⟨⟨b,rhs⟩,old,ContextFreeRule.Rewrites.input_output⟩
    apply ih.trans
    simpa only [List.append_assoc] using (replaces.append_right right).append_left left

omit [DecidableEq T] [DecidableEq g.NT] [Fintype g.NT] in
private theorem unitForest_cons {s : SententialSymbol g} {rhs : List (SententialSymbol g)}
    (trees : ParseForest g (s :: rhs)) : ∃ first tail, trees = .cons first tail := by
  cases trees
  exact ⟨_,_,rfl⟩

omit [DecidableEq T] [DecidableEq g.NT] [Fintype g.NT] in
private theorem unitForest_nil (trees : ParseForest g []) : trees = .nil := by cases trees; rfl

private theorem collapse_children {rhs : List (SententialSymbol g)}
    (trees : ParseForest g rhs)
    (convert : ∀ {a : g.NT} (tree : ParseTree g (.nonterminal a)),
      tree.rules.length ≤ trees.rules.length →
        ∃ newTree : ParseTree (withoutUnit g) (.nonterminal a), newTree.yield = tree.yield) :
    ∃ f : ParseForest (withoutUnit g) rhs, f.yield = trees.yield := by
  induction rhs with
  | nil => rw [unitForest_nil trees]; exact ⟨.nil,rfl⟩
  | cons symbol rhs ih =>
    obtain ⟨head,tail,rfl⟩ := unitForest_cons trees
    have boundTail : tail.rules.length ≤ (ParseForest.cons head tail).rules.length := by
      simp only [ParseForest.rules,List.length_append]
      exact Nat.le_add_left _ _
    obtain ⟨f,fReads⟩ := ih tail (fun tree bound => convert tree (bound.trans boundTail))
    cases symbol with
    | terminal letter =>
      cases head
      exact ⟨.cons (.terminal letter) f, congrArg (List.cons letter) fReads⟩
    | nonterminal a =>
      obtain ⟨tree,reads⟩ := convert head (by
        simp only [ParseForest.rules,List.length_append]
        exact Nat.le_add_right _ _)
      exact ⟨.cons tree f,congrArg₂ List.append reads fReads⟩

theorem collapse_unit_tree {a b : g.NT} (path : UnitPath g a b)
    (tree : ParseTree g (.nonterminal b)) :
    ∃ newTree : ParseTree (withoutUnit g) (.nonterminal a), newTree.yield = tree.yield := by
  have within (budget : ℕ) :
      ∀ {c d : g.NT} (p : UnitPath g c d) (old : ParseTree g (.nonterminal d)),
        old.rules.length ≤ budget → ∃ newTree : ParseTree (withoutUnit g) (.nonterminal c),
          newTree.yield = old.yield := by
    induction budget using Nat.strong_induction_on with
    | h budget ih =>
      intro c d path old bounded
      cases old with
      | production _ rhs rule trees =>
        change trees.rules.length + 1 ≤ budget at bounded
        cases target : unitTarget rhs with
        | none =>
          obtain ⟨children,reads⟩ := collapse_children trees fun t bound =>
            ih t.rules.length (by omega) .refl t le_rfl
          exact ⟨ParseTree.production (g := withoutUnit g) c rhs (mem_withoutUnit.mpr ⟨target,d,path,rule⟩) children,reads⟩
        | some e =>
          obtain rfl := unitTarget_some_iff.mp target
          obtain ⟨first,tail,rfl⟩ := unitForest_cons trees
          rw [unitForest_nil tail] at bounded ⊢
          simp only [ParseTree.yield,ParseForest.yield,ParseForest.rules,List.append_nil] at bounded ⊢
          exact ih first.rules.length (by omega) (.tail path rule) first le_rfl
  exact within tree.rules.length path tree le_rfl

/-- Math Workspace anchor: h-d4b99f85e94fc1e2 (withoutUnit_language). -/
theorem withoutUnit_language : (withoutUnit g).language = g.language := by
  ext word
  constructor
  · exact withoutUnit_derives_old
  · intro old
    obtain ⟨tree,reads⟩ := (language_iff_parse_tree (g := g) word).mp old
    obtain ⟨newTree,equal⟩ := collapse_unit_tree (.refl : UnitPath g g.initial g.initial) tree
    exact (language_iff_parse_tree (g := withoutUnit g) word).mpr ⟨newTree,equal.trans reads⟩

end MathLibrary.MathematicalComputerScience.ContextFree
