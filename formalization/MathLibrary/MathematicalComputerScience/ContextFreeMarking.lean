import MathLibrary.MathematicalComputerScience.ContextFreeDerivationTrees
import Mathlib.Data.Fintype.Card

/-!
# Finite marking of nullable and productive nonterminals

Starting from the empty set, each round adds the inputs of enabled
productions. In the nullable calculation terminal symbols are never
enabled. In the productive calculation they are enabled from the start.
The first successful round supplies an actual complete tree.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

def enabled [DecidableEq g.NT] (terminalAllowed : Bool) (known : Finset g.NT) :
    SententialSymbol g → Bool
  | .terminal _ => terminalAllowed
  | .nonterminal a => decide (a ∈ known)

def markStep (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (terminalAllowed : Bool) (known : Finset g.NT) : Finset g.NT :=
  known ∪ (g.rules.filter (fun rule => rule.output.all (enabled terminalAllowed known))).image ContextFreeRule.input

def marks (g : ContextFreeGrammar T) [DecidableEq g.NT] (terminalAllowed : Bool) : ℕ → Finset g.NT
  | 0 => ∅
  | round + 1 => markStep g terminalAllowed (marks g terminalAllowed round)

theorem mem_markStep [DecidableEq g.NT] {allow : Bool} {known : Finset g.NT} {a : g.NT} :
    a ∈ markStep g allow known ↔ a ∈ known ∨
      ∃ rhs, (⟨a,rhs⟩ : ContextFreeRule T g.NT) ∈ g.rules ∧ rhs.all (enabled allow known) = true := by
  rw [markStep, Finset.mem_union]
  apply or_congr_right
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨input, rhs⟩, member, rfl⟩
    exact ⟨rhs, Finset.mem_filter.mp member⟩
  · rintro ⟨rhs, present, available⟩
    exact ⟨⟨a,rhs⟩, Finset.mem_filter.mpr ⟨present, available⟩, rfl⟩

theorem enabled_mono [DecidableEq g.NT] {allow : Bool} {left right : Finset g.NT} (more : left ⊆ right)
    {s : SententialSymbol g} : enabled allow left s = true → enabled allow right s = true := by
  cases s with
  | terminal _ => exact id
  | nonterminal a =>
    intro active
    exact decide_eq_true (more (of_decide_eq_true active))

theorem marks_succ_subset [DecidableEq g.NT] (allow : Bool) (n : ℕ) :
    marks g allow n ⊆ marks g allow (n + 1) :=
  fun _ member => mem_markStep.mpr (Or.inl member)

theorem marks_mono [DecidableEq g.NT] (allow : Bool) : Monotone (marks g allow) := by
  intro k n le
  induction le with
  | refl => rfl
  | step _ ih => exact ih.trans (marks_succ_subset allow _)

def AllowedYield (terminalAllowed : Bool) (word : List T) : Prop :=
  terminalAllowed = true ∨ word = []

theorem AllowedYield.append {allow : Bool} {x y : List T}
    (left : AllowedYield allow x) (right : AllowedYield allow y) :
    AllowedYield allow (x ++ y) := by
  rcases left with yes | rfl
  · exact Or.inl yes
  · exact right

theorem AllowedYield.of_append {allow : Bool} {x y : List T} (both : AllowedYield allow (x ++ y)) :
    AllowedYield allow x ∧ AllowedYield allow y := by
  rcases both with yes | empty
  · exact ⟨Or.inl yes, Or.inl yes⟩
  · obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp empty
    exact ⟨Or.inr rfl, Or.inr rfl⟩

private theorem forest_of_enabled [DecidableEq g.NT] {allow : Bool} {known : Finset g.NT}
    (inhabited : ∀ a ∈ known, ∃ tree : ParseTree g (.nonterminal a), AllowedYield allow tree.yield)
    (symbols : List (SententialSymbol g)) (available : symbols.all (enabled allow known) = true) :
    ∃ forest : ParseForest g symbols, AllowedYield allow forest.yield := by
  induction symbols with
  | nil => exact ⟨.nil, Or.inr rfl⟩
  | cons s tail ih =>
    have active : enabled allow known s = true ∧ tail.all (enabled allow known) = true := by
      simpa only [List.all_cons, Bool.and_eq_true] using available
    obtain ⟨first, others⟩ := active
    obtain ⟨rest, reads⟩ := ih others
    cases s with
    | terminal letter => exact ⟨.cons (.terminal letter) rest, AllowedYield.append (Or.inl first) reads⟩
    | nonterminal a =>
      obtain ⟨tree, good⟩ := inhabited a (of_decide_eq_true first)
      exact ⟨.cons tree rest, good.append reads⟩

theorem marks_sound [DecidableEq g.NT] (allow : Bool) (n : ℕ) :
    ∀ a ∈ marks g allow n, ∃ tree : ParseTree g (.nonterminal a), AllowedYield allow tree.yield := by
  induction n with
  | zero => intro a member; exact (Finset.notMem_empty a member).elim
  | succ n ih =>
    intro a member
    rcases mem_markStep.mp member with old | ⟨rhs,present,available⟩
    · exact ih a old
    · obtain ⟨forest, good⟩ := forest_of_enabled ih rhs available
      exact ⟨.production a rhs present forest, good⟩

mutual
  theorem ParseTree.eventually_enabled [DecidableEq g.NT] {allow : Bool} {symbol : SententialSymbol g}
      (tree : ParseTree g symbol) (good : AllowedYield allow tree.yield) :
      ∃ n, enabled allow (marks g allow n) symbol = true := by
    cases tree with
    | terminal letter =>
      rcases good with positive | empty
      · exact ⟨0,positive⟩
      · contradiction
    | production a rhs present children =>
      obtain ⟨n, ready⟩ := children.eventually_enabled good
      exact ⟨n + 1, decide_eq_true (mem_markStep.mpr (Or.inr ⟨rhs,present,ready⟩))⟩

  theorem ParseForest.eventually_enabled [DecidableEq g.NT] {allow : Bool}
      {symbols : List (SententialSymbol g)} (forest : ParseForest g symbols)
      (good : AllowedYield allow forest.yield) :
      ∃ n, symbols.all (enabled allow (marks g allow n)) = true := by
    cases forest with
    | nil => exact ⟨0,rfl⟩
    | @cons s tail head rest =>
      obtain ⟨left,right⟩ := AllowedYield.of_append good
      obtain ⟨m, first⟩ := head.eventually_enabled left
      obtain ⟨n, others⟩ := rest.eventually_enabled right
      refine ⟨max m n, ?_⟩
      rw [List.all_cons, Bool.and_eq_true]
      constructor
      · exact enabled_mono (marks_mono allow (le_max_left m n)) first
      · exact List.all_eq_true.mpr (fun symbol member =>
          enabled_mono (marks_mono allow (le_max_right m n)) ((List.all_eq_true.mp others) symbol member))
end

end MathLibrary.MathematicalComputerScience.ContextFree

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

theorem marks_fixed_after [DecidableEq g.NT] {allow : Bool} {k : ℕ}
    (fixed : marks g allow k = marks g allow (k + 1)) (extra : ℕ) :
    marks g allow (k + extra) = marks g allow k := by
  induction extra with
  | zero => rfl
  | succ n ih =>
    change markStep g allow (marks g allow (k+n)) = marks g allow k
    rw [ih]
    exact fixed.symm

/-- Math Workspace anchor: h-e747cbd58c5683d7 (marks stable at card). -/
theorem marks_stable_at_card [Fintype g.NT] [DecidableEq g.NT] (allow : Bool) :
    marks g allow (Fintype.card g.NT) = marks g allow (Fintype.card g.NT + 1) := by
  let size := Fintype.card g.NT
  by_contra unstable
  have increase (k : ℕ) (bound : k ≤ size) :
      (marks g allow k).card < (marks g allow (k + 1)).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨marks_succ_subset allow _,?_⟩
    intro equal
    have atSize := marks_fixed_after equal (size-k)
    have afterSize := marks_fixed_after equal ((size+1)-k)
    rw [Nat.add_sub_cancel' bound] at atSize
    rw [Nat.add_sub_cancel' (bound.trans (Nat.le_succ _))] at afterSize
    exact unstable (atSize.trans afterSize.symm)
  have lower (n : ℕ) (within : n ≤ size + 1) : n ≤ (marks g allow n).card := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      exact (ih (by omega)).trans_lt (increase n (by omega))
  have upper : (marks g allow (size + 1)).card ≤ size :=
    Finset.card_le_univ _
  exact (Nat.not_succ_le_self size) ((lower (size + 1) le_rfl).trans upper)

/-- Math Workspace anchor: h-e747cbd58c5683d7 (fixed marks exact). -/
theorem fixed_marks_exact [Fintype g.NT] [DecidableEq g.NT] (allow : Bool) (a : g.NT) :
    a ∈ marks g allow (Fintype.card g.NT) ↔
      ∃ tree : ParseTree g (.nonterminal a), AllowedYield allow tree.yield := by
  constructor
  · exact marks_sound (g := g) allow _ a
  · rintro ⟨tree,good⟩
    obtain ⟨n,ready⟩ := tree.eventually_enabled good
    have member : a ∈ marks g allow n := of_decide_eq_true ready
    by_cases early : n ≤ Fintype.card g.NT
    · exact marks_mono allow early member
    · let size := Fintype.card g.NT
      have later : size ≤ n := by omega
      have fixed := marks_fixed_after (marks_stable_at_card (g := g) allow) (n-size)
      change marks g allow (size + (n - size)) = _ at fixed
      rw [Nat.add_sub_cancel' later] at fixed
      exact fixed ▸ member

/-- Math Workspace anchor: h-e8ec47a80b89a692 (nullable marks exact). -/
theorem nullable_marks_exact [Fintype g.NT] [DecidableEq g.NT] (a : g.NT) :
    a ∈ marks g false (Fintype.card g.NT) ↔ g.Derives [.nonterminal a] [] := by
  rw [fixed_marks_exact]
  change (∃ tree : ParseTree g (.nonterminal a), AllowedYield false tree.yield) ↔
    g.Derives [.nonterminal a] (([] : List T).map Symbol.terminal)
  rw [derives_iff_parse_tree]
  simp [AllowedYield]

theorem productive_marks_exact [Fintype g.NT] [DecidableEq g.NT] (a : g.NT) :
    a ∈ marks g true (Fintype.card g.NT) ↔ ∃ word : List T, g.Derives [.nonterminal a] (word.map Symbol.terminal) := by
  rw [fixed_marks_exact]
  constructor
  · rintro ⟨tree,_⟩
    exact ⟨tree.yield,tree.derives⟩
  · rintro ⟨word,path⟩
    obtain ⟨tree,_⟩ := (derives_iff_parse_tree a word).mp path
    exact ⟨tree, Or.inl rfl⟩

theorem context_free_empty_iff_unproductive [Fintype g.NT] [DecidableEq g.NT] :
    g.language = 0 ↔ g.initial ∉ marks g true (Fintype.card g.NT) := by
  rw [productive_marks_exact]
  constructor
  · rintro r ⟨word,path⟩
    have member := (g.mem_language_iff word).mpr path
    rw [r] at member
    exact member
  · intro empty
    ext word
    exact iff_of_false (fun member => empty ⟨word,(g.mem_language_iff word).mp member⟩)
      (fun impossible => impossible)

end MathLibrary.MathematicalComputerScience.ContextFree
