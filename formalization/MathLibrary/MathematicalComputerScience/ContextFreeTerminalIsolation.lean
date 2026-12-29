import MathLibrary.MathematicalComputerScience.ContextFreeUnitRemoval

/-!
# Isolating terminals in long context-free productions

Long right sides replace each terminal by its own new variable. Reading a
new variable as the old terminal makes its lexical rule an identity, and
each transplanted old rule a genuine old derivation step.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u}

theorem derives_flatMap_of_rules {source target : ContextFreeGrammar T}
    (fold : SententialSymbol source → List (SententialSymbol target))
    (valid : ∀ r ∈ source.rules, target.Derives (fold (.nonterminal r.input)) (r.output.flatMap fold))
    {before after : List (SententialSymbol source)}
    (run : source.Derives before after) : target.Derives (before.flatMap fold) (after.flatMap fold) := by
  induction run with
  | refl => exact .refl _
  | tail _ step ih =>
    obtain ⟨r,member,used⟩ := step
    obtain ⟨left,right,rfl,rfl⟩ := used.exists_parts
    apply ih.trans
    have next := ((valid r member).append_right (right.flatMap fold)).append_left (left.flatMap fold)
    simpa only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] using next

theorem derives_map_of_rules {source target : ContextFreeGrammar T}
    (lift : SententialSymbol source → SententialSymbol target)
    (valid : ∀ r ∈ source.rules, target.Derives [lift (.nonterminal r.input)] (r.output.map lift))
    {before after : List (SententialSymbol source)}
    (run : source.Derives before after) : target.Derives (before.map lift) (after.map lift) := by
  induction run with
  | refl => exact .refl _
  | tail _ step ih =>
    obtain ⟨r,member,used⟩ := step
    obtain ⟨left,right,rfl,rfl⟩ := used.exists_parts
    apply ih.trans
    have next := ((valid r member).append_right (right.map lift)).append_left (left.map lift)
    simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc] using next

theorem derives_map_of_symbols {α : Type*} {g : ContextFreeGrammar T}
    (s : List α) (f h : α → SententialSymbol g)
    (valid : ∀ a ∈ s, g.Derives [f a] [h a]) : g.Derives (s.map f) (s.map h) := by
  induction s with
  | nil => exact .refl _
  | cons first rest ih =>
    have head := (valid first (List.mem_cons_self ..)).append_right (rest.map f)
    have tail := (ih (fun a present => valid a (List.mem_cons_of_mem _ present))).append_left [h first]
    exact head.trans tail

variable {T0 : Type} {g : ContextFreeGrammar T0}

abbrev IsolatedName (g : ContextFreeGrammar T0) := g.NT ⊕ T0

def keepOldSymbol : Symbol T0 g.NT → Symbol T0 (IsolatedName g)
  | .terminal a => .terminal a
  | .nonterminal b => .nonterminal (.inl b)

def isolateRhsSymbol : Symbol T0 g.NT → Symbol T0 (IsolatedName g)
  | .terminal a => .nonterminal (.inr a)
  | .nonterminal b => .nonterminal (.inl b)

def eraseTerminalAlias : Symbol T0 (IsolatedName g) → Symbol T0 g.NT
  | .terminal a => .terminal a
  | .nonterminal (.inl b) => .nonterminal b
  | .nonterminal (.inr a) => .terminal a

@[simp] theorem erase_keepOldSymbol (s : Symbol T0 g.NT) : eraseTerminalAlias (keepOldSymbol s) = s := by
  cases s <;> rfl

@[simp] theorem erase_isolateRhsSymbol (s : Symbol T0 g.NT) : eraseTerminalAlias (isolateRhsSymbol s) = s := by
  cases s <;> rfl

@[simp] theorem erase_keepOldList (symbols : List (Symbol T0 g.NT)) :
    (symbols.map keepOldSymbol).map eraseTerminalAlias = symbols := by
  induction symbols with
  | nil => rfl
  | cons first rest ih => simp [ih]

@[simp] theorem erase_isolateRhsList (symbols : List (Symbol T0 g.NT)) :
    (symbols.map isolateRhsSymbol).map eraseTerminalAlias = symbols := by
  induction symbols with
  | nil => rfl
  | cons first rest ih => simp [ih]

def isolateOldRule (r : ContextFreeRule T0 g.NT) : ContextFreeRule T0 (IsolatedName g) :=
  ⟨.inl r.input, if 2 ≤ r.output.length then r.output.map isolateRhsSymbol else r.output.map keepOldSymbol⟩

def terminalAliasRule (g : ContextFreeGrammar T0) (a : T0) : ContextFreeRule T0 (IsolatedName g) :=
  ⟨.inr a,[.terminal a]⟩

variable [DecidableEq T0] [DecidableEq g.NT]

def terminalAliasRules (r : ContextFreeRule T0 g.NT) : Finset (ContextFreeRule T0 (IsolatedName g)) :=
  if 2 ≤ r.output.length then r.output.toFinset.biUnion fun symbol =>
    match symbol with | .terminal a => {terminalAliasRule g a} | .nonterminal _ => ∅
  else ∅

def isolateTerminals (g : ContextFreeGrammar T0) [DecidableEq g.NT] : ContextFreeGrammar T0 where
  NT := IsolatedName g
  initial := .inl g.initial
  rules := g.rules.image isolateOldRule ∪ g.rules.biUnion terminalAliasRules

theorem isolateOldRule_mem {r : ContextFreeRule T0 g.NT} (present : r ∈ g.rules) :
    isolateOldRule r ∈ (isolateTerminals g).rules :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r,present,rfl⟩)

theorem terminalAliasRule_mem {r : ContextFreeRule T0 g.NT} (present : r ∈ g.rules)
    (long : 2 ≤ r.output.length) {a : T0} (used : Symbol.terminal a ∈ r.output) :
    terminalAliasRule g a ∈ (isolateTerminals g).rules := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,present,?_⟩)
  rw [terminalAliasRules,if_pos long]
  exact Finset.mem_biUnion.mpr ⟨.terminal a,List.mem_toFinset.mpr used,Finset.mem_singleton_self _⟩

theorem isolate_rule_view {r : ContextFreeRule T0 (IsolatedName g)}
    (member : r ∈ (isolateTerminals g).rules) :
    (∃ old ∈ g.rules, r = isolateOldRule old) ∨
      (∃ old ∈ g.rules, ∃ a, 2 ≤ old.output.length ∧ .terminal a ∈ old.output ∧ r = terminalAliasRule g a) := by
  rcases Finset.mem_union.mp member with transplanted | aliasRule
  · obtain ⟨old,mem,eq⟩ := Finset.mem_image.mp transplanted
    exact Or.inl ⟨old,mem,eq.symm⟩
  · obtain ⟨old,mem,aliasRule⟩ := Finset.mem_biUnion.mp aliasRule
    rw [terminalAliasRules] at aliasRule
    split at aliasRule
    · rename_i long
      obtain ⟨symbol,used,aliasRule⟩ := Finset.mem_biUnion.mp aliasRule
      cases symbol with
      | terminal a => exact Or.inr ⟨old,mem,a,long,List.mem_toFinset.mp used,Finset.mem_singleton.mp aliasRule⟩
      | nonterminal b => exact (Finset.notMem_empty _ aliasRule).elim
    · exact (Finset.notMem_empty _ aliasRule).elim

theorem isolate_long_rhs_only_variables {r : ContextFreeRule T0 (IsolatedName g)}
    (present : r ∈ (isolateTerminals g).rules) (long : 2 ≤ r.output.length)
    {s : Symbol T0 (IsolatedName g)} (member : s ∈ r.output) : ∃ a, s = .nonterminal a := by
  rcases isolate_rule_view present with ⟨old,_,rfl⟩ | ⟨_,_,_,_,_,rfl⟩
  · by_cases length : 2 ≤ old.output.length
    · simp only [isolateOldRule,if_pos length] at member
      obtain ⟨symbol,_,rfl⟩ := List.mem_map.mp member
      cases symbol <;> exact ⟨_,rfl⟩
    · simp [isolateOldRule,length] at long
  · simp [terminalAliasRule] at long

theorem isolate_fresh (fresh : FreshStart g) : FreshStart (isolateTerminals g) := by
  intro r present forbidden
  rcases isolate_rule_view present with ⟨old,premise,rfl⟩ | ⟨_,_,_,_,_,rfl⟩
  · have reads : Symbol.nonterminal g.initial ∈ (isolateOldRule old).output.map eraseTerminalAlias :=
      List.mem_map_of_mem forbidden
    by_cases long : 2 ≤ old.output.length
    · exact fresh old premise (by simpa [isolateOldRule,long] using reads)
    · exact fresh old premise (by simpa [isolateOldRule,long] using reads)
  · change (Symbol.nonterminal (.inl g.initial) : Symbol T0 (IsolatedName g)) ∈
      [.terminal _] at forbidden
    cases List.mem_singleton.mp forbidden

omit [DecidableEq T0] [DecidableEq g.NT] in
theorem isolateOldRule_length (r : ContextFreeRule T0 g.NT) :
    (isolateOldRule r).output.length = r.output.length := by
  change (if 2 ≤ r.output.length then r.output.map isolateRhsSymbol else r.output.map keepOldSymbol).length = _
  split <;> apply List.length_map

theorem isolate_onlyInitial (only : OnlyInitialEmpty g) : OnlyInitialEmpty (isolateTerminals g) := by
  intro r present empty
  rcases isolate_rule_view present with ⟨old,premise,rfl⟩ | ⟨_,_,_,_,_,rfl⟩
  · have length := congrArg List.length empty
    have oldLength : old.output.length = 0 := (isolateOldRule_length (g := g) old).symm.trans length
    exact congrArg Sum.inl (only old premise (List.length_eq_zero_iff.mp oldLength))
  · change [_] = [] at empty
    cases empty

theorem isolate_has_no_unit (noUnit : ∀ r ∈ g.rules, ¬ IsUnitProduction r)
    {r : ContextFreeRule T0 (IsolatedName g)} (present : r ∈ (isolateTerminals g).rules) :
    ¬ IsUnitProduction (g := isolateTerminals g) r := by
  rintro ⟨b,unit⟩
  rcases isolate_rule_view present with ⟨old,premise,rfl⟩ | ⟨_,_,a,_,_,rfl⟩
  · have length := congrArg List.length unit
    have oldLength : old.output.length = 1 := (isolateOldRule_length (g := g) old).symm.trans length
    have short : ¬ 2 ≤ old.output.length := by omega
    have one : old.output.map (keepOldSymbol (g := g)) = [.nonterminal b] := by
      change (if 2 ≤ old.output.length then old.output.map isolateRhsSymbol else old.output.map keepOldSymbol) = _ at unit
      rwa [if_neg short] at unit
    cases rhs : old.output with
    | nil => simp [rhs] at oldLength
    | cons first rest =>
      rw [rhs,List.length_cons] at oldLength
      have restEmpty : rest = [] := List.length_eq_zero_iff.mp (by omega)
      subst rest
      cases first with
      | terminal a =>
        rw [rhs] at one
        cases List.cons.inj one |>.1
      | nonterminal a => exact noUnit old premise ⟨a,rhs⟩
  · change [Symbol.terminal a] = [.nonterminal b] at unit
    cases List.cons.inj unit |>.1

theorem erased_isolation_derives {source target : List (SententialSymbol (isolateTerminals g))}
    (derives : (isolateTerminals g).Derives source target) :
    g.Derives (source.map eraseTerminalAlias) (target.map eraseTerminalAlias) := by
  apply derives_map_of_rules eraseTerminalAlias ?_ derives
  intro rule present
  rcases isolate_rule_view present with ⟨r,old,rfl⟩ | ⟨_,_,a,_,_,rfl⟩
  · have step : g.Produces [.nonterminal r.input] r.output :=
      ⟨r,old,ContextFreeRule.Rewrites.input_output⟩
    have preserved : ((isolateOldRule r).output.map (eraseTerminalAlias (g := g))) = r.output := by
      change (if 2 ≤ r.output.length then r.output.map isolateRhsSymbol else r.output.map keepOldSymbol).map eraseTerminalAlias = _
      split
      · exact erase_isolateRhsList r.output
      · exact erase_keepOldList r.output
    change g.Derives [.nonterminal r.input] _
    exact Eq.mp (congrArg (g.Derives [.nonterminal r.input]) preserved.symm) step.single
  · exact .refl _

theorem isolation_lifts_derives {source target : List (SententialSymbol g)}
    (derives : g.Derives source target) :
    (isolateTerminals g).Derives (source.map keepOldSymbol) (target.map keepOldSymbol) := by
  apply derives_map_of_rules (source := g) (target := isolateTerminals g) keepOldSymbol ?_ derives
  intro r present
  have step : (isolateTerminals g).Produces [.nonterminal (.inl r.input)] (isolateOldRule r).output :=
    ⟨isolateOldRule r,isolateOldRule_mem present,ContextFreeRule.Rewrites.input_output⟩
  by_cases long : 2 ≤ r.output.length
  · have old := step.single
    simp only [isolateOldRule,if_pos long] at old
    apply old.trans
    apply derives_map_of_symbols
    intro symbol used
    cases symbol with
    | nonterminal b => exact .refl _
    | terminal a =>
      exact (show (isolateTerminals g).Produces [.nonterminal (.inr a)] [.terminal a] from
        ⟨terminalAliasRule g a,terminalAliasRule_mem present long used,ContextFreeRule.Rewrites.input_output⟩).single
  · simpa only [isolateOldRule,if_neg long,keepOldSymbol] using step.single

/-- Math Workspace anchor: h-6dd846e09874bdc6 (isolate_terminals_language). -/
theorem isolate_terminals_language : (isolateTerminals g).language = g.language := by
  ext word
  rw [ContextFreeGrammar.mem_language_iff,ContextFreeGrammar.mem_language_iff]
  constructor
  · intro run
    simpa [isolateTerminals,eraseTerminalAlias,List.map_map,Function.comp_def] using erased_isolation_derives run
  · intro run
    simpa [isolateTerminals,keepOldSymbol,List.map_map,Function.comp_def] using isolation_lifts_derives run

end MathLibrary.MathematicalComputerScience.ContextFree
