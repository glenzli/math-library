import MathLibrary.MathematicalComputerScience.ContextFreeNormalForm

/-!
# Chronological rewrite traces and the exceptional empty rule

A trace records each actual production in its rewritten order. With a
fresh start and an empty rule only at that start, any successful empty
trace has exactly one step.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

inductive RewriteTrace (g : ContextFreeGrammar T) :
    List (SententialSymbol g) → List (ContextFreeRule T g.NT) → List (SententialSymbol g) → Prop
  | stop (form : List (SententialSymbol g)) : RewriteTrace g form [] form
  | step {source next finish : List (SententialSymbol g)}
      {r : ContextFreeRule T g.NT} {rules : List (ContextFreeRule T g.NT)}
      (present : r ∈ g.rules) (rewrites : r.Rewrites source next)
      (rest : RewriteTrace g next rules finish) : RewriteTrace g source (r :: rules) finish

theorem RewriteTrace.derives {source target : List (SententialSymbol g)} {list : List (ContextFreeRule T g.NT)}
    (path : RewriteTrace g source list target) : g.Derives source target := by
  induction path with
  | stop form => exact .refl form
  | step present step _ ih => exact ContextFreeGrammar.Produces.trans_derives ⟨_,present,step⟩ ih

theorem exists_rewrite_trace {source target : List (SententialSymbol g)} (path : g.Derives source target) :
    ∃ list, RewriteTrace g source list target := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],.stop _⟩
  | head step _ ih =>
    obtain ⟨r,present,rewrites⟩ := step
    obtain ⟨list,rest⟩ := ih
    exact ⟨r :: list,.step present rewrites rest⟩

theorem RewriteTrace.empty_source {target : List (SententialSymbol g)} {list : List (ContextFreeRule T g.NT)}
    (path : RewriteTrace g [] list target) : list = [] ∧ target = [] := by
  cases path with
  | stop => exact ⟨rfl,rfl⟩
  | step _ rewrites _ => exact (List.not_mem_nil (rewrites.nonterminal_input_mem)).elim

theorem singleton_rewrite {r : ContextFreeRule T g.NT} {a : g.NT} {next : List (SententialSymbol g)}
    (step : r.Rewrites [.nonterminal a] next) : r.input = a ∧ next = r.output := by
  have input := Symbol.nonterminal.inj (List.mem_singleton.mp step.nonterminal_input_mem)
  obtain ⟨p,q,sourceEq,targetEq⟩ := step.exists_parts
  have length := congrArg List.length sourceEq
  simp only [List.length_append,List.length_singleton] at length
  have first : p = [] := List.length_eq_zero_iff.mp (by omega)
  have last : q = [] := List.length_eq_zero_iff.mp (by omega)
  exact ⟨input, by simpa only [first,last,List.nil_append,List.append_nil] using targetEq⟩

theorem noninitial_step_preserves_absence_and_length (fresh : FreshStart g) (only : OnlyInitialEmpty g)
    {source target : List (SententialSymbol g)} (absent : .nonterminal g.initial ∉ source)
    (step : g.Produces source target) : .nonterminal g.initial ∉ target ∧ source.length ≤ target.length := by
  obtain ⟨rule,present,rewrites⟩ := step
  have outputPositive : 0 < rule.output.length := by
    apply List.length_pos_of_ne_nil
    intro noOutput
    have atStart := only rule present noOutput
    exact absent (atStart ▸ rewrites.nonterminal_input_mem)
  obtain ⟨p,q,sourceEq,targetEq⟩ := rewrites.exists_parts
  have pFree : .nonterminal g.initial ∉ p := by
    intro member
    apply absent
    rw [sourceEq]
    exact List.mem_append_left _ (List.mem_append_left _ member)
  have qFree : .nonterminal g.initial ∉ q := by
    intro member
    apply absent
    rw [sourceEq]
    exact List.mem_append_right _ member
  constructor
  · rw [targetEq]
    simp only [List.mem_append, not_or]
    exact ⟨⟨pFree,fresh rule present⟩,qFree⟩
  · rw [sourceEq,targetEq]
    simp only [List.length_append, List.length_singleton]
    omega

theorem noninitial_derivation_preserves_absence_and_length (fresh : FreshStart g) (only : OnlyInitialEmpty g)
    {source target : List (SententialSymbol g)} (absent : .nonterminal g.initial ∉ source)
    (path : g.Derives source target) : .nonterminal g.initial ∉ target ∧ source.length ≤ target.length := by
  induction path with
  | refl => exact ⟨absent,le_rfl⟩
  | tail _ step ih =>
    have right := noninitial_step_preserves_absence_and_length fresh only ih.1 step
    exact ⟨right.1,ih.2.trans right.2⟩

/-- Math Workspace anchor: h-420b67e08d093f27 (fresh empty trace iff). -/
theorem fresh_empty_trace_iff (fresh : FreshStart g) (only : OnlyInitialEmpty g)
    (list : List (ContextFreeRule T g.NT)) :
    RewriteTrace g [.nonterminal g.initial] list [] ↔
      list = [emptyProduction g g.initial] ∧ emptyProduction g g.initial ∈ g.rules := by
  constructor
  · intro path
    cases path with
    | step present rewrites rest =>
      obtain ⟨input,nextEq⟩ := singleton_rewrite rewrites
      subst nextEq
      have lengthNonincreasing := (noninitial_derivation_preserves_absence_and_length
        fresh only (fresh _ present) rest.derives).2
      have empty : _ = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero lengthNonincreasing)
      have noMore : _ = [] := (RewriteTrace.empty_source (empty ▸ rest)).1
      rename_i actualRule remaining
      have ruleEq : actualRule = emptyProduction g g.initial := by
        apply ContextFreeRule.ext
        · exact input
        · change _ = []
          exact empty
      constructor
      · rw [noMore, ruleEq]
      · exact ruleEq ▸ present
  · rintro ⟨rfl,present⟩
    exact .step present ContextFreeRule.Rewrites.input_output (.stop [])

/-- Math Workspace anchor: h-420b67e08d093f27 (fresh empty word iff). -/
theorem fresh_empty_word_iff (fresh : FreshStart g) (only : OnlyInitialEmpty g) :
    ([] : List T) ∈ g.language ↔ emptyProduction g g.initial ∈ g.rules := by
  rw [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro derives
    obtain ⟨trace,path⟩ := exists_rewrite_trace derives
    exact ((fresh_empty_trace_iff fresh only trace).mp path).2
  · exact fun present =>
    ((fresh_empty_trace_iff fresh only _).mpr ⟨rfl,present⟩).derives

end MathLibrary.MathematicalComputerScience.ContextFree
