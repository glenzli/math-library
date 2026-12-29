import MathLibrary.MathematicalComputerScience.ContextFreeDerivationTrees

/-!
# Leftmost derivations and rule traces

A chronological step replaces the first nonterminal after a prefix of
terminal symbols. A cursor describes the same trace by consuming that
prefix as it is exposed. Reading a tree in preorder gives the exact trace.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u
variable {T : Type u} {g : ContextFreeGrammar T}

/-- Math Workspace anchor: h-1341b5f5be3a311c (LeftmostStep). -/
def LeftmostStep (g : ContextFreeGrammar T) (r : ContextFreeRule T g.NT)
    (source next : List (SententialSymbol g)) : Prop :=
  r ∈ g.rules ∧ ∃ prefixWord : List T, ∃ suffixWord : List (SententialSymbol g),
    source = prefixWord.map Symbol.terminal ++ .nonterminal r.input :: suffixWord ∧
    next = prefixWord.map Symbol.terminal ++ r.output ++ suffixWord

theorem leftmost_prefix_unique {a : g.NT} {prefix₁ prefix₂ : List T}
    {tail₁ tail₂ : List (SententialSymbol g)}
    (same : prefix₁.map Symbol.terminal ++ .nonterminal a :: tail₁ =
      prefix₂.map Symbol.terminal ++ .nonterminal a :: tail₂) :
    prefix₁ = prefix₂ ∧ tail₁ = tail₂ := by
  induction prefix₁ generalizing prefix₂ with
  | nil =>
    cases prefix₂ with
    | nil => exact ⟨rfl, (List.cons.inj same).2⟩
    | cons c cs => cases (List.cons.inj same).1
  | cons c cs ih =>
    cases prefix₂ with
    | nil => cases (List.cons.inj same).1
    | cons d ds =>
      have heads := (List.cons.inj same).1
      have tails := ih (List.cons.inj same).2
      cases heads
      exact ⟨congrArg (List.cons c) tails.1, tails.2⟩

theorem LeftmostStep.deterministic {r : ContextFreeRule T g.NT} {source next₁ next₂}
    (first : LeftmostStep g r source next₁) (second : LeftmostStep g r source next₂) :
    next₁ = next₂ := by
  obtain ⟨_, p, v, rewrite, rfl⟩ := first
  obtain ⟨_, q, w, again, rfl⟩ := second
  obtain ⟨rfl, rfl⟩ := leftmost_prefix_unique (rewrite.symm.trans again)
  rfl

theorem LeftmostStep.produces {r : ContextFreeRule T g.NT} {source next}
    (step : LeftmostStep g r source next) : g.Produces source next := by
  obtain ⟨present, prefixWord, suffixWord, rfl, rfl⟩ := step
  refine ⟨r, present, ?_⟩
  rw [List.append_assoc]
  exact (ContextFreeRule.Rewrites.head (r := r) suffixWord).append_left
    (prefixWord.map Symbol.terminal)

/-- Math Workspace anchor: h-1341b5f5be3a311c (LeftmostPath). -/
inductive LeftmostPath (g : ContextFreeGrammar T) :
    List (SententialSymbol g) → List (ContextFreeRule T g.NT) → List (SententialSymbol g) → Prop
  | stop (form : List (SententialSymbol g)) : LeftmostPath g form [] form
  | step {source next finish : List (SententialSymbol g)} {r : ContextFreeRule T g.NT}
      {rules : List (ContextFreeRule T g.NT)} (first : LeftmostStep g r source next)
      (rest : LeftmostPath g next rules finish) : LeftmostPath g source (r :: rules) finish

theorem LeftmostPath.prependTerminals {source finish : List (SententialSymbol g)}
    {trace : List (ContextFreeRule T g.NT)} (path : LeftmostPath g source trace finish) (p : List T) :
    LeftmostPath g (p.map Symbol.terminal ++ source) trace (p.map Symbol.terminal ++ finish) := by
  induction path with
  | stop form => exact .stop _
  | step first _ ih =>
    obtain ⟨present, q, suffixWord, rfl, rfl⟩ := first
    apply LeftmostPath.step _ ih
    exact ⟨present, p ++ q, suffixWord, by simp only [List.map_append, List.append_assoc],
      by simp only [List.map_append, List.append_assoc]⟩

inductive LeftmostCursor (g : ContextFreeGrammar T) :
    List (SententialSymbol g) → List (ContextFreeRule T g.NT) → List T → Prop
  | stop : LeftmostCursor g [] [] []
  | emit (a : T) {form : List (SententialSymbol g)}
      {trace : List (ContextFreeRule T g.NT)} {word : List T}
      (rest : LeftmostCursor g form trace word) :
      LeftmostCursor g (.terminal a :: form) trace (a :: word)
  | expand (input : g.NT) (output : List (SententialSymbol g))
      (present : (⟨input, output⟩ : ContextFreeRule T g.NT) ∈ g.rules)
      {form : List (SententialSymbol g)} {trace : List (ContextFreeRule T g.NT)} {word : List T}
      (rest : LeftmostCursor g (output ++ form) trace word) :
      LeftmostCursor g (.nonterminal input :: form) (⟨input, output⟩ :: trace) word

theorem LeftmostCursor.append {first second : List (SententialSymbol g)}
    {p q : List (ContextFreeRule T g.NT)} {x y : List T}
    (left : LeftmostCursor g first p x) (right : LeftmostCursor g second q y) :
    LeftmostCursor g (first ++ second) (p ++ q) (x ++ y) := by
  induction left with
  | stop => exact right
  | emit a _ ih => exact .emit a ih
  | expand input output present _ ih =>
    exact .expand input output present (by simpa only [List.append_assoc] using ih)

theorem LeftmostCursor.emitPrefix {form : List (SententialSymbol g)}
    {trace : List (ContextFreeRule T g.NT)} {word : List T}
    (cursor : LeftmostCursor g form trace word) (prefixWord : List T) :
    LeftmostCursor g (prefixWord.map Symbol.terminal ++ form) trace (prefixWord ++ word) := by
  induction prefixWord with
  | nil => exact cursor
  | cons a rest ih => exact .emit a ih

theorem LeftmostCursor.removePrefix {form : List (SententialSymbol g)}
    {trace : List (ContextFreeRule T g.NT)} {word : List T} (prefixWord : List T)
    (cursor : LeftmostCursor g (prefixWord.map Symbol.terminal ++ form) trace word) :
    ∃ suffixWord, word = prefixWord ++ suffixWord ∧ LeftmostCursor g form trace suffixWord := by
  induction prefixWord generalizing word with
  | nil => exact ⟨word, rfl, cursor⟩
  | cons a rest ih =>
    cases cursor with
    | emit _ next =>
      obtain ⟨suffixWord, rfl, remaining⟩ := ih next
      exact ⟨suffixWord, rfl, remaining⟩

theorem LeftmostCursor.toPath {form : List (SententialSymbol g)}
    {trace : List (ContextFreeRule T g.NT)} {word : List T} (cursor : LeftmostCursor g form trace word) :
    LeftmostPath g form trace (word.map Symbol.terminal) := by
  induction cursor with
  | stop => exact .stop _
  | emit a _ ih => exact ih.prependTerminals [a]
  | expand input output present _ ih =>
    exact .step ⟨present, [], _, rfl, rfl⟩ ih

theorem LeftmostPath.toCursor {form finish : List (SententialSymbol g)}
    {trace : List (ContextFreeRule T g.NT)} (path : LeftmostPath g form trace finish) :
    ∀ word : List T, finish = word.map Symbol.terminal → LeftmostCursor g form trace word := by
  induction path with
  | stop form =>
    rintro word rfl
    simpa only [List.append_nil] using (LeftmostCursor.stop (g := g)).emitPrefix word
  | step first _ ih =>
    intro word finishes
    obtain ⟨present, prefixWord, suffixWord, rfl, rfl⟩ := first
    obtain ⟨produced, rfl, below⟩ :=
      LeftmostCursor.removePrefix prefixWord (by simpa only [List.append_assoc] using ih word finishes)
    exact (LeftmostCursor.expand _ _ present below).emitPrefix prefixWord

mutual
  theorem ParseTree.cursor {s : SententialSymbol g} (tree : ParseTree g s) :
      LeftmostCursor g [s] tree.rules tree.yield := by
    cases tree with
    | terminal a => exact .emit a .stop
    | production a rhs present children =>
      exact .expand a rhs present (by simpa only [List.append_nil] using children.cursor)

  theorem ParseForest.cursor {ss : List (SententialSymbol g)} (forest : ParseForest g ss) :
      LeftmostCursor g ss forest.rules forest.yield := by
    cases forest with
    | nil => exact .stop
    | cons head tail => exact head.cursor.append tail.cursor
end

theorem LeftmostCursor.forest {form : List (SententialSymbol g)}
    {trace : List (ContextFreeRule T g.NT)} {word : List T}
    (cursor : LeftmostCursor g form trace word) :
    ∃ f : ParseForest g form, f.rules = trace ∧ f.yield = word := by
  induction cursor with
  | stop => exact ⟨.nil, rfl, rfl⟩
  | emit a _ ih =>
    obtain ⟨f, log, reads⟩ := ih
    exact ⟨.cons (.terminal a) f, log, congrArg (List.cons a) reads⟩
  | expand a output present _ ih =>
    obtain ⟨f, log, reads⟩ := ih
    let halves := f.split
    let result := ParseForest.cons (.production a output present halves.1) halves.2
    have sameTrees := ParseForest.append_split f
    have rules := congrArg ParseForest.rules sameTrees
    have yields := congrArg ParseForest.yield sameTrees
    refine ⟨result, ?_, ?_⟩
    · rw [ParseForest.append_rules] at rules
      exact congrArg (List.cons ⟨a, output⟩) (rules.trans log)
    · rw [ParseForest.append_yield] at yields
      exact yields.trans reads

private theorem forest_eq_by_trace_bound (budget : ℕ) :
    ∀ {form : List (SententialSymbol g)} (left right : ParseForest g form),
      left.rules = right.rules → left.rules.length ≤ budget → left = right := by
  induction budget using Nat.strong_induction_on with
  | h budget lessRules =>
    have forWidth (width : ℕ) :
        ∀ {form : List (SententialSymbol g)}, form.length ≤ width →
          ∀ (left right : ParseForest g form), left.rules = right.rules →
            left.rules.length ≤ budget → left = right := by
      induction width using Nat.strong_induction_on with
      | h width lessSymbols =>
        intro form widthBound left right same bound
        cases form with
        | nil =>
          cases left
          cases right
          rfl
        | cons symbol tail =>
          cases left with
          | cons first leftRest =>
            cases right with
            | cons second rightRest =>
              cases symbol with
              | terminal a =>
                cases first
                cases second
                have smaller : tail.length < width := by
                  simp only [List.length_cons] at widthBound
                  omega
                have equal := lessSymbols tail.length smaller le_rfl leftRest rightRest same bound
                cases equal
                rfl
              | nonterminal a =>
                cases first with
                | production _ rhs₁ present₁ children₁ =>
                  cases second with
                  | production _ rhs₂ present₂ children₂ =>
                    have logs : (⟨a, rhs₁⟩ :: (children₁.rules ++ leftRest.rules) :
                        List (ContextFreeRule T g.NT)) =
                        (⟨a, rhs₂⟩ :: (children₂.rules ++ rightRest.rules)) := same
                    have rhsEqual := congrArg ContextFreeRule.output (List.cons.inj logs).1
                    change rhs₁ = rhs₂ at rhsEqual
                    subst rhs₂
                    let flat := children₁.append leftRest
                    have steps : flat.rules.length < budget := by
                      change (children₁.append leftRest).rules.length < budget
                      rw [ParseForest.append_rules]
                      change (⟨a,rhs₁⟩ :: (children₁.rules ++ leftRest.rules) :
                        List (ContextFreeRule T g.NT)).length ≤ budget at bound
                      simp only [List.length_cons] at bound
                      omega
                    have trace : flat.rules = (children₂.append rightRest).rules := by
                      simpa only [flat, ParseForest.append_rules] using (List.cons.inj logs).2
                    have glued := lessRules flat.rules.length steps flat (children₂.append rightRest) trace le_rfl
                    have halves := congrArg (ParseForest.split (xs := rhs₁) (ys := tail)) glued
                    change (children₁.append leftRest).split = (children₂.append rightRest).split at halves
                    rw [ParseForest.split_append, ParseForest.split_append] at halves
                    have childrenEqual := congrArg Prod.fst halves
                    have tailsEqual := congrArg Prod.snd halves
                    cases childrenEqual
                    cases tailsEqual
                    rfl
    intro form left right same bound
    exact forWidth form.length le_rfl left right same bound

theorem ParseForest.eq_of_rule_trace {form : List (SententialSymbol g)}
    (left right : ParseForest g form) (same : left.rules = right.rules) : left = right :=
  forest_eq_by_trace_bound left.rules.length left right same le_rfl

theorem ParseTree.eq_of_rule_trace {s : SententialSymbol g}
    (left right : ParseTree g s) (same : left.rules = right.rules) : left = right := by
  have asForests : (ParseForest.cons left .nil).rules = (ParseForest.cons right .nil).rules :=
    congrArg (fun trace => trace ++ []) same
  exact (ParseForest.cons.inj (ParseForest.eq_of_rule_trace _ _ asForests)).1

noncomputable def parseTreeEquivLeftmostPath (a : g.NT) (word : List T) :
    {tree : ParseTree g (.nonterminal a) // tree.yield = word} ≃
      {trace : List (ContextFreeRule T g.NT) //
        LeftmostPath g [.nonterminal a] trace (word.map Symbol.terminal)} :=
  Equiv.ofBijective (fun tree =>
    ⟨tree.val.rules, by simpa only [tree.property] using tree.val.cursor.toPath⟩) (by
      constructor
      · intro first second equal
        exact Subtype.ext (ParseTree.eq_of_rule_trace _ _ (congrArg Subtype.val equal))
      · intro candidate
        obtain ⟨forest, steps, reads⟩ := (candidate.property.toCursor word rfl).forest
        cases forest with
        | cons head tail =>
          cases tail
          have headline : head.yield = word := (List.append_nil _).symm.trans reads
          have headRules : head.rules = candidate.val := (List.append_nil _).symm.trans steps
          exact ⟨⟨head, headline⟩, Subtype.ext headRules⟩)

end MathLibrary.MathematicalComputerScience.ContextFree
