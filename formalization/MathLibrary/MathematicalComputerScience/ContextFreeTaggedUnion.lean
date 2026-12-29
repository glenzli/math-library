import MathLibrary.MathematicalComputerScience.ContextFreeFreshStart
import MathLibrary.MathematicalComputerScience.ContextFreeRewriteTrace
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option

/-! The disjoint union of productions with an independent two-choice start. -/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u v w
variable {T : Type u} {g h : ContextFreeGrammar T}

private theorem reflect_mapped_rewrite {N : Type v} {M : Type w} (tag : N ↪ M) (r : ContextFreeRule T N)
    {source : List (Symbol T N)} {target : List (Symbol T M)}
    (step : (mapProduction tag r).Rewrites (source.map (mapNonterminal tag)) target) :
    ∃ target', r.Rewrites source target' ∧ target = target'.map (mapNonterminal tag) := by
  obtain ⟨left,right,start,finish⟩ := step.exists_parts
  change source.map (mapNonterminal tag) = left ++ [Symbol.nonterminal (tag r.input)] ++ right at start
  rw [List.append_assoc] at start
  obtain ⟨originalLeft,oldTail,split,leftEq,rightEq⟩ := List.map_eq_append_iff.mp start
  cases oldTail with
  | nil => contradiction
  | cons middle originalRight =>
    change mapNonterminal tag middle :: originalRight.map (mapNonterminal tag) =
      Symbol.nonterminal (tag r.input) :: right at rightEq
    obtain ⟨sourceMiddle,tailMapped⟩ := List.cons.inj rightEq
    have middleEq : middle = Symbol.nonterminal r.input :=
      mapNonterminal_injective tag.injective sourceMiddle
    subst middle
    refine ⟨originalLeft ++ r.output ++ originalRight,?_ ,?_⟩
    · rw [split]
      simpa only [List.append_assoc,List.singleton_append] using
        ContextFreeRule.rewrites_of_exists_parts r originalLeft originalRight
    · rw [finish,leftEq.symm,tailMapped.symm]
      simp [mapProduction]

private theorem derives_under_tag (tag : g.NT ↪ h.NT)
    (includes : ∀ r ∈ g.rules, mapProduction tag r ∈ h.rules)
    {source target : List (SententialSymbol g)} (derive : g.Derives source target) :
    h.Derives (source.map (mapNonterminal tag)) (target.map (mapNonterminal tag)) := by
  induction derive with
  | refl => exact .refl _
  | tail _ produces ih =>
    obtain ⟨rule,present,step⟩ := produces
    exact ih.trans_produces ⟨mapProduction tag rule,includes _ present,rewrites_mapNonterminal step tag⟩

private theorem reflects_from_tag (tag : g.NT ↪ h.NT)
    (back : ∀ r ∈ h.rules, ∀ a : g.NT, r.input = tag a → ∃ r' ∈ g.rules, r = mapProduction tag r')
    {source : List (SententialSymbol g)} {target : List (SententialSymbol h)}
    (derive : h.Derives (source.map (mapNonterminal tag)) target) :
    ∃ result, g.Derives source result ∧ target = result.map (mapNonterminal tag) := by
  induction derive with
  | refl => exact ⟨source,.refl _,rfl⟩
  | tail _ produces ih =>
    obtain ⟨middle,lifted,rfl⟩ := ih
    obtain ⟨rule,present,step⟩ := produces
    obtain ⟨symbol,_,reads⟩ := List.mem_map.mp step.nonterminal_input_mem
    cases symbol with
    | terminal => contradiction
    | nonterminal a =>
      have hasInput := (Symbol.nonterminal.inj reads).symm
      obtain ⟨old,oldPresent,rfl⟩ := back rule present a hasInput
      obtain ⟨dest,advance,reads⟩ := reflect_mapped_rewrite tag old step
      exact ⟨dest,lifted.trans_produces ⟨old,oldPresent,advance⟩,reads⟩

private theorem mapped_terminals (tag : g.NT ↪ h.NT) (word : List T) :
    (word.map Symbol.terminal).map (mapNonterminal tag) = word.map Symbol.terminal := by
  simp [List.map_map,Function.comp_def,mapNonterminal]

private theorem reflects_terminal_derivation (tag : g.NT ↪ h.NT)
    (back : ∀ r ∈ h.rules, ∀ a : g.NT, r.input = tag a → ∃ r' ∈ g.rules, r = mapProduction tag r')
    {word : List T} (derive : h.Derives [.nonterminal (tag g.initial)] (word.map Symbol.terminal)) :
    g.Derives [.nonterminal g.initial] (word.map Symbol.terminal) := by
  obtain ⟨result,path,same⟩ := reflects_from_tag tag back (source := [.nonterminal g.initial]) derive
  have correct : result = word.map Symbol.terminal :=
    (List.map_injective_iff.mpr (mapNonterminal_injective tag.injective))
      (same.symm.trans (mapped_terminals tag word).symm)
  rwa [correct] at path

abbrev unionLeftTag (N M : Type u) : N ↪ Option (N ⊕ M) :=
  ⟨fun a => some (.inl a),fun _ _ eq => Sum.inl.inj (Option.some.inj eq)⟩

abbrev unionRightTag (N M : Type u) : M ↪ Option (N ⊕ M) :=
  ⟨fun a => some (.inr a),fun _ _ eq => Sum.inr.inj (Option.some.inj eq)⟩

abbrev unionLeftEntry (g h : ContextFreeGrammar T) : ContextFreeRule T (Option (g.NT ⊕ h.NT)) :=
  ⟨none,[.nonterminal (unionLeftTag g.NT h.NT g.initial)]⟩

abbrev unionRightEntry (g h : ContextFreeGrammar T) : ContextFreeRule T (Option (g.NT ⊕ h.NT)) :=
  ⟨none,[.nonterminal (unionRightTag g.NT h.NT h.initial)]⟩

abbrev unionGrammar (g h : ContextFreeGrammar T) [DecidableEq T] [DecidableEq g.NT] [DecidableEq h.NT] :
    ContextFreeGrammar T where
  NT := Option (g.NT ⊕ h.NT)
  initial := none
  rules := insert (unionLeftEntry g h) (insert (unionRightEntry g h)
    (g.rules.map (mapProductionEmbedding (unionLeftTag g.NT h.NT)) ∪
      h.rules.map (mapProductionEmbedding (unionRightTag g.NT h.NT))))

variable [DecidableEq T] [DecidableEq g.NT] [DecidableEq h.NT]

private theorem union_rule_cases {rule : ContextFreeRule T (unionGrammar g h).NT}
    (present : rule ∈ (unionGrammar g h).rules) :
    rule = unionLeftEntry g h ∨ rule = unionRightEntry g h ∨
      (∃ r ∈ g.rules, rule = mapProduction (unionLeftTag g.NT h.NT) r) ∨
      (∃ r ∈ h.rules, rule = mapProduction (unionRightTag g.NT h.NT) r) := by
  change rule ∈ insert (unionLeftEntry g h) (insert (unionRightEntry g h)
    (g.rules.map (mapProductionEmbedding (unionLeftTag g.NT h.NT)) ∪
      h.rules.map (mapProductionEmbedding (unionRightTag g.NT h.NT)))) at present
  simp only [Finset.mem_insert,Finset.mem_union,Finset.mem_map] at present
  rcases present with rfl | rfl | ⟨r,member,rfl⟩ | ⟨r,member,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl ⟨r,member,rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r,member,rfl⟩))

private theorem union_rule_left (r : ContextFreeRule T (unionGrammar g h).NT) (member : r ∈ (unionGrammar g h).rules)
    (a : g.NT) (reads : r.input = unionLeftTag g.NT h.NT a) :
    ∃ old ∈ g.rules, r = mapProduction (unionLeftTag g.NT h.NT) old := by
  rcases union_rule_cases member with rfl | rfl | ⟨old,present,rfl⟩ | ⟨old,present,rfl⟩
  · contradiction
  · contradiction
  · exact ⟨old,present,rfl⟩
  · change (some (.inr old.input) : Option (g.NT ⊕ h.NT)) = some (.inl a) at reads
    injection reads with different
    cases different

private theorem union_rule_right (r : ContextFreeRule T (unionGrammar g h).NT) (member : r ∈ (unionGrammar g h).rules)
    (a : h.NT) (reads : r.input = unionRightTag g.NT h.NT a) :
    ∃ old ∈ h.rules, r = mapProduction (unionRightTag g.NT h.NT) old := by
  rcases union_rule_cases member with rfl | rfl | ⟨old,present,rfl⟩ | ⟨old,present,rfl⟩
  · contradiction
  · contradiction
  · change (some (.inl old.input) : Option (g.NT ⊕ h.NT)) = some (.inr a) at reads
    injection reads with different
    cases different
  · exact ⟨old,present,rfl⟩

/-- Math Workspace anchor: h-ad366d4378cb7e02 (union_grammar_language). -/
theorem union_grammar_language : (unionGrammar g h).language = g.language ⊔ h.language := by
  ext word
  change word ∈ (unionGrammar g h).language ↔ word ∈ g.language ∨ word ∈ h.language
  simp only [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro path
    rcases ContextFreeGrammar.derives_iff_eq_or_head.mp path with stops | ⟨next,⟨rule,member,rewrite⟩,tail⟩
    · have occurs : Symbol.nonterminal (unionGrammar g h).initial ∈ word.map Symbol.terminal := by
        rw [← stops]
        exact List.mem_singleton_self _
      obtain ⟨_,_,impossible⟩ := List.mem_map.mp occurs
      cases impossible
    · obtain ⟨first,output⟩ := singleton_rewrite (g := unionGrammar g h) rewrite
      subst next
      rcases union_rule_cases member with rfl | rfl | ⟨old,present,rfl⟩ | ⟨old,present,rfl⟩
      · exact Or.inl (reflects_terminal_derivation (g := g) (h := unionGrammar g h) (unionLeftTag g.NT h.NT) union_rule_left tail)
      · exact Or.inr (reflects_terminal_derivation (g := h) (h := unionGrammar g h) (unionRightTag g.NT h.NT) union_rule_right tail)
      · contradiction
      · contradiction
  · rintro (left | right)
    · apply ContextFreeGrammar.Produces.trans_derives (v := [.nonterminal (unionLeftTag g.NT h.NT g.initial)])
      · exact ⟨unionLeftEntry g h,Finset.mem_insert_self _ _,ContextFreeRule.Rewrites.input_output⟩
      · have lifted := derives_under_tag (h := unionGrammar g h) (unionLeftTag g.NT h.NT)
          (fun r present => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨r,present,rfl⟩)))) left
        simpa only [List.map_singleton,List.map_map,Function.comp_def,mapNonterminal] using lifted
    · apply ContextFreeGrammar.Produces.trans_derives (v := [.nonterminal (unionRightTag g.NT h.NT h.initial)])
      · exact ⟨unionRightEntry g h,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          ContextFreeRule.Rewrites.input_output⟩
      · have lifted := derives_under_tag (h := unionGrammar g h) (unionRightTag g.NT h.NT)
          (fun r present => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨r,present,rfl⟩)))) right
        simpa only [List.map_singleton,List.map_map,Function.comp_def,mapNonterminal] using lifted

theorem union_grammar_finite [Finite g.NT] [Finite h.NT] : Finite (unionGrammar g h).NT := by
  change Finite (Option (g.NT ⊕ h.NT))
  infer_instance

omit [DecidableEq T] [DecidableEq g.NT] [DecidableEq h.NT] in
theorem context_free_union {L R : Language T} (left : L.IsContextFree) (right : R.IsContextFree) :
    (L ⊔ R).IsContextFree := by
  classical
  obtain ⟨leftGrammar,rfl⟩ := left
  obtain ⟨rightGrammar,rfl⟩ := right
  exact ⟨unionGrammar leftGrammar rightGrammar,union_grammar_language⟩

end MathLibrary.MathematicalComputerScience.ContextFree
