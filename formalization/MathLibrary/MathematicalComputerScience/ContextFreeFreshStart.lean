import MathLibrary.MathematicalComputerScience.ContextFreeNormalForm

/-!
# A fresh initial nonterminal

The original nonterminals are embedded using some. The new initial
nonterminal is none, and its only production points to the original
initial symbol. Lifting and projecting actual rewrites prove equality
of the two languages, including the empty word.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.ContextFree

universe u v w
variable {T : Type u} {N : Type v} {M : Type w}

def mapNonterminal (f : N → M) : Symbol T N → Symbol T M
  | .terminal a => .terminal a
  | .nonterminal a => .nonterminal (f a)

def mapProduction (f : N → M) (r : ContextFreeRule T N) : ContextFreeRule T M :=
  ⟨f r.input, r.output.map (mapNonterminal f)⟩

theorem mapNonterminal_injective {f : N → M} (injective : Function.Injective f) :
    Function.Injective (mapNonterminal (T := T) f) := by
  intro x y same
  cases x <;> cases y
  · exact congrArg Symbol.terminal (Symbol.terminal.inj same)
  · cases same
  · cases same
  · exact congrArg Symbol.nonterminal (injective (Symbol.nonterminal.inj same))

def mapProductionEmbedding (f : N ↪ M) : ContextFreeRule T N ↪ ContextFreeRule T M where
  toFun := mapProduction f
  inj' := by
    intro r s equal
    apply ContextFreeRule.ext
    · exact f.injective (congrArg ContextFreeRule.input equal)
    · apply List.map_injective_iff.mpr (mapNonterminal_injective f.injective)
      exact congrArg ContextFreeRule.output equal

theorem rewrites_mapNonterminal {r : ContextFreeRule T N} {source target : List (Symbol T N)}
    (step : r.Rewrites source target) (f : N → M) :
    (mapProduction f r).Rewrites (source.map (mapNonterminal f)) (target.map (mapNonterminal f)) := by
  induction step with
  | head tail =>
    rw [List.map_append]
    exact .head _
  | cons x step ih => exact .cons _ ih

variable {g : ContextFreeGrammar T}

def freshEntry (g : ContextFreeGrammar T) : ContextFreeRule T (Option g.NT) :=
  ⟨none, [.nonterminal (some g.initial)]⟩

abbrev withFreshStart (g : ContextFreeGrammar T) [DecidableEq T] [DecidableEq g.NT] : ContextFreeGrammar T where
  NT := Option g.NT
  initial := none
  rules := insert (freshEntry g) (g.rules.map (mapProductionEmbedding ⟨some, Option.some_injective _⟩))

/-- Math Workspace anchor: h-35c45730e9befa11 (withFreshStart fresh). -/
theorem withFreshStart_fresh [DecidableEq T] [DecidableEq g.NT] : FreshStart (withFreshStart g) := by
  intro r member occurs
  change r ∈ insert (freshEntry g) (g.rules.map (mapProductionEmbedding ⟨some, Option.some_injective _⟩))
    at member
  rcases Finset.mem_insert.mp member with direct | old
  · subst r
    change (Symbol.nonterminal none : Symbol T (Option g.NT)) ∈ [.nonterminal (some g.initial)] at occurs
    have symbolEq : (Symbol.nonterminal none : Symbol T (Option g.NT)) =
        Symbol.nonterminal (some g.initial) := List.mem_singleton.mp occurs
    have impossible : (none : Option g.NT) = some g.initial := Symbol.nonterminal.inj symbolEq
    cases impossible
  · obtain ⟨source, _, rfl⟩ := Finset.mem_map.mp old
    change Symbol.nonterminal none ∈ source.output.map (mapNonterminal some) at occurs
    obtain ⟨s,_,mapped⟩ := List.mem_map.mp occurs
    cases s <;> cases mapped

theorem lifted_derivation [DecidableEq T] [DecidableEq g.NT] {source target : List (SententialSymbol g)}
    (path : g.Derives source target) :
    (withFreshStart g).Derives (source.map (mapNonterminal some)) (target.map (mapNonterminal some)) := by
  induction path with
  | refl => exact .refl _
  | tail _ step ih =>
    obtain ⟨r,present,converts⟩ := step
    apply ih.trans_produces
    refine ⟨mapProduction some r, ?_, rewrites_mapNonterminal converts some⟩
    exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨r,present,rfl⟩)

theorem collapse_lifted_production (r : ContextFreeRule T g.NT) :
    mapProduction (fun x : Option g.NT => x.getD g.initial) (mapProduction some r) = r := by
  apply ContextFreeRule.ext
  · rfl
  · rw [mapProduction, mapProduction, List.map_map]
    have pointwise (s : Symbol T g.NT) :
        mapNonterminal (fun x : Option g.NT => x.getD g.initial) (mapNonterminal some s) = id s := by
      cases s <;> rfl
    exact (List.map_congr_left (fun s _ => pointwise s)).trans (List.map_id _)

theorem collapse_fresh_derivation [DecidableEq T] [DecidableEq g.NT]
    {source target : List (SententialSymbol (withFreshStart g))}
    (path : (withFreshStart g).Derives source target) :
    g.Derives (source.map (mapNonterminal (fun x => x.getD g.initial)))
      (target.map (mapNonterminal (fun x => x.getD g.initial))) := by
  induction path with
  | refl => exact .refl _
  | tail _ step ih =>
    obtain ⟨r,present,converts⟩ := step
    change r ∈ insert (freshEntry g) (g.rules.map (mapProductionEmbedding ⟨some, Option.some_injective _⟩))
      at present
    rcases Finset.mem_insert.mp present with direct | old
    · subst r
      obtain ⟨p,q,sourceEq,targetEq⟩ := converts.exists_parts
      rw [sourceEq] at ih
      rw [targetEq]
      simpa only [freshEntry, List.map_append, List.map_singleton, mapNonterminal,
        Option.getD_none, Option.getD_some] using ih
    · obtain ⟨r,member,rfl⟩ := Finset.mem_map.mp old
      have converts := rewrites_mapNonterminal converts (fun x : Option g.NT => x.getD g.initial)
      change (mapProduction (fun x : Option g.NT => x.getD g.initial) (mapProduction some r)).Rewrites _ _
        at converts
      rw [collapse_lifted_production] at converts
      exact ih.trans_produces ⟨r,member,converts⟩

/-- Math Workspace anchor: h-35c45730e9befa11 (withFreshStart language). -/
theorem withFreshStart_language [DecidableEq T] [DecidableEq g.NT] :
    (withFreshStart g).language = g.language := by
  ext word
  simp only [ContextFreeGrammar.mem_language_iff]
  constructor
  · intro path
    have lifted := collapse_fresh_derivation path
    simpa only [List.map_singleton, List.map_map, Function.comp_def, mapNonterminal] using lifted
  · intro path
    have start : (withFreshStart g).Produces [.nonterminal none] [.nonterminal (some g.initial)] :=
      ⟨freshEntry g, Finset.mem_insert_self _ _, ContextFreeRule.Rewrites.input_output⟩
    apply start.trans_derives
    simpa only [List.map_singleton, List.map_map, Function.comp_def, mapNonterminal] using lifted_derivation path

end MathLibrary.MathematicalComputerScience.ContextFree
