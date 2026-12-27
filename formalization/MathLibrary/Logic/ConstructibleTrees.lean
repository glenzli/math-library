import MathLibrary.Logic.ConstructibleCardinality

namespace MathLibrary.Logic.ConstructibleTrees

open ZFSet Ordinal Order Set
open MathLibrary.Logic.FiniteLevyReflection
open MathLibrary.Logic.ConstructibleHierarchy
open MathLibrary.Logic.ConstructibleInitialStages (Def DefCode definedSubset)
universe u

private theorem born_exists (α : Ordinal.{u}) :
    ∀ x ∈ constructible α, ∃ β < α, x ∈ constructible (succ β) ∧ x ∉ constructible β := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [constructible_zero]
  | succ α ih =>
    intro x hx
    by_cases h : x ∈ constructible α
    · obtain ⟨β,hβ,hx',hn⟩ := ih x h
      exact ⟨β,hβ.trans (Order.lt_succ α),hx',hn⟩
    · exact ⟨α,Order.lt_succ α,hx,h⟩
  | limit α hlim ih =>
    intro x hx
    rw [constructible_limit α hlim,ZFSet.mem_iUnion] at hx
    obtain ⟨β,hβ⟩ := hx
    obtain ⟨γ,hγ,hx',hn⟩ := ih β.1 β.2 x hβ
    exact ⟨γ,hγ.trans β.2,hx',hn⟩

/-- The unique predecessor of the first constructible level containing x. -/
noncomputable def birth (α : Ordinal.{u}) (x : constructible α) : Ordinal.{u} :=
  Classical.choose (born_exists α x.1 x.2)

theorem birth_spec (α : Ordinal.{u}) (x : constructible α) :
    birth α x < α ∧ x.1 ∈ constructible (succ (birth α x)) ∧ x.1 ∉ constructible (birth α x) :=
  Classical.choose_spec (born_exists α x.1 x.2)

theorem birth_unique (α : Ordinal.{u}) (x : constructible α) (β : Ordinal.{u})
    (h : x.1 ∈ constructible (succ β)) (hn : x.1 ∉ constructible β) : birth α x = β := by
  obtain ⟨_,hb,hbn⟩ := birth_spec α x
  rcases lt_trichotomy (birth α x) β with hlt | he | hgt
  · exact False.elim (hn (constructible_layer_properties.2.1 _ _ (Order.succ_le_of_lt hlt) hb))
  · exact he
  · exact False.elim (hbn (constructible_layer_properties.2.1 _ _ (Order.succ_le_of_lt hgt) h))

/-- A valid actual definition code at x's birth: one formula with finitely
many genuine parameters from the previous layer, actually defining x. -/
def BirthCode (α : Ordinal.{u}) (x : constructible α) :=
  {c : DefCode (constructible (birth α x)) // definedSubset _ c = x.1}

theorem birth_code_nonempty (α : Ordinal.{u}) (x : constructible α) : Nonempty (BirthCode α x) := by
  have h := (birth_spec α x).2.1
  rw [constructible_succ] at h
  obtain ⟨c,hc⟩ := (ZFSet.mem_sep.mp h).2
  exact ⟨⟨c,hc.symm⟩⟩

/-- A deterministic valid code selection exists; the result below is valid
for any such selection, including the source's least-code selection. -/
noncomputable def chooseCode (α : Ordinal.{u}) (x : constructible α) : BirthCode α x :=
  Classical.choice (birth_code_nonempty α x)

private abbrev SyntaxCode := Σ n : ℕ, Formula (n+1)

private noncomputable def syntaxNumber : SyntaxCode → ℕ :=
  Classical.choose (Countable.exists_injective_nat SyntaxCode)

private theorem syntaxNumber_injective : Function.Injective syntaxNumber :=
  Classical.choose_spec (Countable.exists_injective_nat SyntaxCode)

/-- All labels consist of a genuine earlier ordinal and a natural number
encoding the full formula and its parameter arity. The ordinary inductive list
tree is finite and keeps the parameter order. -/
inductive DefinitionTree (α : Ordinal.{u}) where
  | node : Iio α → ℕ → List (DefinitionTree α) → DefinitionTree α

private def parameter (α : Ordinal.{u}) (x : constructible α)
    (c : BirthCode α x) (i : Fin c.1.1) : constructible α :=
  ⟨(c.1.2.2 i).1,constructible_layer_properties.2.1 _ _ (birth_spec α x).1.le (c.1.2.2 i).2⟩

private theorem parameter_birth_lt (α : Ordinal.{u}) (x : constructible α)
    (c : BirthCode α x) (i : Fin c.1.1) :
    birth α (parameter α x c i) < birth α x := by
  have hx : (parameter α x c i).1 ∈ constructible (birth α x) := (c.1.2.2 i).2
  apply lt_of_not_ge
  intro h
  exact (birth_spec α (parameter α x c i)).2.2
    (constructible_layer_properties.2.1 _ _ h hx)

/-- Build the finite ordered definition tree by recursion on the actual
strictly decreasing birth ordinal of the parameters. -/
noncomputable def definitionTree (α : Ordinal.{u}) (codes : ∀ x : constructible α, BirthCode α x)
    (x : constructible α) : DefinitionTree α :=
  .node ⟨birth α x,(birth_spec α x).1⟩
    (syntaxNumber ⟨(codes x).1.1,(codes x).1.2.1⟩)
    (List.ofFn fun i => definitionTree α codes (parameter α x (codes x) i))
termination_by birth α x
decreasing_by exact parameter_birth_lt _ _ _ _

private theorem definedSubset_eq_of_same_code
    {β γ : Ordinal.{u}} (he : β = γ)
    (c : DefCode (constructible β)) (d : DefCode (constructible γ))
    (hsyn : (⟨c.1,c.2.1⟩ : SyntaxCode) = ⟨d.1,d.2.1⟩)
    (hpar : ∀ (i : Fin c.1) (j : Fin d.1), i.1 = j.1 → (c.2.2 i).1 = (d.2.2 j).1) :
    definedSubset _ c = definedSubset _ d := by
  subst γ
  obtain ⟨n,f,s⟩ := c
  obtain ⟨m,g,t⟩ := d
  have hn : n = m := congrArg Sigma.fst hsyn
  subst m
  have hf : f = g := eq_of_heq (Sigma.mk.inj hsyn).2
  subst g
  have hp : s = t := by
    funext i
    exact Subtype.ext (hpar i i rfl)
  subst t
  rfl

private theorem tree_injective (α : Ordinal.{u})
    (codes : ∀ x : constructible α, BirthCode α x) :
    Function.Injective (definitionTree α codes) := by
  intro x
  induction x using (InvImage.wf (birth α) Ordinal.lt_wf).induction with
  | h x ih =>
    intro y he
    rw [definitionTree,definitionTree] at he
    obtain ⟨hβ,hj,hchildren⟩ := DefinitionTree.node.inj he
    have hβ' : birth α x = birth α y := congrArg Subtype.val hβ
    have hs : (⟨(codes x).1.1,(codes x).1.2.1⟩ : SyntaxCode) =
      ⟨(codes y).1.1,(codes y).1.2.1⟩ := syntaxNumber_injective hj
    have hp (i : Fin (codes x).1.1) (j : Fin (codes y).1.1) (hij : i.1 = j.1) :
        ((codes x).1.2.2 i).1 = ((codes y).1.2.2 j).1 := by
      have hget := congrArg (fun l : List (DefinitionTree α) => l[i.1]?) hchildren
      have hlt : i.1 < (codes y).1.1 := hij.symm ▸ j.2
      have he' : definitionTree α codes (parameter α x (codes x) i) =
          definitionTree α codes (parameter α y (codes y) j) := by
        simp only [List.getElem?_ofFn,dif_pos i.2,dif_pos hlt,Option.some.injEq] at hget
        have hj' : (⟨i.1,hlt⟩ : Fin (codes y).1.1) = j := Fin.ext hij
        exact hj' ▸ hget
      have heq := ih _ (parameter_birth_lt α x (codes x) i) he'
      exact congrArg Subtype.val heq
    apply Subtype.ext
    rw [← (codes x).2,← (codes y).2]
    exact definedSubset_eq_of_same_code hβ' _ _ hs hp

/-- Math Workspace anchor: h-0739ff13cf966464

For every valid deterministic choice of the actual birth definitions,
the finite ordered tree with labels in α × ℕ is an injection. The actual
birth-code family is nonempty, so an injection exists without assuming
the desired cardinal bound or a decoder. -/
theorem constructible_definition_trees (α : Ordinal.{u}) :
    (∀ codes : ∀ x : constructible α, BirthCode α x, Function.Injective (definitionTree α codes)) ∧
      ∃ f : constructible α → DefinitionTree α, Function.Injective f :=
  ⟨tree_injective α,definitionTree α (chooseCode α),tree_injective α (chooseCode α)⟩

end MathLibrary.Logic.ConstructibleTrees
