import MathLibrary.Logic.ConstructibleCardinality
import Mathlib.Data.List.Shortlex
import Mathlib.Order.WellFounded

namespace MathLibrary.Logic.ConstructibleCodeWellorder

open ZFSet Ordinal Order Set
open MathLibrary.Logic.FiniteLevyReflection
open MathLibrary.Logic.ConstructibleHierarchy
open MathLibrary.Logic.ConstructibleInitialStages (Def DefCode definedSubset)
universe u

abbrev SyntaxCode := Σ n : ℕ, Formula (n+1)

/-- Fix a single numbering of the genuine syntax, including its parameter arity. -/
noncomputable def syntaxNumber : SyntaxCode → ℕ :=
  Classical.choose (Countable.exists_injective_nat SyntaxCode)

theorem syntaxNumber_injective : Function.Injective syntaxNumber :=
  Classical.choose_spec (Countable.exists_injective_nat SyntaxCode)

/-- Encode the exact formula number and the ordered tuple of actual parameters. -/
noncomputable def codeKey (M : ZFSet.{u}) (c : DefCode M) : ℕ × List M :=
  (syntaxNumber ⟨c.1,c.2.1⟩, List.ofFn c.2.2)

private theorem key_injective (M : ZFSet.{u}) : Function.Injective (codeKey M) := by
  intro c d h
  obtain ⟨n,f,s⟩ := c
  obtain ⟨m,g,t⟩ := d
  have hsyn : (⟨n,f⟩ : SyntaxCode) = ⟨m,g⟩ :=
    syntaxNumber_injective (congrArg Prod.fst h)
  have hn : n = m := congrArg Sigma.fst hsyn
  subst m
  have hf : f = g := eq_of_heq (Sigma.mk.inj hsyn).2
  subst g
  have hp : s = t := List.ofFn_inj.mp (congrArg Prod.snd h)
  subst t
  rfl

/-- Formula number first. The tuple suborder is shortlex, which is
exactly ordinary dictionary order when formula numbers (and arities) agree. -/
def codeRel (M : ZFSet.{u}) (r : M → M → Prop) : DefCode M → DefCode M → Prop :=
  InvImage (Prod.Lex (· < ·) (List.Shortlex r)) (codeKey M)

/-- Math Workspace anchor: h-8de5e9bf2557479e -/
theorem codeRel_iff (M : ZFSet.{u}) (r : M → M → Prop) (c d : DefCode M) :
    codeRel M r c d ↔
      (codeKey M c).1 < (codeKey M d).1 ∨
      (codeKey M c).1 = (codeKey M d).1 ∧
        List.Lex r (List.ofFn c.2.2) (List.ofFn d.2.2) := by
  change Prod.Lex (· < ·) (List.Shortlex r) (codeKey M c) (codeKey M d) ↔ _
  rw [Prod.lex_def]
  apply or_congr Iff.rfl
  apply and_congr_right
  intro h
  have hs : (⟨c.1,c.2.1⟩ : SyntaxCode) = ⟨d.1,d.2.1⟩ :=
    syntaxNumber_injective h
  have hn : c.1 = d.1 := congrArg (fun z : SyntaxCode => z.1) hs
  change List.Shortlex r (List.ofFn c.2.2) (List.ofFn d.2.2) ↔ _
  apply List.shortlex_iff_lex
  simpa only [List.length_ofFn] using hn

/-- Math Workspace anchor: h-8de5e9bf2557479e -/
theorem code_wellorder (M : ZFSet.{u}) (r : M → M → Prop) [IsWellOrder M r] :
    IsWellOrder (DefCode M) (codeRel M r) := by
  letI : IsWellFounded (DefCode M) (codeRel M r) :=
    ⟨InvImage.wf _ (WellFounded.prod_lex Nat.lt_wfRel.wf
      (List.Shortlex.wf (IsWellFounded.wf (r := r))))⟩
  letI : Std.Trichotomous (codeRel M r) :=
    InvImage.trichotomous (key_injective M)
  exact IsWellOrder.mk

private theorem code_nonempty (M : ZFSet.{u}) (x : Def M) :
    ({c : DefCode M | definedSubset M c = x.1} : Set (DefCode M)).Nonempty := by
  obtain ⟨c,hc⟩ := (ZFSet.mem_sep.mp x.2).2
  exact ⟨c,hc.symm⟩

/-- Actual least code defining a given member of Def(M), with syntax and
parameters evaluated genuinely in M. This is an external Lean construction. -/
noncomputable def leastCode (M : ZFSet.{u}) (r : M → M → Prop) [IsWellOrder M r]
    (x : Def M) : DefCode M :=
  (code_wellorder M r).wf.min _ (code_nonempty M x)

theorem leastCode_spec (M : ZFSet.{u}) (r : M → M → Prop) [IsWellOrder M r]
    (x : Def M) :
    definedSubset M (leastCode M r x) = x.1 ∧
    ∀ c : DefCode M, definedSubset M c = x.1 → ¬codeRel M r c (leastCode M r x) := by
  let wf := (code_wellorder M r).wf
  constructor
  · exact wf.min_mem {c : DefCode M | definedSubset M c = x.1} (code_nonempty M x)
  · intro c hc
    exact wf.not_lt_min {d : DefCode M | definedSubset M d = x.1} hc

theorem leastCode_unique (M : ZFSet.{u}) (r : M → M → Prop) [IsWellOrder M r]
    (x : Def M) (c : DefCode M) (hc : definedSubset M c = x.1)
    (hmin : ∀ d : DefCode M, definedSubset M d = x.1 → ¬codeRel M r d c) :
    c = leastCode M r x := by
  letI := code_wellorder M r
  exact Std.Trichotomous.trichotomous _ _
    ((leastCode_spec M r x).2 c hc) (hmin _ (leastCode_spec M r x).1)

private theorem leastCode_injective (M : ZFSet.{u}) (r : M → M → Prop) [IsWellOrder M r] :
    Function.Injective (leastCode M r) := by
  intro x y h
  apply Subtype.ext
  rw [← (leastCode_spec M r x).1, ← (leastCode_spec M r y).1, h]

/-- Old members are in the left summand, new members in the right,
each with its actual least defining code. -/
noncomputable def stageKey (M : ZFSet.{u}) (r : M → M → Prop) [IsWellOrder M r]
    (x : Def M) : M ⊕ DefCode M := by
  classical
  exact if h : x.1 ∈ M then Sum.inl ⟨x.1,h⟩ else Sum.inr (leastCode M r x)

private theorem stageKey_injective (M : ZFSet.{u}) (r : M → M → Prop) [IsWellOrder M r] :
    Function.Injective (stageKey M r) := by
  classical
  intro x y h
  by_cases hx : x.1 ∈ M <;> by_cases hy : y.1 ∈ M
  · apply Subtype.ext
    have hh : (⟨x.1,hx⟩ : M) = ⟨y.1,hy⟩ := by simpa [stageKey,hx,hy] using h
    exact congrArg (fun z : M => z.1) hh
  · simp [stageKey,hx,hy] at h
  · simp [stageKey,hx,hy] at h
  · apply leastCode_injective M r
    simpa [stageKey,hx,hy] using h

def successorRel (M : ZFSet.{u}) (r : M → M → Prop) [IsWellOrder M r] :
    Def M → Def M → Prop := InvImage (Sum.Lex r (codeRel M r)) (stageKey M r)

theorem successor_wellorder (M : ZFSet.{u}) (r : M → M → Prop) [IsWellOrder M r] :
    IsWellOrder (Def M) (successorRel M r) := by
  letI := code_wellorder M r
  letI : IsWellFounded (Def M) (successorRel M r) :=
    ⟨InvImage.wf _ (Sum.lex_wf (IsWellFounded.wf (r := r))
      (IsWellFounded.wf (r := codeRel M r)))⟩
  letI : Std.Trichotomous (successorRel M r) :=
    InvImage.trichotomous (stageKey_injective M r)
  exact IsWellOrder.mk

theorem old_order_unchanged (M : ZFSet.{u}) (r : M → M → Prop) [IsWellOrder M r]
    (x y : Def M) (hx : x.1 ∈ M) (hy : y.1 ∈ M) :
    successorRel M r x y ↔ r ⟨x.1,hx⟩ ⟨y.1,hy⟩ := by
  classical
  change Sum.Lex r (codeRel M r) (stageKey M r x) (stageKey M r y) ↔ _
  simp only [stageKey, dif_pos hx, dif_pos hy]
  constructor
  · intro h
    cases h with
    | inl h => exact h
  · exact Sum.Lex.inl

theorem old_before_new (M : ZFSet.{u}) (r : M → M → Prop) [IsWellOrder M r]
    (x y : Def M) (hx : x.1 ∈ M) (hy : y.1 ∉ M) :
    successorRel M r x y := by
  classical
  change Sum.Lex r (codeRel M r) (stageKey M r x) (stageKey M r y)
  simp only [stageKey, dif_pos hx, dif_neg hy]
  exact Sum.Lex.sep _ _

theorem new_order_by_least_code (M : ZFSet.{u}) (r : M → M → Prop) [IsWellOrder M r]
    (x y : Def M) (hx : x.1 ∉ M) (hy : y.1 ∉ M) :
    successorRel M r x y ↔ codeRel M r (leastCode M r x) (leastCode M r y) := by
  classical
  change Sum.Lex r (codeRel M r) (stageKey M r x) (stageKey M r y) ↔ _
  simp only [stageKey, dif_neg hx, dif_neg hy]
  constructor
  · intro h
    cases h with
    | inr h => exact h
  · exact Sum.Lex.inr

/-- The source's actual successor-layer step, starting from an arbitrary
wellorder of the genuine L_α. The equality identifies the constructed domain
with L_{α+1}. The result neither assumes the least codes nor assumes the
new order; both are constructed by the external Lean definitions above.
Math Workspace anchor: h-8de5e9bf2557479e -/
theorem constructible_successor_local (α : Ordinal.{u})
    (r : constructible α → constructible α → Prop) [IsWellOrder (constructible α) r] :
    let M := constructible α
    constructible (succ α) = Def M ∧ M ⊆ Def M ∧
    IsWellOrder (Def M) (successorRel M r) ∧
    (∀ x : Def M, x.1 ∉ M → ∃! c : DefCode M,
      definedSubset M c = x.1 ∧ ∀ d : DefCode M,
        definedSubset M d = x.1 → ¬codeRel M r d c) ∧
    (∀ (x y : Def M) (hx : x.1 ∈ M) (hy : y.1 ∈ M),
      successorRel M r x y ↔ r ⟨x.1,hx⟩ ⟨y.1,hy⟩) ∧
    (∀ (x y : Def M), x.1 ∈ M → y.1 ∉ M → successorRel M r x y) ∧
    (∀ (x y : Def M), x.1 ∉ M → y.1 ∉ M →
      (successorRel M r x y ↔ codeRel M r (leastCode M r x) (leastCode M r y))) := by
  dsimp only
  refine ⟨constructible_succ α, ?_, successor_wellorder _ _, ?_, ?_, ?_, ?_⟩
  · rw [← constructible_succ]
    exact constructible_layer_properties.2.1 _ _ (Order.le_succ α)
  · intro x _
    refine ⟨leastCode _ r x, leastCode_spec _ r x, ?_⟩
    intro c hc
    exact leastCode_unique _ r x c hc.1 hc.2
  · exact old_order_unchanged _ r
  · exact old_before_new _ r
  · exact new_order_by_least_code _ r

section Limit

variable {limitOrd : Ordinal.{u}}

def liftStage {β γ : Ordinal.{u}} (h : β ≤ γ)
    (x : constructible β) : constructible γ :=
  ⟨x.1,constructible_layer_properties.2.1 _ _ h x.2⟩

/-- The union relation at a limit: a comparison in any one earlier
constructible layer witnessing both elements. -/
def limitRel (r : ∀ β : Iio limitOrd, constructible β.1 → constructible β.1 → Prop)
    (x y : constructible limitOrd) : Prop :=
  ∃ β : Iio limitOrd, ∃ hx : x.1 ∈ constructible β.1, ∃ hy : y.1 ∈ constructible β.1,
    r β ⟨x.1,hx⟩ ⟨y.1,hy⟩

variable (r : ∀ β : Iio limitOrd, constructible β.1 → constructible β.1 → Prop)
variable (hw : ∀ β, IsWellOrder (constructible β.1) (r β))
variable (agree : ∀ (β γ : Iio limitOrd) (h : β.1 ≤ γ.1) (x y : constructible β.1),
    r γ (liftStage h x) (liftStage h y) ↔ r β x y)
variable (earlier : ∀ (β γ : Iio limitOrd), β.1 ≤ γ.1 → ∀ (x y : constructible γ.1),
    x.1 ∈ constructible β.1 → y.1 ∉ constructible β.1 → r γ x y)

private theorem limit_mem_stage (hlim : IsSuccLimit limitOrd) (x : constructible limitOrd) :
    ∃ β : Iio limitOrd, x.1 ∈ constructible β.1 := by
  obtain ⟨z,h⟩ := x
  change ∃ β : Iio limitOrd, z ∈ constructible β.1
  rwa [constructible_limit limitOrd hlim, ZFSet.mem_iUnion] at h

private theorem common_stage (hlim : IsSuccLimit limitOrd) (x y : constructible limitOrd) :
    ∃ β : Iio limitOrd, x.1 ∈ constructible β.1 ∧ y.1 ∈ constructible β.1 := by
  obtain ⟨β,hβ⟩ := limit_mem_stage hlim x
  obtain ⟨γ,hγ⟩ := limit_mem_stage hlim y
  exact ⟨⟨max β.1 γ.1,show max β.1 γ.1 < limitOrd from max_lt (show β.1 < limitOrd from β.2) (show γ.1 < limitOrd from γ.2)⟩,
    constructible_layer_properties.2.1 _ _ (le_max_left _ _) hβ,
    constructible_layer_properties.2.1 _ _ (le_max_right _ _) hγ⟩

include agree in
theorem limit_agrees (β : Iio limitOrd) (x y : constructible limitOrd)
    (hx : x.1 ∈ constructible β.1) (hy : y.1 ∈ constructible β.1) :
    limitRel r x y ↔ r β ⟨x.1,hx⟩ ⟨y.1,hy⟩ := by
  constructor
  · rintro ⟨γ,hxγ,hyγ,hxy⟩
    rcases le_total β.1 γ.1 with h | h
    · exact (agree β γ h _ _).mp hxy
    · exact (agree γ β h _ _).mpr hxy
  · exact fun h => ⟨β,hx,hy,h⟩

include earlier in
theorem limit_old_before_new (hlim : IsSuccLimit limitOrd)
    (β : Iio limitOrd) (x y : constructible limitOrd)
    (hx : x.1 ∈ constructible β.1) (hy : y.1 ∉ constructible β.1) :
    limitRel r x y := by
  obtain ⟨γ,hxγ,hyγ⟩ := common_stage hlim x y
  have h : β.1 ≤ γ.1 := by
    by_contra! hn
    exact hy (constructible_layer_properties.2.1 _ _ hn.le hyγ)
  exact ⟨γ,hxγ,hyγ,earlier β γ h _ _ hx hy⟩

include hw agree earlier in
/-- Actual limit gluing, conditional exactly on wellorders at earlier
stages and compatibility as initial segments. It constructs the union and
proves it is a wellorder; it does not assume existence of a global recursive
family or conclude internal choice.
Math Workspace anchor: h-ef0d4e2ac4d41cc1 -/
theorem constructible_limit_local (hlim : IsSuccLimit limitOrd) :
    IsWellOrder (constructible limitOrd) (limitRel r) ∧
    (∀ (β : Iio limitOrd) (x y : constructible limitOrd)
      (hx : x.1 ∈ constructible β.1) (hy : y.1 ∈ constructible β.1),
      limitRel r x y ↔ r β ⟨x.1,hx⟩ ⟨y.1,hy⟩) ∧
    (∀ (β : Iio limitOrd) (x y : constructible limitOrd),
      x.1 ∈ constructible β.1 → y.1 ∉ constructible β.1 → limitRel r x y) := by
  have wf : WellFounded (limitRel r) := by
    apply WellFounded.wellFounded_iff_has_min.mpr
    intro A hA
    obtain ⟨a,ha⟩ := hA
    obtain ⟨β,hβ⟩ := limit_mem_stage hlim a
    let B : Set (constructible β.1) := {z | liftStage β.2.le z ∈ A}
    have hB : B.Nonempty := ⟨⟨a.1,hβ⟩,ha⟩
    letI := hw β
    obtain ⟨m,hm,hmin⟩ := (IsWellFounded.wf (r := r β)).has_min B hB
    refine ⟨liftStage β.2.le m,hm,?_⟩
    intro y hy hylt
    by_cases hyβ : y.1 ∈ constructible β.1
    · exact hmin ⟨y.1,hyβ⟩ hy
        ((limit_agrees r agree β y (liftStage β.2.le m) hyβ m.2).mp hylt)
    · obtain ⟨γ,hyγ,hmγ,hr⟩ := hylt
      have h : β.1 ≤ γ.1 := by
        by_contra! hn
        exact hyβ (constructible_layer_properties.2.1 _ _ hn.le hyγ)
      letI := hw γ
      exact (IsWellFounded.wf (r := r γ)).asymmetric _ _
        (earlier β γ h _ _ m.2 hyβ) hr
  have tri : Std.Trichotomous (limitRel r) := by
    constructor
    intro x y hxy hyx
    obtain ⟨β,hx,hy⟩ := common_stage hlim x y
    letI := hw β
    have ht : (⟨x.1,hx⟩ : constructible β.1) = ⟨y.1,hy⟩ :=
      Std.Trichotomous.trichotomous _ _
        (fun h => hxy ⟨β,hx,hy,h⟩) (fun h => hyx ⟨β,hy,hx,h⟩)
    exact Subtype.ext (congrArg (fun z : constructible β.1 => z.1) ht)
  letI : IsWellFounded (constructible limitOrd) (limitRel r) := ⟨wf⟩
  letI := tri
  exact ⟨IsWellOrder.mk,limit_agrees r agree,limit_old_before_new r earlier hlim⟩

end Limit

end MathLibrary.Logic.ConstructibleCodeWellorder
