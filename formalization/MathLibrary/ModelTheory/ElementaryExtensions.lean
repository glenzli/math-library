import Mathlib.ModelTheory.Satisfiability

/-!
# Elementary substructures and extensions with new elements

Tarski–Vaught gives an exact witness interface. The elementary extension below
has a prescribed carrier size and has equally many elements outside the old
model. This last conclusion matters when the two carriers have the same size.
-/

set_option autoImplicit false

open FirstOrder FirstOrder.Language
open scoped Cardinal
open CategoryTheory

namespace MathLibrary.ModelTheory

universe u v w z

/-- Math Workspace anchor: h-36527bae9ddc3a0f (Tarski–Vaught).
The one-variable witness criterion is equivalent to elementarity. -/
theorem elementary_iff_witness {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (S : L.Substructure M) :
    S.IsElementary ↔
      ∀ (n : ℕ) (formula : L.BoundedFormula Empty (n + 1)) (parameters : Fin n → S) (a : M),
        formula.Realize default (Fin.snoc (Subtype.val ∘ parameters) a) →
          ∃ b : S, formula.Realize default (Fin.snoc (Subtype.val ∘ parameters) (b : M)) := by
  constructor
  · intro elementary n formula parameters a ha
    let A : L.ElementarySubstructure M := ⟨S, elementary⟩
    let e := A.subtype
    have original : formula.ex.Realize (e ∘ (default : Empty → A)) (e ∘ parameters) := by
      rw [BoundedFormula.realize_ex, Unique.eq_default (e ∘ default)]
      exact ⟨a, ha⟩
    have internal := (e.map_boundedFormula formula.ex default parameters).mp original
    obtain ⟨b, hb⟩ := BoundedFormula.realize_ex.mp internal
    have lifted := (e.map_boundedFormula formula default (Fin.snoc parameters b)).mpr hb
    rw [Unique.eq_default (e ∘ default), Fin.comp_snoc] at lifted
    exact ⟨b, lifted⟩
  · exact S.isElementary_of_exists

/-- Math Workspace anchor: h-13719fa6ac7e6866 (Downward Löwenheim–Skolem).
The textbook's cardinal bound also holds when the whole model is below that bound. -/
theorem exists_elementary_substructure_bounded {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Nonempty M] (seed : Set M) :
    ∃ S : L.ElementarySubstructure M,
      seed ⊆ S ∧ Cardinal.lift.{max u v} #S ≤
        max ℵ₀ (max (Cardinal.lift.{w} L.card) (Cardinal.lift.{max u v} #seed)) := by
  let κ := max ℵ₀ (max (Cardinal.lift.{w} L.card) (Cardinal.lift.{max u v} #seed))
  have infinite_bound : ℵ₀ ≤ κ := le_max_left _ _
  have language_bound : Cardinal.lift.{w} L.card ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have seed_bound : Cardinal.lift.{max u v} #seed ≤ κ := (le_max_right _ _).trans (le_max_right _ _)
  by_cases fits : κ ≤ Cardinal.lift.{max u v} #M
  · obtain ⟨S, includes, card⟩ :=
      L.exists_elementarySubstructure_card_eq seed κ infinite_bound
        (by simpa only [Cardinal.lift_lift] using Cardinal.lift_le.{w}.2 seed_bound)
        (by simpa only [Cardinal.lift_lift] using Cardinal.lift_le.{max u v}.2 language_bound)
        (by simpa only [Cardinal.lift_lift] using Cardinal.lift_le.{w}.2 fits)
    have card_in_ambient : Cardinal.lift.{max u v} #S = κ := by
      have lifted : Cardinal.lift.{w} (Cardinal.lift.{max u v} #S) = Cardinal.lift.{w} κ := by
        simpa only [Cardinal.lift_lift] using card
      exact Cardinal.lift_inj.mp lifted
    exact ⟨S, includes, card_in_ambient.le⟩
  · let S : L.ElementarySubstructure M := ⊤
    refine ⟨S, fun x _ => ElementarySubstructure.mem_top x, ?_⟩
    exact (Cardinal.lift_le.mpr (Cardinal.mk_le_of_injective S.subtype_injective)).trans
      (le_of_not_ge fits)

private def restrictElementary {L : Language.{u, v}} {M : Type w} {N : Type z}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N)
    (S : L.ElementarySubstructure N) (includes : ∀ x, e x ∈ S) :
    M ↪ₑ[L] S where
  toFun x := ⟨e x, includes x⟩
  map_formula' _ formula parameters :=
    (S.subtype.map_formula formula (fun i => ⟨e (parameters i), includes (parameters i)⟩)).symm.trans
      (e.map_formula formula parameters)

/-- Math Workspace anchor: h-c1acc31013713293 (Upward extension with new elements).
Take a larger preliminary extension, then choose the final elementary substructure
around the old model and a set of the requested size disjoint from it. -/
theorem exists_elementary_extension_with_new_elements
    {L : Language.{u, v}} (M : Type w) [L.Structure M] [Infinite M]
    (κ : Cardinal.{z}) (infinite_bound : ℵ₀ ≤ κ)
    (language_bound : Cardinal.lift.{z} L.card ≤ Cardinal.lift.{max u v} κ)
    (model_bound : Cardinal.lift.{z} #M ≤ Cardinal.lift.{w} κ) :
    ∃ (N : Bundled (L.Structure : Type z → Type (max u v z))) (e : M ↪ₑ[L] N),
      #N = κ ∧ #((Set.range e : Set N)ᶜ : Set N) = κ := by
  let larger := Order.succ κ
  have grows : κ < larger := Order.lt_succ κ
  obtain ⟨B, ⟨e⟩, cardB⟩ := exists_elementaryEmbedding_card_eq_of_ge L M larger
    (language_bound.trans (Cardinal.lift_le.{max u v}.mpr grows.le))
    (model_bound.trans (Cardinal.lift_le.{w}.mpr grows.le))
  letI : Infinite B := Infinite.of_injective e e.injective
  let old : Set B := Set.range e
  let outside : Set B := oldᶜ
  have old_bound : #old ≤ κ := by
    apply Cardinal.lift_le.{w}.mp
    change Cardinal.lift.{w} #(Set.range e) ≤ Cardinal.lift.{w} κ
    rw [Cardinal.mk_range_eq_of_injective e.injective]
    exact model_bound
  have outside_card : #outside = larger := by
    rw [← cardB]
    apply Cardinal.mk_compl_of_infinite old
    rw [cardB]
    exact old_bound.trans_lt grows
  obtain ⟨selected, selected_card⟩ := Cardinal.le_mk_iff_exists_set.mp
    (show κ ≤ #outside from grows.le.trans_eq outside_card.symm)
  let fresh : Set B := Subtype.val '' selected
  have fresh_card : #fresh = κ :=
    (Cardinal.mk_image_eq Subtype.val_injective).trans selected_card
  have outside_old {x : B} (hx : x ∈ fresh) : x ∉ old := by
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property
  have joint_bound : #(old ∪ fresh : Set B) ≤ κ := by
    calc
      #(old ∪ fresh : Set B) ≤ #old + #fresh := Cardinal.mk_union_le old fresh
      _ ≤ κ + κ := add_le_add old_bound fresh_card.le
      _ = κ := Cardinal.add_eq_self infinite_bound
  obtain ⟨S, includes, cardS⟩ := L.exists_elementarySubstructure_card_eq (old ∪ fresh) κ
    infinite_bound (by simpa using joint_bound) language_bound
    (by simpa [cardB] using grows.le)
  have size : #S = κ := by simpa using cardS
  let restricted := restrictElementary e S (fun x => includes (Or.inl ⟨x, rfl⟩))
  let newPart : Set S := (Set.range restricted)ᶜ
  let stillNew (x : fresh) : newPart := by
    refine ⟨⟨x.val, includes (Or.inr x.property)⟩, ?_⟩
    rintro ⟨m, equal⟩
    have projected := congrArg (fun y : S => y.val) equal
    exact outside_old x.property ⟨m, projected⟩
  have lower : κ ≤ #newPart := by
    refine fresh_card.ge.trans (Cardinal.mk_le_of_injective (f := stillNew) ?_)
    intro x y equal
    exact Subtype.ext (congrArg (fun z : newPart => z.val.val) equal)
  have upper : #newPart ≤ #S := Cardinal.mk_le_of_injective Subtype.val_injective
  exact ⟨Bundled.of S, restricted, size, le_antisymm (upper.trans size.le) lower⟩

end MathLibrary.ModelTheory
