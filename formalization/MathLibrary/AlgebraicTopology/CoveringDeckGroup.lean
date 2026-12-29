import Mathlib.GroupTheory.QuotientGroup.Basic
import MathLibrary.AlgebraicTopology.CoveringFundamentalGroup
import MathLibrary.AlgebraicTopology.CoveringPrerequisites
import MathLibrary.AlgebraicTopology.DeckTransformations

namespace MathLibrary.AlgebraicTopology

open Set
open scoped QuotientGroup

noncomputable section

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- The image of the actual induced fundamental group homomorphism at a chosen lift.
The opposite group implements the book's convention of traversing the left path first. -/
def covering_subgroup (cover : IsCoveringMap p) {x : X} (a : ↥(p ⁻¹' {x})) :
    Subgroup (FundamentalGroup X x)ᵐᵒᵖ :=
  (FundamentalGroup.mapOfEq ⟨p, cover.continuous⟩ a.2).range.op

/-- Monodromy of a loop as a right action in the book's multiplication convention. -/
def covering_loop_monodromy (cover : IsCoveringMap p) {x : X}
    (g : (FundamentalGroup X x)ᵐᵒᵖ) (a : ↥(p ⁻¹' {x})) : ↥(p ⁻¹' {x}) :=
  cover.monodromy (FundamentalGroup.toPath g.unop) a

theorem covering_loop_monodromy_one (cover : IsCoveringMap p) {x : X} (a : ↥(p ⁻¹' {x})) :
    covering_loop_monodromy cover 1 a = a :=
  congrFun (cover.monodromy_refl (x := x)) a

theorem covering_loop_monodromy_mul (cover : IsCoveringMap p) {x : X}
    (g h : (FundamentalGroup X x)ᵐᵒᵖ) (a : ↥(p ⁻¹' {x})) :
    covering_loop_monodromy cover (g * h) a =
      covering_loop_monodromy cover h (covering_loop_monodromy cover g a) :=
  cover.monodromy_trans_apply (FundamentalGroup.toPath g.unop) (FundamentalGroup.toPath h.unop) a

private theorem fundamental_group_mapOfEq_rfl {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (q : C(A, B)) (a : A) :
    FundamentalGroup.mapOfEq q (rfl : q a = q a) = FundamentalGroup.map q a := by
  ext g
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  rw [FundamentalGroup.mapOfEq_apply, Path.cast_rfl_rfl]
  rfl

/-- The covering subgroup consists of the loops with monodromy fixing the chosen lift. -/
theorem covering_subgroup_mem_iff (cover : IsCoveringMap p) {x : X} (a : ↥(p ⁻¹' {x}))
    (g : (FundamentalGroup X x)ᵐᵒᵖ) :
    g ∈ covering_subgroup cover a ↔ covering_loop_monodromy cover g a = a := by
  rcases a with ⟨e, he⟩
  change p e = x at he
  subst x
  change g.unop ∈ (FundamentalGroup.mapOfEq ⟨p, cover.continuous⟩ rfl).range ↔ _
  rw [fundamental_group_mapOfEq_rfl]
  exact covering_fundamental_group_range_iff cover e (FundamentalGroup.toPath g.unop)

private theorem covering_monodromy_map_cast (cover : IsCoveringMap p) {a b : E} {x y : X}
    (ha : p a = x) (hb : p b = y) (γ : Path a b) :
    cover.monodromy (.mk ((γ.map cover.continuous).cast ha.symm hb.symm)) ⟨a, ha⟩ = ⟨b, hb⟩ := by
  subst x
  subst y
  exact cover.monodromy_map (.mk γ)

/-- In a path-connected covering, every point in a target fibre is the endpoint of the lift of
a path from the chosen starting fibre point. -/
theorem covering_path_monodromy_surjective [PathConnectedSpace E] (cover : IsCoveringMap p)
    {x y : X} (a : ↥(p ⁻¹' {x})) :
    Function.Surjective (fun α : Path.Homotopic.Quotient x y => cover.monodromy α a) := by
  intro b
  let γ := PathConnectedSpace.somePath (a : E) (b : E)
  let α := (γ.map cover.continuous).cast a.2.symm b.2.symm
  exact ⟨.mk α, covering_monodromy_map_cast cover a.2 b.2 γ⟩

/-- In a path-connected covering, the monodromy orbit of a fibre point is the whole fibre. -/
theorem covering_loop_monodromy_surjective [PathConnectedSpace E] (cover : IsCoveringMap p)
    {x : X} (a : ↥(p ⁻¹' {x})) :
    Function.Surjective (fun g : (FundamentalGroup X x)ᵐᵒᵖ => covering_loop_monodromy cover g a) := by
  intro b
  obtain ⟨α, h⟩ := covering_path_monodromy_surjective cover a b
  exact ⟨MulOpposite.op (FundamentalGroup.fromPath α), h⟩

/-- Changing a point in the fibre by lifting `g` conjugates the covering subgroup by `g`. -/
theorem covering_subgroup_at_monodromy_mem_iff (cover : IsCoveringMap p) {x : X}
    (a : ↥(p ⁻¹' {x})) (g h : (FundamentalGroup X x)ᵐᵒᵖ) :
    h ∈ covering_subgroup cover (covering_loop_monodromy cover g a) ↔
      g * h * g⁻¹ ∈ covering_subgroup cover a := by
  simp only [covering_subgroup_mem_iff, covering_loop_monodromy_mul]
  have cancel : covering_loop_monodromy cover g⁻¹ (covering_loop_monodromy cover g a) = a := by
    rw [← covering_loop_monodromy_mul, mul_inv_cancel, covering_loop_monodromy_one]
  constructor
  · intro hh
    rw [hh, cancel]
  · intro hh
    apply (cover.monodromy_bijective (FundamentalGroup.toPath (g⁻¹).unop)).injective
    exact hh.trans cancel.symm

/-- The endpoint of lifting `g` has the same covering subgroup exactly when `g` normalizes it. -/
theorem covering_subgroup_at_monodromy_eq_iff (cover : IsCoveringMap p) {x : X}
    (a : ↥(p ⁻¹' {x})) (g : (FundamentalGroup X x)ᵐᵒᵖ) :
    covering_subgroup cover (covering_loop_monodromy cover g a) = covering_subgroup cover a ↔
      g ∈ Subgroup.normalizer (covering_subgroup cover a : Set (FundamentalGroup X x)ᵐᵒᵖ) := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro hh h
    have step := covering_subgroup_at_monodromy_mem_iff cover a g h
    simpa only [hh] using step
  · intro hh
    ext h
    exact (covering_subgroup_at_monodromy_mem_iff cover a g h).trans (hh h).symm

/-- Deck transformations preserve the covering subgroup of a fibre point. -/
theorem covering_subgroup_deck_eq (cover : IsCoveringMap p) (T : DeckTransformations p)
    {x : X} (a : ↥(p ⁻¹' {x})) :
    covering_subgroup cover (deck_on_fibre T a) = covering_subgroup cover a := by
  ext g
  simp only [covering_subgroup_mem_iff, covering_loop_monodromy, ← deck_commutes_monodromy]
  refine ⟨?_, congrArg (deck_on_fibre T)⟩
  intro h
  exact Subtype.ext (T.1.injective (congrArg Subtype.val h))

private theorem covering_lift_at_fibre [PathConnectedSpace E] [LocPathConnectedSpace E]
    (cover : IsCoveringMap p) {x : X} {a b : ↥(p ⁻¹' {x})}
    (h : covering_subgroup cover a ≤ covering_subgroup cover b) :
    ∃! F : C(E, E), F a = b ∧ p ∘ F = p := by
  rcases a with ⟨a, ha⟩
  change p a = x at ha
  subst x
  refine (covering_lift_criterion (f := ⟨p, cover.continuous⟩) cover b.2).mpr ?_
  intro g hg
  change MulOpposite.op g ∈ covering_subgroup cover b
  apply h
  change g ∈ (FundamentalGroup.mapOfEq ⟨p, cover.continuous⟩ (rfl : p a = p a)).range
  simpa only [fundamental_group_mapOfEq_rfl] using hg

/-- Two points of a fibre with the same covering subgroup are related by a deck transformation.
The two compatible lifts of the projection supply mutually inverse continuous maps. -/
theorem exists_deck_of_same_covering_subgroup [PathConnectedSpace E] [LocPathConnectedSpace X]
    (cover : IsCoveringMap p) {x : X} {a b : ↥(p ⁻¹' {x})}
    (h : covering_subgroup cover a = covering_subgroup cover b) :
    ∃ T : DeckTransformations p, deck_on_fibre T a = b := by
  letI : LocPathConnectedSpace E := covering_locPathConnectedSpace cover
  obtain ⟨F, ⟨F_base, F_lifts⟩, _⟩ := covering_lift_at_fibre cover h.le
  obtain ⟨G, ⟨G_base, G_lifts⟩, _⟩ := covering_lift_at_fibre cover h.ge
  have left_inv : (G ∘ F : E → E) = id :=
    cover.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id
      (funext fun e => (congrFun G_lifts (F e)).trans (congrFun F_lifts e)) a (by
        change G (F a) = a
        rw [F_base, G_base])
  have right_inv : (F ∘ G : E → E) = id :=
    cover.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id
      (funext fun e => (congrFun F_lifts (G e)).trans (congrFun G_lifts e)) b (by
        change F (G b) = b
        rw [G_base, F_base])
  let T : E ≃ₜ E := ⟨⟨F, G, congrFun left_inv, congrFun right_inv⟩, F.continuous, G.continuous⟩
  exact ⟨deckOfHomeomorph T F_lifts, Subtype.ext F_base⟩

abbrev covering_normalizer (cover : IsCoveringMap p) {x : X} (a : ↥(p ⁻¹' {x})) :
    Subgroup (FundamentalGroup X x)ᵐᵒᵖ := Subgroup.normalizer (covering_subgroup cover a)

section Normalizer

variable [PathConnectedSpace E] [LocPathConnectedSpace X]

private def deckOfNormalizer (cover : IsCoveringMap p) {x : X} (a : ↥(p ⁻¹' {x}))
    (g : covering_normalizer cover a) : DeckTransformations p :=
  (exists_deck_of_same_covering_subgroup cover
    ((covering_subgroup_at_monodromy_eq_iff cover a g).mpr g.property).symm).choose

private theorem deckOfNormalizer_eval (cover : IsCoveringMap p) {x : X} (a : ↥(p ⁻¹' {x}))
    (g : covering_normalizer cover a) :
    deck_on_fibre (deckOfNormalizer cover a g) a = covering_loop_monodromy cover g a :=
  (exists_deck_of_same_covering_subgroup cover
    ((covering_subgroup_at_monodromy_eq_iff cover a g).mpr g.property).symm).choose_spec

/-- Each normalizing loop determines the deck transformation that sends the chosen point
to the endpoint of its lift. -/
def normalizer_deckHom (cover : IsCoveringMap p) {x : X} (a : ↥(p ⁻¹' {x})) :
    covering_normalizer cover a →* DeckTransformations p where
  toFun := deckOfNormalizer cover a
  map_one' := by
    apply deck_fibre_eval_injective cover a
    exact (deckOfNormalizer_eval cover a 1).trans (covering_loop_monodromy_one cover a)
  map_mul' g h := by
    apply deck_fibre_eval_injective cover a
    change deck_on_fibre (deckOfNormalizer cover a (g * h)) a =
      deck_on_fibre (deckOfNormalizer cover a g) (deck_on_fibre (deckOfNormalizer cover a h) a)
    rw [deckOfNormalizer_eval, deckOfNormalizer_eval cover a h]
    change covering_loop_monodromy cover (g.1 * h.1) a = _
    rw [covering_loop_monodromy_mul]
    simp only [covering_loop_monodromy, deck_commutes_monodromy, deckOfNormalizer_eval]

theorem normalizer_deckHom_eval (cover : IsCoveringMap p) {x : X} (a : ↥(p ⁻¹' {x}))
    (g : covering_normalizer cover a) :
    deck_on_fibre (normalizer_deckHom cover a g) a = covering_loop_monodromy cover g a :=
  deckOfNormalizer_eval cover a g

/-- On the endpoint of the lift of `α`, a normalizing loop acts by adding its representative
at the start of `α`, in the order used in the textbook. -/
theorem normalizer_deckHom_monodromy (cover : IsCoveringMap p) {x y : X}
    (a : ↥(p ⁻¹' {x})) (g : covering_normalizer cover a) (α : Path.Homotopic.Quotient x y) :
    deck_on_fibre (normalizer_deckHom cover a g) (cover.monodromy α a) =
      cover.monodromy ((FundamentalGroup.toPath (g.1.unop)).trans α) a := by
  rw [deck_commutes_monodromy, normalizer_deckHom_eval, cover.monodromy_trans_apply]
  rfl

theorem normalizer_deckHom_surjective (cover : IsCoveringMap p) {x : X} (a : ↥(p ⁻¹' {x})) :
    Function.Surjective (normalizer_deckHom cover a) := by
  intro T
  obtain ⟨g, h⟩ := covering_loop_monodromy_surjective cover a (deck_on_fibre T a)
  change covering_loop_monodromy cover g a = deck_on_fibre T a at h
  have hg : g ∈ covering_normalizer cover a := by
    apply (covering_subgroup_at_monodromy_eq_iff cover a g).mp
    rw [h]
    exact covering_subgroup_deck_eq cover T a
  refine ⟨⟨g, hg⟩, deck_fibre_eval_injective cover a ?_⟩
  exact (normalizer_deckHom_eval cover a ⟨g, hg⟩).trans h

theorem normalizer_deckHom_ker (cover : IsCoveringMap p) {x : X} (a : ↥(p ⁻¹' {x})) :
    (normalizer_deckHom cover a).ker = (covering_subgroup cover a).subgroupOf
      (covering_normalizer cover a) := by
  ext g
  rw [MonoidHom.mem_ker]
  change normalizer_deckHom cover a g = 1 ↔ (g : (FundamentalGroup X x)ᵐᵒᵖ) ∈ covering_subgroup cover a
  rw [covering_subgroup_mem_iff]
  constructor
  · intro hg
    rw [← normalizer_deckHom_eval, hg]
    rfl
  · intro hg
    apply deck_fibre_eval_injective cover a
    exact (normalizer_deckHom_eval cover a g).trans hg

/-- Math Workspace anchor: h-923ba18bffb0293e. The deck transformation group of a
path-connected covering is the normalizer of its covering subgroup modulo that subgroup. -/
def normalizerQuotientDeckEquiv (cover : IsCoveringMap p) {x : X} (a : ↥(p ⁻¹' {x})) :
    (covering_normalizer cover a ⧸ (covering_subgroup cover a).subgroupOf
      (covering_normalizer cover a)) ≃* DeckTransformations p :=
  (QuotientGroup.quotientMulEquivOfEq (normalizer_deckHom_ker cover a).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (normalizer_deckHom cover a)
      (normalizer_deckHom_surjective cover a))

theorem normalizerQuotientDeckEquiv_mk (cover : IsCoveringMap p) {x : X} (a : ↥(p ⁻¹' {x}))
    (g : covering_normalizer cover a) :
    normalizerQuotientDeckEquiv cover a (QuotientGroup.mk g) = normalizer_deckHom cover a g := by
  unfold normalizerQuotientDeckEquiv
  rw [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

end Normalizer

end

end MathLibrary.AlgebraicTopology
