import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Two-color choices on a regular cyclic three-point set

A value of the first color carries a Boolean label, and a value of the second color
carries the unique label in `Unit`. The cyclic group acts on positions.
-/

namespace MathLibrary.CategoryTheory.CyclicColoring

abbrev Position := ZMod 3
abbrev C₃ := Multiplicative Position
abbrev Mark := Bool ⊕ Unit
abbrev Coloring := Position → Mark

scoped instance : MulAction C₃ Coloring where
  smul g c i := c (i - g.toAdd)
  one_smul c := funext fun i => congrArg c (sub_zero i)
  mul_smul g h c := funext fun i => congrArg c (sub_add_eq_sub_sub i g.toAdd h.toAdd)

private abbrev Triple := Mark × Mark × Mark

private def read_triple (c : Coloring) : Triple := (c 0, c 1, c 2)

private def from_triple (t : Triple) (i : Position) : Mark :=
  if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2

private theorem cases_position : ∀ i : Position, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private theorem triple_injective : Function.Injective read_triple := by
  intro left right same
  funext i
  rcases cases_position i with rfl | rfl | rfl
  · exact congrArg Prod.fst same
  · exact congrArg (fun t : Triple => t.2.1) same
  · exact congrArg (fun t : Triple => t.2.2) same

/-- Orbit labels for all first-color choices, one second-color position, and two
second-color positions, in that order. -/
abbrev FreeCode := Bool ⊕ ((Bool × Bool) ⊕ Bool)

/-- The label of a constant choice, or a free orbit label and its rotation. -/
abbrev Code := Mark ⊕ (FreeCode × Position)

private def free_triple : FreeCode → Triple
  | .inl b => (.inl b, .inl (!b), .inl (!b))
  | .inr (.inl (b₁, b₂)) => (.inr (), .inl b₁, .inl b₂)
  | .inr (.inr b) => (.inl b, .inr (), .inr ())

/-- Use position zero for the unique minority Boolean, unique second-color
position, or unique first-color position, respectively. -/
def representative (r : FreeCode) : Coloring := from_triple (free_triple r)

private def expand : Code → Coloring
  | .inl a => fun _ => a
  | .inr (r, k) => Multiplicative.ofAdd k • representative r

private def decode : Triple → Code
  | (.inl a, .inl b, .inl c) =>
    if a = b then
      if a = c then .inl (.inl a) else .inr (.inl c, 2)
    else if a = c then .inr (.inl b, 1)
    else .inr (.inl a, 0)
  | (.inr _, .inl b, .inl c) => .inr (.inr (.inl (b, c)), 0)
  | (.inl a, .inr _, .inl c) => .inr (.inr (.inl (c, a)), 1)
  | (.inl a, .inl b, .inr _) => .inr (.inr (.inl (a, b)), 2)
  | (.inl a, .inr _, .inr _) => .inr (.inr (.inr a), 0)
  | (.inr _, .inl b, .inr _) => .inr (.inr (.inr b), 1)
  | (.inr _, .inr _, .inl c) => .inr (.inr (.inr c), 2)
  | (.inr _, .inr _, .inr _) => .inl (.inr ())

private theorem decode_expand : ∀ c : Code, decode (read_triple (expand c)) = c := by decide

private theorem expand_decode : ∀ t : Triple, read_triple (expand (decode t)) = t := by decide

/-- Explicit enumeration of every coloring by its constant label or its free
representative and cyclic displacement.

Math Workspace anchor: h-f8eacfcc1373a289
-/
def coloring_equiv : Code ≃ Coloring where
  toFun := expand
  invFun c := decode (read_triple c)
  left_inv := decode_expand
  right_inv c := triple_injective (expand_decode (read_triple c))

private def mark_weight {S T : Type*} : S ⊕ T → Nat
  | .inl _ => 0
  | .inr _ => 1

/-- Number of positions choosing the second color. -/
def t_count {S T : Type*} (c : Position → S ⊕ T) : Nat :=
  mark_weight (c 0) + mark_weight (c 1) + mark_weight (c 2)

/-- Relabel the two sets of choices by bijections with the finite model. -/
def relabel_choices {S T : Type*} (s : S ≃ Bool) (t : T ≃ Unit) :
    (Position → S ⊕ T) ≃ Coloring :=
  Equiv.piCongrRight fun _ => s.sumCongr t

/-- Relabeling the values commutes with rotation of the positions. -/
theorem relabel_equivariant {S T : Type*} (s : S ≃ Bool) (t : T ≃ Unit)
    (c : Position → S ⊕ T) (g : C₃) :
    relabel_choices s t (fun i => c (i - g.toAdd)) = g • relabel_choices s t c := rfl

/-- Relabeling within each color preserves the number of second-color positions. -/
theorem relabel_t_count {S T : Type*} (s : S ≃ Bool) (t : T ≃ Unit) (c : Position → S ⊕ T) :
    t_count (relabel_choices s t c) = t_count c := by
  have weight (a : S ⊕ T) : mark_weight (s.sumCongr t a) = mark_weight a := by cases a <;> rfl
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (weight (c 0)) (weight (c 1))) (weight (c 2))

private def constant_sector : Mark → Nat
  | .inl _ => 0
  | .inr _ => 3

private def free_sector : FreeCode → Nat
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private def code_sector : Code → Nat
  | .inl a => constant_sector a
  | .inr (r, _) => free_sector r

private theorem expand_sector : ∀ c : Code, t_count (expand c) = code_sector c := by decide

private theorem moved_sector (r : FreeCode) (g : C₃) :
    t_count (g • representative r) = free_sector r :=
  expand_sector (.inr (r, g.toAdd))

private theorem orbit_map_injective (r : FreeCode) :
    Function.Injective (fun k : Position => Multiplicative.ofAdd k • representative r) := by
  intro k l h
  have same : (Sum.inr (r, k) : Code) = Sum.inr (r, l) := coloring_equiv.injective h
  exact congrArg Prod.snd (Sum.inr.inj same)

/-- Fixed colorings are precisely the constant colorings.

Math Workspace anchor: h-f8eacfcc1373a289
-/
def fixed_colorings : Mark ≃ ↥(MulAction.fixedPoints C₃ Coloring) where
  toFun a := ⟨fun _ => a, MulAction.mem_fixedPoints.mpr (fun _ => rfl)⟩
  invFun c := c.val 0
  left_inv _ := rfl
  right_inv c := Subtype.ext (funext fun i => by
    have same := congrFun (MulAction.mem_fixedPoints.mp c.property (Multiplicative.ofAdd i)) i
    change c.val (i - i) = c.val i at same
    simpa only [sub_self] using same)

private theorem representative_not_fixed (r : FreeCode) :
    representative r ∉ MulAction.fixedPoints C₃ Coloring := by
  intro fixed
  have same : Multiplicative.ofAdd (1 : Position) • representative r =
      Multiplicative.ofAdd (0 : Position) • representative r := by
    change Multiplicative.ofAdd (1 : Position) • representative r = (1 : C₃) • representative r
    exact (MulAction.mem_fixedPoints.mp fixed (Multiplicative.ofAdd 1)).trans (one_smul _ _).symm
  exact one_ne_zero (orbit_map_injective r same)

private theorem representatives_distinct (r s : FreeCode)
    (same : MulAction.orbit C₃ (representative r) = MulAction.orbit C₃ (representative s)) :
    r = s := by
  obtain ⟨g, move_eq⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbit_eq_iff.mp same)
  have source_eq : coloring_equiv (.inr (s, g.toAdd)) = coloring_equiv (.inr (r, 0)) :=
    move_eq.trans (one_smul C₃ (representative r)).symm
  exact (congrArg Prod.fst (Sum.inr.inj (coloring_equiv.injective source_eq))).symm

/-- The cyclic action has trivial stabilizer at each nonfixed coloring.

Math Workspace anchor: h-f8eacfcc1373a289
-/
theorem free_point_action_injective (c : Coloring) (hc : c ∉ MulAction.fixedPoints C₃ Coloring) :
    Function.Injective (fun g : C₃ => g • c) := by
  obtain ⟨code, rfl⟩ := coloring_equiv.surjective c
  rcases code with mark | ⟨r, k⟩
  · exact (hc (fixed_colorings mark).property).elim
  · intro g h same
    let displacement : C₃ := Multiplicative.ofAdd k
    change g • (displacement • representative r) = h • (displacement • representative r) at same
    have codes : (g * displacement).toAdd = (h * displacement).toAdd :=
      orbit_map_injective r (by
        change (g * displacement) • representative r = (h * displacement) • representative r
        simpa only [mul_smul] using same)
    exact mul_right_cancel (congrArg Multiplicative.ofAdd codes)

/-- Actual orbit subsets of nonfixed colorings. -/
abbrev FreeOrbits := {o : Set Coloring //
  ∃ c : Coloring, c ∉ MulAction.fixedPoints C₃ Coloring ∧ o = MulAction.orbit C₃ c}

/-- Every nonfixed orbit has a unique label in the three cases above.

Math Workspace anchor: h-f8eacfcc1373a289
-/
noncomputable def free_orbits : FreeCode ≃ FreeOrbits :=
  Equiv.ofBijective (fun r => ⟨MulAction.orbit C₃ (representative r),
      ⟨representative r, representative_not_fixed r, rfl⟩⟩) (by
    constructor
    · intro r s equal
      exact representatives_distinct r s (congrArg Subtype.val equal)
    · rintro ⟨o, c, not_fixed, ho⟩
      obtain ⟨code, rfl⟩ := coloring_equiv.surjective c
      rcases code with mark | ⟨r, k⟩
      · exact (not_fixed (fixed_colorings mark).property).elim
      · refine ⟨r, Subtype.ext ?_⟩
        exact (MulAction.orbit_smul (Multiplicative.ofAdd k) (representative r)).symm.trans ho.symm)

/-- Every labeled nonfixed orbit is parametrized without repetition by the
three cyclic displacements.

Math Workspace anchor: h-f8eacfcc1373a289
-/
noncomputable def displacements (r : FreeCode) :
    Position ≃ ↥(MulAction.orbit C₃ (representative r)) :=
  Equiv.ofBijective (fun k => ⟨Multiplicative.ofAdd k • representative r,
    MulAction.mem_orbit_iff.mpr ⟨Multiplicative.ofAdd k, rfl⟩⟩) (by
    constructor
    · intro k l equal
      exact orbit_map_injective r (congrArg Subtype.val equal)
    · rintro ⟨c, hc⟩
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hc
      exact ⟨g.toAdd, Subtype.ext hg⟩)

abbrev ColoringsAt (n : Nat) := {c : Coloring // t_count c = n}

abbrev FixedAt (n : Nat) := {c : ↥(MulAction.fixedPoints C₃ Coloring) // t_count c.val = n}

abbrev FreeOrbitsAt (n : Nat) := {o : FreeOrbits // ∀ c ∈ o.val, t_count c = n}

private def colorings_at_equiv (n : Nat) :
    {c : Code // code_sector c = n} ≃ ColoringsAt n :=
  coloring_equiv.subtypeEquiv fun c => by rw [show t_count (coloring_equiv c) = code_sector c from
    expand_sector c]

private def fixed_at_equiv (n : Nat) :
    {a : Mark // constant_sector a = n} ≃ FixedAt n :=
  fixed_colorings.subtypeEquiv fun a => by cases a <;> rfl

private noncomputable def free_orbits_at_equiv (n : Nat) :
    {r : FreeCode // free_sector r = n} ≃ FreeOrbitsAt n :=
  free_orbits.subtypeEquiv fun r => by
    change free_sector r = n ↔ ∀ c ∈ MulAction.orbit C₃ (representative r), t_count c = n
    constructor
    · intro count c hc
      obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hc
      exact (moved_sector r g).trans count
    · intro count
      exact (moved_sector r 1).symm.trans
        (count _ (MulAction.mem_orbit_iff.mpr ⟨1, rfl⟩))

private theorem card_colorings_at (n : Nat) :
    Nat.card (ColoringsAt n) = Fintype.card {c : Code // code_sector c = n} :=
  (Nat.card_congr (colorings_at_equiv n).symm).trans Nat.card_eq_fintype_card

private theorem card_fixed_at (n : Nat) :
    Nat.card (FixedAt n) = Fintype.card {a : Mark // constant_sector a = n} :=
  (Nat.card_congr (fixed_at_equiv n).symm).trans Nat.card_eq_fintype_card

private theorem card_free_at (n : Nat) :
    Nat.card (FreeOrbitsAt n) = Fintype.card {r : FreeCode // free_sector r = n} :=
  (Nat.card_congr (free_orbits_at_equiv n).symm).trans Nat.card_eq_fintype_card

/-- For zero through three second-color positions, the total, fixed, and
free-orbit counts are the displayed triples of rows.

Math Workspace anchor: h-f8eacfcc1373a289
-/
theorem sector_counts :
    (Nat.card (ColoringsAt 0), Nat.card (ColoringsAt 1),
      Nat.card (ColoringsAt 2), Nat.card (ColoringsAt 3)) = (8, 12, 6, 1) ∧
    (Nat.card (FixedAt 0), Nat.card (FixedAt 1), Nat.card (FixedAt 2), Nat.card (FixedAt 3)) =
      (2, 0, 0, 1) ∧
    (Nat.card (FreeOrbitsAt 0), Nat.card (FreeOrbitsAt 1),
      Nat.card (FreeOrbitsAt 2), Nat.card (FreeOrbitsAt 3)) = (2, 4, 2, 0) := by
  simp only [card_colorings_at, card_fixed_at, card_free_at]
  decide

/-- Each nonfixed orbit has exactly three elements.

Math Workspace anchor: h-f8eacfcc1373a289
-/
theorem free_orbit_size (o : FreeOrbits) : Nat.card ↥o.val = 3 := by
  obtain ⟨r, rfl⟩ := free_orbits.surjective o
  exact (Nat.card_congr (displacements r).symm).trans (by rw [Nat.card_eq_fintype_card]; decide)

/-- Three fixed choices and eight free three-element orbits exhaust the original
twenty-seven choices.

Math Workspace anchor: h-f8eacfcc1373a289
-/
theorem coloring_totals :
    Nat.card ↥(MulAction.fixedPoints C₃ Coloring) = 3 ∧ Nat.card FreeOrbits = 8 ∧
    Nat.card Coloring = 3 + 8 * 3 ∧ Nat.card Coloring = (2 + 1) ^ 3 := by
  have fixed : Nat.card ↥(MulAction.fixedPoints C₃ Coloring) = 3 :=
    (Nat.card_congr fixed_colorings.symm).trans (by rw [Nat.card_eq_fintype_card]; decide)
  have free : Nat.card FreeOrbits = 8 :=
    (Nat.card_congr free_orbits.symm).trans (by rw [Nat.card_eq_fintype_card]; decide)
  have total : Nat.card Coloring = 27 :=
    (Nat.card_congr coloring_equiv.symm).trans (by rw [Nat.card_eq_fintype_card]; decide)
  exact ⟨fixed, free, total, total⟩

end MathLibrary.CategoryTheory.CyclicColoring
