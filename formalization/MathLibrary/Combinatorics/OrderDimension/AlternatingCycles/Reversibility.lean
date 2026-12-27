import MathLibrary.Combinatorics.OrderDimension.CriticalPairs.Realizers
import Mathlib.Order.Extension.Linear

/-!
# The alternating-cycle obstruction to simultaneous reversal

A step starts by following a requested reversal and ends by following a weak
comparison in the original order. A nonempty closed sequence of these steps
is exactly an alternating cycle.
-/

namespace MathLibrary.Combinatorics.OrderDimension

universe u

variable {P : Type u} [PartialOrder P]

/-- An edge in the original strict order or a new edge reversing a requested pair. -/
def AddedComparison (requests : P → P → Prop) (x y : P) : Prop :=
  x < y ∨ requests y x

/-- One reversal followed by zero or more comparisons in the original order. -/
def AlternatingStep (requests : P → P → Prop) (x y : P) : Prop :=
  ∃ a, requests a x ∧ a ≤ y

/-- A positive-length cycle of reversals joined by weak comparisons. -/
def HasAlternatingCycle (requests : P → P → Prop) : Prop :=
  ∃ x, Relation.TransGen (AlternatingStep requests) x x

/-- A single extension satisfies all requested strict reversals. -/
def Reversible (requests : P → P → Prop) : Prop :=
  ∃ E : ExtensionOrder P, ∀ ⦃x y⦄, requests x y → E.Reverses x y

variable {requests : P → P → Prop}

private theorem alternating_path_extend_le {x y z : P}
    (path : Relation.TransGen (AlternatingStep requests) x y) (hyz : y ≤ z) :
    Relation.TransGen (AlternatingStep requests) x z := by
  cases path with
  | single edge =>
    obtain ⟨a, h, hay⟩ := edge
    exact .single ⟨a, h, hay.trans hyz⟩
  | tail previous edge =>
    obtain ⟨a, h, hay⟩ := edge
    exact previous.tail ⟨a, h, hay.trans hyz⟩

private theorem compress_added_path {x y : P}
    (path : Relation.TransGen (AddedComparison requests) x y) :
    x < y ∨ ∃ b, x ≤ b ∧ Relation.TransGen (AlternatingStep requests) b y := by
  induction path with
  | single edge =>
    exact edge.elim Or.inl (fun h => Or.inr ⟨x, le_rfl, .single ⟨_, h, le_rfl⟩⟩)
  | @tail b c _ edge ih =>
    rcases edge with hbc | request
    · rcases ih with hxb | ⟨a, hxa, path⟩
      · exact Or.inl (hxb.trans hbc)
      · exact Or.inr ⟨a, hxa, alternating_path_extend_le path hbc.le⟩
    · have step : AlternatingStep requests b c := ⟨c, request, le_rfl⟩
      rcases ih with hxb | ⟨a, hxa, path⟩
      · exact Or.inr ⟨b, hxb.le, .single step⟩
      · exact Or.inr ⟨a, hxa, path.tail step⟩

/-- A cycle in the enlarged directed relation yields an alternating cycle. -/
theorem hasAlternatingCycle_of_added_cycle {x : P}
    (path : Relation.TransGen (AddedComparison requests) x x) : HasAlternatingCycle requests := by
  rcases compress_added_path path with impossible | ⟨b, hxb, alternate⟩
  · exact (lt_irrefl x impossible).elim
  · exact ⟨b, alternating_path_extend_le alternate hxb⟩

private theorem ExtensionOrder.reverses_alternating_path (E : ExtensionOrder P)
    (hE : ∀ ⦃x y⦄, requests x y → E.Reverses x y) {x y : P}
    (path : Relation.TransGen (AlternatingStep requests) x y) : E.Reverses y x := by
  have step {a b : P} (h : AlternatingStep requests a b) : E.Reverses b a := by
    obtain ⟨c, hca, hcb⟩ := h
    have reversed := hE hca
    have follows := E.extends_le hcb
    exact ⟨E.trans reversed.1 follows, fun hba => reversed.2 (E.trans follows hba)⟩
  induction path with
  | single edge => exact step edge
  | tail _ edge ih =>
    have next := step edge
    exact ⟨E.trans ih.1 next.1, fun h => ih.2 (E.trans next.1 h)⟩

/-- Theorem 34.1: simultaneous reversal is equivalent to absence of alternating cycles. -/
theorem reversible_iff_no_alternating_cycle (requests : P → P → Prop) :
    Reversible requests ↔ ¬ HasAlternatingCycle requests := by
  constructor
  · rintro ⟨E, hE⟩ ⟨x, cycle⟩
    have h := E.reverses_alternating_path @hE cycle
    exact h.2 h.1
  · intro acyclic
    have noLoop (x : P) (path : Relation.TransGen (AddedComparison requests) x x) : False :=
      acyclic (hasAlternatingCycle_of_added_cycle path)
    let reach (x y : P) : Prop := x = y ∨ Relation.TransGen (AddedComparison requests) x y
    letI : IsPartialOrder P reach := {
      refl := fun _ => Or.inl rfl
      trans := by
        intro _ _ _ hab hbc
        rcases hab with equal | path
        · cases equal
          exact hbc
        rcases hbc with equal | next
        · cases equal
          exact Or.inr path
        · exact Or.inr (path.trans next)
      antisymm := by
        intro x _ hab hba
        rcases hab with equal | path
        · exact equal
        rcases hba with equal | previous
        · exact equal.symm
        · exact (noLoop x (path.trans previous)).elim }
    obtain ⟨s, hs, extendsReach⟩ := extend_partialOrder reach
    letI : IsLinearOrder P s := hs
    let E : ExtensionOrder P := {
      rel := s
      extends_le := fun {x y} h => extendsReach x y <|
        (eq_or_lt_of_le h).imp id (fun strict => .single (Or.inl strict))
      trans := fun h k => hs.trans _ _ _ h k
      antisymm := fun h k => hs.antisymm _ _ h k
      total := fun x y => hs.total x y }
    refine ⟨E, ?_⟩
    intro x y requested
    have edge : Relation.TransGen (AddedComparison requests) y x := .single (Or.inr requested)
    have forward : s y x := extendsReach y x (Or.inr edge)
    refine ⟨forward, ?_⟩
    intro backward
    have equal : y = x := hs.antisymm _ _ forward backward
    exact noLoop x (equal ▸ edge)

end MathLibrary.Combinatorics.OrderDimension
