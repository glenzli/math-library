import Mathlib.AlgebraicTopology.CechNerve
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-! # The Čech nerve of the three-point cover of a two-point set -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

/-- The two Boolean labels represent `a, b`, and the final summand represents `c`.

Math Workspace anchor: h-deecfaca11c79d58 -/
abbrev ThreePointCechDomain := Bool ⊕ Unit

/-- The three-point cover sends `a, b` to zero and `c` to one.

Math Workspace anchor: h-deecfaca11c79d58 -/
def threePointCechCover : ThreePointCechDomain → Bool
  | .inl _ => false
  | .inr _ => true

/-- Both points of the base have a preimage under the cover.

Math Workspace anchor: h-deecfaca11c79d58 -/
theorem threePointCechCover_surjective : Function.Surjective threePointCechCover := by
  intro y
  cases y
  · exact ⟨.inl false, rfl⟩
  · exact ⟨.inr (), rfl⟩

/-- The simplicial object is the Čech nerve in the category of types.

Math Workspace anchor: h-deecfaca11c79d58 -/
def threePointCechNerve : SimplicialObject Type :=
  (Arrow.mk (asHom threePointCechCover)).cechNerve

/-- The object in degree `n` of the Čech nerve.

Math Workspace anchor: h-deecfaca11c79d58 -/
abbrev ThreePointCechLevel (n : ℕ) := threePointCechNerve.obj (op ⦋n⦌)

local notation "legs[" n "]" => (fun _ : Fin (n + 1) => asHom threePointCechCover)

/-- Projection to one of the `n+1` coordinates in the wide pullback.

Math Workspace anchor: h-deecfaca11c79d58 -/
abbrev threePointCechProjection (n : ℕ) (x : ThreePointCechLevel n) (i : Fin (n + 1)) :
    ThreePointCechDomain :=
  WidePullback.π (legs[n]) i x

private abbrev levelBase (n : ℕ) (x : ThreePointCechLevel n) : Bool :=
  WidePullback.base (legs[n]) x

/-- A base value together with a tuple whose coordinates lie over that value.

Math Workspace anchor: h-deecfaca11c79d58 -/
abbrev ThreePointCechFiberTuple (n : ℕ) :=
  { t : Bool × (Fin (n + 1) → ThreePointCechDomain) // ∀ i, threePointCechCover (t.2 i) = t.1 }

private def fromFiberTuple (n : ℕ) : ThreePointCechFiberTuple n → ThreePointCechLevel n :=
  WidePullback.lift (arrows := legs[n]) (asHom fun t : ThreePointCechFiberTuple n => t.1.1)
    (fun i => asHom fun t : ThreePointCechFiberTuple n => t.1.2 i)
    (fun i => types_ext _ _ (fun t => t.2 i))

private theorem fromFiberTuple_base (n : ℕ) (t : ThreePointCechFiberTuple n) :
    levelBase n (fromFiberTuple n t) = t.1.1 :=
  congr_fun (WidePullback.lift_base (arrows := legs[n]) _ _ _) t

private theorem fromFiberTuple_projection (n : ℕ) (t : ThreePointCechFiberTuple n) (i : Fin (n + 1)) :
    threePointCechProjection n (fromFiberTuple n t) i = t.1.2 i :=
  congr_fun (WidePullback.lift_π (arrows := legs[n]) _ _ _ i) t

/-- The wide pullback is the set of tuples in one fiber of the cover.

Math Workspace anchor: h-deecfaca11c79d58 -/
def threePointCechFiberTupleEquiv (n : ℕ) : ThreePointCechLevel n ≃ ThreePointCechFiberTuple n where
  toFun x := ⟨(levelBase n x, threePointCechProjection n x), fun i =>
    congr_fun (WidePullback.π_arrow (legs[n]) i) x⟩
  invFun := fromFiberTuple n
  left_inv _ :=
    Concrete.widePullback_ext (legs[n]) _ _ (fromFiberTuple_base n _)
      (fun i => fromFiberTuple_projection n _ i)
  right_inv t := Subtype.ext (Prod.ext (fromFiberTuple_base n t) (funext (fromFiberTuple_projection n t)))

private def fiberTupleSplit (n : ℕ) :
    ThreePointCechFiberTuple n ≃ ((Fin (n + 1) → Bool) ⊕ Unit) where
  toFun t :=
    if t.1.1 then .inr () else .inl (fun i => (t.1.2 i).elim id (fun _ => false))
  invFun
    | .inl xs => ⟨(false, fun i => .inl (xs i)), fun _ => rfl⟩
    | .inr _ => ⟨(true, fun _ => .inr ()), fun _ => rfl⟩
  left_inv t := by
    obtain ⟨⟨b, xs⟩, h⟩ := t
    cases b
    · apply Subtype.ext
      refine Prod.ext rfl (funext fun i => ?_)
      change Sum.inl ((xs i).elim id (fun _ => false)) = xs i
      cases hi : xs i with
      | inl _ => rfl
      | inr _ =>
        have himage := h i
        simp [threePointCechCover, hi] at himage
    · apply Subtype.ext
      refine Prod.ext rfl (funext fun i => ?_)
      change Sum.inr () = xs i
      cases hi : xs i with
      | inl _ =>
        have himage := h i
        simp [threePointCechCover, hi] at himage
      | inr v =>
        cases v
        rfl
  right_inv t := by
    cases t with
    | inl xs => rfl
    | inr x =>
      cases x
      rfl

/-- Each level is the disjoint union of all tuples in the two-point fiber and the constant tuple at `c`.

Math Workspace anchor: h-deecfaca11c79d58 -/
def threePointCechLevelEquiv (n : ℕ) : ThreePointCechLevel n ≃ ((Fin (n + 1) → Bool) ⊕ Unit) :=
  (threePointCechFiberTupleEquiv n).trans (fiberTupleSplit n)

/-- The level in degree `n` has `2^(n+1)+1` elements.

Math Workspace anchor: h-deecfaca11c79d58 -/
theorem threePointCechLevel_card (n : ℕ) :
    Nat.card (ThreePointCechLevel n) = 2 ^ (n + 1) + 1 := by
  rw [Nat.card_congr (threePointCechLevelEquiv n), Nat.card_eq_fintype_card]
  simp [Fintype.card_sum]

/-- The second level has nine elements.

Math Workspace anchor: h-deecfaca11c79d58 -/
theorem threePointCechLevel_two_card : Nat.card (ThreePointCechLevel 2) = 9 :=
  (threePointCechLevel_card 2).trans (by decide)

/-- The actual simplicial face map omits the coordinate indexed by `i`.

Math Workspace anchor: h-deecfaca11c79d58 -/
theorem threePointCechProjection_face (n : ℕ) (i : Fin (n + 2)) (x : ThreePointCechLevel (n + 1))
    (j : Fin (n + 1)) :
    threePointCechProjection n (threePointCechNerve.δ i x) j =
      threePointCechProjection (n + 1) x (i.succAbove j) :=
  congr_fun (WidePullback.lift_π (arrows := legs[n]) (WidePullback.base (legs[n + 1]))
    (fun k => WidePullback.π (legs[n + 1]) (i.succAbove k))
    (fun k => WidePullback.π_arrow (legs[n + 1]) (i.succAbove k)) j) x

private def alternatingCoordinates (first : Bool) : ThreePointCechFiberTuple 2 :=
  ⟨(false, ![.inl first, .inl (!first), .inl first]), by
    intro i
    fin_cases i <;> rfl⟩

/-- The alternating triple with first coordinate `a` or `b`, according to its Boolean label.

Math Workspace anchor: h-deecfaca11c79d58 -/
def threePointCechAlternating (first : Bool) : ThreePointCechLevel 2 :=
  fromFiberTuple 2 (alternatingCoordinates first)

/-- The three faces of the alternating triple, in deletion order.

Math Workspace anchor: h-deecfaca11c79d58 -/
theorem threePointCechAlternating_faces (first : Bool) :
    (threePointCechProjection 1 (threePointCechNerve.δ 0 (threePointCechAlternating first)) =
      ![.inl (!first), .inl first]) ∧
    (threePointCechProjection 1 (threePointCechNerve.δ 1 (threePointCechAlternating first)) =
      ![.inl first, .inl first]) ∧
    (threePointCechProjection 1 (threePointCechNerve.δ 2 (threePointCechAlternating first)) =
      ![.inl first, .inl (!first)]) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    funext j
    rw [threePointCechProjection_face, threePointCechAlternating, fromFiberTuple_projection]
    fin_cases j <;> rfl

end

end MathLibrary.SheafTheory
