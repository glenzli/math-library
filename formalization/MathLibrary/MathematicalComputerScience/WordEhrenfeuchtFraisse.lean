import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Set.Basic

/-!
# A finite-round game on colored positions

A relation stores the chosen pairs. The recursive rules allow a move from
either structure and require agreement on colors, strict order and equality.
Ordered sums and repeated blocks carry winning strategies.
-/

set_option autoImplicit false

namespace MathLibrary.MathematicalComputerScience.WordEF

universe u

structure Positions (α : Type u) where
  Point : Type
  before : Point → Point → Prop
  color : Point → α

variable {α : Type u}

abbrev Pairing (A B : Positions α) := A.Point → B.Point → Prop

structure Agreement {A B : Positions α} (R : Pairing A B) : Prop where
  color {a : A.Point} {b : B.Point} : R a b → A.color a = B.color b
  equal {a a' : A.Point} {b b' : B.Point} : R a b → R a' b' → (a = a' ↔ b = b')
  before {a a' : A.Point} {b b' : B.Point} : R a b → R a' b' →
    (A.before a a' ↔ B.before b b')

def withPair {A B : Positions α} (R : Pairing A B) (a : A.Point) (b : B.Point) : Pairing A B :=
  fun x y => (x = a ∧ y = b) ∨ R x y

/-- Math Workspace anchor: h-5f22e47e1947418b (Wins). -/
def Wins {A B : Positions α} : ℕ → Pairing A B → Prop
  | 0, R => Agreement R
  | r + 1, R =>
    Agreement R ∧
    (∀ a : A.Point, ∃ b : B.Point, Wins r (withPair R a b)) ∧
    (∀ b : B.Point, ∃ a : A.Point, Wins r (withPair R a b))

abbrev empty {A B : Positions α} : Pairing A B := fun _ _ => False

variable {A B C D : Positions α}

theorem Wins.agrees {r : ℕ} {R : Pairing A B} (wins : Wins r R) : Agreement R := by
  cases r with
  | zero => exact wins
  | succ r => exact wins.1

theorem Agreement.subpair {R S : Pairing A B} (agrees : Agreement R)
    (contained : ∀ a b, S a b → R a b) : Agreement S :=
  ⟨fun h => agrees.color (contained _ _ h),
    fun h h' => agrees.equal (contained _ _ h) (contained _ _ h'),
    fun h h' => agrees.before (contained _ _ h) (contained _ _ h')⟩

theorem Wins.subpair {r : ℕ} {R S : Pairing A B}
    (wins : Wins r R) (contained : ∀ a b, S a b → R a b) : Wins r S := by
  induction r generalizing R S with
  | zero => exact Agreement.subpair wins contained
  | succ r ih =>
    have extend (a : A.Point) (b : B.Point) (future : Wins r (withPair R a b)) :
        Wins r (withPair S a b) := ih future (fun x y h => h.imp_right (contained x y))
    exact ⟨wins.agrees.subpair contained, fun a => (wins.2.1 a).imp (extend a),
      fun b => (wins.2.2 b).imp (fun a => extend a b)⟩

theorem Wins.fewer {r : ℕ} {R : Pairing A B} (wins : Wins (r + 1) R) : Wins r R := by
  induction r generalizing R with
  | zero => exact wins.1
  | succ r ih =>
    exact ⟨wins.1, fun a => (wins.2.1 a).imp (fun _ future => ih future),
      fun b => (wins.2.2 b).imp (fun _ future => ih future)⟩

theorem Wins.of_le {r q : ℕ} {R : Pairing A B} (wins : Wins q R) (bound : r ≤ q) : Wins r R := by
  induction bound with
  | refl => exact wins
  | step _ ih => exact ih wins.fewer

theorem diagonal_wins (A : Positions α) (rounds : ℕ) : Wins rounds (fun a b : A.Point => a = b) := by
  have agrees : Agreement (A := A) (B := A) (fun a b => a = b) :=
    ⟨fun h => congrArg A.color h, fun h h' => by rw [h, h'], fun h h' => by rw [h, h']⟩
  induction rounds with
  | zero => exact agrees
  | succ r ih =>
    have future (a : A.Point) : Wins r (withPair (fun p q => p = q) a a) :=
      ih.subpair (fun _ _ => fun h => h.elim (fun matched => matched.1.trans matched.2.symm) id)
    exact ⟨agrees, fun a => ⟨a, future a⟩, fun b => ⟨b, future b⟩⟩

def Positions.sum (A B : Positions α) : Positions α where
  Point := A.Point ⊕ B.Point
  before
  | .inl a, .inl b => A.before a b
  | .inl _, .inr _ => True
  | .inr _, .inl _ => False
  | .inr a, .inr b => B.before a b
  color := Sum.elim A.color B.color

def sumPairing (R : Pairing A C) (S : Pairing B D) : Pairing (A.sum B) (C.sum D)
  | .inl a, .inl c => R a c
  | .inr b, .inr d => S b d
  | _, _ => False

theorem Agreement.sum {R : Pairing A C} {S : Pairing B D}
    (left : Agreement R) (right : Agreement S) : Agreement (sumPairing R S) := by
  constructor
  · intro a c h
    cases a <;> cases c
    · exact left.color h
    · exact h.elim
    · exact h.elim
    · exact right.color h
  · intro a b c d h h'
    cases a <;> cases c <;> try contradiction
    all_goals cases b <;> cases d <;> try contradiction
    · exact ⟨fun eq => congrArg Sum.inl ((left.equal h h').mp (Sum.inl.inj eq)),
        fun eq => congrArg Sum.inl ((left.equal h h').mpr (Sum.inl.inj eq))⟩
    · simp
    · simp
    · exact ⟨fun eq => congrArg Sum.inr ((right.equal h h').mp (Sum.inr.inj eq)),
        fun eq => congrArg Sum.inr ((right.equal h h').mpr (Sum.inr.inj eq))⟩
  · intro a b c d h h'
    cases a <;> cases c <;> try contradiction
    all_goals cases b <;> cases d <;> try contradiction
    · exact left.before h h'
    · rfl
    · rfl
    · exact right.before h h'

theorem Wins.sum {r : ℕ} {R : Pairing A C} {S : Pairing B D}
    (left : Wins r R) (right : Wins r S) : Wins r (sumPairing R S) := by
  induction r generalizing R S with
  | zero => exact Agreement.sum left right
  | succ r ih =>
    have addLeft (a : A.Point) (c : C.Point) (future : Wins r (withPair R a c)) :
        Wins r (withPair (sumPairing R S) (Sum.inl a) (Sum.inl c)) := by
      apply (ih future right.fewer).subpair
      intro x y h
      rcases h with ⟨rfl, rfl⟩ | old
      · exact Or.inl ⟨rfl, rfl⟩
      · cases x <;> cases y <;> first | exact Or.inr old | exact old
    have addRight (b : B.Point) (d : D.Point) (future : Wins r (withPair S b d)) :
        Wins r (withPair (sumPairing R S) (Sum.inr b) (Sum.inr d)) := by
      apply (ih left.fewer future).subpair
      intro x y h
      rcases h with ⟨rfl, rfl⟩ | old
      · exact Or.inl ⟨rfl, rfl⟩
      · cases x <;> cases y <;> first | exact Or.inr old | exact old
    refine ⟨left.agrees.sum right.agrees, ?_, ?_⟩
    · rintro (a | b)
      · obtain ⟨c, future⟩ := left.2.1 a
        exact ⟨Sum.inl c, addLeft a c future⟩
      · obtain ⟨d, future⟩ := right.2.1 b
        exact ⟨Sum.inr d, addRight b d future⟩
    · rintro (c | d)
      · obtain ⟨a, future⟩ := left.2.2 c
        exact ⟨Sum.inl a, addLeft a c future⟩
      · obtain ⟨b, future⟩ := right.2.2 d
        exact ⟨Sum.inr b, addRight b d future⟩

/-- Place one copy of the same colored model at each index, ordered lexicographically. -/
def Positions.copies (I : Positions Unit) (A : Positions α) : Positions α where
  Point := I.Point × A.Point
  before x y := I.before x.1 y.1 ∨ (x.1 = y.1 ∧ A.before x.2 y.2)
  color x := A.color x.2

def copiesPairing {I J : Positions Unit} (R : Pairing I J) (A : Positions α) :
    Pairing (I.copies A) (J.copies A) :=
  fun x y => R x.1 y.1 ∧ x.2 = y.2

theorem Agreement.copies {I J : Positions Unit} {R : Pairing I J}
    (agreement : Agreement R) (A : Positions α) : Agreement (copiesPairing R A) where
  color h := congrArg A.color h.2
  equal h h' :=
    ⟨fun eq => Prod.ext ((agreement.equal h.1 h'.1).mp (congrArg Prod.fst eq))
        (h.2.symm.trans ((congrArg Prod.snd eq).trans h'.2)),
      fun eq => Prod.ext ((agreement.equal h.1 h'.1).mpr (congrArg Prod.fst eq))
        (h.2.trans ((congrArg Prod.snd eq).trans h'.2.symm))⟩
  before h h' := by
    change (_ ∨ (_ ∧ _)) ↔ (_ ∨ (_ ∧ _))
    rw [agreement.before h.1 h'.1, agreement.equal h.1 h'.1, h.2, h'.2]

theorem Wins.copies {I J : Positions Unit} {R : Pairing I J}
    {r : ℕ} (wins : Wins r R) (A : Positions α) : Wins r (copiesPairing R A) := by
  induction r generalizing R with
  | zero => exact Agreement.copies wins A
  | succ r ih =>
    have advance (i : I.Point) (j : J.Point) (offset : A.Point) (step : Wins r (withPair R i j)) :
        Wins r (withPair (copiesPairing R A) (i, offset) (j, offset)) := by
      apply (ih step).subpair
      intro x y h
      rcases h with ⟨rfl, rfl⟩ | old
      · exact ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact ⟨Or.inr old.1, old.2⟩
    refine ⟨wins.agrees.copies A, ?_, ?_⟩
    · rintro ⟨i, offset⟩
      obtain ⟨j, step⟩ := wins.2.1 i
      exact ⟨(j, offset), advance i j offset step⟩
    · rintro ⟨j, offset⟩
      obtain ⟨i, step⟩ := wins.2.2 j
      exact ⟨(i, offset), advance i j offset step⟩

structure PositionIso (A B : Positions α) where
  points : A.Point ≃ B.Point
  color (x : A.Point) : A.color x = B.color (points x)
  before (x y : A.Point) : A.before x y ↔ B.before (points x) (points y)

def PositionIso.symm (iso : PositionIso A B) : PositionIso B A where
  points := iso.points.symm
  color x := by simpa using (iso.color (iso.points.symm x)).symm
  before x y := by simpa using (iso.before (iso.points.symm x) (iso.points.symm y)).symm

def PositionIso.trans (left : PositionIso A B) (right : PositionIso B C) : PositionIso A C where
  points := left.points.trans right.points
  color x := (left.color x).trans (right.color _)
  before x y := (left.before x y).trans (right.before _ _)

theorem Wins.transport {r : ℕ} {R : Pairing A B} (wins : Wins r R)
    (left : PositionIso C A) (right : PositionIso D B) :
    Wins r (fun x y => R (left.points x) (right.points y)) := by
  have agrees {S : Pairing A B} (preserves : Agreement S) :
      Agreement (fun x y => S (left.points x) (right.points y)) := by
    constructor
    · intro x y h
      exact (left.color x).trans ((preserves.color h).trans (right.color y).symm)
    · intro x x' y y' h h'
      exact ⟨fun eq => right.points.injective ((preserves.equal h h').mp (congrArg left.points eq)),
        fun eq => left.points.injective ((preserves.equal h h').mpr (congrArg right.points eq))⟩
    · intro x x' y y' h h'
      exact (left.before x x').trans ((preserves.before h h').trans (right.before y y').symm)
  induction r generalizing R with
  | zero => exact agrees wins
  | succ r ih =>
    have advance (x : C.Point) (y : D.Point) (future : Wins r (withPair R (left.points x) (right.points y))) :
        Wins r (withPair (fun p q => R (left.points p) (right.points q)) x y) := by
      apply (ih future).subpair
      intro p q h
      rcases h with ⟨rfl, rfl⟩ | old
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr old
    refine ⟨agrees wins.1, ?_, ?_⟩
    · intro x
      obtain ⟨b, future⟩ := wins.2.1 (left.points x)
      obtain ⟨y, rfl⟩ := right.points.surjective b
      exact ⟨y, advance x y future⟩
    · intro y
      obtain ⟨a, future⟩ := wins.2.2 (right.points y)
      obtain ⟨x, rfl⟩ := left.points.surjective a
      exact ⟨x, advance x y future⟩

end MathLibrary.MathematicalComputerScience.WordEF
