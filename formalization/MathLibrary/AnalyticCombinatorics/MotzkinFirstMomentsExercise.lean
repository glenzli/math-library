import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace MathLibrary.AnalyticCombinatorics
open Finset
open scoped BigOperators

/-- Actual step alphabet; the order of steps is retained. Math Workspace anchor: h-a3cfb73bfd597922 -/
inductive MotzkinStep where
  | up
  | flat
  | down
deriving DecidableEq

open MotzkinStep

/-- Every length-n word appears exactly once in this finite set. Math Workspace anchor: h-a3cfb73bfd597922 -/
def motzkinWords : ℕ → Finset (List MotzkinStep)
  | 0 => {[]}
  | n+1 => ((motzkinWords n).image (fun w=>up::w) ∪
      (motzkinWords n).image (fun w=>flat::w)) ∪
      (motzkinWords n).image (fun w=>down::w)

/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem mem_motzkinWords (n : ℕ) (w : List MotzkinStep) :
    w ∈ motzkinWords n ↔ w.length=n := by
  induction n generalizing w with
  | zero => cases w <;> simp [motzkinWords]
  | succ n ih =>
    cases w with
    | nil => simp [motzkinWords]
    | cons s w => cases s <;> simp [motzkinWords,ih]

/-- Starting at relative height k, require all steps legal and final height zero. Math Workspace anchor: h-a3cfb73bfd597922 -/
def motzkinValid : ℕ → List MotzkinStep → Bool
  | k,[] => k==0
  | k,up::w => motzkinValid (k+1) w
  | k,flat::w => motzkinValid k w
  | 0,down::_ => false
  | k+1,down::w => motzkinValid k w

/-- The exact set of nonnegative excursions of length n, independent of absolute origin. Math Workspace anchor: h-a3cfb73bfd597922 -/
def motzkinExcursions (n:ℕ) : Finset (List MotzkinStep) :=
  (motzkinWords n).filter (fun w=>motzkinValid 0 w=true)

/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem mem_motzkinExcursions (n:ℕ) (w:List MotzkinStep) :
    w∈motzkinExcursions n ↔ w.length=n ∧ motzkinValid 0 w=true := by
  rw [motzkinExcursions,Finset.mem_filter,mem_motzkinWords]

/-- The original height-dependent product of actual step weights. Math Workspace anchor: h-a3cfb73bfd597922 -/
def motzkinWordWeight {R:Type*} [CommSemiring R] (a b:ℕ→R) :
    ℕ→List MotzkinStep→R
  | _,[] => 1
  | h,up::w => motzkinWordWeight a b (h+1) w
  | h,flat::w => a h * motzkinWordWeight a b h w
  | h,down::w => b h * motzkinWordWeight a b (h-1) w

/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
def motzkinMoment {R:Type*} [CommSemiring R] (a b:ℕ→R) (h n:ℕ) : R :=
  ∑ w∈motzkinExcursions n,motzkinWordWeight a b h w

/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinExcursions_zero : motzkinExcursions 0={[]} := by decide
/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinExcursions_one : motzkinExcursions 1={[flat]} := by decide
/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinExcursions_two : motzkinExcursions 2={[flat,flat],[up,down]} := by decide
/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinExcursions_three : motzkinExcursions 3={
    [flat,flat,flat],[flat,up,down],[up,down,flat],[up,flat,down]} := by decide
set_option maxRecDepth 2000 in
/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinExcursions_four : motzkinExcursions 4={
    [flat,flat,flat,flat],[flat,flat,up,down],[flat,up,flat,down],
    [flat,up,down,flat],[up,flat,flat,down],[up,flat,down,flat],
    [up,down,flat,flat],[up,down,up,down],[up,up,down,down]} := by decide

/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinMoment_zero {R:Type*} [CommSemiring R] (a b:ℕ→R) (h:ℕ) :
    motzkinMoment a b h 0=1 := by
  simp [motzkinMoment,motzkinExcursions_zero,motzkinWordWeight]

/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinMoment_one {R:Type*} [CommSemiring R] (a b:ℕ→R) (h:ℕ) :
    motzkinMoment a b h 1=a h := by
  simp [motzkinMoment,motzkinExcursions_one,motzkinWordWeight]

/-- The degree-two through degree-four coefficient comparisons of the true
first-return equation: the left part is horizontal, the right part has the
inner excursion one height higher, followed by the original-height suffix. Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinMoment_firstReturn_low {R:Type*} [CommSemiring R] (a b:ℕ→R)
    (h m:ℕ) (hm:m≤2) :
    motzkinMoment a b h (m+2)=a h * motzkinMoment a b h (m+1)+
      b (h+1) * ∑ j∈range (m+1),motzkinMoment a b (h+1) j *
        motzkinMoment a b h (m-j) := by
  interval_cases m <;>
    simp [motzkinMoment, motzkinExcursions_zero,motzkinExcursions_one,
      motzkinExcursions_two,motzkinExcursions_three,motzkinExcursions_four,
      motzkinWordWeight,Finset.sum_insert,Finset.sum_range_succ] <;> ring

/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinMoment_two {R:Type*} [CommSemiring R] (a b:ℕ→R) (h:ℕ) :
    motzkinMoment a b h 2=a h^2+b (h+1) := by
  rw [show (2:ℕ)=0+2 by rfl,motzkinMoment_firstReturn_low a b h 0 (by decide)]
  simp [motzkinMoment_zero,motzkinMoment_one]
  ring

/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinMoment_three {R:Type*} [CommSemiring R] (a b:ℕ→R) (h:ℕ) :
    motzkinMoment a b h 3=a h^3+2*a h*b (h+1)+a (h+1)*b (h+1) := by
  rw [show (3:ℕ)=1+2 by rfl,motzkinMoment_firstReturn_low a b h 1 (by decide)]
  simp [motzkinMoment_zero,motzkinMoment_one,motzkinMoment_two,Finset.sum_range_succ]
  ring

/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinMoment_four {R:Type*} [CommSemiring R] (a b:ℕ→R) (h:ℕ) :
    motzkinMoment a b h 4 = a h^4+3*a h^2*b (h+1)+2*a h*a (h+1)*b (h+1)+
      a (h+1)^2*b (h+1)+b (h+1)^2+b (h+1)*b (h+2) := by
  rw [show (4:ℕ)=2+2 by rfl,motzkinMoment_firstReturn_low a b h 2 (by decide)]
  simp [motzkinMoment_zero,motzkinMoment_one,motzkinMoment_two,
    motzkinMoment_three,Finset.sum_range_succ]
  ring

/-- Maximum relative height actually visited, including endpoints. Math Workspace anchor: h-a3cfb73bfd597922 -/
def motzkinPeak : ℕ→List MotzkinStep→ℕ
  | k,[] => k
  | k,up::w => max k (motzkinPeak (k+1) w)
  | k,flat::w => max k (motzkinPeak k w)
  | k,down::w => max k (motzkinPeak (k-1) w)

/-- An actual horizontal step at relative height at least two. Math Workspace anchor: h-a3cfb73bfd597922 -/
def motzkinUpperHorizontal : ℕ→List MotzkinStep→Bool
  | _,[] => false
  | k,up::w => motzkinUpperHorizontal (k+1) w
  | k,flat::w => decide (2≤k) || motzkinUpperHorizontal k w
  | k,down::w => motzkinUpperHorizontal (k-1) w

/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinPeak_two_first (n:ℕ) (hn:n<4) :
    (motzkinExcursions n).filter (fun w=>2≤motzkinPeak 0 w)=∅ := by
  interval_cases n
  · rw [motzkinExcursions_zero]; decide
  · rw [motzkinExcursions_one]; decide
  · rw [motzkinExcursions_two]; decide
  · rw [motzkinExcursions_three]; decide

/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinPeak_two_four :
    (motzkinExcursions 4).filter (fun w=>2≤motzkinPeak 0 w)={[up,up,down,down]} := by
  rw [motzkinExcursions_four]
  decide

/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinUpperHorizontal_low (n:ℕ) (hn:n≤4) :
    (motzkinExcursions n).filter (fun w=>motzkinUpperHorizontal 0 w=true)=∅ := by
  interval_cases n
  · rw [motzkinExcursions_zero]; decide
  · rw [motzkinExcursions_one]; decide
  · rw [motzkinExcursions_two]; decide
  · rw [motzkinExcursions_three]; decide
  · rw [motzkinExcursions_four]; decide

/-- Math Workspace anchor: h-a3cfb73bfd597922 -/
theorem motzkinPeak_two_four_weight {R:Type*} [CommSemiring R]
    (a b:ℕ→R) (h:ℕ) :
    ∑ w∈(motzkinExcursions 4).filter (fun w=>2≤motzkinPeak 0 w),
        motzkinWordWeight a b h w=b (h+1)*b (h+2) := by
  rw [motzkinPeak_two_four]
  simp [motzkinWordWeight]
  ring

end MathLibrary.AnalyticCombinatorics
