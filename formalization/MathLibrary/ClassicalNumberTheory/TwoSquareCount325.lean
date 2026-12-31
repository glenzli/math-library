import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def twoSquareList (n : ℕ) : List (ℤ × ℤ) :=
  (((List.range (2*n.sqrt+1)).flatMap fun (i : ℕ) =>
    (List.range (2*n.sqrt+1)).map fun (j : ℕ) =>
      ((i:ℤ)-(n.sqrt:ℤ),(j:ℤ)-(n.sqrt:ℤ)))).filter
      (fun z => decide (z.1^2+z.2^2=(n:ℤ)))

private def primitiveTwoSquareList (n : ℕ) : List (ℤ × ℤ) :=
  (twoSquareList n).filter (fun z => decide (Nat.gcd z.1.natAbs z.2.natAbs=1))

/-- The actual finite set of all signed ordered integer lattice solutions.
Math Workspace anchor: h-c76cc1a031ad6c37 -/
def twoSquarePoints (n : ℕ) : Finset (ℤ × ℤ) :=
  (twoSquareList n).toFinset

/-- The actual primitive solutions, without identifying signs or permutations.
Math Workspace anchor: h-c76cc1a031ad6c37 -/
def primitiveTwoSquarePoints (n : ℕ) : Finset (ℤ × ℤ) :=
  (primitiveTwoSquareList n).toFinset

/-- The finite representation set is exhaustive for every natural n, not a
truncated search or a conditional claim about an external count formula.
Math Workspace anchor: h-c76cc1a031ad6c37 -/
theorem twoSquarePoints_mem_iff (n : ℕ) (x y : ℤ) :
    (x,y)∈twoSquarePoints n ↔ x^2+y^2=(n:ℤ) := by
  simp only [twoSquarePoints,List.mem_toFinset,twoSquareList,List.mem_filter,decide_eq_true_eq, List.mem_flatMap,List.mem_map]
  constructor
  · exact fun h => h.2
  · intro h
    have hl : n < (n.sqrt+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
    have hlim : (n:ℤ) < ((n.sqrt:ℤ)+1)^2 := by exact_mod_cast hl
    have hbound (t : ℤ) (ht : t^2≤(n:ℤ)) :
        -(n.sqrt:ℤ)≤t ∧ t≤(n.sqrt:ℤ) := by
      have hs : t.natAbs≤n.sqrt := by
        by_contra! hbad
        have hh : ((n.sqrt:ℤ)+1)^2≤t^2 := by
          apply Int.natAbs_le_iff_sq_le.mp
          have he : ((n.sqrt:ℤ)+1).natAbs=n.sqrt+1 := by
            rw [← Int.natCast_succ, Int.natAbs_natCast]
          rw [he]
          omega
        exact (not_le_of_gt hlim) (hh.trans ht)
      rcases Int.natAbs_eq t with he|he <;> rw [he] <;> omega
    obtain ⟨hxlo,hxhi⟩ := hbound x (by nlinarith [sq_nonneg y])
    obtain ⟨hylo,hyhi⟩ := hbound y (by nlinarith [sq_nonneg x])
    let i := (x+(n.sqrt:ℤ)).toNat
    let j := (y+(n.sqrt:ℤ)).toNat
    refine ⟨⟨i,by rw [List.mem_range]; dsimp [i]; omega,j,by rw [List.mem_range]; dsimp [j]; omega,?_⟩,h⟩
    apply Prod.ext <;> dsimp [i,j] <;> omega

/-- The primitive finite set contains precisely all coprime-coordinate
integer representations, so the cardinality counts genuine primitive points.
Math Workspace anchor: h-c76cc1a031ad6c37 -/
theorem primitiveTwoSquarePoints_mem_iff (n : ℕ) (x y : ℤ) :
    (x,y)∈primitiveTwoSquarePoints n ↔ x^2+y^2=(n:ℤ) ∧ Nat.gcd x.natAbs y.natAbs=1 := by
  have h := twoSquarePoints_mem_iff n x y
  rw [twoSquarePoints,List.mem_toFinset] at h
  simp only [primitiveTwoSquarePoints,List.mem_toFinset,primitiveTwoSquareList,
    List.mem_filter,decide_eq_true_eq,h]

/-- Actual finite cardinalities of all representations and the primitive
representations at 325, with the source's factorization verified.
Math Workspace anchor: h-c76cc1a031ad6c37 -/
theorem two_square_count_325 :
    (twoSquarePoints 325).card=24 ∧
    (primitiveTwoSquarePoints 325).card=16 ∧
    (325:ℕ)=5^2*13 := by
  have hs : Nat.sqrt 325 = 18 := (Nat.eq_sqrt'.mpr (by decide)).symm
  have hL : (twoSquareList 325).Nodup := by
    unfold twoSquareList
    rw [hs]
    decide
  have hP : (primitiveTwoSquareList 325).Nodup := by
    unfold primitiveTwoSquareList twoSquareList
    rw [hs]
    decide
  rw [twoSquarePoints,primitiveTwoSquarePoints,List.toFinset_card_of_nodup hL,List.toFinset_card_of_nodup hP]
  unfold primitiveTwoSquareList twoSquareList
  rw [hs]
  decide

/-- All and only the listed nonnegative ordered pairs occur, and their
actual gcd values identify exactly the two primitive sign/permutation orbits.
Math Workspace anchor: h-c76cc1a031ad6c37 -/
theorem two_square_count_325_sorted :
    (∀ x y : ℤ, 0≤x → x≤y → (x^2+y^2=325 ↔
      (x,y)=(1,18) ∨ (x,y)=(6,17) ∨ (x,y)=(10,15))) ∧
    Nat.gcd 1 18=1 ∧ Nat.gcd 6 17=1 ∧ Nat.gcd 10 15=5 := by
  refine ⟨?_,by decide,by decide,by decide⟩
  intro x y hx hxy
  constructor
  · intro hn
    have hm := (twoSquarePoints_mem_iff 325 x y).mpr (by exact hn)
    have hfinite : ∀ z ∈ twoSquareList 325, 0≤z.1 → z.1≤z.2 →
        z=(1,18) ∨ z=(6,17) ∨ z=(10,15) := by
      unfold twoSquareList
      rw [show Nat.sqrt 325=18 from (Nat.eq_sqrt'.mpr (by decide)).symm]
      decide
    exact hfinite (x,y) (List.mem_toFinset.mp hm) hx hxy
  · rintro (h|h|h)
    · have hx' := congrArg Prod.fst h
      have hy' := congrArg Prod.snd h
      change x=1 at hx'
      change y=18 at hy'
      rw [hx',hy']; decide
    · have hx' := congrArg Prod.fst h
      have hy' := congrArg Prod.snd h
      change x=6 at hx'
      change y=17 at hy'
      rw [hx',hy']; decide
    · have hx' := congrArg Prod.fst h
      have hy' := congrArg Prod.snd h
      change x=10 at hx'
      change y=15 at hy'
      rw [hx',hy']; decide

end MathLibrary.ClassicalNumberTheory
