import MathLibrary.ClassicalNumberTheory.TwoSquareCount325
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private def listView100 (n : ℕ) : List (ℤ × ℤ) :=
  ((List.range (2*n.sqrt+1)).flatMap fun (i : ℕ) =>
    (List.range (2*n.sqrt+1)).map fun (j : ℕ) =>
      ((i:ℤ)-(n.sqrt:ℤ),(j:ℤ)-(n.sqrt:ℤ))).filter
      (fun z => decide (z.1^2+z.2^2=(n:ℤ)))

private def primitiveListView100 (n : ℕ) : List (ℤ × ℤ) :=
  (listView100 n).filter (fun z => decide (Nat.gcd z.1.natAbs z.2.natAbs=1))

private theorem listView100_card (n : ℕ) (h : (listView100 n).Nodup) :
    (twoSquarePoints n).card=(listView100 n).length := by
  change (listView100 n).toFinset.card=(listView100 n).length
  exact List.toFinset_card_of_nodup h

private theorem primitiveListView100_card (n : ℕ) (h : (primitiveListView100 n).Nodup) :
    (primitiveTwoSquarePoints n).card=(primitiveListView100 n).length := by
  change (primitiveListView100 n).toFinset.card=(primitiveListView100 n).length
  exact List.toFinset_card_of_nodup h

/-- The source's actual real character modulo four, with integer values.
Math Workspace anchor: h-a3b6c60a6fd1e59a -/
def twoSquareChi4 (d : ℕ) : ℤ :=
  if d%2=0 then 0 else if d%4=1 then 1 else -1

/-- The actual positive square-divisors, obtained by filtering Nat.divisors.
Math Workspace anchor: h-a3b6c60a6fd1e59a -/
def twoSquareSquareDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => d^2∣n)

/-- Exact true signed ordered and primitive counts at all four arguments of
the source's square-divisor inversion, using the proved exhaustive sets.
Math Workspace anchor: h-a3b6c60a6fd1e59a -/
theorem two_square_counts_for_100_inversion :
    (twoSquarePoints 100).card=12 ∧ (twoSquarePoints 25).card=12 ∧
    (twoSquarePoints 4).card=4 ∧ (twoSquarePoints 1).card=4 ∧
    (primitiveTwoSquarePoints 100).card=0 ∧ (primitiveTwoSquarePoints 25).card=8 ∧
    (primitiveTwoSquarePoints 4).card=0 ∧ (primitiveTwoSquarePoints 1).card=4 := by
  have h100 : Nat.sqrt 100=10 := (Nat.eq_sqrt'.mpr (by decide)).symm
  have h25 : Nat.sqrt 25=5 := (Nat.eq_sqrt'.mpr (by decide)).symm
  have h4 : Nat.sqrt 4=2 := (Nat.eq_sqrt'.mpr (by decide)).symm
  have h1 : Nat.sqrt 1=1 := (Nat.eq_sqrt'.mpr (by decide)).symm
  have c100 : (listView100 100).Nodup := by unfold listView100; rw [h100]; decide
  have c25 : (listView100 25).Nodup := by unfold listView100; rw [h25]; decide
  have c4 : (listView100 4).Nodup := by unfold listView100; rw [h4]; decide
  have c1 : (listView100 1).Nodup := by unfold listView100; rw [h1]; decide
  have p100 : (primitiveListView100 100).Nodup := by unfold primitiveListView100 listView100; rw [h100]; decide
  have p25 : (primitiveListView100 25).Nodup := by unfold primitiveListView100 listView100; rw [h25]; decide
  have p4 : (primitiveListView100 4).Nodup := by unfold primitiveListView100 listView100; rw [h4]; decide
  have p1 : (primitiveListView100 1).Nodup := by unfold primitiveListView100 listView100; rw [h1]; decide
  rw [listView100_card _ c100,listView100_card _ c25,listView100_card _ c4,listView100_card _ c1,
    primitiveListView100_card _ p100,primitiveListView100_card _ p25,primitiveListView100_card _ p4,primitiveListView100_card _ p1]
  unfold primitiveListView100 listView100
  rw [h100,h25,h4,h1]
  decide

/-- Actual divisor set, its odd divisors, and all actual positive square
divisors in the source example.
Math Workspace anchor: h-a3b6c60a6fd1e59a -/
theorem two_square_divisors_100 :
    (100:ℕ)=2^2*5^2 ∧ (100:ℕ).divisors = {1,2,4,5,10,20,25,50,100} ∧
    ((100:ℕ).divisors.filter (fun d => d%2≠0)) = {1,5,25} ∧
    twoSquareSquareDivisors 100 = {1,2,5,10} := by
  have hd : (100:ℕ).divisors = {1,2,4,5,10,20,25,50,100} := by
    rw [← Nat.filter_dvd_eq_divisors (by decide : (100:ℕ)≠0)]
    decide
  refine ⟨by decide,hd,?_,?_⟩
  · rw [hd]
    decide
  · rw [twoSquareSquareDivisors,hd]
    decide

/-- The literal chi4 divisor sum computes the actual total count, independently
verified in the true lattice set rather than assuming the general formula.
Math Workspace anchor: h-a3b6c60a6fd1e59a -/
theorem two_square_chi4_sum_100 :
    (∑ d ∈ (100:ℕ).divisors,twoSquareChi4 d)=3 ∧
    4*(∑ d ∈ (100:ℕ).divisors,twoSquareChi4 d)=
      ((twoSquarePoints 100).card:ℤ) := by
  have hs : (∑ d ∈ (100:ℕ).divisors,twoSquareChi4 d)=3 := by
    rw [two_square_divisors_100.2.1]
    norm_num [twoSquareChi4,Finset.sum_insert]
  exact ⟨hs,by rw [hs,two_square_counts_for_100_inversion.1]; norm_num⟩

/-- Specialized square-divisor forward identities at the four actual lattice
sets, giving the concrete inversion without assuming the general formula.
Math Workspace anchor: h-a3b6c60a6fd1e59a -/
theorem two_square_forward_at_100 :
    (twoSquarePoints 100).card =
      (primitiveTwoSquarePoints 100).card+(primitiveTwoSquarePoints 25).card+
      (primitiveTwoSquarePoints 4).card+(primitiveTwoSquarePoints 1).card ∧
    (twoSquarePoints 25).card=(primitiveTwoSquarePoints 25).card+(primitiveTwoSquarePoints 1).card ∧
    (twoSquarePoints 4).card=(primitiveTwoSquarePoints 4).card+(primitiveTwoSquarePoints 1).card ∧
    (twoSquarePoints 1).card=(primitiveTwoSquarePoints 1).card := by
  rcases two_square_counts_for_100_inversion with ⟨h100,h25,h4,h1,p100,p25,p4,p1⟩
  rw [h100,h25,h4,h1,p100,p25,p4,p1]
  decide

/-- Actual Mathlib Möbius weights and the finite inversion sum 12−12−4+4=0;
the result equals the true primitive lattice count.
Math Workspace anchor: h-a3b6c60a6fd1e59a -/
theorem two_square_moebius_inversion_100 :
    ArithmeticFunction.moebius 1=1 ∧ ArithmeticFunction.moebius 2= -1 ∧
    ArithmeticFunction.moebius 5= -1 ∧ ArithmeticFunction.moebius 10=1 ∧
    (∑ d ∈ twoSquareSquareDivisors 100,
      ArithmeticFunction.moebius d*((twoSquarePoints (100/d^2)).card:ℤ))=0 ∧
    ((primitiveTwoSquarePoints 100).card:ℤ) =
      (∑ d ∈ twoSquareSquareDivisors 100,
        ArithmeticFunction.moebius d*((twoSquarePoints (100/d^2)).card:ℤ)) := by
  have h1 := ArithmeticFunction.moebius_apply_one
  have h2 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 2)
  have h5 := ArithmeticFunction.moebius_apply_prime (by decide : Nat.Prime 5)
  have h10 : ArithmeticFunction.moebius 10=1 := by
    rw [show (10:ℕ)=2*5 by decide,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime (by decide : Nat.Coprime 2 5),
      h2,h5]
    norm_num
  rcases two_square_counts_for_100_inversion with ⟨c100,c25,c4,c1,p100,p25,p4,p1⟩
  have hsum : (∑ d ∈ twoSquareSquareDivisors 100,
      ArithmeticFunction.moebius d*((twoSquarePoints (100/d^2)).card:ℤ))=0 := by
    rw [two_square_divisors_100.2.2.2]
    norm_num [Finset.sum_insert,h1,h2,h5,h10,c100,c25,c4,c1]
  exact ⟨h1,h2,h5,h10,hsum,by rw [p100,hsum]; norm_num⟩

end MathLibrary.ClassicalNumberTheory
