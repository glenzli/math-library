import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

namespace MathLibrary.ClassicalNumberTheory
open scoped BigOperators ArithmeticFunction.Moebius

/-- Möbius inversion in the integer ring for the exact orbit-count
identity assumed by Exercise 42.4. Both sequences are natural counts;
this proves the whole weighted inverse, not just three examples.
Math Workspace anchor: h-0b21631873151bfe -/
theorem frobeniusOrbit_weighted_inverse (N b : ℕ → ℕ)
    (h : ∀ n > 0, N n=∑ d ∈ n.divisors,d*b d) (n : ℕ) (hn : 0<n) :
    (n:ℤ)*(b n:ℤ)=∑ d ∈ n.divisors, μ (n/d)*(N d:ℤ) := by
  have hz : ∀ k > 0, (∑ d ∈ k.divisors,((d:ℕ):ℤ)*(b d:ℤ))=(N k:ℤ) := by
    intro k hk
    simpa only [Nat.cast_sum,Nat.cast_mul] using
      congrArg (fun x : ℕ => (x:ℤ)) (h k hk).symm
  have hi := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun k : ℕ => (k:ℤ)*(b k:ℤ)) (g := fun k : ℕ => (N k:ℤ))).mp hz n hn
  simp only [Int.cast_id] at hi
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a d => μ a*(N d:ℤ))] at hi
  exact hi.symm

/-- The exact integer Möbius numerator is divisible by the positive
orbit length and is a nonnegative integer weighted count.
Math Workspace anchor: h-0b21631873151bfe -/
theorem frobeniusOrbit_inverse_integrality (N b : ℕ → ℕ)
    (h : ∀ n > 0, N n=∑ d ∈ n.divisors,d*b d) (n : ℕ) (hn : 0<n) :
    (n:ℤ) ∣ (∑ d ∈ n.divisors, μ (n/d)*(N d:ℤ)) ∧
      0≤(∑ d ∈ n.divisors, μ (n/d)*(N d:ℤ)) := by
  rw [←frobeniusOrbit_weighted_inverse N b h n hn]
  exact ⟨⟨(b n:ℤ),rfl⟩,Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg (b n))⟩

/-- The original Möbius formula with the explicit factor 1/n, over
native rational arithmetic. The source's orbit relation is the premise;
this does not independently establish geometric Frobenius descent.
Math Workspace anchor: h-0b21631873151bfe -/
theorem frobeniusOrbit_moebius_formula (N b : ℕ → ℕ)
    (h : ∀ n > 0, N n=∑ d ∈ n.divisors,d*b d) (n : ℕ) (hn : 0<n) :
    (b n:ℚ)=(1/(n:ℚ))*∑ d ∈ n.divisors, (μ (n/d):ℚ)*(N d:ℚ) := by
  have hq : ∀ k > 0, (∑ d ∈ k.divisors,((d:ℕ):ℚ)*(b d:ℚ))=(N k:ℚ) := by
    intro k hk
    simpa only [Nat.cast_sum,Nat.cast_mul] using
      congrArg (fun x : ℕ => (x:ℚ)) (h k hk).symm
  have hi := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
    (f := fun k : ℕ => (k:ℚ)*(b k:ℚ)) (g := fun k : ℕ => (N k:ℚ))).mp hq n hn
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a d => (μ a:ℚ)*(N d:ℚ))] at hi
  have hnq : (n:ℚ)≠0 := by exact_mod_cast hn.ne'
  rw [hi,one_div,←mul_assoc,inv_mul_cancel₀ hnq,one_mul]

/-- The actual positive divisor sets and native Möbius values for the
three orbit lengths required in the paired answer.
Math Workspace anchor: h-0b21631873151bfe -/
theorem frobeniusOrbit_small_divisors :
    (1:ℕ).divisors={1} ∧ (2:ℕ).divisors={1,2} ∧ (3:ℕ).divisors={1,3} ∧
      μ 1=1 ∧ μ 2= -1 ∧ μ 3= -1 :=
  ⟨by decide,by decide,by decide,ArithmeticFunction.moebius_apply_one,
    ArithmeticFunction.moebius_apply_prime (by decide),
    ArithmeticFunction.moebius_apply_prime (by decide)⟩

/-- Apply the exact inverse to the data supplied by Exercise 42.2:
N₁=9, N₂=63, N₃=324. The three Möbius numerators equal precisely
9,54,315; the corresponding nonnegative natural counts are 9,27,105.
No claim that these supplied point counts have been independently derived.
Math Workspace anchor: h-0b21631873151bfe -/
theorem frobeniusOrbit_three_counts (N b : ℕ → ℕ)
    (h : ∀ n > 0, N n=∑ d ∈ n.divisors,d*b d)
    (hN1 : N 1=9) (hN2 : N 2=63) (hN3 : N 3=324) :
    b 1=9 ∧ b 2=27 ∧ b 3=105 := by
  obtain ⟨hd1,hd2,hd3,hm1,hm2,hm3⟩ := frobeniusOrbit_small_divisors
  have h1 := frobeniusOrbit_weighted_inverse N b h 1 (by decide)
  have h2 := frobeniusOrbit_weighted_inverse N b h 2 (by decide)
  have h3 := frobeniusOrbit_weighted_inverse N b h 3 (by decide)
  rw [hd1,Finset.sum_singleton,show (1:ℕ)/1=1 by decide,hm1,hN1] at h1
  rw [hd2,Finset.sum_insert (by decide),Finset.sum_singleton,
    show (2:ℕ)/1=2 by decide,show (2:ℕ)/2=1 by decide,hm2,hm1,hN1,hN2] at h2
  rw [hd3,Finset.sum_insert (by decide),Finset.sum_singleton,
    show (3:ℕ)/1=3 by decide,show (3:ℕ)/3=1 by decide,hm3,hm1,hN1,hN3] at h3
  norm_num at h1 h2 h3
  omega

#check frobeniusOrbit_weighted_inverse
#print axioms frobeniusOrbit_weighted_inverse
#check frobeniusOrbit_inverse_integrality
#print axioms frobeniusOrbit_inverse_integrality
#check frobeniusOrbit_moebius_formula
#print axioms frobeniusOrbit_moebius_formula
#check frobeniusOrbit_small_divisors
#print axioms frobeniusOrbit_small_divisors
#check frobeniusOrbit_three_counts
#print axioms frobeniusOrbit_three_counts

end MathLibrary.ClassicalNumberTheory
