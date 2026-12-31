import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace MathLibrary.ClassicalNumberTheory

private theorem root_iff_order_three (p : ℕ) [Fact p.Prime] (hp3 : p≠3)
    (x : ZMod p) : x^2+x+1=0 ↔ orderOf x=3 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have ht : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by exact h)
    have hp := (Fact.out : Nat.Prime p)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h1|h3
    · exact hp.ne_one h1
    · exact hp3 h3
  constructor
  · intro h
    have hpow : x^3=1 := by linear_combination (x-1)*h
    have hn : x≠1 := by
      intro h1
      rw [h1] at h
      apply ht
      linear_combination h
    exact orderOf_eq_prime hpow hn
  · intro h
    obtain ⟨hpow,hn⟩ := orderOf_eq_prime_iff.mp h
    have hm : (x-1)*(x^2+x+1)=0 := by linear_combination hpow
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hn)

/-- Actual field roots of X²+X+1 exist precisely when the prime modulus
is one modulo three (outside p=3).
Math Workspace anchor: h-b52136d9fac74060 -/
theorem eisenstein_cube_root_exists (p : ℕ) [Fact p.Prime] (hp3 : p≠3) :
    (∃ x : ZMod p, x^2+x+1=0) ↔ p%3=1 := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp := (Fact.out : Nat.Prime p)
  constructor
  · rintro ⟨x,hx⟩
    have ho := (root_iff_order_three p hp3 x).mp hx
    have hn : x≠0 := by
      intro h
      simp [h] at hx
    have hd := ZMod.orderOf_dvd_card_sub_one hn
    rw [ho,Nat.dvd_iff_mod_eq_zero] at hd
    have hp2 := hp.two_le
    omega
  · intro h
    have hd : 3 ∣ p-1 := by omega
    rw [← ZMod.card_units] at hd
    obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3 hd
    refine ⟨(u : ZMod p), (root_iff_order_three p hp3 _).mpr ?_⟩
    rwa [orderOf_units]

/-- When a root exists, the actual two roots are x and x², distinct,
with no further root. Their exact factorization proves exhaustiveness.
Math Workspace anchor: h-b52136d9fac74060 -/
theorem eisenstein_cube_root_exact_two (p : ℕ) [Fact p.Prime] (hp3 : p≠3)
    (h : p%3=1) :
    ∃ x y : ZMod p, x≠y ∧ x^2+x+1=0 ∧ y^2+y+1=0 ∧
      (∀ z : ZMod p, z^2+z+1=0 ↔ z=x ∨ z=y) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨x,hx⟩ := (eisenstein_cube_root_exists p hp3).mpr h
  obtain ⟨hpow,hn⟩ := orderOf_eq_prime_iff.mp ((root_iff_order_three p hp3 x).mp hx)
  have h0 : x≠0 := by intro h0; simp [h0] at hpow
  have hxy : x≠x^2 := by
    intro hh
    have hh' : x*(x-1)=0 := by linear_combination -hh
    exact hn (sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left h0))
  have hy : (x^2)^2+x^2+1=0 := by
    linear_combination x*hpow+hx
  refine ⟨x,x^2,hxy,hx,hy,?_⟩
  intro z
  have he : (z-x)*(z-x^2)=z^2+z+1 := by
    linear_combination hpow-z*hx
  rw [← he,mul_eq_zero]
  simp only [sub_eq_zero]

end MathLibrary.ClassicalNumberTheory
