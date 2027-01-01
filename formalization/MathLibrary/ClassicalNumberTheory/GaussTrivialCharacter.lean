import Mathlib.NumberTheory.GaussSum
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.ClassicalNumberTheory
open Complex
open scoped BigOperators

/-- The native trivial multiplicative character, extended to the actual
finite field with zero on the nonunit.
Math Workspace anchor: h-31633db4d50ead27 -/
noncomputable def gaussTrivialChar (p : ℕ) [Fact (Nat.Prime p)] : MulChar (ZMod p) ℂ := 1

/-- The true values of the trivial multiplicative character, including zero.
Math Workspace anchor: h-31633db4d50ead27 -/
theorem gaussTrivialChar_values (p : ℕ) [Fact (Nat.Prime p)] :
    gaussTrivialChar p 0=0 ∧ ∀ x : ZMod p, x≠0 → gaussTrivialChar p x=1 := by
  refine ⟨(gaussTrivialChar p).map_zero,?_⟩
  intro x hx
  exact MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)

/-- The original actual Gauss sum of this character with the true standard
additive character.
Math Workspace anchor: h-31633db4d50ead27 -/
noncomputable def gaussTrivialTau (p : ℕ) [Fact (Nat.Prime p)] : ℂ :=
  gaussSum (gaussTrivialChar p) ZMod.stdAddChar

private theorem gaussTrivial_additive_zero (p : ℕ) [Fact (Nat.Prime p)] (a : ZMod p) (ha : a≠0) :
    (∑ x : ZMod p, ZMod.stdAddChar (a*x))=0 := by
  have h := AddChar.sum_mulShift (ψ:=ZMod.stdAddChar (N:=p)) a (ZMod.isPrimitive_stdAddChar p)
  simpa only [mul_comm,if_neg ha,Nat.cast_zero] using h

/-- The actual Gauss sum reduces to the sum over every nonzero element of
the original field, rather than the sum over the full additive field.
Math Workspace anchor: h-31633db4d50ead27 -/
theorem gaussTrivialTau_erase (p : ℕ) [Fact (Nat.Prime p)] :
    gaussTrivialTau p = ∑ x ∈ (Finset.univ:Finset (ZMod p)).erase 0, ZMod.stdAddChar x := by
  unfold gaussTrivialTau gaussSum
  have hs := Finset.sum_erase_add (Finset.univ:Finset (ZMod p))
    (fun x => gaussTrivialChar p x*ZMod.stdAddChar x) (Finset.mem_univ (0:ZMod p))
  change (∑ x ∈ (Finset.univ:Finset (ZMod p)).erase 0, gaussTrivialChar p x*ZMod.stdAddChar x) +
    gaussTrivialChar p 0*ZMod.stdAddChar (0:ZMod p) =
    ∑ x : ZMod p, gaussTrivialChar p x*ZMod.stdAddChar x at hs
  rw [(gaussTrivialChar_values p).1,zero_mul,add_zero] at hs
  rw [←hs]
  apply Finset.sum_congr rfl
  intro x hx
  rw [(gaussTrivialChar_values p).2 x (Finset.ne_of_mem_erase hx),one_mul]

/-- The actual Gauss sum of the trivial character is exactly −1.
Math Workspace anchor: h-31633db4d50ead27 -/
theorem gaussTrivialTau_value (p : ℕ) [Fact (Nat.Prime p)] : gaussTrivialTau p= -1 := by
  have hz : (∑ x : ZMod p, ZMod.stdAddChar x)=0 := by
    simpa only [one_mul] using gaussTrivial_additive_zero p 1 one_ne_zero
  have hs := Finset.sum_erase_add (Finset.univ:Finset (ZMod p)) ZMod.stdAddChar (Finset.mem_univ (0:ZMod p))
  rw [AddChar.map_zero_eq_one,hz] at hs
  rw [gaussTrivialTau_erase]
  exact eq_neg_of_add_eq_zero_left hs

/-- Its genuine modulus is one, not the square root of the field cardinality.
Math Workspace anchor: h-31633db4d50ead27 -/
theorem gaussTrivialTau_norm (p : ℕ) [Fact (Nat.Prime p)] :
    ‖gaussTrivialTau p‖=1 ∧ ‖gaussTrivialTau p‖≠Real.sqrt p := by
  rw [gaussTrivialTau_value,norm_neg,norm_one]
  refine ⟨rfl,?_⟩
  intro h
  have hp : (1:ℝ)<p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  exact hp.ne' (Real.sqrt_eq_one.mp h.symm)

/-- The actual sum of the trivial multiplicative character over the entire
field is p−1. In particular the nontrivial-character zero-sum premise fails.
Math Workspace anchor: h-31633db4d50ead27 -/
theorem gaussTrivialChar_total (p : ℕ) [Fact (Nat.Prime p)] :
    (∑ x : ZMod p, gaussTrivialChar p x)=(p:ℂ)-1 ∧
    (∑ x : ZMod p, gaussTrivialChar p x)≠0 := by
  have hs := Finset.sum_erase_add (Finset.univ:Finset (ZMod p)) (gaussTrivialChar p) (Finset.mem_univ (0:ZMod p))
  rw [(gaussTrivialChar_values p).1,add_zero] at hs
  have hv : (∑ x : ZMod p, gaussTrivialChar p x)=((p-1:ℕ):ℂ) := calc
    _ = ∑ x ∈ (Finset.univ:Finset (ZMod p)).erase 0, gaussTrivialChar p x := hs.symm
    _ = ∑ x ∈ (Finset.univ:Finset (ZMod p)).erase 0, (1:ℂ) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact (gaussTrivialChar_values p).2 x (Finset.ne_of_mem_erase hx)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_erase_of_mem (Finset.mem_univ (0:ZMod p)),
        Finset.card_univ,ZMod.card]
  refine ⟨?_,?_⟩
  · rw [hv,Nat.cast_sub (Fact.out : Nat.Prime p).one_le,Nat.cast_one]
  · rw [hv]
    exact Nat.cast_ne_zero.mpr ((Nat.sub_pos_of_lt (Fact.out : Nat.Prime p).one_lt).ne')

/-- Exactly p−2 actual field elements remain after deleting zero and one,
and every one of their trivial-character values equals one.
Math Workspace anchor: h-31633db4d50ead27 -/
theorem gaussTrivialChar_offdiag (p : ℕ) [Fact (Nat.Prime p)] :
    (∑ t ∈ ((Finset.univ:Finset (ZMod p)).erase 0).erase 1, gaussTrivialChar p t)=(p:ℂ)-2 := by
  have h1 : (1:ZMod p)∈(Finset.univ:Finset (ZMod p)).erase 0 :=
    Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_univ _⟩
  calc
    _ = ∑ t ∈ ((Finset.univ:Finset (ZMod p)).erase 0).erase 1, (1:ℂ) := by
      apply Finset.sum_congr rfl
      intro t ht
      exact (gaussTrivialChar_values p).2 t (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht))
    _ = ((p-2:ℕ):ℂ) := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_erase_of_mem h1,
        Finset.card_erase_of_mem (Finset.mem_univ (0:ZMod p)),Finset.card_univ,ZMod.card,Nat.sub_sub]
    _ = _ := by rw [Nat.cast_sub (Fact.out : Nat.Prime p).two_le,Nat.cast_two]

/-- The actual inner additive sums in the textbook's norm-square expansion:
the diagonal t=1 contributes p−1, and every other t contributes −1.
Math Workspace anchor: h-31633db4d50ead27 -/
theorem gaussTrivial_inner (p : ℕ) [Fact (Nat.Prime p)] (t : ZMod p) :
    (∑ y ∈ (Finset.univ:Finset (ZMod p)).erase 0, ZMod.stdAddChar ((t-1)*y)) =
      if t=1 then (p:ℂ)-1 else -1 := by
  by_cases ht : t=1
  · rw [ht,if_pos rfl]
    simp only [sub_self,zero_mul,AddChar.map_zero_eq_one,Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0:ZMod p)),Finset.card_univ,ZMod.card,
      Nat.cast_sub (Fact.out : Nat.Prime p).one_le,Nat.cast_one]
  · rw [if_neg ht]
    have hzero := gaussTrivial_additive_zero p (t-1) (sub_ne_zero.mpr ht)
    have hs := Finset.sum_erase_add (Finset.univ:Finset (ZMod p))
      (fun y => ZMod.stdAddChar ((t-1)*y)) (Finset.mem_univ (0:ZMod p))
    change (∑ y ∈ (Finset.univ:Finset (ZMod p)).erase 0, ZMod.stdAddChar ((t-1)*y)) +
      ZMod.stdAddChar ((t-1)*0) = ∑ y : ZMod p, ZMod.stdAddChar ((t-1)*y) at hs
    rw [mul_zero,AddChar.map_zero_eq_one,hzero] at hs
    exact eq_neg_of_add_eq_zero_left hs

/-- The actual double-sum expression in the source proof at the trivial
character, with diagonal and off-diagonal contributions preserved.
Math Workspace anchor: h-31633db4d50ead27 -/
theorem gaussTrivial_expansion (p : ℕ) [Fact (Nat.Prime p)] :
    (∑ t ∈ (Finset.univ:Finset (ZMod p)).erase 0,
      gaussTrivialChar p t*(∑ y ∈ (Finset.univ:Finset (ZMod p)).erase 0, ZMod.stdAddChar ((t-1)*y))) =
      (p:ℂ)-1-(∑ t ∈ ((Finset.univ:Finset (ZMod p)).erase 0).erase 1,gaussTrivialChar p t) := by
  have h1 : (1:ZMod p)∈(Finset.univ:Finset (ZMod p)).erase 0 :=
    Finset.mem_erase.mpr ⟨one_ne_zero,Finset.mem_univ _⟩
  have hsplit := Finset.sum_erase_add ((Finset.univ:Finset (ZMod p)).erase 0)
    (fun t => gaussTrivialChar p t*(∑ y ∈ (Finset.univ:Finset (ZMod p)).erase 0, ZMod.stdAddChar ((t-1)*y))) h1
  have hrest :
      (∑ t ∈ ((Finset.univ:Finset (ZMod p)).erase 0).erase 1,
        gaussTrivialChar p t*(∑ y ∈ (Finset.univ:Finset (ZMod p)).erase 0, ZMod.stdAddChar ((t-1)*y))) =
        -(∑ t ∈ ((Finset.univ:Finset (ZMod p)).erase 0).erase 1, gaussTrivialChar p t) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [gaussTrivial_inner p t,if_neg (Finset.ne_of_mem_erase ht),mul_neg,mul_one]
  change
    (∑ t ∈ ((Finset.univ:Finset (ZMod p)).erase 0).erase 1,
      gaussTrivialChar p t*(∑ y ∈ (Finset.univ:Finset (ZMod p)).erase 0, ZMod.stdAddChar ((t-1)*y))) +
      gaussTrivialChar p 1*(∑ y ∈ (Finset.univ:Finset (ZMod p)).erase 0, ZMod.stdAddChar ((1-1)*y)) =
    ∑ t ∈ (Finset.univ:Finset (ZMod p)).erase 0,
      gaussTrivialChar p t*(∑ y ∈ (Finset.univ:Finset (ZMod p)).erase 0, ZMod.stdAddChar ((t-1)*y)) at hsplit
  rw [hrest,gaussTrivial_inner p 1,if_pos rfl,(gaussTrivialChar p).map_one,one_mul] at hsplit
  rw [←hsplit]
  ring

/-- The exact source expansion now gives p−1−(p−2)=1, in agreement
with the squared modulus of the actual original Gauss sum, not p.
Math Workspace anchor: h-31633db4d50ead27 -/
theorem gaussTrivial_norm_square_expansion (p : ℕ) [Fact (Nat.Prime p)] :
    ((‖gaussTrivialTau p‖^2:ℝ):ℂ) =
      (∑ t ∈ (Finset.univ:Finset (ZMod p)).erase 0,
        gaussTrivialChar p t*(∑ y ∈ (Finset.univ:Finset (ZMod p)).erase 0, ZMod.stdAddChar ((t-1)*y))) ∧
    (∑ t ∈ (Finset.univ:Finset (ZMod p)).erase 0,
      gaussTrivialChar p t*(∑ y ∈ (Finset.univ:Finset (ZMod p)).erase 0, ZMod.stdAddChar ((t-1)*y)))=1 := by
  have h : (∑ t ∈ (Finset.univ:Finset (ZMod p)).erase 0,
      gaussTrivialChar p t*(∑ y ∈ (Finset.univ:Finset (ZMod p)).erase 0, ZMod.stdAddChar ((t-1)*y)))=1 := by
    rw [gaussTrivial_expansion p,gaussTrivialChar_offdiag p]
    ring
  exact ⟨by rw [h,(gaussTrivialTau_norm p).1,one_pow,Complex.ofReal_one],h⟩

#check gaussTrivialChar
#print axioms gaussTrivialChar
#check gaussTrivialChar_values
#print axioms gaussTrivialChar_values
#check gaussTrivialTau
#print axioms gaussTrivialTau
#check gaussTrivialTau_erase
#print axioms gaussTrivialTau_erase
#check gaussTrivialTau_value
#print axioms gaussTrivialTau_value
#check gaussTrivialTau_norm
#print axioms gaussTrivialTau_norm
#check gaussTrivialChar_total
#print axioms gaussTrivialChar_total
#check gaussTrivialChar_offdiag
#print axioms gaussTrivialChar_offdiag
#check gaussTrivial_inner
#print axioms gaussTrivial_inner
#check gaussTrivial_expansion
#print axioms gaussTrivial_expansion
#check gaussTrivial_norm_square_expansion
#print axioms gaussTrivial_norm_square_expansion

end MathLibrary.ClassicalNumberTheory
