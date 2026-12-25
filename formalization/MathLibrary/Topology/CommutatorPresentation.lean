import MathLibrary.Topology.AlexanderPresentation
import Mathlib.GroupTheory.PresentedGroup

namespace MathLibrary.Topology

noncomputable section

/-- The group presented by the commutator relation of Exercise 37.2. -/
abbrev commutatorPresentedGroup := PresentedGroup ({commutator_word} : Set (FreeGroup (Fin 2)))

private def pairGenerator (i : Fin 2) : Multiplicative (ℤ × ℤ) :=
  Multiplicative.ofAdd (if i = 0 then (1, 0) else (0, 1))

private def commutatorToPair : commutatorPresentedGroup →* Multiplicative (ℤ × ℤ) :=
  PresentedGroup.toGroup (f := pairGenerator) fun r hr => by
    obtain rfl := Set.mem_singleton_iff.mp hr
    simp [commutator_word, mul_assoc, mul_comm, mul_left_comm]

private abbrev commutatorGenerator (i : Fin 2) : commutatorPresentedGroup := PresentedGroup.of i

private theorem commutator_generators_commute :
    Commute (commutatorGenerator 0) (commutatorGenerator 1) := by
  have h := PresentedGroup.one_of_mem (rels := {commutator_word}) (Set.mem_singleton _)
  simp only [commutator_word] at h
  apply eq_of_mul_inv_eq_one
  simpa only [mul_inv_rev, mul_assoc, PresentedGroup.of] using h

private def pairToCommutator : Multiplicative (ℤ × ℤ) →* commutatorPresentedGroup where
  toFun z := commutatorGenerator 0 ^ z.toAdd.1 * commutatorGenerator 1 ^ z.toAdd.2
  map_one' := by
    change commutatorGenerator 0 ^ (0 : ℤ) * commutatorGenerator 1 ^ (0 : ℤ) = 1
    simp
  map_mul' p q := by
    change commutatorGenerator 0 ^ (p.toAdd.1 + q.toAdd.1) *
      commutatorGenerator 1 ^ (p.toAdd.2 + q.toAdd.2) = _
    simp only [zpow_add]
    exact ((commutator_generators_commute.symm.zpow_zpow p.toAdd.2 q.toAdd.1).mul_mul_mul_comm _ _).symm

private theorem commutator_pair_left_inverse : Function.LeftInverse pairToCommutator commutatorToPair := by
  have h : pairToCommutator.comp commutatorToPair = MonoidHom.id commutatorPresentedGroup := by
    apply PresentedGroup.ext
    intro i
    fin_cases i <;> simp [pairToCommutator, commutatorToPair, pairGenerator]
  exact fun g => DFunLike.congr_fun h g

private theorem commutator_pair_right_inverse : Function.RightInverse pairToCommutator commutatorToPair := by
  intro g
  apply Multiplicative.toAdd.injective
  have h₀ : commutatorToPair (commutatorGenerator 0) = Multiplicative.ofAdd (1, 0) := by
    simp [commutatorToPair, pairGenerator]
  have h₁ : commutatorToPair (commutatorGenerator 1) = Multiplicative.ofAdd (0, 1) := by
    simp [commutatorToPair, pairGenerator]
  change (commutatorToPair (commutatorGenerator 0 ^ g.toAdd.1 *
    commutatorGenerator 1 ^ g.toAdd.2)).toAdd = g.toAdd
  rw [map_mul, map_zpow, map_zpow, h₀, h₁]
  apply Prod.ext <;> simp

/-- Normal-form coordinates for the actual presented group. -/
def commutatorPresentedEquiv : commutatorPresentedGroup ≃* Multiplicative (ℤ × ℤ) where
  toFun := commutatorToPair
  invFun := pairToCommutator
  left_inv := commutator_pair_left_inverse
  right_inv := commutator_pair_right_inverse
  map_mul' := map_mul _

private def pairSum : (ℤ × ℤ) →+ ℤ := AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ

/-- The total-exponent map with both generators sent to one. -/
def commutatorDeckExponent : commutatorPresentedGroup →* Multiplicative ℤ :=
  pairSum.toMultiplicative.comp commutatorPresentedEquiv.toMonoidHom

theorem commutator_deck_exponent_agrees (w : FreeGroup (Fin 2)) :
    commutatorDeckExponent (PresentedGroup.mk {commutator_word} w) = exponent_hom w := by
  have h : commutatorDeckExponent.comp (PresentedGroup.mk {commutator_word}) = exponent_hom := by
    apply FreeGroup.ext_hom
    intro i
    change commutatorDeckExponent (commutatorGenerator i) = exponent_hom (FreeGroup.of i)
    apply Multiplicative.toAdd.injective
    change (commutatorDeckExponent (commutatorGenerator i)).toAdd = exponent_sum (FreeGroup.of i)
    rw [exponent_sum_of]
    fin_cases i <;>
      simp [commutatorDeckExponent, commutatorPresentedEquiv, commutatorToPair, pairSum, pairGenerator]
  exact DFunLike.congr_fun h w

/-- The total-exponent homomorphism is onto, using the first generator. -/
theorem commutator_deck_exponent_surjective : Function.Surjective commutatorDeckExponent := by
  intro k
  let x := FreeGroup.of (0 : Fin 2)
  refine ⟨PresentedGroup.mk {commutator_word} (x ^ k.toAdd), ?_⟩
  rw [commutator_deck_exponent_agrees, map_zpow]
  apply Multiplicative.toAdd.injective
  change (exponent_hom x ^ k.toAdd).toAdd = k.toAdd
  rw [toAdd_zpow]
  change k.toAdd • exponent_sum x = k.toAdd
  simp [x]

private def commutatorKernelEquivPair :
    commutatorDeckExponent.ker ≃* Multiplicative pairSum.ker where
  toFun k := Multiplicative.ofAdd ⟨(commutatorPresentedEquiv k.val).toAdd, by
    exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp k.property)⟩
  invFun k := ⟨commutatorPresentedEquiv.symm (Multiplicative.ofAdd k.toAdd.val), by
    rw [MonoidHom.mem_ker]
    change pairSum.toMultiplicative (commutatorPresentedEquiv
      (commutatorPresentedEquiv.symm (Multiplicative.ofAdd k.toAdd.val))) = 1
    rw [MulEquiv.apply_symm_apply]
    exact k.toAdd.property⟩
  left_inv k := by apply Subtype.ext; exact commutatorPresentedEquiv.symm_apply_apply k.val
  right_inv k := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact congrArg Multiplicative.toAdd
      (commutatorPresentedEquiv.apply_symm_apply (Multiplicative.ofAdd k.toAdd.val))
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact congrArg Multiplicative.toAdd (map_mul commutatorPresentedEquiv p.val q.val)

/-- The integral coordinate of the kernel of the actual level-shift homomorphism. -/
def commutatorDeckKernelEquivInt : commutatorDeckExponent.ker ≃* Multiplicative ℤ :=
  commutatorKernelEquivPair.trans integer_pair_sum_kernel.toMultiplicative

/-- Conjugation by any element, in particular a lift of the first deck generator, fixes this kernel. -/
theorem commutator_deck_conjugation (g : commutatorPresentedGroup) (k : commutatorDeckExponent.ker) :
    g * k.val * g⁻¹ = k.val := by
  apply commutatorPresentedEquiv.injective
  simp [mul_assoc]

local notation "Λ" => LaurentPolynomial ℤ

private abbrev levelOneIdeal : Ideal Λ := Ideal.span {(LaurentPolynomial.T 1 - 1 : Λ)}

private def laurentAtOne : Λ →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)

private theorem levelOneIdeal_le_kernel : levelOneIdeal ≤ RingHom.ker laurentAtOne := by
  apply Ideal.span_le.mpr
  intro r hr
  obtain rfl := Set.mem_singleton_iff.mp hr
  change laurentAtOne (LaurentPolynomial.T 1 - 1) = 0
  simp [laurentAtOne, LaurentPolynomial.eval₂_T]

private theorem level_one_mk_T_one : Ideal.Quotient.mk levelOneIdeal (LaurentPolynomial.T 1) = 1 := by
  apply sub_eq_zero.mp
  rw [← map_one (Ideal.Quotient.mk levelOneIdeal), ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

private theorem level_one_mk_T (n : ℤ) : Ideal.Quotient.mk levelOneIdeal (LaurentPolynomial.T n) = 1 := by
  let q := Ideal.Quotient.mk levelOneIdeal
  have hp : q (LaurentPolynomial.T 1) = 1 := level_one_mk_T_one
  have hn : q (LaurentPolynomial.T (-1)) = 1 := by
    calc
      _ = q (LaurentPolynomial.T (-1)) * q (LaurentPolynomial.T 1) := by rw [hp, mul_one]
      _ = _ := by rw [← map_mul, ← LaurentPolynomial.T_add]; norm_num [LaurentPolynomial.T_zero]
  cases n with
  | ofNat n =>
    have he : (LaurentPolynomial.T (n : ℤ) : Λ) = (LaurentPolynomial.T 1) ^ n := by
      rw [LaurentPolynomial.T_pow, mul_one]
    change q (LaurentPolynomial.T (n : ℤ)) = 1
    rw [he, map_pow, hp, one_pow]
  | negSucc n =>
    have he : (LaurentPolynomial.T (Int.negSucc n) : Λ) = (LaurentPolynomial.T (-1)) ^ (n + 1) := by
      rw [LaurentPolynomial.T_pow]
      congr 1
      omega
    change q (LaurentPolynomial.T (Int.negSucc n)) = 1
    rw [he, map_pow, hn, one_pow]

/-- The Laurent quotient computed for the commutator presentation evaluates to
the integers, with all Laurent powers acting by one. -/
noncomputable def commutatorLaurentQuotientEquivInt :
    Λ ⧸ levelOneIdeal ≃+* ℤ := by
  let q := Ideal.Quotient.mk levelOneIdeal
  let f := Ideal.Quotient.lift levelOneIdeal laurentAtOne fun _ hr =>
    RingHom.mem_ker.mp (levelOneIdeal_le_kernel hr)
  let g := q.comp LaurentPolynomial.C
  apply RingEquiv.ofRingHom f g
  · apply RingHom.ext
    intro a
    change f (q (LaurentPolynomial.C a)) = a
    rw [Ideal.Quotient.lift_mk]
    simp [laurentAtOne]
  · apply RingHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change g (f (q p)) = q p
    rw [Ideal.Quotient.lift_mk]
    induction p using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | C_mul_T n a =>
      have he : laurentAtOne (LaurentPolynomial.C a * LaurentPolynomial.T n) = a := by
        simp [laurentAtOne, LaurentPolynomial.eval₂_T]
      change q (LaurentPolynomial.C (laurentAtOne (LaurentPolynomial.C a * LaurentPolynomial.T n))) =
        q (LaurentPolynomial.C a * LaurentPolynomial.T n)
      rw [he, map_mul, level_one_mk_T, mul_one]

theorem commutator_laurent_deck_action (x : Λ ⧸ levelOneIdeal) :
    Ideal.Quotient.mk levelOneIdeal (LaurentPolynomial.T 1) * x = x := by
  rw [level_one_mk_T_one, one_mul]

end
end MathLibrary.Topology
