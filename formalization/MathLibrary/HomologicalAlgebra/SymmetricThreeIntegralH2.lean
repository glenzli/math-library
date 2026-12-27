import MathLibrary.HomologicalAlgebra.IntegralH2Characters
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

/-!
# Integral second cohomology of the symmetric group on three letters

Actual characters, the order-two class of 1/2 in ℚ/ℤ, and genuine
group-cohomology restriction to the two kinds of cyclic subgroups.
-/

set_option autoImplicit false

open CategoryTheory groupCohomology Equiv
open MathLibrary.HomologicalAlgebra.IntegralH2Characters

namespace MathLibrary.HomologicalAlgebra.SymmetricThreeIntegralH2

abbrev S3 := Perm (Fin 3)

/-- The class of the actual rational number 1/2. -/
def halfClass : RatModInt := ratQuotient (1/2)

theorem halfClass_twice : (2 : ℕ) • halfClass = 0 := by
  rw [halfClass, ← map_nsmul]
  apply (Submodule.Quotient.mk_eq_zero _).2
  refine ⟨(1 : ℤ), ?_⟩
  change ((1 : ℤ) : ℚ) = (2 : ℕ) • (1/2 : ℚ)
  norm_num

theorem halfClass_ne_zero : halfClass ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero intInRat.range).1 h
  change (m : ℚ) = (1/2 : ℚ) at hm
  have hd := congrArg Rat.den hm
  simp at hd

/-- The complete 2-torsion of the actual quotient ℚ/ℤ. -/
theorem twice_zero_iff (x : RatModInt) : (2 : ℕ) • x = 0 ↔ x = 0 ∨ x = halfClass := by
  constructor
  · refine Submodule.Quotient.induction_on intInRat.range x ?_
    intro q h
    change (2 : ℕ) • ratQuotient q = 0 at h
    rw [← map_nsmul] at h
    obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero intInRat.range).1 h
    change (m : ℚ) = (2 : ℕ) • q at hm
    rw [nsmul_eq_mul] at hm
    by_cases h' : m % 2 = 0
    · have hk : m = 2 * (m/2) := by omega
      have hq : q = ((m/2 : ℤ) : ℚ) := by
        have hk' := congrArg (fun z : ℤ => (z : ℚ)) hk
        push_cast at hk'
        norm_num at hm
        linarith
      left
      apply (Submodule.Quotient.mk_eq_zero _).2
      exact ⟨m/2,hq.symm⟩
    · have hk : m = 2 * (m/2) + 1 := by omega
      have hq : q - 1/2 = ((m/2 : ℤ) : ℚ) := by
        have hk' := congrArg (fun z : ℤ => (z : ℚ)) hk
        push_cast at hk'
        norm_num at hm
        linarith
      right
      exact (Submodule.Quotient.eq _).2 ⟨m/2,hq.symm⟩
  · rintro (rfl | rfl)
    · simp
    · exact halfClass_twice

/-- The sign character with values 0 and 1/2 mod ℤ, obtained from the
actual permutation sign homomorphism. -/
def signToHalf : ℤˣ →* Multiplicative RatModInt where
  toFun u := Multiplicative.ofAdd (if u = 1 then 0 else halfClass)
  map_one' := by simp
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl
    · simp
    · simp
    · simp
    · change Multiplicative.ofAdd (if (-1 : ℤˣ) * -1 = 1 then 0 else halfClass) =
        Multiplicative.ofAdd (if (-1 : ℤˣ) = 1 then 0 else halfClass) *
          Multiplicative.ofAdd (if (-1 : ℤˣ) = 1 then 0 else halfClass)
      have hn : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [neg_mul_neg,one_mul,if_true,hn,if_false]
      change (0 : RatModInt) = halfClass + halfClass
      simpa only [two_nsmul] using halfClass_twice.symm

/-- Nonzero sign character on the actual permutation group. -/
noncomputable def signCharacter : Additive S3 →+ RatModInt :=
  AddMonoidHom.toMultiplicativeRight.symm (signToHalf.comp Perm.sign)

theorem signCharacter_swap (x y : Fin 3) (h : x ≠ y) :
    signCharacter (Additive.ofMul (Equiv.swap x y)) = halfClass := by
  change (if Perm.sign (Equiv.swap x y) = 1 then 0 else halfClass) = halfClass
  rw [Perm.sign_swap h, if_neg (by decide)]

theorem signCharacter_threeCycle (σ : S3) (h : σ.IsThreeCycle) :
    signCharacter (Additive.ofMul σ) = 0 := by
  change (if Perm.sign σ = 1 then 0 else halfClass) = 0
  rw [h.sign,if_pos rfl]

/-- Every character has equal values on any two transpositions. -/
theorem character_same_swap (c : Additive S3 →+ RatModInt) {x y w z : Fin 3}
    (hxy : x ≠ y) (hwz : w ≠ z) :
    c (Additive.ofMul (Equiv.swap x y)) = c (Additive.ofMul (Equiv.swap w z)) := by
  have h := (AddMonoidHom.toMultiplicativeRight c).map_isConj (Perm.isConj_swap hxy hwz)
  have he := isConj_iff_eq.mp h
  exact congrArg Multiplicative.toAdd he

/-- Equality on one transposition determines the entire character, by
actual generation of the symmetric group by transpositions. -/
theorem character_ext_swap {c d : Additive S3 →+ RatModInt} {x y : Fin 3} (hxy : x ≠ y)
    (h : c (Additive.ofMul (Equiv.swap x y)) = d (Additive.ofMul (Equiv.swap x y))) :
    c = d := by
  apply AddMonoidHom.ext
  intro g
  change c (Additive.ofMul g.toMul) = d (Additive.ofMul g.toMul)
  induction g.toMul using Perm.swap_induction_on with
  | one => exact (map_zero c).trans (map_zero d).symm
  | swap_mul f w z hwz ih =>
    change c (Additive.ofMul (Equiv.swap w z) + Additive.ofMul f) =
      d (Additive.ofMul (Equiv.swap w z) + Additive.ofMul f)
    rw [map_add,map_add,ih,character_same_swap c hwz hxy,h,← character_same_swap d hwz hxy]

theorem character_swap_twice (c : Additive S3 →+ RatModInt) (x y : Fin 3) (h : x ≠ y) :
    (2 : ℕ) • c (Additive.ofMul (Equiv.swap x y)) = 0 := by
  rw [← map_nsmul]
  have hpow : (Equiv.swap x y)^2 = 1 := by
    exact orderOf_dvd_iff_pow_eq_one.1 (by rw [Perm.IsSwap.orderOf ⟨x,y,h,rfl⟩])
  change c (Additive.ofMul ((Equiv.swap x y)^2)) = 0
  rw [hpow]
  exact map_zero _

/-- There are exactly the two described actual characters of S₃. -/
theorem character_eq_zero_or_sign (c : Additive S3 →+ RatModInt) :
    c = 0 ∨ c = signCharacter := by
  have hxy : (0 : Fin 3) ≠ 1 := by decide
  rcases (twice_zero_iff _).1 (character_swap_twice c 0 1 hxy) with h | h
  · left
    apply character_ext_swap hxy
    exact h
  · right
    apply character_ext_swap hxy
    exact h.trans (signCharacter_swap 0 1 hxy).symm

theorem signCharacter_ne_zero : signCharacter ≠ 0 := by
  intro h
  have hh := congrArg (fun c : Additive S3 →+ RatModInt => c (Additive.ofMul (Equiv.swap 0 1))) h
  change signCharacter (Additive.ofMul (Equiv.swap 0 1)) = 0 at hh
  rw [signCharacter_swap 0 1 (by decide)] at hh
  exact halfClass_ne_zero hh

theorem signCharacter_twice : (2 : ℕ) • signCharacter = 0 := by
  apply AddMonoidHom.ext
  intro g
  change (2 : ℕ) • (if Perm.sign g.toMul = 1 then 0 else halfClass) = 0
  split <;> simp [halfClass_twice]

/-- The actual character module is additively generated by the nonzero
sign character of order 2. -/
noncomputable def signInts : ℤ →+ (Additive S3 →+ RatModInt) where
  toFun n := n • signCharacter
  map_zero' := zero_zsmul _
  map_add' := fun a b => add_zsmul _ a b

/-- The real additive map from ℤ/2 into the character group. -/
noncomputable def signFromZMod : ZMod 2 →+ (Additive S3 →+ RatModInt) :=
  ZMod.lift 2 ⟨signInts, by
    change (2 : ℤ) • signCharacter = 0
    exact_mod_cast signCharacter_twice⟩

theorem signFromZMod_one : signFromZMod 1 = signCharacter := by
  change signFromZMod ((1 : ℤ) : ZMod 2) = signCharacter
  rw [signFromZMod, ZMod.lift_coe]
  exact one_zsmul _

private theorem finTwo_cases (z : Fin 2) : z = 0 ∨ z = 1 := by
  have hz : z.val < 2 := z.isLt
  have h : z.val = 0 ∨ z.val = 1 := by omega
  rcases h with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

theorem zmodTwo_cases (z : ZMod 2) : z = 0 ∨ z = 1 :=
  finTwo_cases z

theorem signFromZMod_bijective : Function.Bijective signFromZMod := by
  constructor
  · intro a b h
    rcases zmodTwo_cases a with rfl | rfl <;> rcases zmodTwo_cases b with rfl | rfl
    · rfl
    · rw [map_zero,signFromZMod_one] at h
      exact False.elim (signCharacter_ne_zero h.symm)
    · rw [map_zero,signFromZMod_one] at h
      exact False.elim (signCharacter_ne_zero h)
    · rfl
  · intro c
    rcases character_eq_zero_or_sign c with rfl | rfl
    · exact ⟨0,map_zero _⟩
    · exact ⟨1,signFromZMod_one⟩

/-- Genuine group-cohomology H²(S₃,ℤ) ≅ ℤ/2 as ℤ modules. -/
noncomputable def integralH2S3 : H2 (trivialCoeff S3 ℤ) ≅ ModuleCat.of ℤ (ZMod 2) :=
  integralH2IsoCharacters ≪≫ (LinearEquiv.ofBijective
    signFromZMod.toIntLinearMap signFromZMod_bijective).symm.toModuleIso

/-- Actual generator as an element of its cyclic subgroup. -/
def cyclicGenerator (σ : S3) : Subgroup.zpowers σ :=
  ⟨σ, Subgroup.mem_zpowers σ⟩

/-- Every element of this genuine subgroup is an integer power of its
distinguished element. -/
theorem cyclicGenerator_zpow (σ : S3) (g : Subgroup.zpowers σ) :
    ∃ n : ℤ, cyclicGenerator σ ^ n = g := by
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.1 g.property
  exact ⟨n, Subtype.ext hn⟩

/-- Characters of an actual cyclic subgroup are determined by the value
on its generator. -/
theorem cyclic_character_ext (σ : S3) {c d : Additive (Subgroup.zpowers σ) →+ RatModInt}
    (h : c (Additive.ofMul (cyclicGenerator σ)) = d (Additive.ofMul (cyclicGenerator σ))) :
    c = d := by
  apply AddMonoidHom.ext
  intro g
  obtain ⟨n,hn⟩ := cyclicGenerator_zpow σ g.toMul
  change c (Additive.ofMul g.toMul) = d (Additive.ofMul g.toMul)
  rw [← hn]
  change c (n • Additive.ofMul (cyclicGenerator σ)) = d (n • Additive.ofMul (cyclicGenerator σ))
  rw [map_zsmul,map_zsmul,h]

theorem cyclic_swap_card (σ : S3) (h : σ.IsSwap) :
    Nat.card (Subgroup.zpowers σ) = 2 := (Nat.card_zpowers σ).trans h.orderOf

theorem cyclic_threeCycle_card (σ : S3) (h : σ.IsThreeCycle) :
    Nat.card (Subgroup.zpowers σ) = 3 := (Nat.card_zpowers σ).trans h.orderOf

/-- Every character of the transposition subgroup sends its actual
generator to a class killed by two. -/
theorem cyclic_swap_character_twice (σ : S3) (h : σ.IsSwap)
    (d : Additive (Subgroup.zpowers σ) →+ RatModInt) :
    (2 : ℕ) • d (Additive.ofMul (cyclicGenerator σ)) = 0 := by
  have hpow : σ ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.1 (by rw [h.orderOf])
  have hp : cyclicGenerator σ ^ 2 = 1 := Subtype.ext hpow
  rw [← map_nsmul]
  change d (Additive.ofMul (cyclicGenerator σ ^ 2)) = 0
  rw [hp]
  exact map_zero _

/-- Actual character restriction to a subgroup generated by any
transposition is bijective. -/
theorem cyclic_swap_character_restriction (σ : S3) (h : σ.IsSwap) :
    Function.Bijective (characterPullback (Subgroup.zpowers σ).subtype) := by
  obtain ⟨x,y,hxy,rfl⟩ := h
  constructor
  · intro c d h
    apply character_ext_swap hxy
    exact congrArg (fun j : Additive (Subgroup.zpowers (Equiv.swap x y)) →+ RatModInt =>
      j (Additive.ofMul (cyclicGenerator (Equiv.swap x y)))) h
  · intro d
    rcases (twice_zero_iff _).1 (cyclic_swap_character_twice (Equiv.swap x y) ⟨x,y,hxy,rfl⟩ d)
      with hd | hd
    · refine ⟨0, ?_⟩
      apply cyclic_character_ext
      exact hd.symm
    · refine ⟨signCharacter, ?_⟩
      apply cyclic_character_ext
      exact (signCharacter_swap x y hxy).trans hd.symm

/-- Actual character restriction to the subgroup generated by any
three-cycle is identically zero. -/
theorem cyclic_threeCycle_character_restriction (σ : S3) (h : σ.IsThreeCycle) :
    characterPullback (Subgroup.zpowers σ).subtype = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply cyclic_character_ext
  rcases character_eq_zero_or_sign c with rfl | rfl
  · rfl
  · exact signCharacter_threeCycle σ h

/-- Restriction of actual H²(S₃,ℤ) to any C₂ generated by a
transposition is an isomorphism. -/
theorem integralH2S3_restrict_swap_isIso (σ : S3) (h : σ.IsSwap) :
    IsIso (actualPullback (Subgroup.zpowers σ).subtype ℤ 2) := by
  classical
  let f := (Subgroup.zpowers σ).subtype
  letI : Fintype (Subgroup.zpowers σ) := Fintype.ofFinite _
  haveI : IsIso (characterPullback f) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (cyclic_swap_character_restriction σ h)
  have hnat := integralH2IsoCharacters_naturality f
  haveI : IsIso (actualPullback f ℤ 2 ≫ (integralH2IsoCharacters (G := Subgroup.zpowers σ)).hom) := by
    rw [hnat]
    infer_instance
  exact IsIso.of_isIso_comp_right (actualPullback f ℤ 2)
    (integralH2IsoCharacters (G := Subgroup.zpowers σ)).hom

/-- Restriction of actual H²(S₃,ℤ) to any C₃ generated by a
three-cycle is the zero morphism. -/
theorem integralH2S3_restrict_threeCycle_zero (σ : S3) (h : σ.IsThreeCycle) :
    actualPullback (Subgroup.zpowers σ).subtype ℤ 2 = 0 := by
  classical
  let f := (Subgroup.zpowers σ).subtype
  letI : Fintype (Subgroup.zpowers σ) := Fintype.ofFinite _
  apply (cancel_mono (integralH2IsoCharacters (G := Subgroup.zpowers σ)).hom).1
  rw [integralH2IsoCharacters_naturality,cyclic_threeCycle_character_restriction σ h]
  simp

end MathLibrary.HomologicalAlgebra.SymmetricThreeIntegralH2
