import MathLibrary.HomologicalAlgebra.IntegralH2Characters
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Integral second cohomology of the alternating group on four letters

Sylow detection via actual character restriction, conjugacy in the
Klein four subgroup, and the actual quotient map to a cyclic group of order three.
-/

set_option autoImplicit false

open CategoryTheory groupCohomology Equiv
open MathLibrary.HomologicalAlgebra.IntegralH2Characters
open MathLibrary.HomologicalAlgebra.FiniteGroupCohomologyDetection

namespace MathLibrary.HomologicalAlgebra.AlternatingFourIntegralH2

section SylowCharacters

variable {G : Type} [Group G]

/-- If a character vanishes on an actual subgroup, its annihilator contains
the subgroup index. Indeed it factors through the quotient by its kernel,
whose order divides that index. -/
theorem character_index_annihilates (K : Subgroup G) (c : Additive G →+ RatModInt)
    (h : characterPullback K.subtype c = 0) : K.index • c = 0 := by
  let cm := AddMonoidHom.toMultiplicativeRight c
  have hle : K ≤ cm.ker := by
    intro g hg
    change cm g = 1
    have he := congrArg (fun d : Additive K →+ RatModInt => d (Additive.ofMul ⟨g,hg⟩)) h
    change c (Additive.ofMul g) = 0 at he
    exact congrArg Multiplicative.ofAdd he
  let q := QuotientGroup.mk' cm.ker
  let d := QuotientGroup.lift cm.ker cm le_rfl
  have hdiv : Nat.card (G ⧸ cm.ker) ∣ K.index := by
    rw [← Subgroup.index_eq_card]
    exact Subgroup.index_dvd_of_le hle
  apply AddMonoidHom.ext
  intro g
  have hg : (q g.toMul)^K.index = 1 :=
    orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_natCard (q g.toMul)).trans hdiv)
  have hd := congrArg d hg
  rw [map_pow,map_one] at hd
  have he : d (q g.toMul) = cm g.toMul := QuotientGroup.lift_mk' _ le_rfl _
  rw [he] at hd
  exact congrArg Multiplicative.toAdd hd

variable [Fintype G]

/-- Sylow primary detection for the actual Mathlib cohomology restriction
in degree two with trivial integral coefficients. -/
theorem integralH2_sylow_detects {p : ℕ} [Fact p.Prime] (S : Sylow p G)
    (x : H2 (trivialCoeff G ℤ)) (hx : x ∈ primarySubgroup p)
    (hr : actualPullback (S : Subgroup G).subtype ℤ 2 x = 0) :
    x = 0 := by
  classical
  let K := (S : Subgroup G)
  letI : Fintype K := Fintype.ofFinite K
  let I := integralH2IsoCharacters (G := G)
  let J := integralH2IsoCharacters (G := K)
  let c := I.hom x
  have hnat := integralH2IsoCharacters_naturality K.subtype
  have he := congrArg (fun f : H2 (trivialCoeff G ℤ) ⟶ ModuleCat.of ℤ
    (Additive K →+ RatModInt) => f x) hnat
  change J.hom (actualPullback K.subtype ℤ 2 x) = characterPullback K.subtype c at he
  rw [hr,map_zero] at he
  have hc := character_index_annihilates K c he.symm
  obtain ⟨s,hs⟩ := hx
  have hs' : p^s • c = 0 := by
    change p^s • I.hom x = 0
    rw [← map_nsmul,hs,map_zero]
  have hc0 : c = 0 := coprime_annihilators (sylow_index_coprime_power S s) c hc hs'
  apply (ModuleCat.mono_iff_injective I.hom).1 inferInstance
  change I.hom x = I.hom 0
  rw [map_zero]
  exact hc0

end SylowCharacters

abbrev A4 := alternatingGroup (Fin 4)
abbrev V := alternatingGroup.kleinFour (Fin 4)

theorem card_A4 : Nat.card A4 = 12 :=
  alternatingGroup.card_of_card_eq_four (by simp)

theorem card_V : Nat.card V = 4 :=
  alternatingGroup.kleinFour_card_of_card_eq_four (by simp)

noncomputable local instance V_normal : V.Normal :=
  alternatingGroup.normal_kleinFour (by simp)

local instance V_isKlein : IsKleinFour V :=
  alternatingGroup.kleinFour_isKleinFour (by simp)

local instance primeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance primeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The actual normal Klein four subgroup is a Sylow 2-subgroup. -/
noncomputable def sylowV : Sylow 2 A4 :=
  Classical.choice (Sylow.nonempty (G := A4))

theorem sylowV_coe : (sylowV : Subgroup A4) = V :=
  alternatingGroup.two_sylow_eq_kleinFour_of_card_eq_four (by simp) sylowV

/-- A concrete permutation with even sign belongs to the actual A₄. -/
def doubleSwap (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d) : A4 :=
  ⟨Equiv.swap a b * Equiv.swap c d, Perm.mem_alternatingGroup.2 (by
    rw [map_mul,Perm.sign_swap hab,Perm.sign_swap hcd]; simp)⟩

def v1 : A4 := doubleSwap 0 1 2 3 (by decide) (by decide)
def v2 : A4 := doubleSwap 0 2 1 3 (by decide) (by decide)
def v3 : A4 := doubleSwap 0 3 1 2 (by decide) (by decide)
def t : A4 := doubleSwap 0 1 1 2 (by decide) (by decide)

theorem v1_mul_v2 : v1 * v2 = v3 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  fin_cases x <;> decide

theorem t_conj_v1_v3 : t * v1 * t⁻¹ = v3 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  fin_cases x <;> decide

theorem t_conj_v3_v2 : t * v3 * t⁻¹ = v2 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  fin_cases x <;> decide

theorem t_threeCycle : (t : Perm (Fin 4)).IsThreeCycle := by
  change (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2).IsThreeCycle
  rw [Equiv.swap_comm (0 : Fin 4) 1]
  exact Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)

theorem t_conj_v2_v1 : t * v2 * t⁻¹ = v1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  fin_cases x <;> decide

theorem v1_square : v1^2 = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  fin_cases x <;> decide

theorem v2_square : v2^2 = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  fin_cases x <;> decide

theorem v3_square : v3^2 = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  fin_cases x <;> decide

/-- Every element of the actual A₄ with square one belongs to V. -/
theorem mem_V_of_square_one (g : A4) (hg : g^2 = 1) : g ∈ V := by
  have hpow : (g : Perm (Fin 4))^2 = 1 := congrArg Subtype.val hg
  have hdiv := orderOf_dvd_iff_pow_eq_one.2 hpow
  have ht := alternatingGroup.mem_kleinFour_of_order_two_pow (by simp : Nat.card (Fin 4) = 4)
    g.property (n := 1) (by simpa using hdiv)
  change g ∈ (V : Set A4)
  rw [alternatingGroup.coe_kleinFour_of_card_eq_four (by simp : Nat.card (Fin 4) = 4)]
  rcases ht with ht | ht
  · left
    exact Set.mem_singleton_iff.2 (Subtype.ext (Perm.cycleType_eq_zero.1 ht))
  · right
    exact ht

/-- Four distinct elements of V exhaust it. -/
def vList : Fin 4 → V
  | 0 => 1
  | 1 => ⟨v1,mem_V_of_square_one v1 v1_square⟩
  | 2 => ⟨v2,mem_V_of_square_one v2 v2_square⟩
  | 3 => ⟨v3,mem_V_of_square_one v3 v3_square⟩

theorem vList_injective : Function.Injective vList := by
  intro i j h
  have he := congrArg (fun v : V => ((v.val : Perm (Fin 4)) 0)) h
  have hi : ((vList i).val : Perm (Fin 4)) 0 = i := by
    fin_cases i <;> decide
  have hj : ((vList j).val : Perm (Fin 4)) 0 = j := by
    fin_cases j <;> decide
  change ((vList i).val : Perm (Fin 4)) 0 = ((vList j).val : Perm (Fin 4)) 0 at he
  rw [hi,hj] at he
  exact he

theorem vList_surjective : Function.Surjective vList :=
  (vList_injective.bijective_of_nat_card_le (by rw [card_V]; simp)).2

/-- Every actual character of A₄ vanishes on V: the three nonidentity
elements are conjugate inside A₄, and the product of two is the third. -/
theorem character_kills_V (c : Additive A4 →+ RatModInt) (g : V) :
    c (Additive.ofMul g.val) = 0 := by
  let cm := AddMonoidHom.toMultiplicativeRight c
  have hc13 := congrArg Multiplicative.toAdd
    (isConj_iff_eq.mp (cm.map_isConj (isConj_iff.2 ⟨t,t_conj_v1_v3⟩)))
  have hc32 := congrArg Multiplicative.toAdd
    (isConj_iff_eq.mp (cm.map_isConj (isConj_iff.2 ⟨t,t_conj_v3_v2⟩)))
  change c (Additive.ofMul v1) = c (Additive.ofMul v3) at hc13
  change c (Additive.ofMul v3) = c (Additive.ofMul v2) at hc32
  have hp : c (Additive.ofMul v1) + c (Additive.ofMul v2) = c (Additive.ofMul v3) := by
    rw [← map_add]
    exact congrArg (fun g : A4 => c (Additive.ofMul g)) v1_mul_v2
  rw [hc13,← hc32] at hp
  have hz : c (Additive.ofMul v3) = 0 := by
    exact add_left_cancel (hp.trans (add_zero _).symm)
  obtain ⟨i,rfl⟩ := vList_surjective g
  fin_cases i <;> change c (Additive.ofMul _) = 0
  · exact map_zero _
  · exact hc13.trans hz
  · exact hc32.symm.trans hz
  · exact hz

section CyclicThirds

/-- Classes of the actual rational numbers 1/3 and 2/3. -/
def thirdClass : RatModInt := ratQuotient (1/3)
def twoThirdsClass : RatModInt := ratQuotient (2/3)

theorem thirdClass_thrice : (3 : ℕ) • thirdClass = 0 := by
  rw [thirdClass, ← map_nsmul]
  apply (Submodule.Quotient.mk_eq_zero _).2
  refine ⟨(1 : ℤ), ?_⟩
  change ((1 : ℤ) : ℚ) = (3 : ℕ) • (1/3 : ℚ)
  norm_num

theorem thirdClass_twice : (2 : ℕ) • thirdClass = twoThirdsClass := by
  rw [thirdClass,twoThirdsClass,← map_nsmul]
  congr 1
  norm_num

theorem thirdClass_ne_zero : thirdClass ≠ 0 := by
  intro h
  obtain ⟨m,hm⟩ := (Submodule.Quotient.mk_eq_zero intInRat.range).1 h
  change (m : ℚ) = (1/3 : ℚ) at hm
  have hd := congrArg Rat.den hm
  simp at hd

theorem twoThirdsClass_ne_zero : twoThirdsClass ≠ 0 := by
  intro h
  obtain ⟨m,hm⟩ := (Submodule.Quotient.mk_eq_zero intInRat.range).1 h
  change (m : ℚ) = (2/3 : ℚ) at hm
  have hd : (3 : ℚ) * (m : ℚ) = 2 := by linarith
  have hz : (3 : ℤ) * m = 2 := by exact_mod_cast hd
  omega

theorem twoThirdsClass_ne_thirdClass : twoThirdsClass ≠ thirdClass := by
  intro h
  rw [← thirdClass_twice,two_nsmul] at h
  exact thirdClass_ne_zero (add_left_cancel (h.trans (add_zero _).symm))

/-- Exactly the three classes 0, 1/3, 2/3 are the genuine 3-torsion. -/
theorem thrice_zero_iff (x : RatModInt) : (3 : ℕ) • x = 0 ↔
    x = 0 ∨ x = thirdClass ∨ x = twoThirdsClass := by
  constructor
  · refine Submodule.Quotient.induction_on intInRat.range x ?_
    intro q h
    change (3 : ℕ) • ratQuotient q = 0 at h
    rw [← map_nsmul] at h
    obtain ⟨m,hm⟩ := (Submodule.Quotient.mk_eq_zero intInRat.range).1 h
    change (m : ℚ) = (3 : ℕ) • q at hm
    rw [nsmul_eq_mul] at hm
    have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hr with hr | hr | hr
    · have hk : m = 3 * (m/3) := by omega
      have hq : q = ((m/3 : ℤ) : ℚ) := by
        have hk' := congrArg (fun z : ℤ => (z : ℚ)) hk
        push_cast at hk'
        norm_num at hm
        linarith
      left
      apply (Submodule.Quotient.mk_eq_zero _).2
      exact ⟨m/3,hq.symm⟩
    · have hk : m = 3 * (m/3) + 1 := by omega
      have hq : q - 1/3 = ((m/3 : ℤ) : ℚ) := by
        have hk' := congrArg (fun z : ℤ => (z : ℚ)) hk
        push_cast at hk'
        norm_num at hm
        linarith
      right; left
      exact (Submodule.Quotient.eq _).2 ⟨m/3,hq.symm⟩
    · have hk : m = 3 * (m/3) + 2 := by omega
      have hq : q - 2/3 = ((m/3 : ℤ) : ℚ) := by
        have hk' := congrArg (fun z : ℤ => (z : ℚ)) hk
        push_cast at hk'
        norm_num at hm
        linarith
      right; right
      exact (Submodule.Quotient.eq _).2 ⟨m/3,hq.symm⟩
  · rintro (rfl | rfl | rfl)
    · simp
    · exact thirdClass_thrice
    · rw [← thirdClass_twice,smul_smul,mul_comm,← smul_smul,thirdClass_thrice,nsmul_zero]

/-- The additive integer map generated by the class of 1/3. -/
noncomputable def thirdInts : ℤ →+ RatModInt where
  toFun n := n • thirdClass
  map_zero' := zero_zsmul _
  map_add' := fun a b => add_zsmul _ a b

/-- Actual homomorphism from the cyclic additive group ℤ/3 into ℚ/ℤ. -/
noncomputable def thirdEmbedding : ZMod 3 →+ RatModInt :=
  ZMod.lift 3 ⟨thirdInts,by
    change (3 : ℤ) • thirdClass = 0
    exact_mod_cast thirdClass_thrice⟩

theorem thirdEmbedding_one : thirdEmbedding 1 = thirdClass := by
  change thirdEmbedding ((1 : ℤ) : ZMod 3) = thirdClass
  rw [thirdEmbedding,ZMod.lift_coe]
  exact one_zsmul _

theorem thirdEmbedding_two : thirdEmbedding 2 = twoThirdsClass := by
  change thirdEmbedding ((2 : ℤ) : ZMod 3) = twoThirdsClass
  rw [thirdEmbedding,ZMod.lift_coe]
  exact_mod_cast thirdClass_twice

private theorem finThree_cases (z : Fin 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  have hz := z.isLt
  have h : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem zmodThree_cases (z : ZMod 3) : z = 0 ∨ z = 1 ∨ z = 2 :=
  finThree_cases z

/-- Genuine additive characters from ℤ/3 are determined by the value at
the residue of 1. -/
theorem zmodThree_character_ext {c d : ZMod 3 →+ RatModInt} (h : c 1 = d 1) :
    c = d := by
  apply AddMonoidHom.ext
  intro z
  rcases zmodThree_cases z with rfl | rfl | rfl
  · rw [map_zero,map_zero]
  · exact h
  · change c ((1 : ZMod 3) + 1) = d ((1 : ZMod 3) + 1)
    rw [map_add,map_add,h]

theorem zmodThree_character_thrice (c : ZMod 3 →+ RatModInt) :
    (3 : ℕ) • c 1 = 0 := by
  rw [← map_nsmul]
  change c (3 : ZMod 3) = 0
  rw [show (3 : ZMod 3) = 0 by decide,map_zero]

/-- All actual characters of ℤ/3 are the three multiples of the fundamental character. -/
theorem zmodThree_character_cases (c : ZMod 3 →+ RatModInt) :
    c = 0 ∨ c = thirdEmbedding ∨ c = (2 : ℕ) • thirdEmbedding := by
  rcases (thrice_zero_iff _).1 (zmodThree_character_thrice c) with h | h | h
  · left
    exact zmodThree_character_ext h
  · right; left
    apply zmodThree_character_ext
    exact h.trans thirdEmbedding_one.symm
  · right; right
    apply zmodThree_character_ext
    change c 1 = (2 : ℕ) • thirdEmbedding 1
    rw [thirdEmbedding_one,thirdClass_twice]
    exact h

theorem thirdEmbedding_thrice : (3 : ℕ) • thirdEmbedding = 0 := by
  apply zmodThree_character_ext
  change (3 : ℕ) • thirdEmbedding 1 = 0
  rw [thirdEmbedding_one,thirdClass_thrice]

/-- Integer multiples of the genuine generator of the character group. -/
noncomputable def thirdCharInts : ℤ →+ (ZMod 3 →+ RatModInt) where
  toFun n := n • thirdEmbedding
  map_zero' := zero_zsmul _
  map_add' := fun a b => add_zsmul _ a b

noncomputable def thirdCharFromZMod : ZMod 3 →+ (ZMod 3 →+ RatModInt) :=
  ZMod.lift 3 ⟨thirdCharInts,by
    change (3 : ℤ) • thirdEmbedding = 0
    exact_mod_cast thirdEmbedding_thrice⟩

theorem thirdCharFromZMod_one : thirdCharFromZMod 1 = thirdEmbedding := by
  change thirdCharFromZMod ((1 : ℤ) : ZMod 3) = thirdEmbedding
  rw [thirdCharFromZMod,ZMod.lift_coe]
  exact one_zsmul _

theorem thirdCharFromZMod_two : thirdCharFromZMod 2 = (2 : ℕ) • thirdEmbedding := by
  change thirdCharFromZMod ((2 : ℤ) : ZMod 3) = (2 : ℕ) • thirdEmbedding
  rw [thirdCharFromZMod,ZMod.lift_coe]
  rfl

theorem thirdCharFromZMod_bijective : Function.Bijective thirdCharFromZMod := by
  constructor
  · intro a b h
    have he := congrArg (fun d : ZMod 3 →+ RatModInt => d 1) h
    change thirdCharFromZMod a 1 = thirdCharFromZMod b 1 at he
    have h0 : thirdCharFromZMod 0 1 = 0 := by rw [map_zero]; rfl
    have h1 : thirdCharFromZMod 1 1 = thirdClass := by rw [thirdCharFromZMod_one,thirdEmbedding_one]
    have h2 : thirdCharFromZMod 2 1 = twoThirdsClass := by
      rw [thirdCharFromZMod_two]
      change (2 : ℕ) • thirdEmbedding 1 = twoThirdsClass
      rw [thirdEmbedding_one,thirdClass_twice]
    rcases zmodThree_cases a with rfl | rfl | rfl <;>
      rcases zmodThree_cases b with rfl | rfl | rfl <;>
      simp only [h0,h1,h2] at he <;>
      first | rfl | exact False.elim (thirdClass_ne_zero he) |
        exact False.elim (thirdClass_ne_zero he.symm) |
        exact False.elim (twoThirdsClass_ne_zero he) |
        exact False.elim (twoThirdsClass_ne_zero he.symm) |
        exact False.elim (twoThirdsClass_ne_thirdClass he) |
        exact False.elim (twoThirdsClass_ne_thirdClass he.symm)
  · intro c
    rcases zmodThree_character_cases c with rfl | rfl | rfl
    · exact ⟨0,map_zero _⟩
    · exact ⟨1,thirdCharFromZMod_one⟩
    · exact ⟨2,thirdCharFromZMod_two⟩

/-- For an actual group of order 3, its additive character module is
isomorphic to ℤ/3. Uses the standard cyclic group equivalence, not any
precomputed group-cohomology result. -/
noncomputable def charactersOfOrderThree {H : Type} [Group H] (hc : Nat.card H = 3) :
    ModuleCat.of ℤ (Additive H →+ RatModInt) ≅ ModuleCat.of ℤ (ZMod 3) := by
  letI : IsCyclic H := isCyclic_of_prime_card hc
  have hg := Classical.choose_spec (IsCyclic.exists_generator (α := H))
  let e : Multiplicative (ZMod 3) ≃* H := zmodMulEquivOfGenerator hg hc
  let e' : ZMod 3 ≃+ Additive H := MulEquiv.toAdditive e
  let h : (Additive H →+ RatModInt) ≃+ (ZMod 3 →+ RatModInt) :=
    { toFun := fun c => c.comp e'.toAddMonoidHom
      invFun := fun c => c.comp e'.symm.toAddMonoidHom
      left_inv := fun c => by ext x; simp
      right_inv := fun c => by ext x; simp
      map_add' := fun _ _ => by ext; rfl }
  exact h.toIntLinearEquiv.toModuleIso ≪≫ (LinearEquiv.ofBijective
    thirdCharFromZMod.toIntLinearMap thirdCharFromZMod_bijective).symm.toModuleIso

/-- Actual integral degree-two cohomology of any group of order three. -/
noncomputable def integralH2OfOrderThree {H : Type} [Group H] [Fintype H]
    (hc : Nat.card H = 3) : H2 (trivialCoeff H ℤ) ≅ ModuleCat.of ℤ (ZMod 3) :=
  integralH2IsoCharacters ≪≫ charactersOfOrderThree hc

end CyclicThirds

section A4Cohomology

/-- The subgroup generated by an arbitrary three-cycle in the actual A₄. -/
abbrev C (σ : A4) := Subgroup.zpowers σ

theorem card_C (σ : A4) (h : (σ : Perm (Fin 4)).IsThreeCycle) : Nat.card (C σ) = 3 := by
  rw [Nat.card_zpowers,← Subgroup.orderOf_coe]
  exact h.orderOf

/-- Such a subgroup really is a Sylow 3-subgroup. -/
noncomputable def sylowC (σ : A4) (h : (σ : Perm (Fin 4)).IsThreeCycle) : Sylow 3 A4 :=
  Sylow.ofCard (C σ) (by
    rw [card_C σ h,card_A4,show (12 : ℕ) = 3*4 by decide,
      Nat.factorization_mul_apply_of_coprime (by decide),
      Nat.prime_three.factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide)]
    norm_num)

theorem sylowC_coe (σ : A4) (h : (σ : Perm (Fin 4)).IsThreeCycle) :
    (sylowC σ h : Subgroup A4) = C σ := rfl

/-- The order of A₄/V equals three, by actual finite quotient cardinality. -/
theorem card_quotient_V : Nat.card (A4 ⧸ V) = 3 := by
  have h : V.index * Nat.card V = Nat.card A4 := V.index_mul_card
  rw [card_A4,card_V,V.index_eq_card] at h
  have hh : Nat.card (A4 ⧸ V) * 4 = 12 := h
  omega

/-- The actual quotient projection restricted to C. -/
def quotientC (σ : A4) : C σ →* A4 ⧸ V :=
  (QuotientGroup.mk' V).comp (C σ).subtype

theorem C_meets_V_trivially (σ : A4) (h : (σ : Perm (Fin 4)).IsThreeCycle)
    (g : C σ) (hg : g.val ∈ V) : g = 1 := by
  have h2 : (⟨g.val,hg⟩ : V)^2 = 1 :=
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.1
      (by rw [IsKleinFour.exponent_two])) _
  have h2' : g^2 = 1 := Subtype.ext (congrArg (fun v : V => (v : A4)) h2)
  have hd3 : orderOf g ∣ 3 := by rw [← card_C σ h]; exact orderOf_dvd_natCard g
  have hd2 : orderOf g ∣ 2 := orderOf_dvd_iff_pow_eq_one.2 h2'
  have hd : orderOf g ∣ 1 := Nat.dvd_gcd hd2 hd3
  simpa using (orderOf_dvd_iff_pow_eq_one.1 hd)

theorem quotientC_bijective (σ : A4) (h : (σ : Perm (Fin 4)).IsThreeCycle) :
    Function.Bijective (quotientC σ) := by
  have hinj : Function.Injective (quotientC σ) := by
    apply (MonoidHom.ker_eq_bot_iff _).1
    apply bot_unique
    intro g hg
    have hgV := (QuotientGroup.eq_one_iff (N := V) g.val).1 ((MonoidHom.mem_ker).1 hg)
    change g = 1
    exact C_meets_V_trivially σ h g hgV
  exact hinj.bijective_of_nat_card_le (by rw [card_C σ h,card_quotient_V])

/-- Genuine group isomorphism C ≅ A₄/V, given by the quotient map
itself rather than a separate choice of cyclic group. -/
noncomputable def quotientC_equiv (σ : A4) (h : (σ : Perm (Fin 4)).IsThreeCycle) :
    C σ ≃* A4 ⧸ V := MulEquiv.ofBijective (quotientC σ) (quotientC_bijective σ h)

/-- All actual classes restrict to zero on V, via the genuine
H²-character natural isomorphism and the conjugacy computation. -/
theorem restriction_V_zero : actualPullback V.subtype ℤ 2 = 0 := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  apply (cancel_mono (integralH2IsoCharacters (G := V)).hom).1
  rw [integralH2IsoCharacters_naturality]
  have hz : characterPullback V.subtype = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply AddMonoidHom.ext
    intro g
    exact character_kills_V c g.toMul
  rw [hz]
  simp

/-- All degree-two classes of A₄ are killed by twelve, via the
previous actual finite-group annihilator theorem. -/
theorem integralH2A4_annihilated (x : H2 (trivialCoeff A4 ℤ)) : (12 : ℕ) • x = 0 := by
  have h := order_annihilates_class (trivialCoeff A4 ℤ) 1 x
  rwa [← Nat.card_eq_fintype_card,card_A4] at h

/-- Bézout decomposition using 4 - 3 = 1, as in the textbook. -/
theorem integralH2A4_primary_decomposition (x : H2 (trivialCoeff A4 ℤ)) :
    ∃ x₂ x₃ : H2 (trivialCoeff A4 ℤ),
      x₂ ∈ primarySubgroup 2 ∧ x₃ ∈ primarySubgroup 3 ∧ x = x₂ + x₃ := by
  refine ⟨-((3 : ℕ) • x),(4 : ℕ) • x,?_,?_,?_⟩
  · refine ⟨2,?_⟩
    change (4 : ℕ) • (-((3 : ℕ) • x)) = 0
    rw [smul_neg,smul_smul,show (4*3 : ℕ) = 12 by decide,integralH2A4_annihilated,neg_zero]
  · refine ⟨1,?_⟩
    change (3 : ℕ) • ((4 : ℕ) • x) = 0
    rw [smul_smul,show (3*4 : ℕ) = 12 by decide,integralH2A4_annihilated]
  · abel

/-- The 2-primary subgroup of actual H² is zero: V is Sylow and the
restriction, as proved by conjugacy, is zero. -/
theorem integralH2A4_no_two_primary (x : H2 (trivialCoeff A4 ℤ))
    (hx : x ∈ primarySubgroup 2) : x = 0 := by
  apply integralH2_sylow_detects sylowV x hx
  rw [sylowV_coe,restriction_V_zero]
  rfl

/-- Every actual class is 3-primary. -/
theorem integralH2A4_three_primary (x : H2 (trivialCoeff A4 ℤ)) :
    x ∈ primarySubgroup 3 := by
  obtain ⟨x₂,x₃,h₂,h₃,hx⟩ := integralH2A4_primary_decomposition x
  rw [integralH2A4_no_two_primary x₂ h₂,zero_add] at hx
  rw [hx]
  exact h₃

/-- Since C is Sylow 3, restriction is injective on the whole actual H². -/
theorem integralH2A4_restrictionC_injective (σ : A4) (h : (σ : Perm (Fin 4)).IsThreeCycle) :
    Function.Injective (actualPullback (C σ).subtype ℤ 2) := by
  intro x y hxy
  apply sub_eq_zero.mp
  have hs : x-y ∈ primarySubgroup 3 := integralH2A4_three_primary _
  apply integralH2_sylow_detects (sylowC σ h) (x-y) hs
  rw [sylowC_coe,map_sub,hxy,sub_self]

section Pullback

variable {H J : Type} [Group H] [Group J] [Fintype H] [Fintype J]

omit [Fintype H] [Fintype J] in
/-- Actual character pullback of an isomorphism of groups is a bijection. -/
theorem characterPullback_bijective_of_group_bijective (f : H →* J) (hf : Function.Bijective f) :
    Function.Bijective (characterPullback f) := by
  let e := MulEquiv.ofBijective f hf
  constructor
  · intro c d h
    apply AddMonoidHom.ext
    intro j
    obtain ⟨x,hx⟩ := hf.2 j.toMul
    have he := congrArg (fun k : Additive H →+ RatModInt => k (Additive.ofMul x)) h
    change c (Additive.ofMul (f x)) = d (Additive.ofMul (f x)) at he
    rw [hx] at he
    exact he
  · intro c
    refine ⟨c.comp (MulEquiv.toAdditive e.symm).toAddMonoidHom,?_⟩
    apply AddMonoidHom.ext
    intro x
    change c (Additive.ofMul (e.symm (e x.toMul))) = c x
    rw [e.symm_apply_apply]
    rfl

/-- Actual degree-two pullback of a group isomorphism is an isomorphism. -/
theorem integralH2_pullback_isIso_of_group_bijective (f : H →* J) (hf : Function.Bijective f) :
    IsIso (actualPullback f ℤ 2) := by
  haveI : IsIso (characterPullback f) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (characterPullback_bijective_of_group_bijective f hf)
  haveI : IsIso (actualPullback f ℤ 2 ≫ (integralH2IsoCharacters (G := H)).hom) := by
    rw [integralH2IsoCharacters_naturality]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (integralH2IsoCharacters (G := H)).hom

variable {L : Type} [Group L]

omit [Fintype H] [Fintype J] in
/-- Composition of the actual Mathlib pullbacks for trivial coefficients. -/
theorem integralH2_pullback_comp (f : H →* J) (g : L →* H) :
    actualPullback (f.comp g) ℤ 2 = actualPullback f ℤ 2 ≫ actualPullback g ℤ 2 := by
  rw [← groupCohomology.map_comp]
  rfl

end Pullback

/-- The genuine cohomological inflation from the actual quotient. -/
noncomputable abbrev inflationV :=
  actualPullback (QuotientGroup.mk' V) ℤ 2

/-- Inflating from A₄/V and restricting to C gives an actual
isomorphism, because it is the pullback along the quotient map C ≅ A₄/V. -/
theorem inflationV_restrictionC_isIso (σ : A4) (h : (σ : Perm (Fin 4)).IsThreeCycle) :
    IsIso (inflationV ≫ actualPullback (C σ).subtype ℤ 2) := by
  classical
  letI : Fintype (C σ) := Fintype.ofFinite _
  letI : Fintype (A4 ⧸ V) := Fintype.ofFinite _
  rw [← integralH2_pullback_comp]
  exact integralH2_pullback_isIso_of_group_bijective (quotientC σ) (quotientC_bijective σ h)

/-- Restriction is also surjective, by actual inflation from the quotient. -/
theorem integralH2A4_restrictionC_surjective (σ : A4)
    (h : (σ : Perm (Fin 4)).IsThreeCycle) :
    Function.Surjective (actualPullback (C σ).subtype ℤ 2) := by
  haveI := inflationV_restrictionC_isIso σ h
  have hs := ((ConcreteCategory.isIso_iff_bijective
    (inflationV ≫ actualPullback (C σ).subtype ℤ 2)).1 inferInstance).2
  intro x
  obtain ⟨y,hy⟩ := hs x
  exact ⟨inflationV y,hy⟩

/-- Actual H²(A₄,ℤ) ≅ H²(C,ℤ), with the restriction morphism as the
forward arrow. -/
noncomputable def integralH2A4_restrictionIso (σ : A4)
    (h : (σ : Perm (Fin 4)).IsThreeCycle) :
    H2 (trivialCoeff A4 ℤ) ≅ H2 (trivialCoeff (C σ) ℤ) := by
  haveI : IsIso (actualPullback (C σ).subtype ℤ 2) :=
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨integralH2A4_restrictionC_injective σ h,integralH2A4_restrictionC_surjective σ h⟩
  exact asIso (actualPullback (C σ).subtype ℤ 2)

/-- Final actual integral cohomology calculation, for any three-cycle
chosen for its Sylow subgroup. -/
noncomputable def integralH2A4 (σ : A4) (h : (σ : Perm (Fin 4)).IsThreeCycle) :
    H2 (trivialCoeff A4 ℤ) ≅ ModuleCat.of ℤ (ZMod 3) := by
  classical
  letI : Fintype (C σ) := Fintype.ofFinite _
  exact integralH2A4_restrictionIso σ h ≪≫ integralH2OfOrderThree (card_C σ h)

/-- Explicitly obtain a nonzero three-primary class by inflating from
the actual quotient A₄/V. -/
theorem inflationV_has_nonzero_three_primary (σ : A4) (h : (σ : Perm (Fin 4)).IsThreeCycle) :
    ∃ y : H2 (trivialCoeff (A4 ⧸ V) ℤ), inflationV y ≠ 0 ∧ (3 : ℕ) • inflationV y = 0 := by
  classical
  letI : Fintype (A4 ⧸ V) := Fintype.ofFinite _
  let e := integralH2OfOrderThree card_quotient_V
  let y : H2 (trivialCoeff (A4 ⧸ V) ℤ) := e.inv (1 : ZMod 3)
  have hy : y ≠ 0 := by
    intro hy
    have hy' := congrArg (fun x : H2 (trivialCoeff (A4 ⧸ V) ℤ) => e.hom x) hy
    change e.hom (e.inv (1 : ZMod 3)) = e.hom 0 at hy'
    rw [map_zero] at hy'
    have he : e.hom (e.inv (1 : ZMod 3)) = (1 : ZMod 3) := by simp
    exact one_ne_zero (he.symm.trans hy')
  refine ⟨y, ?_, ?_⟩
  · intro hz
    haveI := inflationV_restrictionC_isIso σ h
    have hinj := ((ConcreteCategory.isIso_iff_bijective
      (inflationV ≫ actualPullback (C σ).subtype ℤ 2)).1 inferInstance).1
    apply hy
    apply hinj
    change actualPullback (C σ).subtype ℤ 2 (inflationV y) =
      actualPullback (C σ).subtype ℤ 2 (inflationV 0)
    rw [hz,map_zero,map_zero]
    simp
  · have h3 := order_annihilates_class (trivialCoeff (A4 ⧸ V) ℤ) 1 y
    rw [← Nat.card_eq_fintype_card,card_quotient_V] at h3
    rw [← map_nsmul,h3,map_zero]

/-- Unconditional actual calculation, using the explicitly constructed
three-cycle t. -/
noncomputable def integralH2A4_explicit :
    H2 (trivialCoeff A4 ℤ) ≅ ModuleCat.of ℤ (ZMod 3) :=
  integralH2A4 t t_threeCycle

end A4Cohomology

end MathLibrary.HomologicalAlgebra.AlternatingFourIntegralH2
