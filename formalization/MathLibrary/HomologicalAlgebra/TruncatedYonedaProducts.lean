import MathLibrary.HomologicalAlgebra.TruncatedStableHom
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Tactic

/-!
# Genuine Yoneda products of truncated polynomial cyclic modules

For complementary positive block lengths a+b=m, write s=a-b, t=b-a
(natural truncated subtraction). The actual degree-one class and degree-two
class are obtained from the genuine short exact syzygy sequences. Their
multiplication is proved in Mathlib's actual Abelian.Ext via naturality of
the short-exact extension class; no artificial multiplication on coordinates.
-/

namespace MathLibrary.HomologicalAlgebra.TruncatedYonedaProducts

open MathLibrary.HomologicalAlgebra.TruncatedPolynomialPeriodic
open MathLibrary.HomologicalAlgebra.TruncatedStableHom
open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

universe u
variable (k : Type u) [Field k] (m : ℕ)
local notation "R" => Trunc k m
local notation "Xbar" => x k m

abbrev M (a : ℕ) := blockObj k m a
abbrev Reg := regularObj k m

/-- The complementary-length notation is exactly the textbook's parameters
s=max(0,2a-m), t=max(0,m-2a), ℓ=min(a,m-a). -/
theorem source_parameters (a b : ℕ) (hab : a+b=m) :
    a-b = 2*a-m ∧ b-a = m-2*a ∧ min a b = min a (m-a) ∧
    (a-b)+min a b = a ∧ a+(b-a)=b+(a-b) := by omega

/-- The power times a quotient map descends exactly when the source
annihilator can be killed by the chosen power in the target. -/
def powerMap (a b h : ℕ) (hab : b ≤ a+h) : Block k m a →ₗ[R] Block k m b :=
  (blockIdeal k m a : Submodule R R).liftQ ((Xbar^h) • q k m b) (by
    intro r hr
    change r ∈ blockIdeal k m a at hr
    rw [blockIdeal, Ideal.mem_span_singleton] at hr
    obtain ⟨w,rfl⟩ := hr
    change blockRed k m b (Xbar^h*(Xbar^a*w)) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [blockIdeal, Ideal.mem_span_singleton]
    refine ⟨Xbar^(h+a-b)*w, ?_⟩
    simp only [← mul_assoc, ← pow_add]
    congr 2
    omega)

theorem powerMap_q (a b h : ℕ) (hab : b ≤ a+h) (r : R) :
    powerMap k m a b h hab (q k m a r) = Xbar^h • q k m b r := rfl

theorem powerMap_gen (a b h : ℕ) (hab : b ≤ a+h) :
    powerMap k m a b h hab (gen k m a) = Xbar^h • gen k m b := rfl

def powHom (a b h : ℕ) (hab : b ≤ a+h) : M k m a ⟶ M k m b :=
  ModuleCat.ofHom (powerMap k m a b h hab)

def samePower (a h : ℕ) : M k m a ⟶ M k m a :=
  powHom k m a a h (by omega)

theorem powHom_comp (a b c s t : ℕ) (h₁ : b ≤ a+s) (h₂ : c ≤ b+t) :
    powHom k m a b s h₁ ≫ powHom k m b c t h₂ =
      powHom k m a c (s+t) (by omega) := by
  apply ModuleCat.hom_ext
  apply cyclic_map_ext k m
  change powerMap k m b c t h₂ (powerMap k m a b s h₁ (gen k m a)) =
    powerMap k m a c (s+t) (by omega) (gen k m a)
  rw [powerMap_gen, map_smul, powerMap_gen, powerMap_gen]
  change blockRed k m c (Xbar^s * (Xbar^t*1)) =
    blockRed k m c (Xbar^(s+t)*1)
  rw [← mul_assoc, ← pow_add]

theorem samePower_zero (a h : ℕ) (hh : a ≤ h) : samePower k m a h = 0 := by
  apply ModuleCat.hom_ext
  apply cyclic_map_ext k m
  change powerMap k m a a h (by omega) (gen k m a) = 0
  rw [powerMap_gen, show h = (h-a)+a by omega, pow_add, ← smul_smul, gen_annihilated, smul_zero]

/-- The reindexed genuine syzygy injection for complementary block lengths. -/
def inj (a b : ℕ) (hab : a+b=m) : Block k m b →ₗ[R] R := by
  have hb : b=m-a := by omega
  subst b
  exact syzygyInclusion k m a (by omega)

theorem inj_gen (a b : ℕ) (hab : a+b=m) :
    inj k m a b hab (gen k m b) = Xbar^a := by
  have hb : b=m-a := by omega
  subst b
  exact syzygyInclusion_gen k m a (by omega)

theorem inj_q (a b : ℕ) (hab : a+b=m) (r : R) :
    inj k m a b hab (q k m b r) = Xbar^a*r := by
  have hb : b=m-a := by omega
  subst b
  exact syzygyInclusion_q k m a (by omega) r

def S (a b : ℕ) (hab : a+b=m) : ShortComplex (ModuleCat R) :=
  ShortComplex.mk (ModuleCat.ofHom (inj k m a b hab)) (ModuleCat.ofHom (q k m a)) (by
    have hb : b=m-a := by omega
    subst b
    exact (syzygySequence k m a (by omega)).zero)

theorem S_exact (a b : ℕ) (hab : a+b=m) : (S k m a b hab).ShortExact := by
  have hb : b=m-a := by omega
  subst b
  exact syzygy_shortExact k m a (by omega)

def delta (a b : ℕ) (hab : a+b=m) : Abelian.Ext (M k m a) (M k m b) 1 :=
  (S_exact k m a b hab).extClass

/-- The two complementary syzygy sequences are related by the actual odd
power maps s and t, with middle multiplication by x^s. -/
def comparison (a b : ℕ) (hab : a+b=m) :
    S k m b a (by omega) ⟶ S k m a b hab where
  τ₁ := powHom k m a b (b-a) (by omega)
  τ₂ := ModuleCat.ofHom (regularMul k m (a-b))
  τ₃ := powHom k m b a (a-b) (by omega)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply cyclic_map_ext k m
    change inj k m a b hab (powerMap k m a b (b-a) (by omega) (gen k m a)) =
      regularMul k m (a-b) (inj k m b a (by omega) (gen k m a))
    rw [powerMap_gen,map_smul,inj_gen,inj_gen]
    change Xbar^(b-a)*Xbar^a = Xbar^(a-b)*Xbar^b
    rw [← pow_add, ← pow_add, show b-a+a = a-b+b by omega]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change q k m a (regularMul k m (a-b) 1) =
      powerMap k m b a (a-b) (by omega) (q k m b 1)
    rw [powerMap_q]
    change q k m a (Xbar^(a-b)*1) = Xbar^(a-b) • q k m a 1
    rw [← map_smul]
    rfl

theorem delta_naturality (a b : ℕ) (hab : a+b=m) :
    (delta k m b a (by omega)).comp
      (Abelian.Ext.mk₀ (powHom k m a b (b-a) (by omega))) (add_zero 1) =
    (Abelian.Ext.mk₀ (powHom k m b a (a-b) (by omega))).comp
      (delta k m a b hab) (zero_add 1) :=
  ShortComplex.ShortExact.extClass_naturality (S_exact k m b a (by omega))
    (S_exact k m a b hab) (comparison k m a b hab)

/-- η: first actual Yoneda class, using the chosen power map out of the syzygy. -/
def eta (a b : ℕ) (hab : a+b=m) : Abelian.Ext (M k m a) (M k m a) 1 :=
  (delta k m a b hab).comp (Abelian.Ext.mk₀ (powHom k m b a (a-b) (by omega))) (add_zero 1)

/-- ζ: genuine two-fold splice of the complementary syzygy exact sequences. -/
def zeta (a b : ℕ) (hab : a+b=m) : Abelian.Ext (M k m a) (M k m a) 2 :=
  (delta k m a b hab).comp (delta k m b a (by omega)) rfl

/-- Actual Yoneda square relation, η²=x^(s+t) ζ. -/
theorem eta_square (a b : ℕ) (hab : a+b=m) :
    (eta k m a b hab).comp (eta k m a b hab) rfl =
      (zeta k m a b hab).comp (Abelian.Ext.mk₀ (samePower k m a (a-b+(b-a)))) (add_zero 2) := by
  let d := delta k m a b hab
  let e := delta k m b a (by omega)
  let s := Abelian.Ext.mk₀ (powHom k m b a (a-b) (by omega))
  let t := Abelian.Ext.mk₀ (powHom k m a b (b-a) (by omega))
  have nat : e.comp t (add_zero 1) = s.comp d (zero_add 1) :=
    delta_naturality k m a b hab
  change (d.comp s (add_zero 1)).comp (d.comp s (add_zero 1)) rfl =
    (d.comp e rfl).comp (Abelian.Ext.mk₀ (samePower k m a (a-b+(b-a)))) (add_zero 2)
  calc
    _ = (d.comp (s.comp d (zero_add 1)) rfl).comp s (add_zero 2) := by
      rw [← Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_second_deg_zero]
    _ = (d.comp (e.comp t (add_zero 1)) rfl).comp s (add_zero 2) := by rw [nat]
    _ = (d.comp e rfl).comp (t.comp s rfl) (add_zero 2) := by
      rw [← Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero]
    _ = _ := by
      congr 2
      change (Abelian.Ext.mk₀ (powHom k m a b (b-a) _)).comp
        (Abelian.Ext.mk₀ (powHom k m b a (a-b) _)) rfl = _
      rw [Abelian.Ext.mk₀_comp_mk₀, powHom_comp]
      congr 2
      omega

/-- Actual η and ζ commute; the two naturality squares interchange
the two adjacent odd lifts, independently of characteristic. -/
theorem eta_zeta_comm (a b : ℕ) (hab : a+b=m) :
    (eta k m a b hab).comp (zeta k m a b hab) rfl =
      (zeta k m a b hab).comp (eta k m a b hab) rfl := by
  let d := delta k m a b hab
  let e := delta k m b a (by omega)
  let s := Abelian.Ext.mk₀ (powHom k m b a (a-b) (by omega))
  let t := Abelian.Ext.mk₀ (powHom k m a b (b-a) (by omega))
  have nat₁ : e.comp t (add_zero 1) = s.comp d (zero_add 1) :=
    delta_naturality k m a b hab
  have nat₂ : d.comp s (add_zero 1) = t.comp e (zero_add 1) :=
    delta_naturality k m b a (by omega)
  change (d.comp s (add_zero 1)).comp (d.comp e rfl) rfl =
    (d.comp e rfl).comp (d.comp s (add_zero 1)) rfl
  calc
    _ = d.comp ((s.comp d (zero_add 1)).comp e rfl) rfl := by
      rw [Abelian.Ext.comp_assoc_of_second_deg_zero]
      congr 1
      exact (Abelian.Ext.comp_assoc s d e (zero_add 1) rfl rfl).symm
    _ = d.comp ((e.comp t (add_zero 1)).comp e rfl) rfl := by rw [nat₁]
    _ = d.comp (e.comp (t.comp e (zero_add 1)) rfl) rfl := by
      rw [Abelian.Ext.comp_assoc_of_second_deg_zero]
    _ = d.comp (e.comp (d.comp s (add_zero 1)) rfl) rfl := by rw [← nat₂]
    _ = _ := (Abelian.Ext.comp_assoc d e (d.comp s (add_zero 1)) rfl rfl rfl).symm

/-- A power at least the block length annihilates every element of the block. -/
theorem power_annihilates (a h : ℕ) (hh : a ≤ h) (z : Block k m a) :
    Xbar^h • z = 0 := by
  obtain ⟨r,rfl⟩ := (blockIdeal k m a : Submodule R R).mkQ_surjective z
  change blockRed k m a (Xbar^h*r) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [blockIdeal, Ideal.mem_span_singleton]
  refine ⟨Xbar^(h-a)*r, ?_⟩
  simp only [←mul_assoc,←pow_add]
  congr 2
  omega

theorem power_gen_nonzero (a h : ℕ) (ha : a ≤ m) (hh : h<a) :
    Xbar^h • gen k m a ≠ 0 := by
  intro hz
  change blockRed k m a (Xbar^h*1) = 0 at hz
  rw [mul_one, x, ← map_pow] at hz
  have hd := (block_proj_zero k m a ha (Polynomial.X^h)).mp hz
  have hD : (Polynomial.X : Polynomial k)^(a-h) ∣ 1 :=
    (pow_mul_dvd_iff k h a 1).mp (by simpa using hd)
  have hX : (Polynomial.X : Polynomial k) ∣ 1 := by
    simpa only [pow_one] using
      (pow_dvd_pow (Polynomial.X : Polynomial k) (by omega : 1 ≤ a-h)).trans hD
  have h1 : (1 : k) = 0 := by simpa using (Polynomial.X_dvd_iff.mp hX)
  exact one_ne_zero h1

/-- Actual dimension shifting in the first variable through the true
projective middle object, all positive degrees. -/
def shiftPositive (a b c n : ℕ) (hab : a+b=m) :
    Abelian.Ext (M k m b) (M k m c) (n+1) ≃ₗ[R]
      Abelian.Ext (M k m a) (M k m c) (n+2) := by
  let d := delta k m a b hab
  let L : Abelian.Ext (M k m b) (M k m c) (n+1) →ₗ[R]
      Abelian.Ext (M k m a) (M k m c) (n+2) :=
    { toFun z := d.comp z (by omega)
      map_add' x y := Abelian.Ext.comp_add d x y _
      map_smul' r x := Abelian.Ext.comp_smul d x _ r }
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro x y h
    have hL : L (x-y) = 0 := by rw [map_sub, h, sub_self]
    have hz : d.comp (x-y) (show 1+(n+1)=n+2 by omega) = 0 := hL
    obtain ⟨w,hw⟩ := Abelian.Ext.contravariant_sequence_exact₁
      (S_exact k m a b hab) (M k m c) (x-y) (by omega) hz
    letI : Projective (S k m a b hab).X₂ := by
      change Projective (Reg k m)
      infer_instance
    have hw0 : w = 0 := Abelian.Ext.eq_zero_of_projective w
    rw [hw0, Abelian.Ext.comp_zero] at hw
    exact sub_eq_zero.mp hw.symm
  · intro z
    letI : Projective (S k m a b hab).X₂ := by
      change Projective (Reg k m)
      infer_instance
    have hz : (Abelian.Ext.mk₀ (S k m a b hab).g).comp z (zero_add _) = 0 :=
      Abelian.Ext.eq_zero_of_projective _
    obtain ⟨w, hw⟩ := Abelian.Ext.contravariant_sequence_exact₃
      (S_exact k m a b hab) (M k m c) z hz (show 1+(n+1)=n+2 by omega)
    exact ⟨w,hw⟩

theorem shiftPositive_apply (a b c n : ℕ) (hab : a+b=m)
    (z : Abelian.Ext (M k m b) (M k m c) (n+1)) :
    shiftPositive k m a b c n hab z = (delta k m a b hab).comp z (by omega) := rfl

/-- The actual first generator is nonzero: restriction from the regular
module into M_a must vanish on the syzygy generator, whereas η does not. -/
theorem eta_ne_zero (a b : ℕ) (hab : a+b=m) (ha : 0<a) (hb : 0<b) :
    eta k m a b hab ≠ 0 := by
  intro hz
  let p := powHom k m b a (a-b) (by omega)
  obtain ⟨w,hw⟩ := Abelian.Ext.contravariant_sequence_exact₁
    (S_exact k m a b hab) (M k m a) (Abelian.Ext.mk₀ p) rfl hz
  rw [← Abelian.Ext.mk₀_homEquiv₀_apply w, Abelian.Ext.mk₀_comp_mk₀] at hw
  have he : (S k m a b hab).f ≫ Abelian.Ext.homEquiv₀ w = p :=
    (Abelian.Ext.mk₀_bijective _ _).1 hw
  have h := congrArg (fun f : M k m b ⟶ M k m a => f.hom (gen k m b)) he
  change (Abelian.Ext.homEquiv₀ w).hom (inj k m a b hab (gen k m b)) =
    powerMap k m b a (a-b) (by omega) (gen k m b) at h
  rw [inj_gen, powerMap_gen] at h
  let L := Abelian.Ext.homEquiv₀ w
  have hmul := L.hom.map_smul (Xbar^a) (show (S k m a b hab).X₂ from (1 : R))
  have h1 : Xbar^a • (show (S k m a b hab).X₂ from (1 : R)) =
      (show (S k m a b hab).X₂ from Xbar^a) := by
    change Xbar^a * 1 = Xbar^a
    exact mul_one _
  rw [h1] at hmul
  have h' := hmul.symm.trans h
  rw [power_annihilates k m a a (by omega)] at h'
  exact power_gen_nonzero k m a (a-b) (by omega) (by omega) h'.symm

theorem delta_ne_zero (a b : ℕ) (hab : a+b=m) (ha : 0<a) (hb : 0<b) :
    delta k m a b hab ≠ 0 := by
  intro hz
  apply eta_ne_zero k m a b hab ha hb
  simp [eta,hz]

theorem zeta_ne_zero (a b : ℕ) (hab : a+b=m) (ha : 0<a) (hb : 0<b) :
    zeta k m a b hab ≠ 0 := by
  intro hz
  have he : shiftPositive k m a b a 0 hab (delta k m b a (by omega)) = 0 := hz
  have h := (shiftPositive k m a b a 0 hab).injective
    (he.trans ((shiftPositive k m a b a 0 hab).map_zero).symm)
  exact delta_ne_zero k m b a (by omega) hb ha h

/-- The zero-degree power class is actual scalar multiplication on M_a. -/
theorem samePower_smul (a h : ℕ) :
    samePower k m a h = Xbar^h • 𝟙 (M k m a) := by
  apply ModuleCat.hom_ext
  apply cyclic_map_ext k m
  exact powerMap_gen k m a a h (by omega)

theorem powerHom_zero (a b h : ℕ) (hab : b ≤ a+h) (hh : b ≤ h) :
    powHom k m a b h hab = 0 := by
  apply ModuleCat.hom_ext
  apply cyclic_map_ext k m
  change powerMap k m a b h hab (gen k m a) = 0
  rw [powerMap_gen]
  exact power_annihilates k m b h hh _

/-- Scalar classes commute with every actual Ext class. -/
theorem scalar_precomp (a b n : ℕ) (z : Abelian.Ext (M k m a) (M k m b) n) (r : R) :
    (Abelian.Ext.mk₀ (r • 𝟙 (M k m a))).comp z (zero_add n) = r • z := by
  have h : Abelian.Ext.mk₀ (r • 𝟙 (M k m a)) = r • Abelian.Ext.mk₀ (𝟙 (M k m a)) :=
    Abelian.Ext.mk₀_smul r (𝟙 (M k m a))
  calc
    _ = (r • Abelian.Ext.mk₀ (𝟙 (M k m a))).comp z (zero_add n) :=
      congrArg (fun f => f.comp z (zero_add n)) h
    _ = _ := by rw [Abelian.Ext.smul_comp, Abelian.Ext.mk₀_id_comp]

theorem scalar_postcomp (a b n : ℕ) (z : Abelian.Ext (M k m a) (M k m b) n) (r : R) :
    z.comp (Abelian.Ext.mk₀ (r • 𝟙 (M k m b))) (add_zero n) = r • z :=
  (Abelian.Ext.smul_eq_comp_mk₀ z r).symm

theorem eta_square_smul (a b : ℕ) (hab : a+b=m) :
    (eta k m a b hab).comp (eta k m a b hab) rfl =
      Xbar^(a-b+(b-a)) • zeta k m a b hab := by
  rw [eta_square, samePower_smul, scalar_postcomp]

/-- Let ℓ=min(a,b). The relation x^ℓη=0 holds in the genuine Ext group. -/
theorem eta_annihilator (a b : ℕ) (hab : a+b=m) :
    Xbar^(min a b) • eta k m a b hab = 0 := by
  have h : Xbar^(min a b) • eta k m a b hab =
      (eta k m a b hab).comp (Abelian.Ext.mk₀ (samePower k m a (min a b))) (add_zero 1) := by
    rw [samePower_smul]
    exact (scalar_postcomp k m a a 1 (eta k m a b hab) (Xbar^(min a b))).symm
  rw [h, eta, Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
  change (delta k m a b hab).comp
    (Abelian.Ext.mk₀ (powHom k m b a (a-b) _ ≫ powHom k m a a (min a b) _))
    (add_zero 1) = 0
  rw [powHom_comp, powerHom_zero k m b a (a-b+min a b) _ (by omega)]
  simp

/-- The other relation x^ℓζ=0: when b<a the actual zero-degree map x^b
factors through the regular module by the complementary syzygy sequence. -/
theorem zeta_annihilator (a b : ℕ) (hab : a+b=m) :
    Xbar^(min a b) • zeta k m a b hab = 0 := by
  have hEq : Xbar^(min a b) • zeta k m a b hab =
      (zeta k m a b hab).comp (Abelian.Ext.mk₀ (samePower k m a (min a b))) (add_zero 2) := by
    rw [samePower_smul]
    exact (scalar_postcomp k m a a 2 (zeta k m a b hab) (Xbar^(min a b))).symm
  rw [hEq]
  by_cases h : a≤b
  · rw [min_eq_left h, samePower_zero k m a a (by omega)]
    simp
  · rw [min_eq_right (by omega : b≤a)]
    have hf : samePower k m a b = (S k m b a (by omega)).f ≫ (S k m a b hab).g := by
      apply ModuleCat.hom_ext
      apply cyclic_map_ext k m
      change powerMap k m a a b (by omega) (gen k m a) =
        q k m a (inj k m b a (by omega) (gen k m a))
      rw [powerMap_gen,inj_gen]
      change Xbar^b • q k m a 1 = q k m a Xbar^b
      rw [← map_smul]
      change q k m a (Xbar^b*1) = q k m a Xbar^b
      rw [mul_one]
      rfl
    have hmk : Abelian.Ext.mk₀ ((S k m b a (by omega)).f ≫ (S k m a b hab).g) =
      (Abelian.Ext.mk₀ (S k m b a (by omega)).f).comp (Abelian.Ext.mk₀ (S k m a b hab).g) rfl :=
      (Abelian.Ext.mk₀_comp_mk₀ _ _).symm
    rw [hf]
    let d := delta k m a b hab
    let e := delta k m b a (by omega)
    let f := Abelian.Ext.mk₀ (S k m b a (by omega)).f
    let g := Abelian.Ext.mk₀ (S k m a b hab).g
    have hkill : e.comp f (add_zero 1) = 0 :=
      (S_exact k m b a (by omega)).extClass_comp
    calc
      _ = (d.comp e rfl).comp (f.comp g rfl) (add_zero 2) :=
        congrArg (fun z => (zeta k m a b hab).comp z (add_zero 2)) hmk
      _ = ((d.comp e rfl).comp f (add_zero 2)).comp g (add_zero 2) :=
        (Abelian.Ext.comp_assoc_of_third_deg_zero (d.comp e rfl) f g (add_zero 2)).symm
      _ = (d.comp (e.comp f (add_zero 1)) rfl).comp g (add_zero 2) :=
        congrArg (fun z => z.comp g (add_zero 2))
          (Abelian.Ext.comp_assoc_of_third_deg_zero d e f rfl)
      _ = _ := by rw [hkill]; simp; rfl

/-- Two actual dimension-shifting isomorphisms give multiplication by ζ
as a linear isomorphism in every positive input degree. -/
def zetaShift (a b c n : ℕ) (hab : a+b=m) :
    Abelian.Ext (M k m a) (M k m c) (n+1) ≃ₗ[R]
      Abelian.Ext (M k m a) (M k m c) (n+3) :=
  (shiftPositive k m b a c n (by omega)).trans (shiftPositive k m a b c (n+1) hab)

theorem zetaShift_apply (a b c n : ℕ) (hab : a+b=m)
    (z : Abelian.Ext (M k m a) (M k m c) (n+1)) :
    zetaShift k m a b c n hab z = (zeta k m a b hab).comp z (by omega) := by
  change (delta k m a b hab).comp ((delta k m b a (by omega)).comp z (by omega)) (by omega) =
    ((delta k m a b hab).comp (delta k m b a (by omega)) rfl).comp z (by omega)
  exact (Abelian.Ext.comp_assoc _ _ _ rfl (by omega) (by omega)).symm

end

end MathLibrary.HomologicalAlgebra.TruncatedYonedaProducts
