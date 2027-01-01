import MathLibrary.ClassicalNumberTheory.QuarticFermatProjectiveCounts
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.ModEq

/-! Exercise42.5, final part: all actual extension point counts satisfy
the required bound, by applying the independent local Jacobi formula to
each finite field, without assuming the general Jacobi lifting theorem.
We also verify the power-sum inequality for the actual base reciprocal
roots separately. No global identification of the two sums is claimed. -/

namespace MathLibrary.ClassicalNumberTheory
open Polynomial Complex
open scoped BigOperators ComplexConjugate

/-- The original divisibility condition holds in each actual extension
of positive degree, by its true cardinality and modular exponentiation.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_extension_divisibility (p n : ℕ) [Fact (Nat.Prime p)]
    (hp : 4∣p-1) (hn : n≠0) : 4∣Nat.card (GaloisField p n)-1 := by
  rw [GaloisField.card p n hn]
  have hp1 : 1≤p := (Fact.out : Nat.Prime p).one_lt.le
  have hpn : 1≤p^n := Nat.succ_le_of_lt (pow_pos (Fact.out : Nat.Prime p).pos n)
  have h : 1≡p [MOD 4] := (Nat.modEq_iff_dvd' hp1).mpr hp
  have hh := h.pow n
  rw [one_pow] at hh
  exact (Nat.modEq_iff_dvd' hpn).mp hh

/-- The two equivalent real expressions for the nth power of a
nonnegative square root, including the inner power under the square root.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_sqrt_power (x : ℝ) (hx : 0≤x) (n : ℕ) :
    (Real.sqrt x)^n=x^((n:ℝ)/2) ∧ Real.sqrt (x^n)=x^((n:ℝ)/2) := by
  constructor
  · calc
      (Real.sqrt x)^n = x^((1/2:ℝ)*(n:ℝ)) := by
        rw [Real.sqrt_eq_rpow,Real.rpow_mul_natCast hx]
      _ = x^((n:ℝ)/2) := by rw [show (1/2:ℝ)*(n:ℝ)=(n:ℝ)/2 by ring]
  · calc
      Real.sqrt (x^n) = x^((n:ℝ)*(1/2:ℝ)) := by
        rw [Real.sqrt_eq_rpow,Real.rpow_natCast_mul hx]
      _ = x^((n:ℝ)/2) := by rw [show (n:ℝ)*(1/2:ℝ)=(n:ℝ)/2 by ring]

/-- The actual six genuine reciprocal roots over any finite field obey
the nth power-sum triangle inequality, with no lifting assumption.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_power_sum_bound {K : Type*} [Field K] [Fintype K]
    (hq : 4∣Nat.card K-1) (t : K) (ht : t≠0) (n : ℕ) :
    ‖∑ c ∈ quarticFermatIndices K, (quarticFermatAlpha t c.1 c.2)^n‖ ≤
      6*(Real.sqrt (Fintype.card K))^n := by
  classical
  calc
    _ ≤ ∑ c ∈ quarticFermatIndices K, ‖(quarticFermatAlpha t c.1 c.2)^n‖ :=
      norm_sum_le _ _
    _ = ∑ _c ∈ quarticFermatIndices K, (Real.sqrt (Fintype.card K))^n := by
      apply Finset.sum_congr rfl
      intro c hc
      obtain ⟨_,_,hχ,hη,hprod⟩ := (quarticFermat_indices_mem c.1 c.2).mp hc
      rw [Complex.norm_pow,quarticFermat_alpha_norm t ht c.1 c.2 hχ hη hprod]
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,quarticFermat_indices_card hq]
      norm_num

/-- The genuine quartic homogeneous scalar quotient point count over
each finite field is within six square roots of q+1, using its own
local character sum and the exact modulus of each local reciprocal
root. This is not a claim identifying it with base-field power sums.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_deviation {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : 4∣Nat.card K-1) (t : K) (ht : t≠0) :
    |(quarticFermatProjectiveCard K t:ℝ)-((Fintype.card K:ℝ)+1)| ≤
      6*Real.sqrt (Fintype.card K) := by
  classical
  have hdiff : (quarticFermatProjectiveCard K t:ℂ)-((Fintype.card K:ℂ)+1) =
      -(∑ c ∈ quarticFermatIndices K,quarticFermatAlpha t c.1 c.2) := by
    rw [quarticFermat_projective_formula hq t ht]
    ring
  rw [←Real.norm_eq_abs,←Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_add,
    Complex.ofReal_natCast,Complex.ofReal_natCast,Complex.ofReal_one,hdiff,norm_neg]
  simpa only [pow_one] using quarticFermat_power_sum_bound hq t ht 1

/-- The actual projective quotient cardinality on the original curve
over the canonical Galois field, with the base value mapped into that
field. Positive extension degrees are used in the next theorem.
Math Workspace anchor: h-8e049a3100d792d1 -/
noncomputable def quarticFermatExtensionPoints (p n : ℕ) [Fact (Nat.Prime p)]
    (t : ZMod p) : ℕ :=
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  quarticFermatProjectiveCard (GaloisField p n) (algebraMap (ZMod p) (GaloisField p n) t)

/-- All actual positive-degree extensions satisfy the requested true
deviation bound, with no extra assumption about lifting character sums.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_extension_bound (p n : ℕ) [Fact (Nat.Prime p)]
    (hp : 4∣p-1) (hn : n≠0) (t : ZMod p) (ht : t≠0) :
    |(quarticFermatExtensionPoints p n t:ℝ)-((p:ℝ)^n+1)| ≤
      6*(p:ℝ)^((n:ℝ)/2) := by
  letI : Fintype (GaloisField p n) := Fintype.ofFinite _
  letI : DecidableEq (GaloisField p n) := Classical.decEq _
  have hq := quarticFermat_extension_divisibility p n hp hn
  have ht' : algebraMap (ZMod p) (GaloisField p n) t≠0 :=
    fun h => ht ((algebraMap (ZMod p) (GaloisField p n)).injective (h.trans (map_zero _).symm))
  have hc : Fintype.card (GaloisField p n)=p^n := by
    rw [←Nat.card_eq_fintype_card,GaloisField.card p n hn]
  have hs := (quarticFermat_sqrt_power (p:ℝ) (Nat.cast_nonneg p) n).2
  have h := quarticFermat_deviation hq _ ht'
  rw [hc,Nat.cast_pow,hs] at h
  exact h

/-- The actual six base reciprocal roots have the power-sum bound in
the original paired answer independently of the local point-count proof.
This statement does not assert any unproved extension lifting relation.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_base_power_bound (p n : ℕ) [Fact (Nat.Prime p)]
    (hp : 4∣p-1) (t : ZMod p) (ht : t≠0) :
    ‖∑ c ∈ quarticFermatIndices (ZMod p), (quarticFermatAlpha t c.1 c.2)^n‖ ≤
      6*(p:ℝ)^((n:ℝ)/2) := by
  have hq : 4∣Nat.card (ZMod p)-1 := by
    rw [Nat.card_eq_fintype_card,ZMod.card]
    exact hp
  have h := quarticFermat_power_sum_bound hq t ht n
  rw [ZMod.card,(quarticFermat_sqrt_power (p:ℝ) (Nat.cast_nonneg p) n).1] at h
  exact h

/-- Complete original Exercise42.5: the true native index has six
elements and no fixed point under simultaneous inversion, and the
actual numerator factors into three genuine paired quadratics, has
degree six and leading coefficient p³. Both the base power-sum
inequality and the actual all-extension point-count deviation hold.
The latter follows directly from the local counts and triangle
inequality, rather than the unformalized general lifting theorem.
Math Workspace anchor: h-8e049a3100d792d1 -/
theorem quarticFermat_ex42_5 (p : ℕ) [Fact (Nat.Prime p)]
    (hp : 4∣p-1) (t : ZMod p) (ht : t≠0) :
    (quarticFermatIndices (ZMod p)).card=6 ∧
    (quarticFermatNumerator t).natDegree=6 ∧
    (quarticFermatNumerator t).leadingCoeff=(p:ℂ)^3 ∧
    (∀ c∈quarticFermatIndices (ZMod p),(c.1⁻¹,c.2⁻¹)≠c) ∧
    (∃ χ : MulChar (ZMod p) ℂ, orderOf χ=4 ∧
      quarticFermatNumerator t =
        quarticFermatPair t χ χ * quarticFermatPair t χ (χ^2) * quarticFermatPair t (χ^2) χ) ∧
    (∀ n : ℕ, ‖∑ c ∈ quarticFermatIndices (ZMod p), (quarticFermatAlpha t c.1 c.2)^n‖ ≤
      6*(p:ℝ)^((n:ℝ)/2)) ∧
    (∀ n : ℕ, n≠0 → |(quarticFermatExtensionPoints p n t:ℝ)-((p:ℝ)^n+1)| ≤
      6*(p:ℝ)^((n:ℝ)/2)) := by
  have hq : 4∣Nat.card (ZMod p)-1 := by
    rw [Nat.card_eq_fintype_card,ZMod.card]
    exact hp
  obtain ⟨hd,hc⟩ := quarticFermat_base_numerator_degree p hp t ht
  obtain ⟨χ,hχ⟩ := quarticFermat_char_exists (ZMod p) hq
  exact ⟨quarticFermat_indices_card hq,hd,hc,
    fun c hm => quarticFermat_indices_no_fixed hq c hm,
    ⟨χ,hχ,quarticFermat_pair_factorization t χ hχ⟩,
    fun n => quarticFermat_base_power_bound p n hp t ht,
    fun n hn => quarticFermat_extension_bound p n hp hn t ht⟩

#check quarticFermat_extension_divisibility
#print axioms quarticFermat_extension_divisibility
#check quarticFermat_sqrt_power
#print axioms quarticFermat_sqrt_power
#check quarticFermat_power_sum_bound
#print axioms quarticFermat_power_sum_bound
#check quarticFermat_deviation
#print axioms quarticFermat_deviation
#check quarticFermatExtensionPoints
#print axioms quarticFermatExtensionPoints
#check quarticFermat_extension_bound
#print axioms quarticFermat_extension_bound
#check quarticFermat_base_power_bound
#print axioms quarticFermat_base_power_bound
#check quarticFermat_ex42_5
#print axioms quarticFermat_ex42_5

end MathLibrary.ClassicalNumberTheory
