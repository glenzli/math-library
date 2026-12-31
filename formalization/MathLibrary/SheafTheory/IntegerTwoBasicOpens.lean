import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Tactic.Ring

/-! # The augmented Čech sequence for `D(2)` and `D(3)` in `Spec ℤ` -/

namespace MathLibrary.SheafTheory

open CategoryTheory TopologicalSpace

noncomputable section

local notation "R₂" => Localization.Away (2 : ℤ)
local notation "R₃" => Localization.Away (3 : ℤ)
local notation "R₆" => Localization.Away (6 : ℤ)

/-- The two basic opens cover the integer spectrum, and their intersection is `D(6)`.

Math Workspace anchor: h-8b144385afb20065 -/
theorem integerBasicOpen_two_three_cover :
    PrimeSpectrum.basicOpen (2 : ℤ) ⊔ PrimeSpectrum.basicOpen 3 = ⊤ ∧
    PrimeSpectrum.basicOpen (6 : ℤ) = PrimeSpectrum.basicOpen 2 ⊓ PrimeSpectrum.basicOpen 3 := by
  constructor
  · ext p
    change ((2 : ℤ) ∉ p.asIdeal ∨ (3 : ℤ) ∉ p.asIdeal) ↔ True
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    by_cases h₂ : (2 : ℤ) ∈ p.asIdeal
    · right
      intro h₃
      have h₁ : (1 : ℤ) ∈ p.asIdeal := by
        simpa only [show (3 : ℤ) - 2 = 1 by norm_num] using p.asIdeal.sub_mem h₃ h₂
      exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h₁)
    · exact Or.inl h₂
  · simpa only [show (2 : ℤ) * 3 = 6 by norm_num] using PrimeSpectrum.basicOpen_mul (2 : ℤ) 3

/-- A fraction with numerator `r` and denominator `d^n` in `ℤ[1/d]`.

Math Workspace anchor: h-8b144385afb20065 -/
def integerAwayFraction (d r : ℤ) (n : ℕ) : Localization.Away d :=
  IsLocalization.mk' (Localization.Away d) r (⟨d ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers d)

private theorem integerAwayFraction_mul (d r : ℤ) (n : ℕ) :
    integerAwayFraction d r n * algebraMap ℤ (Localization.Away d) d ^ n =
      algebraMap ℤ (Localization.Away d) r := by
  rw [← map_pow]
  exact IsLocalization.mk'_spec _ _ _

/-- When `d` divides six, localization gives the restriction from `D(d)` to `D(6)`.

Math Workspace anchor: h-8b144385afb20065 -/
def integerBasicOpenRestrictSix (d : ℤ) (hd : d ∣ (6 : ℤ)) : Localization.Away d →+* R₆ :=
  IsLocalization.Away.lift d (g := algebraMap ℤ R₆) (IsLocalization.Away.isUnit_of_dvd 6 hd)

private theorem integerBasicOpenRestrictSix_map (d : ℤ) (hd : d ∣ (6 : ℤ)) (r : ℤ) :
    integerBasicOpenRestrictSix d hd (algebraMap ℤ (Localization.Away d) r) = algebraMap ℤ R₆ r :=
  IsLocalization.Away.lift_eq d _ r

private theorem two_dvd_six : (2 : ℤ) ∣ 6 := ⟨3, by norm_num⟩

private theorem three_dvd_six : (3 : ℤ) ∣ 6 := ⟨2, by norm_num⟩

local notation "res₂" => integerBasicOpenRestrictSix 2 two_dvd_six
local notation "res₃" => integerBasicOpenRestrictSix 3 three_dvd_six

private theorem integerBasicOpenRestrictSix_mul (d : ℤ) (hd : d ∣ (6 : ℤ))
    (a : Localization.Away d) (n : ℕ) (r : ℤ)
    (h : a * algebraMap ℤ (Localization.Away d) d ^ n = algebraMap ℤ (Localization.Away d) r) :
    integerBasicOpenRestrictSix d hd a * algebraMap ℤ R₆ d ^ n = algebraMap ℤ R₆ r := by
  simpa only [map_mul, map_pow, integerBasicOpenRestrictSix_map] using
    congrArg (integerBasicOpenRestrictSix d hd) h

/-- The augmentation sends an integer to its two localized images.

Math Workspace anchor: h-8b144385afb20065 -/
def integerBasicOpenCechAugmentation : ℤ →+ R₂ × R₃ :=
  (algebraMap ℤ R₂).toAddMonoidHom.prod (algebraMap ℤ R₃).toAddMonoidHom

/-- The differential is the restriction of the second entry minus that of the first.

Math Workspace anchor: h-8b144385afb20065 -/
def integerBasicOpenCechDifference : (R₂ × R₃) →+ R₆ :=
  (res₃).toAddMonoidHom.comp (AddMonoidHom.snd R₂ R₃) -
    (res₂).toAddMonoidHom.comp (AddMonoidHom.fst R₂ R₃)

/-- The three terms of the augmented Čech complex between its zero endpoints.

Math Workspace anchor: h-8b144385afb20065 -/
def integerBasicOpenCech : ShortComplex AddCommGrpCat.{0} :=
  ShortComplex.mk (AddCommGrpCat.ofHom integerBasicOpenCechAugmentation)
    (AddCommGrpCat.ofHom integerBasicOpenCechDifference) (by
      apply AddCommGrpCat.hom_ext
      apply DFunLike.ext
      intro r
      change res₃ (algebraMap ℤ R₃ r) - res₂ (algebraMap ℤ R₂ r) = 0
      rw [integerBasicOpenRestrictSix_map, integerBasicOpenRestrictSix_map, sub_self])

private theorem integerAway_algebraMap_injective (d : ℤ) (hd : d ≠ 0) :
    Function.Injective (algebraMap ℤ (Localization.Away d)) := by
  intro a b h
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq d h
  exact mul_left_cancel₀ (pow_ne_zero n hd) hn

private theorem integerBasicOpen_bezout (s t : ℕ) : IsCoprime ((2 : ℤ) ^ s) (3 ^ t) :=
  (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩).pow

/-- Two localized sections agreeing in `ℤ[1/6]` are restrictions of a single integer.

Math Workspace anchor: h-8b144385afb20065 -/
theorem integerBasicOpenCech_glue (a : R₂) (b : R₃)
    (h : integerBasicOpenCechDifference (a, b) = 0) :
    ∃ z : ℤ, integerBasicOpenCechAugmentation z = (a, b) := by
  change res₃ b - res₂ a = 0 at h
  have hab := sub_eq_zero.mp h
  obtain ⟨s, r, ha⟩ := IsLocalization.Away.surj (2 : ℤ) a
  obtain ⟨t, w, hb⟩ := IsLocalization.Away.surj (3 : ℤ) b
  have h₂ := integerBasicOpenRestrictSix_mul 2 two_dvd_six a s r ha
  have h₃ := integerBasicOpenRestrictSix_mul 3 three_dvd_six b t w hb
  rw [hab] at h₃
  let A := algebraMap ℤ R₆
  have hcross : r * 3 ^ t = w * 2 ^ s := by
    apply integerAway_algebraMap_injective 6 (by norm_num)
    change A (r * 3 ^ t) = A (w * 2 ^ s)
    calc
      A (r * 3 ^ t) = (res₂ a * A 2 ^ s) * A 3 ^ t := by rw [map_mul, map_pow, h₂]
      _ = (res₂ a * A 3 ^ t) * A 2 ^ s := by ring
      _ = A (w * 2 ^ s) := by rw [h₃, map_mul, map_pow]
  obtain ⟨x, y, hbez⟩ := integerBasicOpen_bezout s t
  have hra : (r * x + w * y) * 2 ^ s = r := by
    calc
      _ = r * (x * 2 ^ s) + y * (w * 2 ^ s) := by ring
      _ = r * (x * 2 ^ s + y * 3 ^ t) := by rw [← hcross]; ring
      _ = r := by rw [hbez, mul_one]
  have hrb : (r * x + w * y) * 3 ^ t = w := by
    calc
      _ = x * (r * 3 ^ t) + w * (y * 3 ^ t) := by ring
      _ = w * (x * 2 ^ s + y * 3 ^ t) := by rw [hcross]; ring
      _ = w := by rw [hbez, mul_one]
  refine ⟨r * x + w * y, Prod.ext ?_ ?_⟩
  · change algebraMap ℤ R₂ (r * x + w * y) = a
    apply (IsLocalization.Away.algebraMap_pow_isUnit (S := R₂) (2 : ℤ) s).mul_left_inj.mp
    rw [ha, ← map_pow, ← map_mul, hra]
  · change algebraMap ℤ R₃ (r * x + w * y) = b
    apply (IsLocalization.Away.algebraMap_pow_isUnit (S := R₃) (3 : ℤ) t).mul_left_inj.mp
    rw [hb, ← map_pow, ← map_mul, hrb]

/-- A Bézout identity gives the specified lift of `r / (2^s * 3^t)`.

Math Workspace anchor: h-8b144385afb20065 -/
theorem integerBasicOpenCech_lift_mixed (c : R₆) (r : ℤ) (s t : ℕ)
    (hc : c * (algebraMap ℤ R₆ 2 ^ s * algebraMap ℤ R₆ 3 ^ t) = algebraMap ℤ R₆ r) :
    ∃ x y : ℤ, x * 2 ^ s + y * 3 ^ t = 1 ∧ integerBasicOpenCechDifference
      (integerAwayFraction 2 (-(r * y)) s, integerAwayFraction 3 (r * x) t) = c := by
  obtain ⟨x, y, hbez⟩ := integerBasicOpen_bezout s t
  refine ⟨x, y, hbez, ?_⟩
  let a := integerAwayFraction 2 (-(r * y)) s
  let b := integerAwayFraction 3 (r * x) t
  let A := algebraMap ℤ R₆
  have ha := integerBasicOpenRestrictSix_mul 2 two_dvd_six a s _ (integerAwayFraction_mul 2 _ s)
  have hb := integerBasicOpenRestrictSix_mul 3 three_dvd_six b t _ (integerAwayFraction_mul 3 _ t)
  have h₂ : IsUnit (A 2 ^ s) := (IsLocalization.Away.isUnit_of_dvd (S := R₆) 6 two_dvd_six).pow s
  have h₃ : IsUnit (A 3 ^ t) := (IsLocalization.Away.isUnit_of_dvd (S := R₆) 6 three_dvd_six).pow t
  change res₃ b - res₂ a = c
  apply (h₂.mul h₃).mul_left_injective
  calc
    _ = (res₃ b * A 3 ^ t) * A 2 ^ s - (res₂ a * A 2 ^ s) * A 3 ^ t := by ring
    _ = A ((r * x) * 2 ^ s - (-(r * y)) * 3 ^ t) := by
      rw [ha, hb, map_sub, map_mul A (r * x) (2 ^ s), map_mul A (-(r * y)) (3 ^ t), map_pow, map_pow]
    _ = A r := by
      congr 1
      calc
        _ = r * (x * 2 ^ s + y * 3 ^ t) := by ring
        _ = r := by rw [hbez, mul_one]
    _ = c * (A 2 ^ s * A 3 ^ t) := hc.symm

/-- The difference map is surjective, using the lift with common denominator `6^n`.

Math Workspace anchor: h-8b144385afb20065 -/
theorem integerBasicOpenCechDifference_surjective : Function.Surjective integerBasicOpenCechDifference := by
  intro c
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj (6 : ℤ) c
  have hc : c * (algebraMap ℤ R₆ 2 ^ n * algebraMap ℤ R₆ 3 ^ n) = algebraMap ℤ R₆ r := by
    rw [← mul_pow, ← map_mul, show (2 : ℤ) * 3 = 6 by norm_num]
    exact hr
  obtain ⟨x, y, _, h⟩ := integerBasicOpenCech_lift_mixed c r n n hc
  exact ⟨(integerAwayFraction 2 (-(r * y)) n, integerAwayFraction 3 (r * x) n), h⟩

/-- The augmented Čech complex for `D(2)` and `D(3)` is short exact.

Math Workspace anchor: h-8b144385afb20065 -/
theorem integerBasicOpenCech_shortExact : integerBasicOpenCech.ShortExact where
  exact := (ShortComplex.ab_exact_iff _).mpr fun (a, b) h => integerBasicOpenCech_glue a b h
  mono_f := (AddCommGrpCat.mono_iff_injective _).mpr fun a b h =>
    integerAway_algebraMap_injective 2 (by norm_num) (congrArg Prod.fst h)
  epi_g := (AddCommGrpCat.epi_iff_surjective _).mpr integerBasicOpenCechDifference_surjective

end

end MathLibrary.SheafTheory
