import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Coprime
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.Tactic.Ring

/-! # Stalks of the affine sheaf associated to `ℤ/nℤ` -/

namespace MathLibrary.SheafTheory

open CategoryTheory CategoryTheory.Limits

noncomputable section

/-- The zero prime of the integer spectrum.

Math Workspace anchor: h-a060f0984bbd9313 -/
def integerSpecGenericPoint : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩

/-- The point cut out by a rational prime.

Math Workspace anchor: h-a060f0984bbd9313 -/
def integerSpecPrimePoint {p : ℕ} (hp : p.Prime) : PrimeSpectrum ℤ := by
  letI : Fact p.Prime := ⟨hp⟩
  exact ⟨Ideal.span {(p : ℤ)}, (Int.ideal_span_isMaximal_of_prime p).isPrime⟩

/-- The zero prime is the generic point of the integer spectrum.

Math Workspace anchor: h-a060f0984bbd9313 -/
theorem integerSpecGenericPoint_isGeneric :
    IsGenericPoint integerSpecGenericPoint (Set.univ : Set (PrimeSpectrum ℤ)) := by
  change closure ({integerSpecGenericPoint} : Set (PrimeSpectrum ℤ)) = Set.univ
  rw [PrimeSpectrum.closure_singleton]
  exact PrimeSpectrum.zeroLocus_bot

/-- A point cut out by a rational prime is closed in the integer spectrum.

Math Workspace anchor: h-a060f0984bbd9313 -/
theorem integerSpecPrimePoint_isClosed {p : ℕ} (hp : p.Prime) :
    IsClosed ({integerSpecPrimePoint hp} : Set (PrimeSpectrum ℤ)) := by
  letI : Fact p.Prime := ⟨hp⟩
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (Int.ideal_span_isMaximal_of_prime p)

/-- The stalk of the actual affine module sheaf associated to `ℤ/nℤ`.

Math Workspace anchor: h-a060f0984bbd9313 -/
abbrev integerResidueTildeStalk (n : ℕ) (x : PrimeSpectrum ℤ) :=
  (AlgebraicGeometry.tilde (R := CommRingCat.of ℤ) (ModuleCat.of ℤ (ZMod n))).presheaf.stalk x

private def localizedModuleAddEquiv {R M N : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (S : Submonoid R) (f : M →ₗ[R] N) [IsLocalizedModule S f] : LocalizedModule S M ≃+ N :=
  (IsLocalizedModule.iso S f).toAddEquiv

private def tildeStalkAddEquiv {R : CommRingCat} (M : ModuleCat R) (x : PrimeSpectrum R) :
    (AlgebraicGeometry.tilde M).presheaf.stalk x ≃+ LocalizedModule x.asIdeal.primeCompl M :=
  (localizedModuleAddEquiv x.asIdeal.primeCompl (AlgebraicGeometry.tilde.toStalk M x).hom).symm

/-- The affine module-sheaf stalk is the localization at the point's prime complement.

Math Workspace anchor: h-a060f0984bbd9313 -/
def integerResidueTildeStalkLocalizationIso (n : ℕ) (x : PrimeSpectrum ℤ) :
    integerResidueTildeStalk n x ≃ₗ[ℤ] LocalizedModule x.asIdeal.primeCompl (ZMod n) :=
  (tildeStalkAddEquiv (R := CommRingCat.of ℤ) (ModuleCat.of ℤ (ZMod n)) x).toIntLinearEquiv

private theorem integerResidueStalk_isZero_of_modulus_mem (n : ℕ) (x : PrimeSpectrum ℤ)
    (hn : (n : ℤ) ∈ x.asIdeal.primeCompl) : IsZero (ModuleCat.of ℤ (integerResidueTildeStalk n x)) := by
  let s : x.asIdeal.primeCompl := ⟨(n : ℤ), hn⟩
  have hzero (a : LocalizedModule x.asIdeal.primeCompl (ZMod n)) : a = 0 := by
    refine a.induction_on fun m t => ?_
    rw [← LocalizedModule.zero_mk t]
    refine LocalizedModule.mk_eq.mpr ⟨s, ?_⟩
    change (n : ℤ) • ((t : ℤ) • m) = (n : ℤ) • ((t : ℤ) • 0)
    simp [zsmul_eq_mul]
  let e := integerResidueTildeStalkLocalizationIso n x
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun a b => e.injective ((hzero (e a)).trans (hzero (e b)).symm)⟩

/-- At the generic point the nonzero modulus is inverted, so the stalk vanishes.

Math Workspace anchor: h-a060f0984bbd9313 -/
theorem integerResidueGenericStalk_isZero (n : ℕ) (hn : 2 ≤ n) :
    IsZero (ModuleCat.of ℤ (integerResidueTildeStalk n integerSpecGenericPoint)) := by
  apply integerResidueStalk_isZero_of_modulus_mem n integerSpecGenericPoint
  change (n : ℤ) ∉ (⊥ : Ideal ℤ)
  simpa [Ideal.mem_bot] using (show n ≠ 0 by omega)

private theorem integerPrimeCompl_iff {p : ℕ} (hp : p.Prime) (a : ℤ) :
    a ∈ (integerSpecPrimePoint hp).asIdeal.primeCompl ↔ ¬(p : ℤ) ∣ a := by
  change a ∉ Ideal.span ({(p : ℤ)} : Set ℤ) ↔ _
  rw [Ideal.mem_span_singleton]

private theorem integerPrimeCompl_nat {p n : ℕ} (hp : p.Prime) (hn : ¬p ∣ n) :
    (n : ℤ) ∈ (integerSpecPrimePoint hp).asIdeal.primeCompl := by
  rwa [integerPrimeCompl_iff, Int.natCast_dvd_natCast]

/-- The stalk at the prime `p` is zero if `p` does not divide the modulus.

Math Workspace anchor: h-a060f0984bbd9313 -/
theorem integerResiduePrimeStalk_isZero_of_not_dvd (n : ℕ) {p : ℕ} (hp : p.Prime) (hn : ¬p ∣ n) :
    IsZero (ModuleCat.of ℤ (integerResidueTildeStalk n (integerSpecPrimePoint hp))) :=
  integerResidueStalk_isZero_of_modulus_mem n _ (integerPrimeCompl_nat hp hn)

private theorem integerPrimePower_isUnit {p : ℕ} (hp : p.Prime) (e : ℕ) {a : ℤ}
    (ha : a ∈ (integerSpecPrimePoint hp).asIdeal.primeCompl) : IsUnit (a : ZMod (p ^ e)) := by
  have h : IsCoprime (p : ℤ) a :=
    ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).mpr ((integerPrimeCompl_iff hp a).mp ha)
  exact (ZMod.coe_int_isUnit_iff_isCoprime a (p ^ e)).mpr (by simpa only [Nat.cast_pow] using h.pow_left (m := e))

private abbrev residueReduction {n k : ℕ} (h : k ∣ n) : ZMod n →ₗ[ℤ] ZMod k :=
  (ZMod.castHom h (ZMod k)).toAddMonoidHom.toIntLinearMap

private theorem residueReduction_isLocalized {n p e m : ℕ} (hp : p.Prime) (hn : n = p ^ e * m)
    (hm : ¬p ∣ m) (hd : p ^ e ∣ n) :
    IsLocalizedModule (integerSpecPrimePoint hp).asIdeal.primeCompl (residueReduction hd) where
  map_units s := by
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun z : ZMod (p ^ e) => (s : ℤ) • z)
    simpa only [zsmul_eq_mul] using IsUnit.isUnit_iff_mulLeft_bijective.mp (integerPrimePower_isUnit hp e s.2)
  surj z := by
    obtain ⟨a, ha⟩ := ZMod.castHom_surjective hd z
    exact ⟨(a, 1), by simpa only [one_smul] using ha.symm⟩
  exists_of_eq := by
    intro a b hab
    refine ⟨⟨(m : ℤ), integerPrimeCompl_nat hp hm⟩, ?_⟩
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
    change ZMod.castHom hd (ZMod (p ^ e)) (a : ZMod n) =
      ZMod.castHom hd (ZMod (p ^ e)) (b : ZMod n) at hab
    have h : (a : ZMod (p ^ e)) = (b : ZMod (p ^ e)) := by simpa only [map_intCast] using hab
    have hd' : ((p ^ e : ℕ) : ℤ) ∣ a - b :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub, h, sub_self])
    obtain ⟨k, hk⟩ := hd'
    have hz : (((m : ℤ) * (a - b) : ℤ) : ZMod n) = 0 := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨k, ?_⟩
      rw [hk, hn, Nat.cast_mul]
      ring
    change (m : ℤ) • (a : ZMod n) = (m : ℤ) • (b : ZMod n)
    simpa only [zsmul_eq_mul, Int.cast_mul, Int.cast_sub, mul_sub, sub_eq_zero] using hz

/-- If the modulus is `p^e * m` and `p` does not divide `m`, the stalk is `ℤ/p^eℤ`.

Math Workspace anchor: h-a060f0984bbd9313 -/
def integerResiduePrimeStalkIsoOfFactorization {n p e m : ℕ} (hp : p.Prime)
    (hn : n = p ^ e * m) (hm : ¬p ∣ m) :
    integerResidueTildeStalk n (integerSpecPrimePoint hp) ≃ₗ[ℤ] ZMod (p ^ e) := by
  let d : p ^ e ∣ n := ⟨m, hn⟩
  letI := residueReduction_isLocalized hp hn hm d
  exact ((integerResidueTildeStalkLocalizationIso n (integerSpecPrimePoint hp)).toAddEquiv.trans
    (localizedModuleAddEquiv (integerSpecPrimePoint hp).asIdeal.primeCompl (residueReduction d))).toIntLinearEquiv

/-- The exponent at `p` is the multiplicity of `p` in the modulus.

Math Workspace anchor: h-a060f0984bbd9313 -/
def integerResiduePrimeStalkIso (n : ℕ) (hn : 2 ≤ n) {p : ℕ} (hp : p.Prime) :
    integerResidueTildeStalk n (integerSpecPrimePoint hp) ≃ₗ[ℤ] ZMod (p ^ n.factorization p) :=
  integerResiduePrimeStalkIsoOfFactorization hp (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    (Nat.not_dvd_ordCompl hp (by omega))

/-- The integer local ring at a rational prime.

Math Workspace anchor: h-a060f0984bbd9313 -/
abbrev integerPrimeLocalRing {p : ℕ} (hp : p.Prime) :=
  Localization.AtPrime (integerSpecPrimePoint hp).asIdeal

/-- The principal ideal generated by the indicated prime power in the local integer ring.

Math Workspace anchor: h-a060f0984bbd9313 -/
abbrev integerLocalPrimePowerIdeal {p : ℕ} (hp : p.Prime) (e : ℕ) : Ideal (integerPrimeLocalRing hp) :=
  Ideal.span {(algebraMap ℤ (integerPrimeLocalRing hp) (p : ℤ)) ^ e}

private theorem primePowerSubmonoid_isUnit {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((integerSpecPrimePoint hp).asIdeal.primeCompl.map (Int.castRingHom (ZMod (p ^ e)))) ≤
      IsUnit.submonoid (ZMod (p ^ e)) := by
  rintro _ ⟨a, ha, rfl⟩
  exact integerPrimePower_isUnit hp e ha

private def localPrimePowerReduction {p : ℕ} (hp : p.Prime) (e : ℕ) :
    integerPrimeLocalRing hp →+* ZMod (p ^ e) := by
  let S := (integerSpecPrimePoint hp).asIdeal.primeCompl
  letI : IsLocalization (S.map (Int.castRingHom (ZMod (p ^ e)))) (ZMod (p ^ e)) :=
    IsLocalization.self (primePowerSubmonoid_isUnit hp e)
  exact IsLocalization.map (ZMod (p ^ e)) (Int.castRingHom (ZMod (p ^ e))) S.le_comap_map

private theorem localPrimePowerReduction_ker {p : ℕ} (hp : p.Prime) (e : ℕ) :
    RingHom.ker (localPrimePowerReduction hp e) = integerLocalPrimePowerIdeal hp e := by
  let S := (integerSpecPrimePoint hp).asIdeal.primeCompl
  letI : IsLocalization (S.map (Int.castRingHom (ZMod (p ^ e)))) (ZMod (p ^ e)) :=
    IsLocalization.self (primePowerSubmonoid_isUnit hp e)
  change RingHom.ker (IsLocalization.map (ZMod (p ^ e)) (Int.castRingHom (ZMod (p ^ e)))
    S.le_comap_map : integerPrimeLocalRing hp →+* ZMod (p ^ e)) = integerLocalPrimePowerIdeal hp e
  rw [IsLocalization.ker_map (ZMod (p ^ e)) (Int.castRingHom (ZMod (p ^ e))) rfl,
    ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, Nat.cast_pow, map_pow]

/-- Reducing the local integers modulo `p^e` gives the usual integer residue ring.

Math Workspace anchor: h-a060f0984bbd9313 -/
def integerLocalPrimePowerQuotientIso {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (integerPrimeLocalRing hp ⧸ integerLocalPrimePowerIdeal hp e) ≃+* ZMod (p ^ e) := by
  have hs : Function.Surjective (localPrimePowerReduction hp e) := by
    intro x
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    exact ⟨algebraMap ℤ (integerPrimeLocalRing hp) a, by simp [localPrimePowerReduction]⟩
  exact (Ideal.quotEquivOfEq (localPrimePowerReduction_ker hp e).symm).trans
    (RingHom.quotientKerEquivOfSurjective hs)

/-- The stalk also has the quotient presentation `ℤ_(p) / p^e ℤ_(p)`.

Math Workspace anchor: h-a060f0984bbd9313 -/
def integerResiduePrimeStalkLocalQuotientIso {n p e m : ℕ} (hp : p.Prime)
    (hn : n = p ^ e * m) (hm : ¬p ∣ m) : integerResidueTildeStalk n (integerSpecPrimePoint hp) ≃ₗ[ℤ]
      (integerPrimeLocalRing hp ⧸ integerLocalPrimePowerIdeal hp e) :=
  (integerResiduePrimeStalkIsoOfFactorization hp hn hm).trans
    (integerLocalPrimePowerQuotientIso hp e).symm.toAddEquiv.toIntLinearEquiv

end

end MathLibrary.SheafTheory
