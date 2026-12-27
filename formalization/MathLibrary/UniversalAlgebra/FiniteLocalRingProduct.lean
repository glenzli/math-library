import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Finite local ring factors with their nilpotent thickness retained

Use the existing Mathlib Artinian Jacobson nilpotence theorem and CRT.
Unlike the decomposition of a reduced Artinian ring into fields, the factors
here are quotients by powers of the actual maximal ideals, so the nilpotent
information is not discarded.
-/

namespace MathLibrary.UniversalAlgebra

open scoped BigOperators
open Function

universe u
variable (R : Type u) [CommRing R]

/-- Math Workspace anchor: h-9acb92024dc26d43 The actual intersection of all maximal ideals equals the Jacobson radical. -/
theorem maximal_intersection_eq_jacobson :
    (⨅ m : MaximalSpectrum R, m.asIdeal) = Ideal.jacobson (⊥ : Ideal R) := by
  rw [Ideal.jacobson_bot, Ring.jacobson_eq_sInf_isMaximal,
    iInf, MaximalSpectrum.range_asIdeal]

/-- Math Workspace anchor: h-9acb92024dc26d43 Distinct maximal ideals have coprime positive powers (in fact any powers). -/
theorem maximal_powers_pairwise_coprime (k : ℕ) :
    Pairwise (IsCoprime on fun m : MaximalSpectrum R => m.asIdeal ^ k) := by
  intro m n hmn
  have h : IsCoprime m.asIdeal n.asIdeal :=
    Ideal.isCoprime_iff_sup_eq.mpr (m.isMaximal.coprime_of_ne n.isMaximal
      (fun eq => hmn (MaximalSpectrum.ext eq)))
  exact h.pow

/-- Math Workspace anchor: h-9acb92024dc26d43 The index set is the finite actual maximal spectrum (and is inhabited
for the nonzero ring), rather than an assumed list of factors. -/
theorem finite_maximal_spectrum_finite [Finite R] : Finite (MaximalSpectrum R) := by
  letI : IsArtinianRing R := isArtinian_of_finite
  infer_instance

/-- Math Workspace anchor: h-9acb92024dc26d43 A nonzero commutative ring has an actual maximal ideal. -/
theorem finite_maximal_spectrum_nonempty [Nontrivial R] : Nonempty (MaximalSpectrum R) := by
  obtain ⟨m, hm, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) bot_ne_top
  exact ⟨⟨m, hm⟩⟩

/-- Math Workspace anchor: h-9acb92024dc26d43 With all actual maximal ideals indexed once, the powers' intersection really
is the same power of the Jacobson ideal, not the radical of that power. -/
theorem maximal_powers_intersection [Finite R] (k : ℕ) :
    (⨅ m : MaximalSpectrum R, m.asIdeal ^ k) = (Ideal.jacobson (⊥ : Ideal R)) ^ k := by
  classical
  letI : IsArtinianRing R := isArtinian_of_finite
  letI : Fintype (MaximalSpectrum R) := Fintype.ofFinite _
  have hp (n : ℕ) :
      (∏ m : MaximalSpectrum R, m.asIdeal ^ n) = ⨅ m : MaximalSpectrum R, m.asIdeal ^ n := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime
      (s := (Finset.univ : Finset (MaximalSpectrum R)))
      (J := fun m => m.asIdeal ^ n)
      (fun _ _ _ _ hmn => maximal_powers_pairwise_coprime R n hmn)
  have h1 : (∏ m : MaximalSpectrum R, m.asIdeal) =
      Ideal.jacobson (⊥ : Ideal R) := by
    simpa [pow_one, maximal_intersection_eq_jacobson R] using hp 1
  rw [← hp k, Finset.prod_pow, h1]

/-- Math Workspace anchor: h-9acb92024dc26d43 The exact positive exponent needed for the thickened CRT quotient exists. -/
theorem finite_jacobson_power_zero [Finite R] :
    ∃ k : ℕ, 0 < k ∧ (Ideal.jacobson (⊥ : Ideal R)) ^ k = ⊥ := by
  letI : IsArtinianRing R := isArtinian_of_finite
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  refine ⟨n+1, Nat.succ_pos _, ?_⟩
  rw [pow_succ, hn, zero_mul]
  rfl

/-- Math Workspace anchor: h-9acb92024dc26d43 A positive power of a proper maximal ideal remains proper. -/
theorem maximal_power_quotient_proper (m : MaximalSpectrum R) {k : ℕ} (hk : 0 < k) :
    (m.asIdeal ^ k : Ideal R) ≠ ⊤ := by
  exact ne_top_of_le_ne_top m.isMaximal.ne_top (Ideal.pow_le_self hk.ne')

/-- Math Workspace anchor: h-9acb92024dc26d43 Every maximal-ideal-power quotient is a nonzero local ring. -/
theorem maximal_power_quotient_local (m : MaximalSpectrum R) {k : ℕ} (hk : 0 < k) :
    IsLocalRing (R ⧸ m.asIdeal ^ k) := by
  letI : Nontrivial (R ⧸ m.asIdeal ^ k) :=
    Ideal.Quotient.nontrivial_iff.mpr (maximal_power_quotient_proper R m hk)
  refine IsLocalRing.of_is_unit_or_is_unit_of_add_one ?_
  intro a b hab
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.Quotient.isUnit_mk_pow_iff_notMem _ hk.ne',
    Ideal.Quotient.isUnit_mk_pow_iff_notMem _ hk.ne']
  by_contra h
  push Not at h
  have hxy : x + y ∈ m.asIdeal := m.asIdeal.add_mem h.1 h.2
  have hz : Ideal.Quotient.mk (m.asIdeal ^ k) (x + y - 1) = 0 := by
    rw [map_sub, map_add, map_one, hab, sub_self]
  have hz' := (Ideal.pow_le_self hk.ne' :
      m.asIdeal ^ k ≤ m.asIdeal) ((Ideal.Quotient.eq_zero_iff_mem).mp hz)
  have hone := m.asIdeal.sub_mem hxy hz'
  rw [sub_sub_cancel] at hone
  exact m.isMaximal.ne_top ((Ideal.eq_top_iff_one _).mpr hone)

/-- Math Workspace anchor: h-9acb92024dc26d43 The quotient's unique maximal ideal is precisely m / m^k. -/
theorem maximal_power_quotient_maximal_ideal (m : MaximalSpectrum R) {k : ℕ} (hk : 0 < k) :
    letI := maximal_power_quotient_local R m hk
    IsLocalRing.maximalIdeal (R ⧸ m.asIdeal ^ k) =
      m.asIdeal.map (Ideal.Quotient.mk (m.asIdeal ^ k)) := by
  letI := maximal_power_quotient_local R m hk
  let f := Ideal.Quotient.mk (m.asIdeal ^ k)
  have hcomap : (IsLocalRing.maximalIdeal (R ⧸ m.asIdeal ^ k)).comap f = m.asIdeal := by
    ext x
    change f x ∈ IsLocalRing.maximalIdeal _ ↔ x ∈ m.asIdeal
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    change ¬ IsUnit (Ideal.Quotient.mk (m.asIdeal ^ k) x) ↔ _
    rw [Ideal.Quotient.isUnit_mk_pow_iff_notMem _ hk.ne', not_not]
  calc
    _ = (Ideal.comap f (IsLocalRing.maximalIdeal (R ⧸ m.asIdeal ^ k))).map f :=
      (Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective _).symm
    _ = _ := congrArg (Ideal.map f) hcomap

/-- Math Workspace anchor: h-9acb92024dc26d43 The actual CRT ring equivalence, retaining all the maximal-power quotients. -/
noncomputable def maximal_power_product_equiv [Finite R] (k : ℕ)
    (hk : (Ideal.jacobson (⊥ : Ideal R)) ^ k = ⊥) :
    R ≃+* ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal ^ k :=
  letI : IsArtinianRing R := isArtinian_of_finite
  (RingEquiv.quotientBot R).symm.trans
    ((Ideal.quotEquivOfEq ((maximal_powers_intersection R k).trans hk).symm).trans
      (Ideal.quotientInfRingEquivPiQuotient (fun m : MaximalSpectrum R => m.asIdeal ^ k)
        (maximal_powers_pairwise_coprime R k)))

/-- Math Workspace anchor: h-9acb92024dc26d43 This equivalence is the canonical system of quotient maps. -/
theorem maximal_power_product_equiv_apply [Finite R] (k : ℕ)
    (hk : (Ideal.jacobson (⊥ : Ideal R)) ^ k = ⊥) (x : R) (m : MaximalSpectrum R) :
    maximal_power_product_equiv R k hk x m = Ideal.Quotient.mk (m.asIdeal ^ k) x := rfl

/-- Math Workspace anchor: h-9acb92024dc26d43 For every finite nonzero commutative ring, the simultaneous local-factor
decomposition uses positive powers of all of its actual maximal ideals. -/
theorem finite_ring_local_product [Finite R] [Nontrivial R] :
    ∃ k : ℕ, 0 < k ∧ (Ideal.jacobson (⊥ : Ideal R)) ^ k = ⊥ ∧
      (∀ m : MaximalSpectrum R, IsLocalRing (R ⧸ m.asIdeal ^ k)) ∧
      Nonempty (R ≃+* ∀ m : MaximalSpectrum R, R ⧸ m.asIdeal ^ k) := by
  obtain ⟨k, hk, hzero⟩ := finite_jacobson_power_zero R
  exact ⟨k, hk, hzero, fun m => maximal_power_quotient_local R m hk,
    ⟨maximal_power_product_equiv R k hzero⟩⟩

end MathLibrary.UniversalAlgebra
