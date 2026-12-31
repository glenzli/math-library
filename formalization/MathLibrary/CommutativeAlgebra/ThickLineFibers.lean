import MathLibrary.CommutativeAlgebra.IntegralFibers
import MathLibrary.CommutativeAlgebra.IntegralKrullDimension
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Polynomial
import Mathlib.RingTheory.Polynomial.Quotient

namespace MathLibrary.CommutativeAlgebra.ThickLineFibers

open Polynomial
open scoped TensorProduct

variable (k : Type*) [Field k]

/-- The base `k[t][s]`, with the outer variable representing `s`. -/
abbrev Plane := Polynomial (Polynomial k)

/-- The target `k[t][z]/(z²)`. -/
abbrev ThickLine := AdjoinRoot ((X : Polynomial (Polynomial k)) ^ 2)

private noncomputable def eval_s : Plane k →+* Polynomial k := Polynomial.evalRingHom 0

private theorem eval_s_surjective : Function.Surjective (eval_s k) :=
  fun f => ⟨C f, by simp [eval_s]⟩

private theorem eval_s_ker : RingHom.ker (eval_s k) = Ideal.span {(X : Plane k)} := by
  simpa [eval_s] using Polynomial.ker_evalRingHom (0 : Polynomial k)

/-- The map fixing `t` and sending `s` to zero. -/
noncomputable def base_map : Plane k →+* ThickLine k :=
  (algebraMap (Polynomial k) (ThickLine k)).comp (eval_s k)

/-- The source algebra structure associated with the map in the exercise. -/
@[implicit_reducible]
noncomputable def plane_algebra : Algebra (Plane k) (ThickLine k) :=
  (base_map k).toAlgebra

attribute [local instance 2000] plane_algebra Algebra.toSMul Algebra.toModule

private theorem plane_algebra_map : algebraMap (Plane k) (ThickLine k) = base_map k := rfl

private noncomputable def eval_z : ThickLine k →ₐ[Polynomial k] Polynomial k :=
  AdjoinRoot.liftAlgHom _ (AlgHom.id (Polynomial k) (Polynomial k)) 0 (by simp)

private noncomputable def basis_over_t : Module.Basis (Fin 2) (Polynomial k) (ThickLine k) :=
  (AdjoinRoot.powerBasis' ((monic_X : (X : Polynomial (Polynomial k)).Monic).pow 2)).basis.reindex
    (finCongr (by simp))

private theorem basis_over_t_eq (i : Fin 2) :
    basis_over_t k i = AdjoinRoot.root ((X : Polynomial (Polynomial k)) ^ 2) ^ (i : ℕ) := by
  rw [basis_over_t, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

/-- Math Workspace anchor: h-a1016b597c0cdf8e
The actual map is finite with generators `1,z`, has kernel `(s)`, and its target has dimension one. -/
theorem map_finite_kernel_dimension :
    (base_map k).Finite ∧ RingHom.ker (base_map k) = Ideal.span {(X : Plane k)} ∧
      ringKrullDim (ThickLine k) = 1 ∧
      Submodule.span (Plane k) ({1, AdjoinRoot.root ((X : Polynomial (Polynomial k)) ^ 2)} :
        Set (ThickLine k)) = ⊤ := by
  classical
  let z : ThickLine k := AdjoinRoot.root ((X : Polynomial (Polynomial k)) ^ 2)
  let S : Submodule (Plane k) (ThickLine k) := Submodule.span (Plane k) {1, z}
  have hspan : S = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun x => ?_
    have hmul (a : Polynomial k) (y : ThickLine k) (hy : y ∈ S) : a • y ∈ S := by
      have heq : a • y = (C a : Plane k) • y := by
        simp [Algebra.smul_def, plane_algebra_map, base_map, eval_s]
      rw [heq]
      exact S.smul_mem _ hy
    have hx := (basis_over_t k).sum_repr x
    rw [Fin.sum_univ_two] at hx
    rw [← hx]
    exact S.add_mem (hmul _ _ (by simpa [basis_over_t_eq] using
      (Submodule.subset_span (by simp) : (1 : ThickLine k) ∈ S)))
      (hmul _ _ (by simpa [basis_over_t_eq, z] using
        (Submodule.subset_span (by simp) : z ∈ S)))
  have hfinite : (base_map k).Finite := by
    change Module.Finite (Plane k) (ThickLine k)
    exact .of_fg_top ⟨({1, z} : Finset (ThickLine k)), by simpa [S] using hspan⟩
  have hinj : Function.Injective (algebraMap (Polynomial k) (ThickLine k)) :=
    Function.LeftInverse.injective (eval_z k).commutes
  have hker : RingHom.ker (base_map k) = Ideal.span {(X : Plane k)} :=
    (RingHom.ker_comp_of_injective (eval_s k) hinj).trans (eval_s_ker k)
  letI : Module.Finite (Polynomial k) (ThickLine k) := Module.Finite.of_basis (basis_over_t k)
  have hdim := MathLibrary.CommutativeAlgebra.IntegralKrullDimension.krull_dim_eq_of_integral_injective
    (algebraMap (Polynomial k) (ThickLine k)) (algebraMap_isIntegral_iff.mpr inferInstance) hinj
  rw [IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField k)] at hdim
  exact ⟨hfinite, hker, hdim, hspan⟩

/-- The prime `(s)`. -/
noncomputable def s_prime : PrimeSpectrum (Plane k) :=
  ⟨RingHom.ker (eval_s k), RingHom.ker_isPrime (eval_s k)⟩

private noncomputable def eval_origin : Plane k →+* k :=
  (Polynomial.evalRingHom 0).comp (eval_s k)

private theorem eval_origin_surjective : Function.Surjective (eval_origin k) := by
  have h : Function.Surjective (Polynomial.evalRingHom (0 : k)) := fun a => ⟨C a, by simp⟩
  exact h.comp (eval_s_surjective k)

/-- The prime `(s,t)`. -/
noncomputable def origin_prime : PrimeSpectrum (Plane k) :=
  ⟨RingHom.ker (eval_origin k), RingHom.ker_isPrime (eval_origin k)⟩

/-- Math Workspace anchor: h-a1016b597c0cdf8e
The named points have the indicated defining ideals. -/
theorem named_primes :
    (s_prime k).asIdeal = Ideal.span {(X : Plane k)} ∧
      (origin_prime k).asIdeal = Ideal.span {(X : Plane k), C (X : Polynomial k)} := by
  refine ⟨eval_s_ker k, ?_⟩
  let J : Ideal (Plane k) := Ideal.span {C (X : Polynomial k)}
  have hJ : J.map (eval_s k) = Ideal.span {(X : Polynomial k)} := by
    dsimp only [J]
    rw [Ideal.map_span, Set.image_singleton]
    simp [eval_s]
  change RingHom.ker ((Polynomial.evalRingHom (0 : k)).comp (eval_s k)) = _
  rw [← RingHom.comap_ker, Polynomial.ker_evalRingHom]
  have hzero : (Ideal.span {(X : Polynomial k) - C (0 : k)} : Ideal (Polynomial k)) =
      Ideal.span {(X : Polynomial k)} := by simp
  rw [hzero, ← hJ, Ideal.comap_map_of_surjective _ (eval_s_surjective k),
    ← RingHom.ker_eq_comap_bot, eval_s_ker]
  change Ideal.span {C (X : Polynomial k)} ⊔ Ideal.span {(X : Plane k)} = _
  rw [sup_comm, ← Ideal.span_insert]

private noncomputable def presentation : Polynomial (Plane k) →ₐ[Plane k] ThickLine k where
  __ := (AdjoinRoot.mk ((X : Polynomial (Polynomial k)) ^ 2)).comp
    (Polynomial.mapRingHom (eval_s k))
  commutes' a := by
    change AdjoinRoot.mk ((X : Polynomial (Polynomial k)) ^ 2) ((C a).map (eval_s k)) =
      algebraMap (Plane k) (ThickLine k) a
    rw [map_C, plane_algebra_map]
    rfl

private theorem presentation_surjective : Function.Surjective (presentation k) :=
  (show Function.Surjective (AdjoinRoot.mk ((X : Polynomial (Polynomial k)) ^ 2)) from
    Ideal.Quotient.mk_surjective).comp
      (Polynomial.map_surjective (eval_s k) (eval_s_surjective k))

private theorem presentation_ker :
    RingHom.ker (presentation k).toRingHom = Ideal.span {(X : Polynomial (Plane k)) ^ 2, C (X : Plane k)} := by
  let f := Polynomial.mapRingHom (eval_s k)
  let J : Ideal (Polynomial (Plane k)) := Ideal.span {X ^ 2}
  have hsurj : Function.Surjective f := Polynomial.map_surjective _ (eval_s_surjective k)
  have hJ : J.map f = Ideal.span {(X : Polynomial (Polynomial k)) ^ 2} := by
    dsimp only [J, f]
    rw [Ideal.map_span, Set.image_singleton]
    simp
  change RingHom.ker ((AdjoinRoot.mk ((X : Polynomial (Polynomial k)) ^ 2)).comp f) = _
  rw [← RingHom.comap_ker]
  change (RingHom.ker (Ideal.Quotient.mk (Ideal.span {(X : Polynomial (Polynomial k)) ^ 2}))).comap f = _
  rw [Ideal.mk_ker, ← hJ, Ideal.comap_map_of_surjective f hsurj, ← RingHom.ker_eq_comap_bot]
  change J ⊔ RingHom.ker (Polynomial.mapRingHom (eval_s k)) = _
  rw [Polynomial.ker_mapRingHom, eval_s_ker, Ideal.map_span, Set.image_singleton]
  change Ideal.span {X ^ 2} ⊔ Ideal.span {C (X : Plane k)} = _
  rw [sup_comm, ← Ideal.span_insert, Set.pair_comm]

private noncomputable def over_residue_field (p : PrimeSpectrum (Plane k)) :
    p.asIdeal.Fiber (ThickLine k) ≃ₐ[p.asIdeal.ResidueField]
      (Polynomial p.asIdeal.ResidueField ⧸ Ideal.span
        {(X : Polynomial p.asIdeal.ResidueField) ^ 2, C (algebraMap (Plane k) p.asIdeal.ResidueField X)}) := by
  have hmap :
      (RingHom.ker (presentation k).toRingHom).map (Polynomial.mapRingHom (algebraMap _ _)) =
        Ideal.span {(X : Polynomial p.asIdeal.ResidueField) ^ 2,
          C (algebraMap (Plane k) p.asIdeal.ResidueField X)} := by
    rw [presentation_ker, Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
    simp
  exact (Polynomial.fiberEquivQuotient (presentation k) (presentation_surjective k) p.asIdeal).trans
    (Ideal.quotientEquivAlgOfEq _ hmap)

private theorem over_residue_field_z (p : PrimeSpectrum (Plane k)) :
    over_residue_field k p
        ((1 : p.asIdeal.ResidueField) ⊗ₜ[Plane k] AdjoinRoot.root ((X : Polynomial (Polynomial k)) ^ 2)) =
      Ideal.Quotient.mk _ X := by
  have hx : presentation k X = (AdjoinRoot.root ((X : Polynomial (Polynomial k)) ^ 2) : ThickLine k) := by
    change AdjoinRoot.mk _ ((X : Polynomial (Plane k)).map (eval_s k)) = _
    rw [map_X, AdjoinRoot.mk_X]
  rw [← hx]
  unfold over_residue_field
  rw [AlgEquiv.trans_apply, Polynomial.fiberEquivQuotient_tmul]
  simp only [C_1, one_mul, map_X]
  exact Ideal.quotientEquivAlgOfEq_mk _ _ _

/-- Math Workspace anchor: h-a1016b597c0cdf8e
At the zero prime `s` becomes a unit while vanishing in the target, so the fibre is the zero ring. -/
theorem zero_prime_fibre :
    Subsingleton ((⊥ : PrimeSpectrum (Plane k)).asIdeal.Fiber (ThickLine k)) ∧
    IsEmpty (PrimeSpectrum ((⊥ : PrimeSpectrum (Plane k)).asIdeal.Fiber (ThickLine k))) ∧
    Nat.card (PrimeSpectrum ((⊥ : PrimeSpectrum (Plane k)).asIdeal.Fiber (ThickLine k))) = 0 := by
  let p : PrimeSpectrum (Plane k) := ⊥
  let x := algebraMap (Plane k) p.asIdeal.ResidueField X
  let I : Ideal (Polynomial p.asIdeal.ResidueField) := Ideal.span {X ^ 2, C x}
  have hx : x ≠ 0 := fun hx => X_ne_zero (Ideal.mem_bot.mp (Ideal.algebraMap_residueField_eq_zero.mp hx))
  have hI : I = ⊤ := I.eq_top_of_isUnit_mem (Ideal.subset_span (by simp)) ((hx.isUnit).map C)
  letI : Subsingleton (Polynomial p.asIdeal.ResidueField ⧸ I) := Ideal.Quotient.subsingleton_iff.mpr hI
  let e : p.asIdeal.Fiber (ThickLine k) ≃ (Polynomial p.asIdeal.ResidueField ⧸ I) :=
    (over_residue_field k p).toEquiv
  letI : Subsingleton (p.asIdeal.Fiber (ThickLine k)) := e.injective.subsingleton
  exact ⟨inferInstance, inferInstance, Nat.card_of_isEmpty⟩

private noncomputable def thick_fibre_equiv (p : PrimeSpectrum (Plane k)) (hs : (X : Plane k) ∈ p.asIdeal) :
    p.asIdeal.Fiber (ThickLine k) ≃ₐ[p.asIdeal.ResidueField]
      AdjoinRoot ((X : Polynomial p.asIdeal.ResidueField) ^ 2) := by
  let x := algebraMap (Plane k) p.asIdeal.ResidueField X
  have hx : x = 0 := Ideal.algebraMap_residueField_eq_zero.mpr hs
  have hI : Ideal.span {(X : Polynomial p.asIdeal.ResidueField) ^ 2, C x} = Ideal.span {X ^ 2} := by
    rw [hx, C_0, Ideal.span_pair_zero]
  exact (over_residue_field k p).trans (Ideal.quotientEquivAlgOfEq _ hI)

private theorem thick_fibre_equiv_z (p : PrimeSpectrum (Plane k)) (hs : (X : Plane k) ∈ p.asIdeal) :
    thick_fibre_equiv k p hs
        ((1 : p.asIdeal.ResidueField) ⊗ₜ[Plane k] AdjoinRoot.root ((X : Polynomial (Polynomial k)) ^ 2)) =
      AdjoinRoot.root ((X : Polynomial p.asIdeal.ResidueField) ^ 2) := by
  unfold thick_fibre_equiv
  rw [AlgEquiv.trans_apply, over_residue_field_z]
  exact Ideal.quotientEquivAlgOfEq_mk _ _ _

private theorem one_point_of_truncation (K : Type*) [Field K] :
    Finite (PrimeSpectrum (AdjoinRoot ((X : Polynomial K) ^ 2))) ∧
      Nat.card (PrimeSpectrum (AdjoinRoot ((X : Polynomial K) ^ 2))) = 1 := by
  let J : Ideal (Polynomial K) := Ideal.span {X}
  letI : J.IsMaximal := by
    simpa [J] using (PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C (0 : K)))
  let I : Ideal (Polynomial K) := Ideal.span {X ^ 2}
  let p : PrimeSpectrum (Polynomial K) := ⟨J, inferInstance⟩
  have hz : PrimeSpectrum.zeroLocus (I : Set (Polynomial K)) = {p} := by
    have hIJ : I = J ^ 2 := by
      dsimp only [I, J]
      rw [Ideal.span_singleton_pow]
    rw [hIJ, PrimeSpectrum.zeroLocus_pow J (n := 2) (by decide)]
    exact PrimeSpectrum.zeroLocus_eq_singleton J
  let points := (Ideal.primeSpectrumQuotientOrderIsoZeroLocus I).toEquiv.trans (Equiv.setCongr hz)
  exact ⟨Finite.of_equiv _ points.symm, by simpa using Nat.card_congr points⟩

/-- Math Workspace anchor: h-a1016b597c0cdf8e
A fibre over a prime containing `s` has one point, with its nonzero square-zero coordinate `z`. -/
theorem thick_fibre (p : PrimeSpectrum (Plane k)) (hs : (X : Plane k) ∈ p.asIdeal) :
    Finite (PrimeSpectrum (p.asIdeal.Fiber (ThickLine k))) ∧
    Nat.card (PrimeSpectrum (p.asIdeal.Fiber (ThickLine k))) = 1 ∧
    (let z : p.asIdeal.Fiber (ThickLine k) :=
       (1 : p.asIdeal.ResidueField) ⊗ₜ[Plane k] AdjoinRoot.root ((X : Polynomial (Polynomial k)) ^ 2)
     z ≠ 0 ∧ z ^ 2 = 0) := by
  let e := thick_fibre_equiv k p hs
  obtain ⟨hf, hc⟩ := one_point_of_truncation p.asIdeal.ResidueField
  let points := (PrimeSpectrum.homeomorphOfRingEquiv e.toRingEquiv).toEquiv
  refine ⟨Finite.of_equiv _ points.symm, (Nat.card_congr points).trans hc, ?_, ?_⟩
  · intro hz
    have h := congrArg e hz
    rw [thick_fibre_equiv_z, map_zero] at h
    exact (MathLibrary.CommutativeAlgebra.IntegralFibers.truncated_root_nilpotent
      p.asIdeal.ResidueField (m := 2) (by decide)).2 h
  · apply e.injective
    rw [map_pow, map_zero, thick_fibre_equiv_z, AdjoinRoot.root, ← map_pow]
    exact AdjoinRoot.mk_self

private theorem mem_s_prime : (X : Plane k) ∈ (s_prime k).asIdeal :=
  (named_primes k).1.symm ▸ Ideal.subset_span (Set.mem_singleton _)

private theorem mem_origin_prime : (X : Plane k) ∈ (origin_prime k).asIdeal :=
  (named_primes k).2.symm ▸ Ideal.subset_span (Set.mem_insert _ _)

/-- Math Workspace anchor: h-a1016b597c0cdf8e
At `(s)` the actual fibre algebra is `k(t)[z]/(z²)`. -/
noncomputable def s_prime_fibre :
    (s_prime k).asIdeal.Fiber (ThickLine k) ≃+* AdjoinRoot ((X : Polynomial (RatFunc k)) ^ 2) := by
  let e := thick_fibre_equiv k (s_prime k) (mem_s_prime k)
  let q : (Plane k ⧸ (s_prime k).asIdeal) ≃+* Polynomial k :=
    RingHom.quotientKerEquivOfSurjective (eval_s_surjective k)
  let h : (s_prime k).asIdeal.ResidueField ≃+* RatFunc k :=
    IsFractionRing.ringEquivOfRingEquiv (K := (s_prime k).asIdeal.ResidueField) (L := RatFunc k) q
  exact e.toRingEquiv.trans (AdjoinRoot.mapRingEquiv h _ _ (.of_eq (by simp)))

/-- Math Workspace anchor: h-a1016b597c0cdf8e
At `(s,t)` the actual fibre algebra is `k[z]/(z²)`. -/
noncomputable def origin_fibre :
    (origin_prime k).asIdeal.Fiber (ThickLine k) ≃+* AdjoinRoot ((X : Polynomial k) ^ 2) := by
  let p := (origin_prime k).asIdeal
  letI : p.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (eval_origin_surjective k)
  let e := thick_fibre_equiv k (origin_prime k) (mem_origin_prime k)
  let h : p.ResidueField ≃+* k :=
    (RingEquiv.ofBijective (algebraMap (Plane k ⧸ p) p.ResidueField)
      p.bijective_algebraMap_quotient_residueField).symm.trans
      (RingHom.quotientKerEquivOfSurjective (eval_origin_surjective k))
  exact e.toRingEquiv.trans (AdjoinRoot.mapRingEquiv h _ _ (.of_eq (by simp)))


/-- Math Workspace anchor: h-a1016b597c0cdf8e
The closed fibre is also the quotient of the target by its copy of `t`. -/
noncomputable def origin_fibre_quotient :
    (origin_prime k).asIdeal.Fiber (ThickLine k) ≃+*
      (ThickLine k ⧸ Ideal.span {algebraMap (Polynomial k) (ThickLine k) X}) := by
  let I : Ideal (Polynomial k) := Ideal.span {X}
  let g := (X : Polynomial (Polynomial k)) ^ 2
  have hI : Ideal.span {algebraMap (Polynomial k) (ThickLine k) X} = Ideal.map (AdjoinRoot.of g) I := by
    dsimp only [I]
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let ev : (Polynomial k ⧸ I) ≃+* k :=
    (Ideal.quotEquivOfEq (show I = Ideal.span {X - C (0 : k)} by simp [I])).trans
      (Polynomial.quotientSpanXSubCAlgEquiv (0 : k)).toRingEquiv
  let change_rel := AdjoinRoot.mapRingEquiv ev (g.map (Ideal.Quotient.mk I))
    ((X : Polynomial k) ^ 2) (.of_eq (by simp [g]))
  let reduction : (ThickLine k ⧸ Ideal.map (AdjoinRoot.of g) I) ≃+*
      AdjoinRoot (g.map (Ideal.Quotient.mk I)) := AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot I g
  let e := (Ideal.quotEquivOfEq hI).trans (reduction.trans change_rel)
  exact (origin_fibre k).trans e.symm

end MathLibrary.CommutativeAlgebra.ThickLineFibers
