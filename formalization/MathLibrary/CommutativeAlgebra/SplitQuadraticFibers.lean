import MathLibrary.CommutativeAlgebra.IntegralFibers
import MathLibrary.CommutativeAlgebra.IntegralKrullDimension
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.LocalRing.ResidueField.Polynomial
import Mathlib.RingTheory.Polynomial.Quotient

namespace MathLibrary.CommutativeAlgebra.SplitQuadraticFibers

open Polynomial
open scoped TensorProduct

variable {R : Type*} [CommRing R]

/-- The relation for two sections of an affine line. -/
noncomputable def quadratic (a : R) : Polynomial R := X * (X - C a)

private theorem quadratic_monic (a : R) : (quadratic a).Monic :=
  monic_X.mul (monic_X_sub_C a)

private theorem quadratic_degree [IsDomain R] (a : R) : (quadratic a).natDegree = 2 := by
  rw [quadratic, natDegree_mul X_ne_zero (X_sub_C_ne_zero a), natDegree_X, natDegree_X_sub_C]

private theorem map_quadratic {S : Type*} [CommRing S] (f : R →+* S) (a : R) :
    (quadratic a).map f = quadratic (f a) := by simp [quadratic]

variable (k : Type*) [Field k]

/-- The algebra `k[u][v]/(v(v-u))` over `k[u]`. -/
abbrev Cover := AdjoinRoot (quadratic (X : Polynomial k))

/-- The base point cut out by `u-a`. -/
noncomputable def rational_point (a : k) : PrimeSpectrum (Polynomial k) :=
  ⟨Ideal.span {X - C a}, (PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C a)).isPrime⟩

private noncomputable def over_residue_field (p : PrimeSpectrum (Polynomial k)) :
    p.asIdeal.Fiber (Cover k) ≃ₐ[p.asIdeal.ResidueField]
      AdjoinRoot (quadratic (algebraMap (Polynomial k) p.asIdeal.ResidueField X)) := by
  let f := quadratic (X : Polynomial k)
  have hker : RingHom.ker (AdjoinRoot.mkₐ f).toRingHom = Ideal.span {f} := Ideal.mk_ker
  have hmap :
      (RingHom.ker (AdjoinRoot.mkₐ f).toRingHom).map
          (Polynomial.mapRingHom (algebraMap (Polynomial k) p.asIdeal.ResidueField)) =
        Ideal.span {quadratic (algebraMap (Polynomial k) p.asIdeal.ResidueField X)} := by
    rw [hker, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun g => Ideal.span {g}) (map_quadratic _ _)
  exact (Polynomial.fiberEquivQuotient (AdjoinRoot.mkₐ f)
    Ideal.Quotient.mk_surjective p.asIdeal).trans
    (Ideal.quotientEquivAlgOfEq _ hmap)

private theorem over_residue_field_root (p : PrimeSpectrum (Polynomial k)) :
    over_residue_field k p
        ((1 : p.asIdeal.ResidueField) ⊗ₜ[Polynomial k] AdjoinRoot.root (quadratic (X : Polynomial k))) =
      AdjoinRoot.root (quadratic (algebraMap (Polynomial k) p.asIdeal.ResidueField X)) := by
  change over_residue_field k p ((1 : p.asIdeal.ResidueField) ⊗ₜ[Polynomial k]
    AdjoinRoot.mkₐ (quadratic (X : Polynomial k)) X) = _
  unfold over_residue_field
  rw [AlgEquiv.trans_apply, Polynomial.fiberEquivQuotient_tmul]
  simp only [C_1, one_mul, map_X, AdjoinRoot.root, AdjoinRoot.mk]
  exact Ideal.quotientEquivAlgOfEq_mk _ _ _

private noncomputable def rational_residue_equiv (a : k) :
    (rational_point k a).asIdeal.ResidueField ≃+* k := by
  let p := (rational_point k a).asIdeal
  letI : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C a)
  exact (RingEquiv.ofBijective (algebraMap (Polynomial k ⧸ p) p.ResidueField)
    p.bijective_algebraMap_quotient_residueField).symm.trans
      (Polynomial.quotientSpanXSubCAlgEquiv a).toRingEquiv

private theorem rational_residue_X (a : k) :
    rational_residue_equiv k a (algebraMap (Polynomial k) (rational_point k a).asIdeal.ResidueField X) = a := by
  let p := (rational_point k a).asIdeal
  letI : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C a)
  let e := RingEquiv.ofBijective (algebraMap (Polynomial k ⧸ p) p.ResidueField)
    p.bijective_algebraMap_quotient_residueField
  rw [← Ideal.algebraMap_quotient_residueField_mk]
  change (Polynomial.quotientSpanXSubCAlgEquiv a)
    (e.symm (e (Ideal.Quotient.mk p X))) = a
  rw [RingEquiv.symm_apply_apply]
  exact (Polynomial.quotientSpanXSubCAlgEquiv_mk a X).trans eval_X

/-- Math Workspace anchor: h-d14c4f6175bd4135
The fibre at `(u-a)` has its specific polynomial quotient presentation. -/
noncomputable def rational_fibre (a : k) :
    (rational_point k a).asIdeal.Fiber (Cover k) ≃+* AdjoinRoot (quadratic a) :=
  (over_residue_field k (rational_point k a)).toRingEquiv.trans <|
    AdjoinRoot.mapRingEquiv (rational_residue_equiv k a) _ _ <|
      .of_eq ((map_quadratic _ _).trans (congrArg quadratic (rational_residue_X k a)))

private theorem rational_fibre_root (a : k) :
    rational_fibre k a
        ((1 : (rational_point k a).asIdeal.ResidueField) ⊗ₜ[Polynomial k]
          AdjoinRoot.root (quadratic (X : Polynomial k))) =
      AdjoinRoot.root (quadratic a) := by
  simp [rational_fibre, over_residue_field_root]

variable {k}

/-- Evaluation at the two distinct roots, implemented by the Chinese remainder theorem. -/
noncomputable def split_equiv (a : k) (ha : a ≠ 0) :
    AdjoinRoot (quadratic a) ≃+* k × k := by
  let I : Ideal (Polynomial k) := Ideal.span {X - C 0}
  let J : Ideal (Polynomial k) := Ideal.span {X - C a}
  have hc : IsCoprime I J := (Ideal.isCoprime_span_singleton_iff _ _).2
    (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (by simpa using ha)))
  have hspan : Ideal.span {quadratic a} = I ⊓ J := by
    rw [← Ideal.mul_eq_inf_of_isCoprime hc]
    simp [I, J, quadratic, Ideal.span_singleton_mul_span_singleton]
  exact (Ideal.quotEquivOfEq hspan).trans
    ((Ideal.quotientInfEquivQuotientProd I J hc).trans
      (RingEquiv.prodCongr (Polynomial.quotientSpanXSubCAlgEquiv (0 : k)).toRingEquiv
        (Polynomial.quotientSpanXSubCAlgEquiv a).toRingEquiv))

/-- Math Workspace anchor: h-d14c4f6175bd4135
The product equivalence sends a class to its values at the two roots. -/
theorem split_equiv_mk (a : k) (ha : a ≠ 0) (f : Polynomial k) :
    split_equiv a ha (AdjoinRoot.mk (quadratic a) f) = (f.eval 0, f.eval a) := by
  rfl

private theorem two_points_of_product {K C : Type*} [Field K] [CommRing C]
    (e : C ≃+* K × K) : Finite (PrimeSpectrum C) ∧ Nat.card (PrimeSpectrum C) = 2 ∧ IsReduced C := by
  let points := (PrimeSpectrum.homeomorphOfRingEquiv e).toEquiv.trans
    (PrimeSpectrum.primeSpectrumProdHomeo (R := K) (S := K)).toEquiv
  exact ⟨Finite.of_equiv _ points.symm, by simpa [Nat.card_sum] using Nat.card_congr points,
    isReduced_of_injective e.toRingHom e.injective⟩

variable (k)

/-- Math Workspace anchor: h-d14c4f6175bd4135
Every nonzero rational parameter gives two reduced points. -/
theorem nonzero_rational_fibre (a : k) (ha : a ≠ 0) :
    Nonempty ((rational_point k a).asIdeal.Fiber (Cover k) ≃+* k × k) ∧
      Finite (PrimeSpectrum ((rational_point k a).asIdeal.Fiber (Cover k))) ∧
      Nat.card (PrimeSpectrum ((rational_point k a).asIdeal.Fiber (Cover k))) = 2 ∧
      IsReduced ((rational_point k a).asIdeal.Fiber (Cover k)) := by
  let e := (rational_fibre k a).trans (split_equiv a ha)
  exact ⟨⟨e⟩, two_points_of_product e⟩

private theorem truncated_one_point :
    Finite (PrimeSpectrum (AdjoinRoot ((X : Polynomial k) ^ 2))) ∧
      Nat.card (PrimeSpectrum (AdjoinRoot ((X : Polynomial k) ^ 2))) = 1 := by
  let I : Ideal (Polynomial k) := Ideal.span {X ^ 2}
  let J := (rational_point k 0).asIdeal
  letI : J.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C 0)
  have hIJ : I = J ^ 2 := by simp [I, J, rational_point, Ideal.span_singleton_pow]
  have hzero : PrimeSpectrum.zeroLocus (I : Set (Polynomial k)) = {rational_point k 0} := by
    rw [hIJ, PrimeSpectrum.zeroLocus_pow J (n := 2) (by decide)]
    exact PrimeSpectrum.zeroLocus_eq_singleton J
  let e := (Ideal.primeSpectrumQuotientOrderIsoZeroLocus I).toEquiv.trans (Equiv.setCongr hzero)
  exact ⟨Finite.of_equiv _ e.symm, by simpa using Nat.card_congr e⟩

/-- Math Workspace anchor: h-d14c4f6175bd4135
The zero parameter has one point and a nonzero square-zero fibre coordinate. -/
theorem zero_rational_fibre :
    Nonempty ((rational_point k 0).asIdeal.Fiber (Cover k) ≃+*
      AdjoinRoot ((X : Polynomial k) ^ 2)) ∧
    Finite (PrimeSpectrum ((rational_point k 0).asIdeal.Fiber (Cover k))) ∧
    Nat.card (PrimeSpectrum ((rational_point k 0).asIdeal.Fiber (Cover k))) = 1 ∧
    (let v : (rational_point k 0).asIdeal.Fiber (Cover k) :=
      (1 : (rational_point k 0).asIdeal.ResidueField) ⊗ₜ[Polynomial k]
        AdjoinRoot.root (quadratic (X : Polynomial k))
     v ≠ 0 ∧ v ^ 2 = 0) := by
  let q := quadratic (0 : k)
  let t := (X : Polynomial k) ^ 2
  have hqt : q = t := by simp [q, t, quadratic, pow_two]
  let change_rel := (AdjoinRoot.algEquivOfEq k q t hqt).toRingEquiv
  let e := (rational_fibre k 0).trans change_rel
  have hroot : e ((1 : (rational_point k 0).asIdeal.ResidueField) ⊗ₜ[Polynomial k]
      AdjoinRoot.root (quadratic (X : Polynomial k))) = AdjoinRoot.root t := by
    rw [RingEquiv.trans_apply, rational_fibre_root]
    change AdjoinRoot.algEquivOfEq k q t hqt (AdjoinRoot.root q) = AdjoinRoot.root t
    rw [AdjoinRoot.coe_algEquivOfEq, AdjoinRoot.algHomOfDvd_root]
  obtain ⟨hfinite, hcard⟩ := truncated_one_point k
  let points := (PrimeSpectrum.homeomorphOfRingEquiv e).toEquiv
  refine ⟨⟨e⟩, Finite.of_equiv _ points.symm, (Nat.card_congr points).trans hcard, ?_, ?_⟩
  · intro hz
    have hz' := congrArg e hz
    rw [hroot, map_zero] at hz'
    exact (MathLibrary.CommutativeAlgebra.IntegralFibers.truncated_root_nilpotent k
      (m := 2) (by decide)).2 hz'
  · apply e.injective
    rw [map_pow, map_zero, hroot, AdjoinRoot.root, ← map_pow]
    exact AdjoinRoot.mk_self

private noncomputable def generic_residue_equiv :
    (⊥ : PrimeSpectrum (Polynomial k)).asIdeal.ResidueField ≃+* RatFunc k :=
  IsFractionRing.ringEquivOfRingEquiv (RingEquiv.quotientBot (Polynomial k))

private theorem generic_residue_X :
    generic_residue_equiv k (algebraMap (Polynomial k)
      (⊥ : PrimeSpectrum (Polynomial k)).asIdeal.ResidueField X) = RatFunc.X := by
  have h := IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K := (⊥ : Ideal (Polynomial k)).ResidueField) (L := RatFunc k)
    (RingEquiv.quotientBot (Polynomial k)) (Ideal.Quotient.mk ⊥ (X : Polynomial k))
  exact h.trans RatFunc.algebraMap_X

/-- Math Workspace anchor: h-d14c4f6175bd4135
The generic fibre is the product of two copies of `k(u)`. -/
theorem generic_fibre :
    Nonempty ((⊥ : PrimeSpectrum (Polynomial k)).asIdeal.Fiber (Cover k) ≃+*
      RatFunc k × RatFunc k) ∧
    Finite (PrimeSpectrum ((⊥ : PrimeSpectrum (Polynomial k)).asIdeal.Fiber (Cover k))) ∧
    Nat.card (PrimeSpectrum ((⊥ : PrimeSpectrum (Polynomial k)).asIdeal.Fiber (Cover k))) = 2 ∧
    IsReduced ((⊥ : PrimeSpectrum (Polynomial k)).asIdeal.Fiber (Cover k)) := by
  let p : PrimeSpectrum (Polynomial k) := ⊥
  let coeff_change := AdjoinRoot.mapRingEquiv (generic_residue_equiv k)
    (quadratic (algebraMap (Polynomial k) p.asIdeal.ResidueField X)) (quadratic (RatFunc.X : RatFunc k))
    (.of_eq ((map_quadratic _ _).trans (congrArg quadratic (generic_residue_X k))))
  let e := ((over_residue_field k p).toRingEquiv.trans coeff_change).trans
    (split_equiv (RatFunc.X : RatFunc k) RatFunc.X_ne_zero)
  exact ⟨⟨e⟩, two_points_of_product e⟩

/-- Math Workspace anchor: h-d14c4f6175bd4135
The power basis of the total algebra is indexed by the two powers `1, v`. -/
noncomputable def cover_basis : Module.Basis (Fin 2) (Polynomial k) (Cover k) :=
  (AdjoinRoot.powerBasis' (quadratic_monic (X : Polynomial k))).basis.reindex
    (finCongr (quadratic_degree (X : Polynomial k)))

/-- Math Workspace anchor: h-d14c4f6175bd4135
These basis vectors are the residue classes of the required powers. -/
theorem cover_basis_eq (i : Fin 2) :
    cover_basis k i = AdjoinRoot.root (quadratic (X : Polynomial k)) ^ (i : ℕ) := by
  rw [cover_basis, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  rfl

private noncomputable def at_root_zero : Cover k →ₐ[Polynomial k] Polynomial k :=
  AdjoinRoot.liftAlgHom _ (AlgHom.id (Polynomial k) (Polynomial k)) 0 (by simp [quadratic])

private theorem at_root_zero_surjective : Function.Surjective (at_root_zero k) :=
  fun p => ⟨algebraMap (Polynomial k) (Cover k) p, (at_root_zero k).commutes p⟩

/-- Math Workspace anchor: h-d14c4f6175bd4135
The total algebra is integral over the base, has dimension one, and every fibre has at most two points. -/
theorem cover_dimension_and_bound :
    Function.Injective (algebraMap (Polynomial k) (Cover k)) ∧
    Algebra.IsIntegral (Polynomial k) (Cover k) ∧ ringKrullDim (Cover k) = 1 ∧
    ∀ p : PrimeSpectrum (Polynomial k),
      Finite (p.asIdeal.primesOver (Cover k)) ∧ Nat.card (p.asIdeal.primesOver (Cover k)) ≤ 2 := by
  letI : Module.Finite (Polynomial k) (Cover k) := Module.Finite.of_basis (cover_basis k)
  have hinj : Function.Injective (algebraMap (Polynomial k) (Cover k)) :=
    Function.LeftInverse.injective (at_root_zero k).commutes
  have hint : Algebra.IsIntegral (Polynomial k) (Cover k) := inferInstance
  have hdim := MathLibrary.CommutativeAlgebra.IntegralKrullDimension.krull_dim_eq_of_integral_injective
    (algebraMap (Polynomial k) (Cover k)) (algebraMap_isIntegral_iff.mpr hint) hinj
  rw [IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField k)] at hdim
  exact ⟨hinj, hint, hdim, fun p =>
    MathLibrary.CommutativeAlgebra.IntegralFibers.finite_fiber_card_le _ _ p (cover_basis k)
      (cover_basis k).span_eq⟩

private theorem at_root_zero_ker :
    RingHom.ker (at_root_zero k).toRingHom =
      Ideal.span {AdjoinRoot.root (quadratic (X : Polynomial k))} := by
  let g := quadratic (X : Polynomial k)
  have heval : (at_root_zero k).toRingHom.comp (AdjoinRoot.mk g) = Polynomial.evalRingHom 0 := by
    apply RingHom.ext
    intro f
    change at_root_zero k (AdjoinRoot.mk g f) = f.eval 0
    rw [at_root_zero, AdjoinRoot.liftAlgHom_mk]
    rfl
  have hcomap : (RingHom.ker (at_root_zero k).toRingHom).comap (AdjoinRoot.mk g) =
      Ideal.span {X} := by
    rw [RingHom.comap_ker, heval]
    simpa using Polynomial.ker_evalRingHom (0 : Polynomial k)
  have h := congrArg (Ideal.map (AdjoinRoot.mk g)) hcomap
  have hsurj : Function.Surjective (AdjoinRoot.mk g) := Ideal.Quotient.mk_surjective
  rw [Ideal.map_comap_of_surjective _ hsurj] at h
  rw [Ideal.map_span, Set.image_singleton] at h
  exact h

/-- Math Workspace anchor: h-d14c4f6175bd4135
The prime chain is `(v) ⊊ (u,v)`, with the two indicated contractions. -/
theorem explicit_prime_chain :
    ∃ q₀ q₁ : PrimeSpectrum (Cover k),
      q₀.asIdeal = Ideal.span {AdjoinRoot.root (quadratic (X : Polynomial k))} ∧
      q₁.asIdeal = Ideal.span {algebraMap (Polynomial k) (Cover k) X,
        AdjoinRoot.root (quadratic (X : Polynomial k))} ∧ q₀ < q₁ ∧
      PrimeSpectrum.comap (algebraMap (Polynomial k) (Cover k)) q₀ = ⊥ ∧
      PrimeSpectrum.comap (algebraMap (Polynomial k) (Cover k)) q₁ = rational_point k 0 ∧
      Nonempty ((Cover k ⧸ q₀.asIdeal) ≃+* Polynomial k) ∧
      Nonempty ((Cover k ⧸ q₁.asIdeal) ≃+* k) := by
  let f := (at_root_zero k).toRingHom
  have hsurj : Function.Surjective f := at_root_zero_surjective k
  let p := rational_point k 0
  let q₀ := PrimeSpectrum.comap f (⊥ : PrimeSpectrum (Polynomial k))
  let q₁ := PrimeSpectrum.comap f p
  have hbot : (⊥ : PrimeSpectrum (Polynomial k)) < p := by
    change (⊥ : Ideal (Polynomial k)) < Ideal.span {X - C 0}
    rw [C_0, sub_zero]
    exact bot_lt_iff_ne_bot.mpr fun h => X_ne_zero (R := k)
      (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton _)))
  have hcomp : f.comp (algebraMap (Polynomial k) (Cover k)) = RingHom.id (Polynomial k) :=
    RingHom.ext (at_root_zero k).commutes
  refine ⟨q₀, q₁, at_root_zero_ker k, ?_,
    RingHom.strictMono_comap_of_surjective hsurj hbot, ?_, ?_, ?_, ?_⟩
  · let J : Ideal (Cover k) := Ideal.span {algebraMap (Polynomial k) (Cover k) X,
        AdjoinRoot.root (quadratic (X : Polynomial k))}
    have hm : J.map f = p.asIdeal := by
      have hu : f (algebraMap (Polynomial k) (Cover k) X) = X := (at_root_zero k).commutes X
      have hv : f (AdjoinRoot.root (quadratic (X : Polynomial k))) = 0 := by simp [f, at_root_zero]
      dsimp only [J]
      rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, hu, hv, Set.pair_comm]
      rw [Ideal.span_insert_zero]
      simp [p, rational_point]
    have hker : RingHom.ker f ≤ J := by
      rw [at_root_zero_ker k]
      exact Ideal.span_mono (by simp)
    change p.asIdeal.comap f = J
    rw [← hm, Ideal.comap_map_of_surjective f hsurj]
    exact sup_eq_left.mpr hker
  · simp only [q₀, ← PrimeSpectrum.comap_comp_apply, hcomp, PrimeSpectrum.comap_id]
  · simp only [q₁, ← PrimeSpectrum.comap_comp_apply, hcomp, PrimeSpectrum.comap_id, p]
  · exact ⟨RingHom.quotientKerEquivOfSurjective hsurj⟩
  · let ev : Polynomial k →+* k := Polynomial.evalRingHom 0
    have hev : Function.Surjective ev := fun a => ⟨C a, by simp [ev]⟩
    have hp : p.asIdeal = RingHom.ker ev := (Polynomial.ker_evalRingHom (0 : k)).symm
    have hk : q₁.asIdeal = RingHom.ker (ev.comp f) :=
      (congrArg (Ideal.comap f) hp).trans (RingHom.comap_ker ev f)
    exact ⟨(Ideal.quotEquivOfEq hk).trans
      (RingHom.quotientKerEquivOfSurjective (hev.comp hsurj))⟩

end MathLibrary.CommutativeAlgebra.SplitQuadraticFibers
