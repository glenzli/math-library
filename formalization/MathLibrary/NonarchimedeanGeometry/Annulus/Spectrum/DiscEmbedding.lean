import MathLibrary.NonarchimedeanGeometry.Annulus.Radial.LaurentInAnnulus
import MathLibrary.NonarchimedeanGeometry.RestrictedSeries

/-!
# The closed disc inside the annulus algebra

A restricted series in one variable is a bidisc series independent of the
second coordinate. This identifies the disc algebra with an explicit
subalgebra of the bidisc before passage to the annulus quotient.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u

variable {K : Type u} [NontriviallyNormedField K]

/-- Place the coefficients of a one-variable series on the first coordinate axis. -/
def firstAxisCoefficients (f : RestrictedCoefficients K) : Coefficients K :=
  ofCoefficients (fun p => if p.2 = 0 then f p.1 else 0) (by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.tendsto_zero ε hε
    refine ((Finset.range N).finite_toSet.image (fun n => (n, 0))).subset ?_
    intro p hp
    change ¬ ‖(if p.2 = 0 then f p.1 else 0)‖ < ε at hp
    by_cases h : p.2 = 0
    · refine ⟨p.1, Finset.mem_range.mpr (lt_of_not_ge ?_), Prod.ext rfl h.symm⟩
      intro hge
      apply hp
      rw [if_pos h]
      simpa only [dist_zero_right] using hN _ hge
    · simp [h, hε] at hp)

@[simp] theorem firstAxisCoefficients_apply (f : RestrictedCoefficients K) (p : Index) :
    firstAxisCoefficients f p = if p.2 = 0 then f p.1 else 0 :=
  rfl

theorem firstAxisCoefficients_injective :
    Function.Injective (firstAxisCoefficients : RestrictedCoefficients K → Coefficients K) := by
  intro f g h
  ext n
  simpa using congrArg (fun x : Coefficients K => x (n, 0)) h

theorem norm_firstAxisCoefficients (f : RestrictedCoefficients K) :
    ‖firstAxisCoefficients f‖ = ‖f‖ := by
  apply le_antisymm
  · apply (norm_le_iff _ (norm_nonneg f)).mpr
    intro p
    rw [firstAxisCoefficients_apply]
    split_ifs
    · exact f.norm_apply_le_norm _
    · simp
  · apply (f.norm_le_iff (norm_nonneg _)).mpr
    intro n
    simpa only [firstAxisCoefficients_apply, Prod.snd, if_pos rfl] using
      coeff_norm_le (firstAxisCoefficients f) (n, 0)

theorem toFormalSeries_firstAxisCoefficients (f : RestrictedCoefficients K) :
    toFormalSeries (firstAxisCoefficients f) = PowerSeries.C f.toPowerSeries := by
  apply PowerSeries.ext
  intro j
  apply PowerSeries.ext
  intro i
  rw [coeff_coeff_toFormalSeries, firstAxisCoefficients_apply, PowerSeries.coeff_C]
  by_cases hj : j = 0 <;> simp [hj]

theorem firstAxis_projection_fixed [CompleteSpace K] (a : K) (ha : ‖a‖ < 1)
    (f : RestrictedCoefficients K) : projection a ha (firstAxisCoefficients f) = firstAxisCoefficients f := by
  apply projection_fixed_on_axes
  apply (backward_eq_zero_iff _).mpr
  intro p _ hj
  simp [Nat.ne_of_gt hj]

variable [IsUltrametricDist K]

/-- The U-independent restricted series, with the bidisc norm. -/
noncomputable def discSubalgebra : Subalgebra K (Bidisc K) where
  carrier := Set.range (fun f : RestrictedCoefficients K => toBidisc (firstAxisCoefficients f))
  mul_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨f.cauchyProduct g, ?_⟩
    apply Subtype.ext
    change toFormalSeries (firstAxisCoefficients (f.cauchyProduct g)) =
      toFormalSeries (firstAxisCoefficients f) * toFormalSeries (firstAxisCoefficients g)
    simp only [toFormalSeries_firstAxisCoefficients, RestrictedCoefficients.toPowerSeries_cauchyProduct, map_mul]
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨f + g, ?_⟩
    apply Subtype.ext
    change toFormalSeries (firstAxisCoefficients (f + g)) =
      toFormalSeries (firstAxisCoefficients f) + toFormalSeries (firstAxisCoefficients g)
    simp only [toFormalSeries_firstAxisCoefficients, RestrictedCoefficients.toPowerSeries_add, map_add]
  algebraMap_mem' c := by
    refine ⟨RestrictedCoefficients.ofPolynomial (Polynomial.C c), ?_⟩
    apply Subtype.ext
    change toFormalSeries (firstAxisCoefficients (RestrictedCoefficients.ofPolynomial (Polynomial.C c))) =
      algebraMap K (PowerSeries (PowerSeries K)) c
    rw [toFormalSeries_firstAxisCoefficients, RestrictedCoefficients.toPowerSeries_ofPolynomial,
      PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply, Polynomial.coe_C]
    rfl

/-- The one-variable Tate algebra, embedded as the U-independent subalgebra. -/
abbrev DiscAlgebra (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  ↥(discSubalgebra (K := K))

/-- A null coefficient family as an element of the disc algebra. -/
noncomputable def discOfCoefficients (f : RestrictedCoefficients K) : DiscAlgebra K :=
  ⟨toBidisc (firstAxisCoefficients f), ⟨f, rfl⟩⟩

theorem discOfCoefficients_surjective :
    Function.Surjective (discOfCoefficients : RestrictedCoefficients K → DiscAlgebra K) := by
  rintro ⟨_, f, rfl⟩
  exact ⟨f, rfl⟩

theorem discOfCoefficients_add (f g : RestrictedCoefficients K) :
    discOfCoefficients (f + g) = discOfCoefficients f + discOfCoefficients g := by
  apply Subtype.ext
  apply Subtype.ext
  change toFormalSeries (firstAxisCoefficients (f + g)) =
    toFormalSeries (firstAxisCoefficients f) + toFormalSeries (firstAxisCoefficients g)
  simp only [toFormalSeries_firstAxisCoefficients, RestrictedCoefficients.toPowerSeries_add, map_add]

theorem norm_discOfCoefficients (f : RestrictedCoefficients K) : ‖discOfCoefficients f‖ = ‖f‖ := by
  change ‖toBidisc (firstAxisCoefficients f)‖ = ‖f‖
  rw [norm_toBidisc, norm_firstAxisCoefficients]

instance : NormOneClass (DiscAlgebra K) where
  norm_one := by
    change ‖(1 : Bidisc K)‖ = 1
    exact norm_one

theorem discOfCoefficients_neg (f : RestrictedCoefficients K) :
    discOfCoefficients (-f) = -discOfCoefficients f := by
  apply Subtype.ext
  apply Subtype.ext
  change toFormalSeries (firstAxisCoefficients (-f)) = - toFormalSeries (firstAxisCoefficients f)
  have h : (-f).toPowerSeries = -f.toPowerSeries := by
    ext n
    simp
  rw [toFormalSeries_firstAxisCoefficients, toFormalSeries_firstAxisCoefficients, h, map_neg]

theorem isometry_discOfCoefficients : Isometry (discOfCoefficients (K := K)) :=
  Isometry.of_dist_eq (fun f g => by
    change dist (toBidisc (firstAxisCoefficients f)) (toBidisc (firstAxisCoefficients g)) = dist f g
    have hcoeff : firstAxisCoefficients (f - g) = firstAxisCoefficients f - firstAxisCoefficients g := by
      ext p
      by_cases h : p.2 = 0 <;> simp [h]
    have hsub := map_sub (toBidiscLinear (K := K)) (firstAxisCoefficients f) (firstAxisCoefficients g)
    simp only [toBidiscLinear_apply] at hsub
    rw [dist_eq_norm, dist_eq_norm, ← hsub, ← hcoeff, norm_toBidisc, norm_firstAxisCoefficients])

instance [CompleteSpace K] : CompleteSpace (DiscAlgebra K) :=
  (IsometryEquiv.mk (Equiv.ofBijective discOfCoefficients
    ⟨isometry_discOfCoefficients.injective, discOfCoefficients_surjective⟩)
    isometry_discOfCoefficients).completeSpace_iff.mp inferInstance

private theorem disc_polynomial_eval_formal (p : Polynomial K) :
    ((discOfCoefficients (RestrictedCoefficients.ofPolynomial p)).val).val = PowerSeries.C (p : PowerSeries K) :=
  (toFormalSeries_firstAxisCoefficients _).trans (congrArg PowerSeries.C
    (RestrictedCoefficients.toPowerSeries_ofPolynomial p))

/-- The ordinary polynomials embedded in the disc algebra. -/
noncomputable def discPolynomial : Polynomial K →ₐ[K] DiscAlgebra K where
  toFun p := discOfCoefficients (RestrictedCoefficients.ofPolynomial p)
  map_zero' := by
    apply Subtype.ext
    apply Subtype.ext
    rw [disc_polynomial_eval_formal, Polynomial.coe_zero, map_zero]
    rfl
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    rw [disc_polynomial_eval_formal, Polynomial.coe_one, map_one]
    rfl
  map_add' p q := by
    apply Subtype.ext
    apply Subtype.ext
    change _ = _ + _
    rw [disc_polynomial_eval_formal, disc_polynomial_eval_formal, disc_polynomial_eval_formal,
      Polynomial.coe_add, map_add]
  map_mul' p q := by
    apply Subtype.ext
    apply Subtype.ext
    change _ = _ * _
    rw [disc_polynomial_eval_formal, disc_polynomial_eval_formal, disc_polynomial_eval_formal,
      Polynomial.coe_mul, map_mul]
  commutes' c := by
    apply Subtype.ext
    apply Subtype.ext
    change _ = algebraMap K (PowerSeries (PowerSeries K)) c
    rw [disc_polynomial_eval_formal, Polynomial.algebraMap_apply, Polynomial.coe_C,
      PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply]

theorem dense_discPolynomial : DenseRange (discPolynomial : Polynomial K → DiscAlgebra K) := by
  intro x
  obtain ⟨f, rfl⟩ := discOfCoefficients_surjective x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp
    (RestrictedCoefficients.dense_polynomial_coefficients f) ε hε
  refine ⟨discPolynomial p, Set.mem_range_self p, ?_⟩
  change dist (discOfCoefficients f) (discOfCoefficients (RestrictedCoefficients.ofPolynomial p)) < ε
  exact ((isometry_discOfCoefficients (K := K)).dist_eq
    f (RestrictedCoefficients.ofPolynomial p)).trans_lt hp

/-- The disc's first coordinate. -/
noncomputable def discT : DiscAlgebra K := discPolynomial Polynomial.X

/-- The natural map from the disc algebra to the annulus. -/
noncomputable def discToAnnulus (a : K) : DiscAlgebra K →ₐ[K] AnnulusAlgebra a :=
  (Ideal.Quotient.mkₐ K (annulusIdeal a)).comp discSubalgebra.val

theorem discToAnnulus_apply (a : K) (f : RestrictedCoefficients K) :
    discToAnnulus a (discOfCoefficients f) = classOf a (firstAxisCoefficients f) :=
  rfl

theorem discToAnnulus_T (a : K) : discToAnnulus a (discT (K := K)) = annulusT a := by
  have h : (discT (K := K)).val = bidiscT := by
    apply Subtype.ext
    change ((discOfCoefficients (RestrictedCoefficients.ofPolynomial Polynomial.X)).val).val =
      (bidiscT (K := K)).val
    rw [disc_polynomial_eval_formal, coe_bidiscT, Polynomial.coe_X]
  exact congrArg (Ideal.Quotient.mk (annulusIdeal a)) h

theorem discToAnnulus_polynomial (a : K) (h0 : a ≠ 0) (p : Polynomial K) :
    discToAnnulus a (discPolynomial p) = annulusLaurentInclude h0 (Polynomial.toLaurent p) := by
  have h : ((discToAnnulus a).toRingHom.comp discPolynomial.toRingHom) =
      (annulusLaurentInclude h0).comp Polynomial.toLaurent := by
    apply Polynomial.ringHom_ext
    · intro c
      change discToAnnulus a (discPolynomial (Polynomial.C c)) =
        annulusLaurentInclude h0 (Polynomial.toLaurent (Polynomial.C c))
      have hc : Polynomial.C c = algebraMap K (Polynomial K) c := by
        simp
      rw [Polynomial.toLaurent_C, annulusLaurentInclude_C, hc, AlgHom.commutes, AlgHom.commutes]
    · change discToAnnulus a (discT (K := K)) = annulusLaurentInclude h0 (Polynomial.toLaurent Polynomial.X)
      rw [discToAnnulus_T, Polynomial.toLaurent_X, annulusLaurentInclude_T]
  exact DFunLike.congr_fun h p

theorem norm_discToAnnulus [CompleteSpace K] {a : K} [small : Fact (‖a‖ < 1)] (x : DiscAlgebra K) :
    ‖discToAnnulus a x‖ = ‖x‖ := by
  obtain ⟨f, rfl⟩ := discOfCoefficients_surjective x
  rw [discToAnnulus_apply, norm_classOf, firstAxis_projection_fixed a small.out,
    norm_discOfCoefficients, norm_firstAxisCoefficients]

end MathLibrary.NonarchimedeanGeometry.Annulus
