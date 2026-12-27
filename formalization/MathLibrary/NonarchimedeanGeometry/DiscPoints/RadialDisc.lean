import MathLibrary.NonarchimedeanGeometry.DiscPoints.WeightedGauss
import MathLibrary.NonarchimedeanGeometry.Annulus.Spectrum.DiscEmbedding
import MathLibrary.NonarchimedeanGeometry.Annulus.Evaluation.BidiscEvaluation
import MathLibrary.NonarchimedeanGeometry.BoundedSeminorm

/-!
# The radial family in the spectrum of the closed disc

Weighted Gauss values give a continuous family of spectral points.
Evaluation at T recovers the radius, and positive radius separates these
points from ordinary K-valued evaluations.
-/

open MathLibrary.NonarchimedeanGeometry.Annulus

namespace MathLibrary.NonarchimedeanGeometry.DiscPoints

universe u v

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

private noncomputable def disc_coefficient_equiv : RestrictedCoefficients K ≃ DiscAlgebra K :=
  Equiv.ofBijective discOfCoefficients
    ⟨isometry_discOfCoefficients.injective, discOfCoefficients_surjective⟩

/-- The unique restricted coefficient family of a closed-disc function. -/
noncomputable def disc_coefficients (f : DiscAlgebra K) : RestrictedCoefficients K :=
  disc_coefficient_equiv.symm f

@[simp] theorem disc_coefficients_of_coefficients (f : RestrictedCoefficients K) :
    disc_coefficients (discOfCoefficients f) = f :=
  disc_coefficient_equiv.symm_apply_apply f

private theorem disc_of_coefficients_mul (f g : RestrictedCoefficients K) :
    discOfCoefficients (f.cauchyProduct g) = discOfCoefficients f * discOfCoefficients g := by
  apply Subtype.ext
  apply Subtype.ext
  change toFormalSeries (firstAxisCoefficients (f.cauchyProduct g)) =
    toFormalSeries (firstAxisCoefficients f) * toFormalSeries (firstAxisCoefficients g)
  simp only [toFormalSeries_firstAxisCoefficients, RestrictedCoefficients.toPowerSeries_cauchyProduct, map_mul]

/-- The weighted Gauss value on the bundled closed-disc algebra. -/
noncomputable def radial_disc_value (r : UnitRadius) (f : DiscAlgebra K) : ℝ :=
  discGaussNorm r (disc_coefficients f)

@[simp] theorem radial_disc_value_of_coefficients (r : UnitRadius) (f : RestrictedCoefficients K) :
    radial_disc_value r (discOfCoefficients f) = discGaussNorm r f := by
  simp only [radial_disc_value, disc_coefficients_of_coefficients]

theorem radial_disc_value_polynomial (r : UnitRadius) (p : Polynomial K) :
    radial_disc_value r (discPolynomial p) = discGaussNorm r (RestrictedCoefficients.ofPolynomial p) :=
  radial_disc_value_of_coefficients r (RestrictedCoefficients.ofPolynomial p)

theorem radial_disc_value_scalar (r : UnitRadius) (c : K) :
    radial_disc_value r (algebraMap K (DiscAlgebra K) c) = ‖c‖ := by
  have hc : Polynomial.C c = algebraMap K (Polynomial K) c := by simp
  rw [← AlgHom.commutes (discPolynomial (K := K)) c, ← hc, radial_disc_value_polynomial, discGaussNorm_C]

theorem radial_disc_value_add (r : UnitRadius) (f g : DiscAlgebra K) :
    radial_disc_value r (f + g) ≤ max (radial_disc_value r f) (radial_disc_value r g) := by
  obtain ⟨f, rfl⟩ := discOfCoefficients_surjective f
  obtain ⟨g, rfl⟩ := discOfCoefficients_surjective g
  rw [← discOfCoefficients_add]
  simpa only [radial_disc_value_of_coefficients] using discGaussNorm_add_le r f g

theorem radial_disc_value_neg (r : UnitRadius) (f : DiscAlgebra K) :
    radial_disc_value r (-f) = radial_disc_value r f := by
  obtain ⟨f, rfl⟩ := discOfCoefficients_surjective f
  rw [← discOfCoefficients_neg]
  simp only [radial_disc_value_of_coefficients, discGaussNorm_neg]

theorem radial_disc_value_mul (r : UnitRadius) (f g : DiscAlgebra K) :
    radial_disc_value r (f * g) = radial_disc_value r f * radial_disc_value r g := by
  obtain ⟨f, rfl⟩ := discOfCoefficients_surjective f
  obtain ⟨g, rfl⟩ := discOfCoefficients_surjective g
  rw [← disc_of_coefficients_mul]
  simpa only [radial_disc_value_of_coefficients] using discGaussNorm_mul r f g

theorem radial_disc_value_norm_bound (r : UnitRadius) (f : DiscAlgebra K) :
    radial_disc_value r f ≤ ‖f‖ := by
  obtain ⟨f, rfl⟩ := discOfCoefficients_surjective f
  rw [radial_disc_value_of_coefficients, norm_discOfCoefficients]
  exact discGaussNorm_le r f

/--
Math Workspace anchor: #h-24b823bf558a087d

Every admissible radius gives the bounded multiplicative seminorm defined
by the weighted supremum of the coefficients of a restricted series.
-/
noncomputable def radial_disc_point (r : UnitRadius) : BerkovichPoint K (DiscAlgebra K) where
  seminorm :=
    { toFun := radial_disc_value r
      map_zero' := by rw [← map_zero (algebraMap K (DiscAlgebra K)), radial_disc_value_scalar, norm_zero]
      map_one' := by rw [← map_one (algebraMap K (DiscAlgebra K)), radial_disc_value_scalar, norm_one]
      add_le' := fun f g => (radial_disc_value_add r f g).trans
        (max_le_add_of_nonneg (discGaussNorm_nonneg r _) (discGaussNorm_nonneg r _))
      neg' := radial_disc_value_neg r
      map_mul' := radial_disc_value_mul r }
  isNonarchimedean := radial_disc_value_add r
  extends_norm := radial_disc_value_scalar r
  bounded := ⟨1, zero_lt_one, fun f => by simpa only [one_mul] using radial_disc_value_norm_bound r f⟩

@[simp] theorem radial_disc_point_apply (r : UnitRadius) (f : DiscAlgebra K) :
    radial_disc_point (K := K) r f = radial_disc_value r f :=
  rfl

theorem radial_disc_point_T (r : UnitRadius) :
    radial_disc_point (K := K) r (discT (K := K)) = (r : ℝ) := by
  rw [radial_disc_point_apply, discT, radial_disc_value_polynomial, discGaussNorm_X]

theorem continuous_radial_disc_point : Continuous (radial_disc_point (K := K)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  change Continuous (fun r : UnitRadius => discGaussNorm r (disc_coefficients f))
  exact continuous_discGaussNorm_radius _

theorem radial_disc_point_injective : Function.Injective (radial_disc_point (K := K)) := by
  intro r s h
  apply Subtype.ext
  simpa only [radial_disc_point_T] using
    congrArg (fun x : BerkovichPoint K (DiscAlgebra K) => x (discT (K := K))) h

/--
Math Workspace anchor: #h-24b823bf558a087d

The radial family is a homeomorphism onto its image in the pointwise
spectrum. The inverse is evaluation at T.
-/
noncomputable def radial_disc_homeomorph :
    UnitRadius ≃ₜ Set.range (radial_disc_point (K := K)) where
  toEquiv := Equiv.ofInjective (radial_disc_point (K := K)) radial_disc_point_injective
  continuous_toFun := (continuous_radial_disc_point (K := K)).subtype_mk (fun r => Set.mem_range_self r)
  continuous_invFun := by
    let e : UnitRadius ≃ Set.range (radial_disc_point (K := K)) :=
      Equiv.ofInjective (radial_disc_point (K := K)) radial_disc_point_injective
    have hr (x : Set.range (radial_disc_point (K := K))) : x.val (discT (K := K)) ∈ Set.Icc (0 : ℝ) 1 := by
      obtain ⟨r, h⟩ := x.property
      rw [← h, radial_disc_point_T]
      exact r.property
    let inv : Set.range (radial_disc_point (K := K)) → UnitRadius := fun x => ⟨x.val (discT (K := K)), hr x⟩
    have hinv : e.symm = inv := by
      funext x
      apply Subtype.ext
      have h := congrArg (fun y : Set.range (radial_disc_point (K := K)) => y.val (discT (K := K)))
        (e.apply_symm_apply x)
      change radial_disc_point (K := K) (e.symm x) (discT (K := K)) = x.val (discT (K := K)) at h
      rw [radial_disc_point_T] at h
      exact h
    change Continuous e.symm
    rw [hinv]
    exact ((BerkovichPoint.continuous_apply (discT (K := K))).comp continuous_subtype_val).subtype_mk hr

section Evaluation
variable [CompleteSpace K]
variable {L : Type v} [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]

/-- Evaluation at a closed-disc coordinate, over a complete valued extension. -/
noncomputable def disc_evaluate {t : L} (ht : ‖t‖ ≤ 1) : DiscAlgebra K →ₐ[K] L :=
  (bidiscEvaluation ht (by simp : ‖(0 : L)‖ ≤ 1)).comp discSubalgebra.val

theorem disc_evaluate_coefficients {t : L} (ht : ‖t‖ ≤ 1) (f : RestrictedCoefficients K) :
    disc_evaluate ht (discOfCoefficients f) = ∑' n : ℕ, algebraMap K L (f n) * t ^ n := by
  change bidiscEvaluation ht _ (toBidisc (firstAxisCoefficients f)) = _
  rw [bidiscEvaluation_apply]
  let j : ℕ → Index := fun n => (n, 0)
  let term := evaluationTerm t 0 (firstAxisCoefficients f)
  have hj : Function.Injective j := fun _ _ h => congrArg Prod.fst h
  have support : Function.support term ⊆ Set.range j := by
    rintro ⟨i, k⟩ h
    by_cases hk : k = 0
    · exact ⟨i, Prod.ext rfl hk.symm⟩
    · exfalso
      apply h
      simp [term, evaluationTerm, hk]
  change (∑' p, term p) = _
  rw [← hj.tsum_eq support]
  apply tsum_congr
  intro n
  simp [term, j, evaluationTerm]

theorem disc_evaluate_T {t : L} (ht : ‖t‖ ≤ 1) :
    disc_evaluate ht (discT (K := K)) = t := by
  have eq : (discT (K := K)).val = bidiscT := by
    apply Subtype.ext
    change toFormalSeries (firstAxisCoefficients (RestrictedCoefficients.ofPolynomial Polynomial.X)) = _
    rw [toFormalSeries_firstAxisCoefficients, RestrictedCoefficients.toPowerSeries_ofPolynomial,
      Polynomial.coe_X, coe_bidiscT]
  change bidiscEvaluation ht _ (discT (K := K)).val = _
  rw [eq, bidiscEvaluation_T]

end Evaluation

variable [CompleteSpace K]

/-- A K-rational spectral point is the norm of ordinary evaluation at a K-coordinate. -/
def IsDiscRationalPoint (x : BerkovichPoint K (DiscAlgebra K)) : Prop :=
  ∃ (t : K) (ht : ‖t‖ ≤ 1), ∀ f : DiscAlgebra K, x f = ‖disc_evaluate ht f‖

/--
Math Workspace anchor: #h-24b823bf558a087d

Radius zero is the unique member of the radial family given by evaluation at
a point of the ground field.
-/
theorem radial_disc_point_rational_iff_zero (r : UnitRadius) :
    IsDiscRationalPoint (radial_disc_point (K := K) r) ↔ (r : ℝ) = 0 := by
  constructor
  · rintro ⟨t, ht, heq⟩
    have hc : Polynomial.C t = algebraMap K (Polynomial K) t := by simp
    have ep : discPolynomial (Polynomial.X - Polynomial.C t) =
        discT (K := K) - algebraMap K (DiscAlgebra K) t := by
      rw [map_sub, hc, AlgHom.commutes, discT]
    have ht_eq := heq (discPolynomial (Polynomial.X - Polynomial.C t))
    rw [radial_disc_point_apply, radial_disc_value_polynomial, discGaussNorm_T_sub_C, ep, map_sub,
      disc_evaluate_T, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self, norm_zero] at ht_eq
    exact le_antisymm ((le_max_left _ _).trans_eq ht_eq) r.property.1
  · intro hr
    refine ⟨0, by simp, ?_⟩
    intro f
    obtain ⟨g, rfl⟩ := discOfCoefficients_surjective f
    rw [radial_disc_point_apply, radial_disc_value_of_coefficients, discGaussNorm_radius_zero r hr,
      disc_evaluate_coefficients]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]

end MathLibrary.NonarchimedeanGeometry.DiscPoints
