import MathLibrary.NonarchimedeanGeometry.Annulus.Evaluation.BidiscMonomials

/-!
# Cancellation in the annulus projection

The mixed terms of a finite polynomial cancel under the actual axis
projection. The analytic division operator still records their factorization
by TU − a, and the cancellation strictly decreases the Gauss norm.
-/

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u

variable {K : Type u} [NontriviallyNormedField K]

private noncomputable def coefficientMonomial (p : Index) (c : K) : Coefficients K :=
  ofFiniteSupport (Finsupp.single p c)

/-- The seven coefficient positions of the cancellation example. -/
noncomputable def cancellationCoefficients (a : K) : Coefficients K :=
  (coefficientMonomial (3, 2) 1 - coefficientMonomial (1, 0) (a ^ 2)) +
  (coefficientMonomial (2, 3) 1 - coefficientMonomial (0, 1) (a ^ 2)) +
  (coefficientMonomial (1, 1) 1 - coefficientMonomial (0, 0) a) +
  coefficientMonomial (0, 2) a

variable [IsUltrametricDist K]

private theorem norm_coefficient_monomial (p : Index) (c : K) :
    ‖coefficientMonomial p c‖ = ‖c‖ := by
  rw [← norm_toBidisc]
  exact norm_bidiscMonomial p c

private theorem coefficient_monomial_as_bidisc (p : Index) (c : K) :
    toBidiscLinear (coefficientMonomial p c) =
      algebraMap K (Bidisc K) c * bidiscT ^ p.1 * bidiscU ^ p.2 :=
  bidiscMonomial_eq_powers p c

/-- The finite coefficient family is exactly the polynomial in the two bidisc coordinates. -/
theorem cancellation_polynomial_as_bidisc (a : K) :
    toBidisc (cancellationCoefficients a) =
      (bidiscT ^ 3 * bidiscU ^ 2 - algebraMap K (Bidisc K) (a ^ 2) * bidiscT) +
      (bidiscT ^ 2 * bidiscU ^ 3 - algebraMap K (Bidisc K) (a ^ 2) * bidiscU) +
      (bidiscT * bidiscU - algebraMap K (Bidisc K) a) +
      algebraMap K (Bidisc K) a * bidiscU ^ 2 := by
  change toBidiscLinear (cancellationCoefficients a) = _
  simp only [cancellationCoefficients, map_add, map_sub, coefficient_monomial_as_bidisc,
    map_one, one_mul, pow_one, pow_zero, mul_one]

private theorem cancellation_norm (a : K) (ha : ‖a‖ < 1) :
    ‖cancellationCoefficients a‖ = 1 := by
  have ha₂ : ‖a ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ha.le
  have unit_bound (p : Index) : ‖coefficientMonomial p (1 : K)‖ ≤ 1 := by
    rw [norm_coefficient_monomial, norm_one]
  have square_bound (p : Index) : ‖coefficientMonomial p (a ^ 2)‖ ≤ 1 :=
    (norm_coefficient_monomial p (a ^ 2)).trans_le ha₂
  have scalar_bound (p : Index) : ‖coefficientMonomial p a‖ ≤ 1 :=
    (norm_coefficient_monomial p a).trans_le ha.le
  have add_bound {f g : Coefficients K} (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) : ‖f + g‖ ≤ 1 :=
    (norm_add_bound f g).trans (max_le hf hg)
  have sub_bound {f g : Coefficients K} (hf : ‖f‖ ≤ 1) (hg : ‖g‖ ≤ 1) : ‖f - g‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact add_bound hf (by rwa [norm_neg])
  have upper : ‖cancellationCoefficients a‖ ≤ 1 := by
    unfold cancellationCoefficients
    have first := sub_bound (unit_bound (3, 2)) (square_bound (1, 0))
    have second := sub_bound (unit_bound (2, 3)) (square_bound (0, 1))
    have third := sub_bound (unit_bound (1, 1)) (scalar_bound (0, 0))
    exact add_bound (add_bound (add_bound first second) third) (scalar_bound (0, 2))
  have coefficient_at_max : cancellationCoefficients a (3, 2) = 1 := by
    simp [cancellationCoefficients, coefficientMonomial]
  have lower := coeff_norm_le (cancellationCoefficients a) (3, 2)
  rw [coefficient_at_max, norm_one] at lower
  exact le_antisymm upper lower

private theorem mixed_cancellation_identity {R : Type*} [CommRing R] (x y c : R) :
    (x ^ 3 * y ^ 2 - c ^ 2 * x) + (x ^ 2 * y ^ 3 - c ^ 2 * y) +
        (x * y - c) + c * y ^ 2 =
      (x * y - c) * (x * (x * y + c) + y * (x * y + c) + 1) + c * y ^ 2 := by
  ring

variable [CompleteSpace K]

omit [IsUltrametricDist K] in
private theorem division_axis_monomial (a : K) (ha : ‖a‖ < 1) :
    division a ha (coefficientMonomial (0, 2) a) = 0 := by
  have haxis : backwardShift (coefficientMonomial (0, 2) a) = 0 := by
    apply (backward_eq_zero_iff _).mpr
    intro p hp _
    have hne : ((0, 2) : Index) ≠ p := fun heq => (Nat.ne_of_gt hp) (congrArg Prod.fst heq).symm
    rw [coefficientMonomial, ofFiniteSupport_apply, Finsupp.single_apply, if_neg hne]
  rw [division, ContinuousLinearMap.mul_apply, haxis, map_zero]

/--
Math Workspace anchor: #h-7a55cb98a274793e

The actual projection and division maps give the remainder and factor of the
mixed polynomial. Its Gauss norm and the norm of its quotient class are exact.
-/
theorem cancellation_polynomial_reduction (a : K) [small : Fact (‖a‖ < 1)] :
    let f := cancellationCoefficients a
    let T : Bidisc K := bidiscT
    let U : Bidisc K := bidiscU
    let c := algebraMap K (Bidisc K) a
    toBidisc (projection a small.out f) = c * U ^ 2 ∧
      toBidisc (division a small.out f) = T * (T * U + c) + U * (T * U + c) + 1 ∧
      toBidisc f - toBidisc (projection a small.out f) =
        (T * U - c) * toBidisc (division a small.out f) ∧
      ‖toBidisc f‖ = 1 ∧ ‖classOf a f‖ = ‖a‖ := by
  let f := cancellationCoefficients a
  let T : Bidisc K := bidiscT
  let U : Bidisc K := bidiscU
  let c := algebraMap K (Bidisc K) a
  let q := toBidiscLinear.symm (T * (T * U + c) + U * (T * U + c) + 1)
  let p := coefficientMonomial (0, 2) a
  have hp : toBidisc p = c * U ^ 2 := by
    change toBidiscLinear (coefficientMonomial (0, 2) a) = _
    simp only [coefficient_monomial_as_bidisc, pow_zero, mul_one, c, U]
  have hq : toBidisc q = T * (T * U + c) + U * (T * U + c) + 1 :=
    toBidiscLinear.apply_symm_apply _
  have hf : f = relation a q + p := by
    apply toBidiscLinear.injective
    rw [map_add]
    change toBidisc (cancellationCoefficients a) = toBidisc (relation a q) + toBidisc p
    rw [toBidisc_relation, annulusGenerator_eq, hq, hp, cancellation_polynomial_as_bidisc, map_pow]
    exact mixed_cancellation_identity T U c
  have hdivide : division a small.out f = q := by
    have hleft : division a small.out (relation a q) = q :=
      DFunLike.congr_fun (division_mul_relation a small.out) q
    rw [hf, map_add, hleft]
    change q + division a small.out (coefficientMonomial (0, 2) a) = q
    rw [division_axis_monomial, add_zero]
  have hproject : projection a small.out f = p := by
    rw [projection_apply, hdivide, hf, add_sub_cancel_left]
  have factor : toBidisc f - toBidisc (projection a small.out f) =
      (T * U - c) * toBidisc (division a small.out f) := by
    change toBidiscLinear f - toBidiscLinear (projection a small.out f) = _
    rw [← map_sub, projection_apply, sub_sub_cancel]
    change toBidisc (relation a (division a small.out f)) = _
    rw [toBidisc_relation, annulusGenerator_eq]
  refine ⟨?_, ?_, factor, ?_, ?_⟩
  · exact (congrArg toBidisc hproject).trans hp
  · exact (congrArg toBidisc hdivide).trans hq
  · exact (norm_toBidisc f).trans (cancellation_norm a small.out)
  · rw [norm_classOf, hproject]
    exact norm_coefficient_monomial (0, 2) a

end MathLibrary.NonarchimedeanGeometry.Annulus
