import MathLibrary.NonarchimedeanGeometry.Annulus.Radial.RadialNorm
import MathLibrary.NonarchimedeanGeometry.Annulus.Radial.LaurentGauss

/-!
# The dense Laurent polynomial subalgebra of the annulus

The nonnegative powers lie along the T axis. The coefficient of a negative
power is divided by the corresponding power of a to place it on the U axis.
-/

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u

/-- The axis index corresponding to a Laurent exponent. -/
def laurentAxis : ℤ → Index
  | .ofNat n => (n, 0)
  | .negSucc n => (0, n + 1)

theorem laurentAxis_injective : Function.Injective laurentAxis := by
  intro m n h
  cases m <;> cases n <;> simp_all [laurentAxis]

variable {K : Type u} [NontriviallyNormedField K]

/-- Rewrite a negative power of T as the corresponding power of U divided by a power of a. -/
noncomputable def laurentAxisScalar (a : K) (n : ℤ) (c : K) : K :=
  match n with
  | .ofNat _ => c
  | .negSucc k => c / a ^ (k + 1)

@[simp] theorem laurentAxisScalar_zero (a : K) (n : ℤ) : laurentAxisScalar a n 0 = 0 := by
  cases n <;> simp [laurentAxisScalar]

/-- The finite axis representative of a Laurent polynomial. -/
noncomputable def laurentCoefficients (a : K) (p : LaurentPolynomial K) : Coefficients K :=
  p.sum (fun n c => ofFiniteSupport (Finsupp.single (laurentAxis n) (laurentAxisScalar a n c)))

private def coefficientAt (i : Index) : Coefficients K →+ K where
  toFun f := f i
  map_zero' := rfl
  map_add' := fun _ _ => rfl

theorem laurentCoefficients_on_axis (a : K) (p : LaurentPolynomial K) (n : ℤ) :
    laurentCoefficients a p (laurentAxis n) = laurentAxisScalar a n (p n) := by
  change coefficientAt (laurentAxis n) (p.sum _) = _
  rw [map_finsuppSum]
  change (p.sum fun m c => Finsupp.single (laurentAxis m) (laurentAxisScalar a m c) (laurentAxis n)) = _
  rw [Finsupp.sum_eq_single n]
  · exact Finsupp.single_eq_same
  · intro m _ hmn
    rw [Finsupp.single_apply, if_neg (fun h => hmn (laurentAxis_injective h))]
  · intro _
    rw [laurentAxisScalar_zero, Finsupp.single_zero, Finsupp.zero_apply]

theorem laurentCoefficients_mixed_zero (a : K) (p : LaurentPolynomial K) (ij : Index)
    (hi : 0 < ij.1) (hj : 0 < ij.2) : laurentCoefficients a p ij = 0 := by
  change coefficientAt ij (p.sum _) = 0
  rw [map_finsuppSum]
  apply Finset.sum_eq_zero
  intro n _
  have hn : laurentAxis n ≠ ij := by
    intro h
    cases n with
    | ofNat n => exact (Nat.ne_of_gt hj) (congrArg Prod.snd h).symm
    | negSucc n => exact (Nat.ne_of_gt hi) (congrArg Prod.fst h).symm
  change Finsupp.single (laurentAxis n) (laurentAxisScalar a n (p n)) ij = 0
  rw [Finsupp.single_apply, if_neg hn]

variable [IsUltrametricDist K]

/-- The first annulus coordinate is invertible, with inverse a⁻¹U. -/
noncomputable def annulusTUnit {a : K} (h0 : a ≠ 0) : (AnnulusAlgebra a)ˣ :=
  Units.mkOfMulEqOne (annulusT a) (algebraMap K (AnnulusAlgebra a) a⁻¹ * annulusU a) (by
    calc
      annulusT a * (algebraMap K (AnnulusAlgebra a) a⁻¹ * annulusU a) =
          algebraMap K (AnnulusAlgebra a) a⁻¹ * (annulusT a * annulusU a) := by ac_rfl
      _ = 1 := by rw [annulusT_mul_annulusU, ← map_mul, inv_mul_cancel₀ h0, map_one])

/-- Substitution of the invertible coordinate T into Laurent polynomials. -/
noncomputable def annulusLaurentInclude {a : K} (h0 : a ≠ 0) :
    LaurentPolynomial K →+* AnnulusAlgebra a :=
  LaurentPolynomial.eval₂ (algebraMap K (AnnulusAlgebra a)) (annulusTUnit h0)

private theorem classOf_monomial (a : K) (ij : Index) (c : K) :
    classOf a (ofFiniteSupport (Finsupp.single ij c)) =
      algebraMap K (AnnulusAlgebra a) c * annulusT a ^ ij.1 * annulusU a ^ ij.2 := by
  change (Ideal.Quotient.mk (annulusIdeal a)) (bidiscMonomial ij c) = _
  rw [bidiscMonomial_eq_powers, map_mul, map_mul, map_pow, map_pow]
  exact congrArg (fun v => v * annulusT a ^ ij.1 * annulusU a ^ ij.2)
    ((Ideal.Quotient.mkₐ K (annulusIdeal a)).commutes c)

private theorem annulusLaurentInclude_single {a : K} (h0 : a ≠ 0) (n : ℤ) (c : K) :
    annulusLaurentInclude h0 (AddMonoidAlgebra.single n c) =
      classOf a (ofFiniteSupport (Finsupp.single (laurentAxis n) (laurentAxisScalar a n c))) := by
  rw [classOf_monomial, annulusLaurentInclude, LaurentPolynomial.single_eq_C_mul_T]
  cases n with
  | ofNat n =>
    change (LaurentPolynomial.eval₂ (algebraMap K (AnnulusAlgebra a)) (annulusTUnit h0))
      (LaurentPolynomial.C c * LaurentPolynomial.T (n : ℤ)) =
      algebraMap K (AnnulusAlgebra a) c * annulusT a ^ n * annulusU a ^ 0
    rw [LaurentPolynomial.eval₂_C_mul_T_n, pow_zero, mul_one]
    rfl
  | negSucc n =>
    rw [Int.negSucc_eq, ← Nat.cast_succ, LaurentPolynomial.eval₂_C_mul_T_neg_n]
    change algebraMap K (AnnulusAlgebra a) c *
      (algebraMap K (AnnulusAlgebra a) a⁻¹ * annulusU a) ^ (n + 1) =
      algebraMap K (AnnulusAlgebra a) (c / a ^ (n + 1)) * annulusT a ^ 0 * annulusU a ^ (n + 1)
    rw [mul_pow, div_eq_mul_inv, ← inv_pow, map_mul, map_pow, pow_zero, mul_one]
    ac_rfl

theorem annulusLaurentInclude_eq_classOf {a : K} (h0 : a ≠ 0) (p : LaurentPolynomial K) :
    annulusLaurentInclude h0 p = classOf a (laurentCoefficients a p) := by
  unfold laurentCoefficients
  rw [map_finsuppSum]
  calc
    annulusLaurentInclude h0 p =
        p.sum (fun n c => annulusLaurentInclude h0 (AddMonoidAlgebra.single n c)) := by
      rw [← map_finsuppSum]
      exact congrArg (annulusLaurentInclude h0) (Finsupp.sum_single p).symm
    _ = _ := Finsupp.sum_congr (fun n _ => annulusLaurentInclude_single h0 n (p n))

theorem annulusLaurentInclude_C {a : K} (h0 : a ≠ 0) (c : K) :
    annulusLaurentInclude h0 (LaurentPolynomial.C c) = algebraMap K (AnnulusAlgebra a) c :=
  LaurentPolynomial.eval₂_C _ _ _

theorem annulusLaurentInclude_T {a : K} (h0 : a ≠ 0) :
    annulusLaurentInclude h0 (LaurentPolynomial.T 1) = annulusT a := by
  unfold annulusLaurentInclude
  rw [LaurentPolynomial.eval₂_T, zpow_one]
  rfl

theorem annulusLaurentInclude_U {a : K} (h0 : a ≠ 0) :
    annulusLaurentInclude h0 (LaurentPolynomial.C a * LaurentPolynomial.T (-1)) = annulusU a := by
  unfold annulusLaurentInclude
  rw [map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, zpow_neg_one]
  change algebraMap K (AnnulusAlgebra a) a * (algebraMap K (AnnulusAlgebra a) a⁻¹ * annulusU a) =
    annulusU a
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h0, map_one, one_mul]

theorem finite_annulus_in_laurent_range {a : K} (h0 : a ≠ 0) (p : Index →₀ K) :
    classOf a (ofFiniteSupport p) ∈ (annulusLaurentInclude h0).range := by
  let S := (annulusLaurentInclude h0).range
  have hT : annulusT a ∈ S := ⟨LaurentPolynomial.T 1, annulusLaurentInclude_T h0⟩
  have hU : annulusU a ∈ S := ⟨_, annulusLaurentInclude_U h0⟩
  rw [finite_annulus_expansion]
  apply S.sum_mem
  intro i _
  have hc : algebraMap K (AnnulusAlgebra a) (p i) ∈ S :=
    ⟨LaurentPolynomial.C (p i), annulusLaurentInclude_C h0 (p i)⟩
  exact S.mul_mem (S.mul_mem hc (S.pow_mem hT i.1)) (S.pow_mem hU i.2)

section Norm
variable [CompleteSpace K] {a : K} [small : Fact (‖a‖ < 1)]

theorem exists_laurent_annulus_approximation (h0 : a ≠ 0) (x : AnnulusAlgebra a)
    {ε : ℝ} (hε : 0 < ε) : ∃ p : LaurentPolynomial K, ‖x - annulusLaurentInclude h0 p‖ < ε := by
  obtain ⟨p, hp⟩ := exists_finite_annulus_approximation x hε
  obtain ⟨q, hq⟩ := finite_annulus_in_laurent_range h0 p
  exact ⟨q, by rwa [hq]⟩

theorem annulusLaurent_normalCoefficients (h0 : a ≠ 0) (p : LaurentPolynomial K) :
    normalCoefficients (annulusLaurentInclude h0 p) = laurentCoefficients a p := by
  rw [annulusLaurentInclude_eq_classOf, normalCoefficients, axisEquiv_classOf]
  exact projection_fixed_on_axes _ _ _ ((backward_eq_zero_iff _).mpr
    (laurentCoefficients_mixed_zero a p))

/-- The coefficient of an integer power of T in the unique Laurent expansion. -/
noncomputable def normalLaurentCoefficient (x : AnnulusAlgebra a) (n : ℤ) : K :=
  match n with
  | .ofNat k => normalCoefficients x (k, 0)
  | .negSucc k => a ^ (k + 1) * normalCoefficients x (0, k + 1)

private theorem radialWeight_laurent_axis (r : Radius a) (x : AnnulusAlgebra a) (n : ℤ) :
    ‖normalLaurentCoefficient x n‖ * (r : ℝ) ^ n =
      ‖normalCoefficients x (laurentAxis n)‖ * radialWeight r (laurentAxis n) := by
  cases n with
  | ofNat n => simp [radialWeight, laurentAxis, normalLaurentCoefficient]
  | negSucc n =>
    change ‖a ^ (n + 1) * normalCoefficients x (0, n + 1)‖ * (r : ℝ) ^ Int.negSucc n =
      ‖normalCoefficients x (0, n + 1)‖ * ((r : ℝ) ^ 0 * (‖a‖ / (r : ℝ)) ^ (n + 1))
    rw [norm_mul, norm_pow, zpow_negSucc, pow_zero, one_mul, div_pow, div_eq_mul_inv]
    ac_rfl

theorem radialGauss_eq_laurent_sup (h0 : a ≠ 0) (r : Radius a) (x : AnnulusAlgebra a) :
    radialGauss r x = ⨆ n : ℤ, ‖normalLaurentCoefficient x n‖ * (r : ℝ) ^ n := by
  have hAxis (n : ℤ) : ‖normalLaurentCoefficient x n‖ * (r : ℝ) ^ n ≤ radialGauss r x := by
    rw [radialWeight_laurent_axis]
    exact radialGauss_term_le h0 r x (laurentAxis n)
  have hBound : BddAbove (Set.range (fun n : ℤ => ‖normalLaurentCoefficient x n‖ * (r : ℝ) ^ n)) :=
    ⟨radialGauss r x, by rintro _ ⟨n, rfl⟩; exact hAxis n⟩
  apply le_antisymm ?_ (ciSup_le hAxis)
  apply ciSup_le
  intro ij
  by_cases hj : ij.2 = 0
  · have heq : ij = laurentAxis (Int.ofNat ij.1) := Prod.ext rfl hj
    rw [heq, ← radialWeight_laurent_axis]
    exact le_ciSup hBound _
  · by_cases hi : ij.1 = 0
    · have heq : ij = laurentAxis (Int.negSucc (ij.2 - 1)) := Prod.ext hi (by
        change ij.2 = ij.2 - 1 + 1
        omega)
      rw [heq, ← radialWeight_laurent_axis]
      exact le_ciSup hBound _
    · rw [normalCoefficients_vanish_mixed x ij (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj),
        norm_zero, zero_mul]
      exact (mul_nonneg (norm_nonneg _) (zpow_nonneg (radialRadius_pos h0 r).le 0)).trans
        (le_ciSup hBound 0)

theorem normalLaurentCoefficient_include (h0 : a ≠ 0) (p : LaurentPolynomial K) (n : ℤ) :
    normalLaurentCoefficient (annulusLaurentInclude h0 p) n = p n := by
  cases n with
  | ofNat n =>
    change normalCoefficients (annulusLaurentInclude h0 p) (laurentAxis (Int.ofNat n)) = _
    rw [annulusLaurent_normalCoefficients, laurentCoefficients_on_axis]
    rfl
  | negSucc n =>
    change a ^ (n + 1) * normalCoefficients (annulusLaurentInclude h0 p) (laurentAxis (Int.negSucc n)) = _
    rw [annulusLaurent_normalCoefficients, laurentCoefficients_on_axis]
    change a ^ (n + 1) * (p (Int.negSucc n) / a ^ (n + 1)) = _
    rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ h0)]

/-- The restriction of the analytic radial norm is the finite Laurent Gauss norm. -/
theorem radialGauss_laurent (h0 : a ≠ 0) (r : Radius a) (p : LaurentPolynomial K) :
    radialGauss r (annulusLaurentInclude h0 p) = laurentGauss (r : ℝ) p := by
  simp only [radialGauss_eq_laurent_sup h0, normalLaurentCoefficient_include h0, laurentGauss]

end Norm
end MathLibrary.NonarchimedeanGeometry.Annulus
