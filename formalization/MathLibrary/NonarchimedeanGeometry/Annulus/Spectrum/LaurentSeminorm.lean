import MathLibrary.NonarchimedeanGeometry.Annulus.Spectrum.DiscEmbedding
import MathLibrary.NonarchimedeanGeometry.BoundedSeminorm

/-!
# Extension of a disc seminorm to Laurent polynomials

A disc point with |T| at least |a| has positive |T| when a is nonzero.
Clearing negative powers defines its value on Laurent polynomials, with
independence of the clearing exponent and a radial Gauss bound.
-/

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

/-- The closed radial subset of the disc spectrum. -/
abbrev DiscSpectralAnnulus (a : K) :=
  {x : BerkovichPoint K (DiscAlgebra K) // ‖a‖ ≤ x discT ∧ x discT ≤ 1}

/-- The radius of a point of the spectral annulus. -/
noncomputable def spectralRadius {a : K} (x : DiscSpectralAnnulus a) : Radius a :=
  ⟨x.val discT, x.property.1, x.property.2⟩

/-- A disc point evaluated on ordinary polynomials. -/
noncomputable def discPolynomialSeminorm {a : K} (x : DiscSpectralAnnulus a) :
    MulRingSeminorm (Polynomial K) where
  toFun p := x.val (discPolynomial p)
  map_zero' := by change x.val.seminorm (discPolynomial 0) = 0; rw [map_zero, map_zero]
  map_one' := by change x.val.seminorm (discPolynomial 1) = 1; rw [map_one, map_one]
  map_mul' p q := by
    change x.val.seminorm (discPolynomial (p * q)) = _
    rw [map_mul, map_mul]
  neg' p := by
    change x.val.seminorm (discPolynomial (-p)) = _
    rw [map_neg, map_neg_eq_map]
  add_le' p q := by
    change x.val.seminorm (discPolynomial (p + q)) ≤ _
    rw [map_add]
    exact map_add_le_add x.val.seminorm _ _

theorem discPolynomialSeminorm_nonarch {a : K} (x : DiscSpectralAnnulus a) :
    IsNonarchimedean (discPolynomialSeminorm x : Polynomial K → ℝ) := by
  intro p q
  change x.val.seminorm (discPolynomial (p + q)) ≤ _
  rw [map_add]
  exact x.val.isNonarchimedean _ _

theorem discPolynomialSeminorm_C {a : K} (x : DiscSpectralAnnulus a) (c : K) :
    discPolynomialSeminorm x (Polynomial.C c) = ‖c‖ := by
  change x.val.seminorm (discPolynomial (Polynomial.C c)) = _
  have hc : Polynomial.C c = algebraMap K (Polynomial K) c := by simp
  rw [hc, AlgHom.commutes, x.val.extends_norm]

theorem discPolynomialSeminorm_X {a : K} (x : DiscSpectralAnnulus a) :
    discPolynomialSeminorm x Polynomial.X = (spectralRadius x : ℝ) := rfl

theorem discPolynomialSeminorm_monomial {a : K} (x : DiscSpectralAnnulus a) (n : ℕ) (c : K) :
    discPolynomialSeminorm x (Polynomial.monomial n c) = ‖c‖ * (spectralRadius x : ℝ) ^ n := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, discPolynomialSeminorm_C, discPolynomialSeminorm_X]

theorem discPolynomialSeminorm_le_gauss {a : K} (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    (p : Polynomial K) :
    discPolynomialSeminorm x p ≤ laurentGauss (spectralRadius x) (Polynomial.toLaurent p) := by
  have hr := radialRadius_pos h0 (spectralRadius x)
  have term (n : ℕ) : discPolynomialSeminorm x (Polynomial.monomial n (p.coeff n)) ≤
      laurentGauss (spectralRadius x) (Polynomial.toLaurent p) := by
    rw [discPolynomialSeminorm_monomial, ← zpow_natCast, ← toLaurent_coeff_nat p n]
    exact le_ciSup (bddAbove_laurentGauss_terms hr (Polynomial.toLaurent p)) (n : ℤ)
  calc
    discPolynomialSeminorm x p = discPolynomialSeminorm x
        (∑ n ∈ p.support, Polynomial.monomial n (p.coeff n)) := by
      exact congrArg (discPolynomialSeminorm x) (Polynomial.sum_monomial_eq p).symm
    _ ≤ laurentGauss (spectralRadius x) (Polynomial.toLaurent p) := by
      by_cases h : p.support.Nonempty
      · exact ((discPolynomialSeminorm_nonarch x).apply_sum_le_sup_of_isNonarchimedean h).trans
          (Finset.sup'_le h _ (fun n _ => term n))
      · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, map_zero]
        exact laurentGauss_nonneg hr _

omit [IsUltrametricDist K] in
private theorem toLaurent_X_pow (n : ℕ) :
    Polynomial.toLaurent ((Polynomial.X : Polynomial K) ^ n) = LaurentPolynomial.T (n : ℤ) := by
  rw [map_pow, Polynomial.toLaurent_X, LaurentPolynomial.T_pow, mul_one]

private noncomputable def clearingExponent (p : LaurentPolynomial K) : ℕ :=
  Classical.choose (LaurentPolynomial.exists_T_pow p)

private noncomputable def clearedPolynomial (p : LaurentPolynomial K) : Polynomial K :=
  Classical.choose (Classical.choose_spec (LaurentPolynomial.exists_T_pow p))

omit [IsUltrametricDist K] in
private theorem clearedPolynomial_spec (p : LaurentPolynomial K) :
    Polynomial.toLaurent (clearedPolynomial p) = p * LaurentPolynomial.T (clearingExponent p : ℤ) :=
  Classical.choose_spec (Classical.choose_spec (LaurentPolynomial.exists_T_pow p))

/-- The disc point evaluated on a Laurent polynomial after clearing negative powers. -/
noncomputable def laurentPointValue {a : K} (x : DiscSpectralAnnulus a) (p : LaurentPolynomial K) : ℝ :=
  discPolynomialSeminorm x (clearedPolynomial p) / (spectralRadius x : ℝ) ^ clearingExponent p

theorem laurentPointValue_of_shift {a : K} (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    {p : LaurentPolynomial K} {n : ℕ} {q : Polynomial K}
    (h : Polynomial.toLaurent q = p * LaurentPolynomial.T (n : ℤ)) :
    laurentPointValue x p = discPolynomialSeminorm x q / (spectralRadius x : ℝ) ^ n := by
  let m := clearingExponent p
  let s := clearedPolynomial p
  have heq : s * Polynomial.X ^ n = q * Polynomial.X ^ m := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, map_mul, toLaurent_X_pow, toLaurent_X_pow, clearedPolynomial_spec, h]
    change (p * LaurentPolynomial.T (m : ℤ)) * LaurentPolynomial.T (n : ℤ) =
      (p * LaurentPolynomial.T (n : ℤ)) * LaurentPolynomial.T (m : ℤ)
    ac_rfl
  have hvalue := congrArg (discPolynomialSeminorm x) heq
  simp only [map_mul, map_pow, discPolynomialSeminorm_X] at hvalue
  have hr := (radialRadius_pos h0 (spectralRadius x)).ne'
  exact (div_eq_div_iff (pow_ne_zero m hr) (pow_ne_zero n hr)).mpr hvalue

theorem laurentPointValue_polynomial {a : K} (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    (p : Polynomial K) :
    laurentPointValue x (Polynomial.toLaurent p) = discPolynomialSeminorm x p := by
  rw [laurentPointValue_of_shift h0 x (n := 0) (q := p) (by rw [Nat.cast_zero, LaurentPolynomial.T_zero, mul_one]),
    pow_zero, div_one]

theorem laurentPointValue_nonneg {a : K} (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    (p : LaurentPolynomial K) : 0 ≤ laurentPointValue x p :=
  div_nonneg (apply_nonneg _ _) (pow_nonneg (radialRadius_pos h0 (spectralRadius x)).le _)

theorem laurentPointValue_mul {a : K} (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    (p q : LaurentPolynomial K) : laurentPointValue x (p * q) = laurentPointValue x p * laurentPointValue x q := by
  obtain ⟨m, f, hf⟩ := LaurentPolynomial.exists_T_pow p
  obtain ⟨n, g, hg⟩ := LaurentPolynomial.exists_T_pow q
  have hfg : Polynomial.toLaurent (f * g) = (p * q) * LaurentPolynomial.T (↑(m + n) : ℤ) := by
    rw [map_mul, hf, hg, Nat.cast_add, LaurentPolynomial.T_add]
    ac_rfl
  rw [laurentPointValue_of_shift h0 x hfg, laurentPointValue_of_shift h0 x hf,
    laurentPointValue_of_shift h0 x hg, map_mul, pow_add, div_mul_div_comm]

theorem laurentPointValue_add_le {a : K} (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    (p q : LaurentPolynomial K) :
    laurentPointValue x (p + q) ≤ max (laurentPointValue x p) (laurentPointValue x q) := by
  obtain ⟨m, f, hf⟩ := LaurentPolynomial.exists_T_pow p
  obtain ⟨n, g, hg⟩ := LaurentPolynomial.exists_T_pow q
  have hfg : Polynomial.toLaurent (f * Polynomial.X ^ n + g * Polynomial.X ^ m) =
      (p + q) * LaurentPolynomial.T (↑(m + n) : ℤ) := by
    rw [map_add, map_mul, map_mul, toLaurent_X_pow, toLaurent_X_pow, hf, hg, Nat.cast_add,
      LaurentPolynomial.T_add, add_mul]
    congr 1 <;> ac_rfl
  let r : ℝ := spectralRadius x
  have hr : 0 < r := radialRadius_pos h0 (spectralRadius x)
  have cancel_scale (u : ℝ) (i j : ℕ) : u * r ^ j / r ^ (i + j) = u / r ^ i := by
    rw [pow_add]
    field_simp [pow_ne_zero i hr.ne', pow_ne_zero j hr.ne']
  have hsub := (discPolynomialSeminorm_nonarch x) (f * Polynomial.X ^ n) (g * Polynomial.X ^ m)
  have divide := (div_le_div_iff_of_pos_right (pow_pos hr (m + n))).mpr hsub
  rw [← max_div_div_right (pow_pos hr (m + n)).le] at divide
  simp only [map_mul, map_pow, discPolynomialSeminorm_X] at divide
  change _ / r ^ (m + n) ≤ max (_ * r ^ n / r ^ (m + n)) (_ * r ^ m / r ^ (m + n)) at divide
  rw [cancel_scale _ m n, add_comm m n, cancel_scale _ n m] at divide
  rw [add_comm n m] at divide
  rw [laurentPointValue_of_shift h0 x hfg, laurentPointValue_of_shift h0 x hf,
    laurentPointValue_of_shift h0 x hg]
  exact divide

theorem laurentPointValue_neg {a : K} (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    (p : LaurentPolynomial K) : laurentPointValue x (-p) = laurentPointValue x p := by
  obtain ⟨n, f, hf⟩ := LaurentPolynomial.exists_T_pow p
  have hn : Polynomial.toLaurent (-f) = (-p) * LaurentPolynomial.T (n : ℤ) := by
    rw [map_neg, hf, neg_mul]
  rw [laurentPointValue_of_shift h0 x hn, laurentPointValue_of_shift h0 x hf, map_neg_eq_map]

theorem laurentPointValue_le_gauss {a : K} (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    (p : LaurentPolynomial K) : laurentPointValue x p ≤ laurentGauss (spectralRadius x) p := by
  obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow p
  have hr := radialRadius_pos h0 (spectralRadius x)
  have h := discPolynomialSeminorm_le_gauss h0 x q
  rw [hq, laurentGauss_shift hr, zpow_natCast] at h
  rw [laurentPointValue_of_shift h0 x hq]
  exact (div_le_iff₀ (pow_pos hr n)).mpr h

variable [CompleteSpace K] {a : K} [Fact (‖a‖ < 1)]

theorem laurentPointValue_abs_sub_le (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    (p q : LaurentPolynomial K) :
    |laurentPointValue x p - laurentPointValue x q| ≤
      ‖annulusLaurentInclude h0 p - annulusLaurentInclude h0 q‖ := by
  have hp := (laurentPointValue_add_le h0 x (p - q) q).trans
    (max_le_add_of_nonneg (laurentPointValue_nonneg h0 x _) (laurentPointValue_nonneg h0 x _))
  have hq := (laurentPointValue_add_le h0 x (q - p) p).trans
    (max_le_add_of_nonneg (laurentPointValue_nonneg h0 x _) (laurentPointValue_nonneg h0 x _))
  rw [sub_add_cancel] at hp hq
  rw [← neg_sub p q, laurentPointValue_neg h0] at hq
  have hbound := laurentPointValue_le_gauss h0 x (p - q)
  rw [← radialGauss_laurent h0 (spectralRadius x)] at hbound
  have h := hbound.trans (radialGauss_le_quotient h0 (spectralRadius x) _)
  rw [map_sub] at h
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [CompleteSpace K] [Fact (‖a‖ < 1)] in
theorem continuous_laurentPointValue (h0 : a ≠ 0) (p : LaurentPolynomial K) :
    Continuous (fun x : DiscSpectralAnnulus a => laurentPointValue x p) := by
  obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow p
  simp only [laurentPointValue_of_shift h0 _ hq]
  change Continuous (fun x : DiscSpectralAnnulus a => x.val (discPolynomial q) / x.val discT ^ n)
  exact ((BerkovichPoint.continuous_apply (discPolynomial q)).comp continuous_subtype_val).div
    (((BerkovichPoint.continuous_apply (discT (K := K))).comp continuous_subtype_val).pow n)
    (fun x => pow_ne_zero n (radialRadius_pos h0 (spectralRadius x)).ne')

end MathLibrary.NonarchimedeanGeometry.Annulus
