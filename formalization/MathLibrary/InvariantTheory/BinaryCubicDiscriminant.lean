import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

namespace MathLibrary.InvariantTheory

open scoped Matrix
open MvPolynomial

noncomputable section

variable {K : Type*}

/-- Math Workspace anchor: h-8c440b0ae82495ef

Substituting y = 1 into a polynomial in the two binary coordinates. -/
def binaryCubicDehomogenize [CommSemiring K] : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
  aeval ![Polynomial.X, 1]

/-- Math Workspace anchor: h-8c440b0ae82495ef

The actual homogeneous binary form with ordinary coefficients A, B, C, D. -/
def binaryCubicOfCoefficients [CommSemiring K] (c : Cubic K) : MvPolynomial (Fin 2) K :=
  c.toPoly.homogenize 3

/-- Math Workspace anchor: h-8c440b0ae82495ef

Ordinary coefficients of the binary form, in the order x³, x²y, xy², y³. -/
def binaryCubicCoefficients [CommSemiring K] (f : MvPolynomial (Fin 2) K) : Cubic K :=
  let p := binaryCubicDehomogenize f
  ⟨p.coeff 3, p.coeff 2, p.coeff 1, p.coeff 0⟩

/-- Math Workspace anchor: h-8c440b0ae82495ef

The scalar discriminant with the normalization in equation (17.1). -/
def binaryCubicDiscriminant [CommRing K] (f : MvPolynomial (Fin 2) K) : K :=
  (binaryCubicCoefficients f).discr

/-- Math Workspace anchor: h-8c440b0ae82495ef

The actual linear factor whose coefficients are the row u. -/
def binaryCubicLinearFactor [CommSemiring K] (u : Fin 2 → K) : MvPolynomial (Fin 2) K :=
  C (u 0) * X 0 + C (u 1) * X 1

/-- Math Workspace anchor: h-8c440b0ae82495ef

The two by two determinant of the rows u and v, with this order of rows. -/
def binaryCubicBracket [CommRing K] (u v : Fin 2 → K) : K :=
  u 0 * v 1 - v 0 * u 1

private theorem binaryCubic_natDegree_dehomogenize [CommSemiring K]
    {f : MvPolynomial (Fin 2) K} {n : ℕ} (hf : f.IsHomogeneous n) :
    (binaryCubicDehomogenize f).natDegree ≤ n := by
  rw [binaryCubicDehomogenize, f.as_sum]
  simp only [map_sum, aeval_monomial, Polynomial.algebraMap_eq]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [Finsupp.prod_fintype s (fun i k => ![Polynomial.X, (1 : Polynomial K)] i ^ k)
    (fun _ => pow_zero _)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_pow, mul_one]
  have hsum : s 0 + s 1 = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
      hf (mem_support_iff.mp hs)
  calc
    _ ≤ (Polynomial.C (f.coeff s)).natDegree + (Polynomial.X ^ s 0).natDegree :=
      Polynomial.natDegree_mul_le
    _ = (Polynomial.X ^ s 0).natDegree := by rw [Polynomial.natDegree_C, zero_add]
    _ ≤ s 0 := Polynomial.natDegree_X_pow_le _
    _ ≤ n := by omega

private theorem binaryCubic_eq_of_dehomogenize_eq [CommSemiring K]
    {f g : MvPolynomial (Fin 2) K} {n : ℕ} (hf : f.IsHomogeneous n)
    (hg : g.IsHomogeneous n) (h : binaryCubicDehomogenize f = binaryCubicDehomogenize g) :
    f = g := by
  calc
    f = (binaryCubicDehomogenize f).homogenize n :=
      (Polynomial.homogenize_eq_of_isHomogeneous hf rfl).symm
    _ = g := Polynomial.homogenize_eq_of_isHomogeneous hg h.symm

private theorem binaryCubic_dehomogenize_ofCoefficients [CommSemiring K] (c : Cubic K) :
    binaryCubicDehomogenize (binaryCubicOfCoefficients c) = c.toPoly :=
  Polynomial.aeval_homogenize_X_one _ (Polynomial.natDegree_le_of_degree_le ((Cubic.equiv (R := K)) c).2)

/-- Math Workspace anchor: h-8c440b0ae82495ef

The coefficient chart gives every degree-three homogeneous polynomial and recovers its coefficients. -/
theorem binaryCubic_coefficient_chart [CommSemiring K]
    (f : MvPolynomial (Fin 2) K) (hf : f.IsHomogeneous 3) :
    binaryCubicOfCoefficients (binaryCubicCoefficients f) = f := by
  let p : { p : Polynomial K // p.degree ≤ 3 } :=
    ⟨binaryCubicDehomogenize f, Polynomial.degree_le_of_natDegree_le
      (binaryCubic_natDegree_dehomogenize hf)⟩
  have h : (binaryCubicCoefficients f).toPoly = binaryCubicDehomogenize f :=
    congrArg Subtype.val ((Cubic.equiv (R := K)).apply_symm_apply p)
  exact Polynomial.homogenize_eq_of_isHomogeneous hf h.symm

/-- Math Workspace anchor: h-8c440b0ae82495ef

The ordinary coefficients are recovered from the homogenized cubic. -/
theorem binaryCubic_coefficients_ofCoefficients [CommSemiring K] (c : Cubic K) :
    binaryCubicCoefficients (binaryCubicOfCoefficients c) = c := by
  rw [binaryCubicCoefficients, binaryCubic_dehomogenize_ofCoefficients]
  exact (Cubic.equiv (R := K)).symm_apply_apply c

/-- Math Workspace anchor: h-8c440b0ae82495ef

The discriminant with ordinary coefficients is Mathlib's cubic discriminant, including its
sign and coefficients. -/
theorem binaryCubic_discriminant_ofCoefficients [CommRing K] (c : Cubic K) :
    binaryCubicDiscriminant (binaryCubicOfCoefficients c) = c.discr := by
  rw [binaryCubicDiscriminant, binaryCubic_coefficients_ofCoefficients]

/-- Math Workspace anchor: h-8c440b0ae82495ef

The homogenized cubic is the polynomial with the four ordinary monomials. -/
theorem binaryCubic_ofCoefficients_eq [CommSemiring K] (c : Cubic K) :
    binaryCubicOfCoefficients c =
      C c.a * X 0 ^ 3 + C c.b * X 0 ^ 2 * X 1 +
        C c.c * X 0 * X 1 ^ 2 + C c.d * X 1 ^ 3 := by
  apply binaryCubic_eq_of_dehomogenize_eq (n := 3)
  · exact Polynomial.isHomogeneous_homogenize _
  · have hx : (X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := isHomogeneous_X K _
    have hy : (X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := isHomogeneous_X K _
    exact (((hx.pow 3).C_mul _).add (((hx.pow 2).C_mul _).mul hy)).add
      ((hx.C_mul _).mul (hy.pow 2)) |>.add ((hy.pow 3).C_mul _)
  · rw [binaryCubic_dehomogenize_ofCoefficients]
    simp [binaryCubicDehomogenize, Cubic.toPoly, Polynomial.algebraMap_eq]

private theorem binaryCubic_linear_homogeneous [CommSemiring K] (u : Fin 2 → K) :
    (binaryCubicLinearFactor u).IsHomogeneous 1 :=
  ((isHomogeneous_X K _).C_mul _).add ((isHomogeneous_X K _).C_mul _)

private theorem binaryCubic_product_homogeneous [CommSemiring K] (u v w : Fin 2 → K) :
    (binaryCubicLinearFactor u * binaryCubicLinearFactor v * binaryCubicLinearFactor w).IsHomogeneous 3 :=
  ((binaryCubic_linear_homogeneous u).mul (binaryCubic_linear_homogeneous v)).mul
    (binaryCubic_linear_homogeneous w)

private theorem binaryCubic_dehomogenize_linear [CommSemiring K] (u : Fin 2 → K) :
    binaryCubicDehomogenize (binaryCubicLinearFactor u) =
      Polynomial.C (u 0) * Polynomial.X + Polynomial.C (u 1) := by
  simp [binaryCubicDehomogenize, binaryCubicLinearFactor, Polynomial.algebraMap_eq]

private def productCoefficients [CommSemiring K] (u v w : Fin 2 → K) : Cubic K :=
  ⟨u 0 * v 0 * w 0,
    u 1 * v 0 * w 0 + u 0 * v 1 * w 0 + u 0 * v 0 * w 1,
    u 0 * v 1 * w 1 + u 1 * v 0 * w 1 + u 1 * v 1 * w 0,
    u 1 * v 1 * w 1⟩

private theorem binaryCubic_product_coefficients [CommRing K] (u v w : Fin 2 → K) :
    binaryCubicCoefficients
        (binaryCubicLinearFactor u * binaryCubicLinearFactor v * binaryCubicLinearFactor w) =
      productCoefficients u v w := by
  have hp : binaryCubicDehomogenize
      (binaryCubicLinearFactor u * binaryCubicLinearFactor v * binaryCubicLinearFactor w) =
        (productCoefficients u v w).toPoly := by
    simp only [map_mul, binaryCubic_dehomogenize_linear, Cubic.toPoly, productCoefficients,
      map_add]
    ring
  rw [binaryCubicCoefficients, hp]
  exact (Cubic.equiv (R := K)).symm_apply_apply (productCoefficients u v w)

set_option maxHeartbeats 1000000 in
/-- Math Workspace anchor: h-8c440b0ae82495ef

The bracket identity, including factors at infinity and coincident factors. -/
theorem binaryCubic_discriminant_brackets [CommRing K] (u v w : Fin 2 → K) :
    binaryCubicDiscriminant
        (binaryCubicLinearFactor u * binaryCubicLinearFactor v * binaryCubicLinearFactor w) =
      binaryCubicBracket u v ^ 2 * binaryCubicBracket u w ^ 2 * binaryCubicBracket v w ^ 2 := by
  rw [binaryCubicDiscriminant, binaryCubic_product_coefficients]
  simp only [Cubic.discr, productCoefficients, binaryCubicBracket]
  ring

/-- Math Workspace anchor: h-8c440b0ae82495ef

Pullback by an actual two by two variable substitution z ↦ g z. -/
def binaryCubicSubstitution [CommSemiring K] (g : Matrix (Fin 2) (Fin 2) K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval fun i : Fin 2 => binaryCubicLinearFactor (g i)

/-- Math Workspace anchor: h-8c440b0ae82495ef

The substitution on the polynomial gives composition with g on its values. -/
theorem binaryCubic_eval_substitution [CommSemiring K] (g : Matrix (Fin 2) (Fin 2) K)
    (f : MvPolynomial (Fin 2) K) (z : Fin 2 → K) :
    aeval z (binaryCubicSubstitution g f) = aeval (g *ᵥ z) f := by
  rw [binaryCubicSubstitution, comp_aeval_apply]
  congr 2
  funext i
  simp [binaryCubicLinearFactor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Math Workspace anchor: h-8c440b0ae82495ef

Actual linear substitution preserves the homogeneous degree. -/
theorem binaryCubic_substitution_homogeneous [CommSemiring K] (g : Matrix (Fin 2) (Fin 2) K)
    {f : MvPolynomial (Fin 2) K} (hf : f.IsHomogeneous 3) :
    (binaryCubicSubstitution g f).IsHomogeneous 3 := by
  simpa only [binaryCubicSubstitution, one_mul] using
    hf.aeval (fun i => binaryCubicLinearFactor (g i)) (fun i => binaryCubic_linear_homogeneous (g i))

private theorem binaryCubic_substitution_linear [CommSemiring K]
    (g : Matrix (Fin 2) (Fin 2) K) (u : Fin 2 → K) :
    binaryCubicSubstitution g (binaryCubicLinearFactor u) =
      binaryCubicLinearFactor (u ᵥ* g) := by
  unfold binaryCubicSubstitution
  simp only [binaryCubicLinearFactor, map_add, map_mul, aeval_C, algebraMap_eq, aeval_X,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- Math Workspace anchor: h-8c440b0ae82495ef

Each bracket transforms by the determinant under right multiplication of its coefficient rows. -/
theorem binaryCubic_bracket_vecMul [CommRing K] (g : Matrix (Fin 2) (Fin 2) K)
    (u v : Fin 2 → K) :
    binaryCubicBracket (u ᵥ* g) (v ᵥ* g) = g.det * binaryCubicBracket u v := by
  simp only [binaryCubicBracket, Matrix.det_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

/-- Math Workspace anchor: h-8c440b0ae82495ef

Nonzero rows give the same projective linear factor exactly when their bracket vanishes. -/
theorem binaryCubic_bracket_eq_zero_iff [Field K] {u v : Fin 2 → K}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    binaryCubicBracket u v = 0 ↔ ∃ a : K, a ≠ 0 ∧ v = a • u := by
  constructor
  · intro h
    have heq : u 0 * v 1 = v 0 * u 1 := sub_eq_zero.mp h
    by_cases h0 : u 0 = 0
    · have h1 : u 1 ≠ 0 := by
        intro hz
        apply hu
        funext i
        fin_cases i
        · exact h0
        · exact hz
      have hv0 : v 0 = 0 := by
        have hprod : v 0 * u 1 = 0 := by simpa [h0] using heq.symm
        exact (mul_eq_zero.mp hprod).resolve_right h1
      have hrow : v = (v 1 / u 1) • u := by
        funext i
        fin_cases i
        · simp [hv0, h0]
        · simp [h1]
      refine ⟨v 1 / u 1, ?_, hrow⟩
      intro hzero
      exact hv (by simpa [hzero] using hrow)
    · have hrow : v = (v 0 / u 0) • u := by
        funext i
        fin_cases i
        · simp [h0]
        · change v 1 = v 0 / u 0 * u 1
          rw [div_mul_eq_mul_div, eq_div_iff h0, mul_comm (v 1)]
          exact heq
      refine ⟨v 0 / u 0, ?_, hrow⟩
      intro hzero
      exact hv (by simpa [hzero] using hrow)
  · rintro ⟨a, -, rfl⟩
    simp only [binaryCubicBracket, Pi.smul_apply, smul_eq_mul]
    ring

/-- Math Workspace anchor: h-8c440b0ae82495ef

Every homogeneous binary cubic over an algebraically closed field has three actual linear factors.
The argument pads a dehomogenized degree below three by factors y. -/
theorem binaryCubic_exists_linear_factors [Field K] [IsAlgClosed K]
    (f : MvPolynomial (Fin 2) K) (hf : f.IsHomogeneous 3) :
    ∃ u v w : Fin 2 → K,
      f = binaryCubicLinearFactor u * binaryCubicLinearFactor v * binaryCubicLinearFactor w := by
  classical
  let p := binaryCubicDehomogenize f
  have hp : p.natDegree ≤ 3 := binaryCubic_natDegree_dehomogenize hf
  have hs : p.Splits := IsAlgClosed.splits _
  have hc : p.roots.card = p.natDegree := Polynomial.splits_iff_card_roots.mp hs
  have hp3 : p.roots.card ≤ 3 := hc.trans_le hp
  have heq := hs.eq_prod_roots
  generalize hn : p.roots.card = n at hp3
  interval_cases n
  · have hroots : p.roots = 0 := Multiset.card_eq_zero.mp hn
    rw [hroots] at heq
    refine ⟨![0, p.leadingCoeff], ![0, 1], ![0, 1], ?_⟩
    apply binaryCubic_eq_of_dehomogenize_eq hf (binaryCubic_product_homogeneous _ _ _)
    change p = _
    simpa [binaryCubic_dehomogenize_linear] using heq
  · obtain ⟨r, hroots⟩ := Multiset.card_eq_one.mp hn
    rw [hroots] at heq
    refine ⟨![p.leadingCoeff, -(p.leadingCoeff * r)], ![0, 1], ![0, 1], ?_⟩
    apply binaryCubic_eq_of_dehomogenize_eq hf (binaryCubic_product_homogeneous _ _ _)
    change p = _
    conv_lhs => rw [heq]
    simp [binaryCubic_dehomogenize_linear]
    ring
  · obtain ⟨r, s, hroots⟩ := Multiset.card_eq_two.mp hn
    rw [hroots] at heq
    refine ⟨![p.leadingCoeff, -(p.leadingCoeff * r)], ![1, -s], ![0, 1], ?_⟩
    apply binaryCubic_eq_of_dehomogenize_eq hf (binaryCubic_product_homogeneous _ _ _)
    change p = _
    conv_lhs => rw [heq]
    simp [binaryCubic_dehomogenize_linear]
    ring
  · obtain ⟨r, s, t, hroots⟩ := Multiset.card_eq_three.mp hn
    rw [hroots] at heq
    refine ⟨![p.leadingCoeff, -(p.leadingCoeff * r)], ![1, -s], ![1, -t], ?_⟩
    apply binaryCubic_eq_of_dehomogenize_eq hf (binaryCubic_product_homogeneous _ _ _)
    change p = _
    conv_lhs => rw [heq]
    simp [binaryCubic_dehomogenize_linear]
    ring

/-- Math Workspace anchor: h-8c440b0ae82495ef

The discriminant is invariant under actual SL₂ substitution over an algebraically closed field. -/
theorem binaryCubic_discriminant_slInvariant [Field K] [IsAlgClosed K]
    (g : Matrix.SpecialLinearGroup (Fin 2) K) {f : MvPolynomial (Fin 2) K}
    (hf : f.IsHomogeneous 3) :
    binaryCubicDiscriminant (binaryCubicSubstitution (g : Matrix (Fin 2) (Fin 2) K) f) =
      binaryCubicDiscriminant f := by
  obtain ⟨u, v, w, rfl⟩ := binaryCubic_exists_linear_factors f hf
  simp only [map_mul, binaryCubic_substitution_linear, binaryCubic_discriminant_brackets,
    binaryCubic_bracket_vecMul, g.property, one_mul]

private theorem binaryCubic_linear_smul [CommSemiring K] (a : K) (u : Fin 2 → K) :
    binaryCubicLinearFactor (a • u) = C a * binaryCubicLinearFactor u := by
  simp [binaryCubicLinearFactor, mul_add, mul_assoc]

/-- Math Workspace anchor: h-8c440b0ae82495ef

For a nonzero binary cubic, vanishing is equivalent to having a repeated projective root,
represented by the square of a nonzero linear factor dividing the form. -/
theorem binaryCubic_discriminant_eq_zero_iff [Field K] [IsAlgClosed K]
    {f : MvPolynomial (Fin 2) K} (hf : f.IsHomogeneous 3) (hf0 : f ≠ 0) :
    binaryCubicDiscriminant f = 0 ↔
      ∃ u v : Fin 2 → K, u ≠ 0 ∧ v ≠ 0 ∧
        f = binaryCubicLinearFactor u ^ 2 * binaryCubicLinearFactor v := by
  constructor
  · obtain ⟨u, v, w, rfl⟩ := binaryCubic_exists_linear_factors f hf
    have hu : u ≠ 0 := by
      rintro rfl
      exact hf0 (by simp [binaryCubicLinearFactor])
    have hv : v ≠ 0 := by
      rintro rfl
      exact hf0 (by simp [binaryCubicLinearFactor])
    have hw : w ≠ 0 := by
      rintro rfl
      exact hf0 (by simp [binaryCubicLinearFactor])
    rw [binaryCubic_discriminant_brackets]
    simp only [mul_eq_zero, sq_eq_zero_iff]
    rintro ((huv | huw) | hvw)
    · obtain ⟨a, ha, rfl⟩ := (binaryCubic_bracket_eq_zero_iff hu hv).mp huv
      exact ⟨u, a • w, hu, smul_ne_zero ha hw, by
        simp only [pow_two, binaryCubic_linear_smul]
        ring⟩
    · obtain ⟨a, ha, rfl⟩ := (binaryCubic_bracket_eq_zero_iff hu hw).mp huw
      exact ⟨u, a • v, hu, smul_ne_zero ha hv, by
        simp only [pow_two, binaryCubic_linear_smul]
        ring⟩
    · obtain ⟨a, ha, rfl⟩ := (binaryCubic_bracket_eq_zero_iff hv hw).mp hvw
      exact ⟨v, a • u, hv, smul_ne_zero ha hu, by
        simp only [pow_two, binaryCubic_linear_smul]
        ring⟩
  · rintro ⟨u, v, -, -, rfl⟩
    rw [pow_two, binaryCubic_discriminant_brackets]
    simp [binaryCubicBracket]

end

end MathLibrary.InvariantTheory
