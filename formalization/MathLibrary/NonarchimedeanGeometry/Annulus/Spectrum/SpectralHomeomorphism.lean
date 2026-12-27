import MathLibrary.NonarchimedeanGeometry.Annulus.Spectrum.SpectralExtension

/-!
# The annulus as a closed radial subspace of the disc spectrum

Restriction and extension are inverse. Continuity of extension at every
annulus function follows from the uniform norm estimate on Laurent
approximations.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u v

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {a : K} [small : Fact (‖a‖ < 1)]

noncomputable local instance spectralHomeomorphismSeminormedCommRing : SeminormedCommRing (AnnulusAlgebra a) :=
  NormedCommRing.toSeminormedCommRing

noncomputable local instance spectralHomeomorphismSeminormedAddGroup : SeminormedAddCommGroup (AnnulusAlgebra a) :=
  (inferInstance : NormedAddCommGroup (AnnulusAlgebra a)).toSeminormedAddCommGroup

omit [IsUltrametricDist K] [CompleteSpace K] in
private theorem point_ext_apply {R : Type v} [SeminormedCommRing R] [Algebra K R]
    {x y : BerkovichPoint K R} (h : ∀ f : R, x f = y f) : x = y := by
  cases x
  cases y
  have equality := MulRingSeminorm.ext h
  cases equality
  rfl

/-- The restriction of an annulus point along the one-variable inclusion. -/
noncomputable def restrictAnnulusPoint (y : AnnulusPoint a) : BerkovichPoint K (DiscAlgebra K) where
  seminorm :=
    { toFun f := y (discToAnnulus a f)
      map_zero' := by change y.seminorm (discToAnnulus a 0) = 0; rw [map_zero, map_zero]
      map_one' := by change y.seminorm (discToAnnulus a 1) = 1; rw [map_one, map_one]
      neg' := fun f => by
        change y.seminorm (discToAnnulus a (-f)) = _
        rw [map_neg, map_neg_eq_map]
      map_mul' f g := by
        change y.seminorm (discToAnnulus a (f * g)) = _
        rw [map_mul, map_mul]
      add_le' f g := by
        change y.seminorm (discToAnnulus a (f + g)) ≤ _
        rw [map_add]
        exact map_add_le_add y.seminorm _ _ }
  isNonarchimedean := fun f g => by
    change y.seminorm (discToAnnulus a (f + g)) ≤ _
    rw [map_add]
    exact y.isNonarchimedean _ _
  extends_norm c := by
    change y.seminorm (discToAnnulus a (algebraMap K (DiscAlgebra K) c)) = ‖c‖
    rw [AlgHom.commutes, y.extends_norm]
  bounded := ⟨1, zero_lt_one, fun f => by
    change y (discToAnnulus a f) ≤ 1 * ‖f‖
    rw [one_mul, ← norm_discToAnnulus (a := a) f]
    exact y.apply_le_norm _⟩

theorem restrictAnnulusPoint_apply (y : AnnulusPoint a) (f : DiscAlgebra K) :
    restrictAnnulusPoint y f = y (discToAnnulus a f) := rfl

theorem annulusPoint_radius_bounds (y : AnnulusPoint a) :
    ‖a‖ ≤ y (annulusT a) ∧ y (annulusT a) ≤ 1 := by
  have hT := (y.apply_le_norm (annulusT a)).trans (norm_annulusT_le (a := a))
  have hU := (y.apply_le_norm (annulusU a)).trans (norm_annulusU_le (a := a))
  have hprod : y (annulusT a) * y (annulusU a) = ‖a‖ := by
    change y.seminorm (annulusT a) * y.seminorm (annulusU a) = ‖a‖
    rw [← map_mul, annulusT_mul_annulusU, y.extends_norm]
  exact ⟨hprod.symm.trans_le (mul_le_of_le_one_right (apply_nonneg _ _) hU), hT⟩

/-- Restriction takes values in the closed radial subset of the disc spectrum. -/
noncomputable def restrictToSpectralAnnulus (y : AnnulusPoint a) : DiscSpectralAnnulus a :=
  ⟨restrictAnnulusPoint y, by
    change ‖a‖ ≤ y (discToAnnulus a discT) ∧ y (discToAnnulus a discT) ≤ 1
    rw [discToAnnulus_T]
    exact annulusPoint_radius_bounds y⟩

theorem restrictToSpectralAnnulus_apply (y : AnnulusPoint a) (f : DiscAlgebra K) :
    (restrictToSpectralAnnulus y).val f = y (discToAnnulus a f) := rfl

theorem spectralRadius_restrict (y : AnnulusPoint a) :
    (spectralRadius (restrictToSpectralAnnulus y) : ℝ) = y (annulusT a) := by
  change y (discToAnnulus a discT) = _
  rw [discToAnnulus_T]

omit [CompleteSpace K] small in
private theorem annulusLaurentInclude_T_pow (h0 : a ≠ 0) (n : ℕ) :
    annulusLaurentInclude h0 (LaurentPolynomial.T (n : ℤ)) = annulusT a ^ n :=
  LaurentPolynomial.eval₂_T_n _ _ n

theorem annulusPoint_laurent_value (h0 : a ≠ 0) (y : AnnulusPoint a) (p : LaurentPolynomial K) :
    y (annulusLaurentInclude h0 p) = laurentPointValue (restrictToSpectralAnnulus y) p := by
  obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow p
  have h := congrArg (fun f => y.seminorm (annulusLaurentInclude h0 f)) hq
  change y.seminorm (annulusLaurentInclude h0 (Polynomial.toLaurent q)) =
    y.seminorm (annulusLaurentInclude h0 (p * LaurentPolynomial.T (n : ℤ))) at h
  rw [← discToAnnulus_polynomial a h0, map_mul, annulusLaurentInclude_T_pow h0,
    map_mul, map_pow] at h
  rw [laurentPointValue_of_shift h0 _ hq]
  change y.seminorm _ = y.seminorm (discToAnnulus a (discPolynomial q)) /
    (spectralRadius (restrictToSpectralAnnulus y) : ℝ) ^ n
  rw [spectralRadius_restrict]
  exact (eq_div_iff (pow_ne_zero n (by
    rw [← spectralRadius_restrict y]
    exact (radialRadius_pos h0 _).ne'))).mpr h.symm

omit [CompleteSpace K] in
private theorem continuous_discPoint_as_function (x : BerkovichPoint K (DiscAlgebra K)) :
    Continuous x := by
  have h : LipschitzWith 1 (fun p : DiscAlgebra K => x p) :=
    LipschitzWith.of_dist_le_mul (fun p q => by
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      obtain ⟨u, rfl⟩ := discOfCoefficients_surjective p
      obtain ⟨v, rfl⟩ := discOfCoefficients_surjective q
      have h := x.abs_sub_apply_le_norm_sub (discOfCoefficients u) (discOfCoefficients v)
      have hsub : discOfCoefficients u - discOfCoefficients v = discOfCoefficients (u - v) := by
        rw [sub_eq_add_neg, ← discOfCoefficients_neg, ← discOfCoefficients_add, sub_eq_add_neg]
      rw [hsub, norm_discOfCoefficients] at h
      exact h.trans_eq ((dist_eq_norm u v).symm.trans
        ((isometry_discOfCoefficients (K := K)).dist_eq u v).symm))
  exact h.continuous

theorem restrict_extendDiscPoint (h0 : a ≠ 0) (x : DiscSpectralAnnulus a) :
    restrictToSpectralAnnulus (extendDiscPoint h0 x) = x := by
  apply Subtype.ext
  apply point_ext_apply
  have polynomial_eq (p : Polynomial K) :
      (restrictToSpectralAnnulus (extendDiscPoint h0 x)).val (discPolynomial p) = x.val (discPolynomial p) := by
    rw [restrictToSpectralAnnulus_apply, discToAnnulus_polynomial a h0,
      extendDiscPoint_apply, spectralValue_on_laurent, laurentPointValue_polynomial h0]
    rfl
  exact congrFun ((dense_discPolynomial (K := K)).equalizer
    (continuous_discPoint_as_function (restrictToSpectralAnnulus (extendDiscPoint h0 x)).val)
    (continuous_discPoint_as_function x.val) (funext polynomial_eq))

theorem extend_restrictAnnulusPoint (h0 : a ≠ 0) (y : AnnulusPoint a) :
    extendDiscPoint h0 (restrictToSpectralAnnulus y) = y := by
  apply point_ext_apply
  intro f
  let x := restrictToSpectralAnnulus y
  by_contra neq
  have positive : 0 < |extendDiscPoint h0 x f - y f| := abs_pos.mpr (sub_ne_zero.mpr neq)
  obtain ⟨p, hp⟩ := exists_laurent_annulus_approximation h0 f (half_pos positive)
  let q := annulusLaurentInclude h0 p
  have hq : extendDiscPoint h0 x q = y q := by
    rw [extendDiscPoint_apply, spectralValue_on_laurent, annulusPoint_laurent_value]
  have h₁ := (extendDiscPoint h0 x).abs_sub_apply_le_norm_sub f q
  have h₂ := y.abs_sub_apply_le_norm_sub q f
  rw [norm_sub_rev q f] at h₂
  have triangle : |extendDiscPoint h0 x f - y f| ≤
      |extendDiscPoint h0 x f - extendDiscPoint h0 x q| + |y q - y f| := by
    rw [hq]
    calc
      |extendDiscPoint h0 x f - y f| = |(extendDiscPoint h0 x f - y q) + (y q - y f)| := by
        rw [sub_add_sub_cancel]
      _ ≤ _ := abs_add_le _ _
  exact (not_lt_of_ge (triangle.trans (add_le_add h₁ h₂)))
    (by simpa only [add_halves] using add_lt_add hp hp)

theorem continuous_restrictToSpectralAnnulus :
    Continuous (restrictToSpectralAnnulus : AnnulusPoint a → DiscSpectralAnnulus a) := by
  apply Continuous.subtype_mk
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  exact BerkovichPoint.continuous_apply (discToAnnulus a f)

theorem continuous_extendDiscPoint (h0 : a ≠ 0) :
    Continuous (extendDiscPoint h0 : DiscSpectralAnnulus a → AnnulusPoint a) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro f
  rw [continuous_iff_continuousAt]
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨p, hp⟩ := exists_laurent_annulus_approximation h0 f
    (show 0 < ε / 3 from div_pos hε zero_lt_three)
  have estimate (z : DiscSpectralAnnulus a) :
      |spectralValue h0 z f - laurentPointValue z p| ≤ ‖f - annulusLaurentInclude h0 p‖ := by
    rw [← spectralValue_on_laurent h0 z p]
    exact spectralValue_abs_sub_le h0 z _ _
  have continuity := Metric.tendsto_nhds.mp ((continuous_laurentPointValue h0 p).continuousAt (x := x))
    (ε / 3) (div_pos hε zero_lt_three)
  filter_upwards [continuity] with z hz
  rw [Real.dist_eq] at hz ⊢
  change |spectralValue h0 z f - spectralValue h0 x f| < ε
  let A := spectralValue h0 z f - laurentPointValue z p
  let B := laurentPointValue z p - laurentPointValue x p
  let C := laurentPointValue x p - spectralValue h0 x f
  have eq : spectralValue h0 z f - spectralValue h0 x f = A + B + C := by dsimp [A, B, C]; ring
  have ht : |A| ≤ ‖f - annulusLaurentInclude h0 p‖ := estimate z
  have hs : |C| ≤ ‖f - annulusLaurentInclude h0 p‖ := by
    change |laurentPointValue x p - spectralValue h0 x f| ≤ _
    rw [abs_sub_comm]
    exact estimate x
  have hB : |B| < ε / 3 := hz
  calc
    |spectralValue h0 z f - spectralValue h0 x f| = |A + B + C| := congrArg abs eq
    _ ≤ |A + B| + |C| := abs_add_le (A + B) C
    _ ≤ |A| + |B| + |C| := add_le_add (abs_add_le A B) le_rfl
    _ < ε := by linarith

/--
Math Workspace anchor: #h-3f0eb9750bddce28

Restriction identifies the Berkovich spectrum of the closed annulus with
the corresponding radial subspace of the disc spectrum, with the pointwise
topologies on both sides.
-/
noncomputable def annulusSpectrumHomeomorphism (h0 : a ≠ 0) :
    AnnulusPoint a ≃ₜ DiscSpectralAnnulus a where
  toFun := restrictToSpectralAnnulus
  invFun := extendDiscPoint h0
  left_inv := extend_restrictAnnulusPoint h0
  right_inv := restrict_extendDiscPoint h0
  continuous_toFun := continuous_restrictToSpectralAnnulus
  continuous_invFun := continuous_extendDiscPoint h0

end MathLibrary.NonarchimedeanGeometry.Annulus
