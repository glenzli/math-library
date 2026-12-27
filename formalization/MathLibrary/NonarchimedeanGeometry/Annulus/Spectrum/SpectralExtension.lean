import MathLibrary.NonarchimedeanGeometry.Annulus.Spectrum.LaurentSeminorm

/-!
# Continuous extension of Laurent seminorms

The infimum formula extends the Laurent seminorm with Lipschitz constant one.
Density then preserves multiplicativity and the nonarchimedean triangle
inequality.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {a : K} [small : Fact (‖a‖ < 1)]

-- Use the metric and norm of the constructed Banach quotient.
noncomputable local instance spectralExtensionSeminormedCommRing : SeminormedCommRing (AnnulusAlgebra a) :=
  NormedCommRing.toSeminormedCommRing

noncomputable local instance spectralExtensionSeminormedAddGroup : SeminormedAddCommGroup (AnnulusAlgebra a) :=
  (inferInstance : NormedAddCommGroup (AnnulusAlgebra a)).toSeminormedAddCommGroup

/-- Berkovich points of the annulus with its quotient norm. -/
abbrev AnnulusPoint (a : K) [Fact (‖a‖ < 1)] := BerkovichPoint K (AnnulusAlgebra a)

/-- The norm-continuous extension of a Laurent seminorm. -/
noncomputable def spectralValue (h0 : a ≠ 0) (x : DiscSpectralAnnulus a) (y : AnnulusAlgebra a) : ℝ :=
  sInf (Set.range (fun p : LaurentPolynomial K =>
    laurentPointValue x p + ‖y - annulusLaurentInclude h0 p‖))

private theorem spectralValue_bddBelow (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    (y : AnnulusAlgebra a) :
    BddBelow (Set.range (fun p : LaurentPolynomial K =>
      laurentPointValue x p + ‖y - annulusLaurentInclude h0 p‖)) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact add_nonneg (laurentPointValue_nonneg h0 x p) (norm_nonneg _)⟩

theorem spectralValue_le_approximation (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    (y : AnnulusAlgebra a) (p : LaurentPolynomial K) :
    spectralValue h0 x y ≤ laurentPointValue x p + ‖y - annulusLaurentInclude h0 p‖ :=
  csInf_le (spectralValue_bddBelow h0 x y) (Set.mem_range_self p)

theorem spectralValue_on_laurent (h0 : a ≠ 0) (x : DiscSpectralAnnulus a) (p : LaurentPolynomial K) :
    spectralValue h0 x (annulusLaurentInclude h0 p) = laurentPointValue x p := by
  apply le_antisymm
  · simpa only [sub_self, norm_zero, add_zero] using
      spectralValue_le_approximation h0 x (annulusLaurentInclude h0 p) p
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨q, rfl⟩
    have h := (abs_le.mp (laurentPointValue_abs_sub_le h0 x p q)).2
    linarith

theorem spectralValue_abs_sub_le (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    (y z : AnnulusAlgebra a) : |spectralValue h0 x y - spectralValue h0 x z| ≤ ‖y - z‖ := by
  have side (u v : AnnulusAlgebra a) : spectralValue h0 x u - ‖u - v‖ ≤ spectralValue h0 x v := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨p, rfl⟩
    have h := spectralValue_le_approximation h0 x u p
    have triangle : ‖u - annulusLaurentInclude h0 p‖ ≤ ‖u - v‖ + ‖v - annulusLaurentInclude h0 p‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (u - v) (v - annulusLaurentInclude h0 p)
    linarith
  have hy := side y z
  have hz := side z y
  rw [norm_sub_rev z y] at hz
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def spectralApproximation (h0 : a ≠ 0) (y : AnnulusAlgebra a)
    (n : ℕ) : LaurentPolynomial K :=
  Classical.choose (exists_laurent_annulus_approximation h0 y
    (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)))

private theorem spectralApproximation_error (h0 : a ≠ 0) (y : AnnulusAlgebra a) :
    Tendsto (fun n : ℕ => ‖annulusLaurentInclude h0 (spectralApproximation h0 y n) - y‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => norm_nonneg (annulusLaurentInclude h0 (spectralApproximation h0 y n) - y))
    ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  rw [norm_sub_rev]
  exact (Classical.choose_spec (exists_laurent_annulus_approximation h0 y
    (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)))).le

private theorem tendsto_spectralValue_of_error (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    {u : ℕ → AnnulusAlgebra a} {y : AnnulusAlgebra a}
    (hu : Tendsto (fun n => ‖u n - y‖) atTop (𝓝 0)) :
    Tendsto (fun n => spectralValue h0 x (u n)) atTop (𝓝 (spectralValue h0 x y)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hu ε hε] with n hn
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (u n - y))] at hn
  rw [Real.dist_eq]
  exact (spectralValue_abs_sub_le h0 x _ _).trans_lt hn

private theorem tendsto_product_error {u v : ℕ → AnnulusAlgebra a} {y z : AnnulusAlgebra a}
    (hu : Tendsto (fun n => ‖u n - y‖) atTop (𝓝 0))
    (hv : Tendsto (fun n => ‖v n - z‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖u n * v n - y * z‖) atTop (𝓝 0) := by
  have h (n : ℕ) : ‖u n * v n - y * z‖ ≤
      ‖u n - y‖ * (‖z‖ + ‖v n - z‖) + ‖y‖ * ‖v n - z‖ := by
    have h₁ : ‖v n‖ ≤ ‖z‖ + ‖v n - z‖ := by
      calc
        ‖v n‖ = ‖v n - z + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖v n - z‖ + ‖z‖ := norm_add_le _ _
        _ = ‖z‖ + ‖v n - z‖ := add_comm _ _
    have eq : u n * v n - y * z = (u n - y) * v n + y * (v n - z) := by ring
    rw [eq]
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))) (norm_mul_le _ _))
  refine squeeze_zero (fun n => norm_nonneg (u n * v n - y * z)) h ?_
  simpa only [add_zero, zero_mul, mul_zero] using
    (hu.mul ((tendsto_const_nhds (x := ‖z‖)).add hv)).add
      ((tendsto_const_nhds (x := ‖y‖)).mul hv)

theorem spectralValue_mul (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    (y z : AnnulusAlgebra a) : spectralValue h0 x (y * z) = spectralValue h0 x y * spectralValue h0 x z := by
  let u n := annulusLaurentInclude h0 (spectralApproximation h0 y n)
  let v n := annulusLaurentInclude h0 (spectralApproximation h0 z n)
  have hu : Tendsto (fun n => ‖u n - y‖) atTop (𝓝 0) := spectralApproximation_error h0 y
  have hv : Tendsto (fun n => ‖v n - z‖) atTop (𝓝 0) := spectralApproximation_error h0 z
  have eq (n : ℕ) : spectralValue h0 x (u n * v n) = spectralValue h0 x (u n) * spectralValue h0 x (v n) := by
    simp only [u, v, ← map_mul, spectralValue_on_laurent, laurentPointValue_mul h0]
  exact tendsto_nhds_unique (tendsto_spectralValue_of_error h0 x (tendsto_product_error hu hv))
    (((tendsto_spectralValue_of_error h0 x hu).mul (tendsto_spectralValue_of_error h0 x hv)).congr
      (fun n => (eq n).symm))

theorem spectralValue_neg (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    (y : AnnulusAlgebra a) : spectralValue h0 x (-y) = spectralValue h0 x y := by
  let u n := annulusLaurentInclude h0 (spectralApproximation h0 y n)
  have hu : Tendsto (fun n => ‖u n - y‖) atTop (𝓝 0) := spectralApproximation_error h0 y
  have hneg : Tendsto (fun n => ‖-u n - -y‖) atTop (𝓝 0) :=
    hu.congr (fun n => by
      have heq : -u n - -y = -(u n - y) := by abel
      rw [heq, norm_neg])
  have eq (n : ℕ) : spectralValue h0 x (-u n) = spectralValue h0 x (u n) := by
    simp only [u, ← map_neg, spectralValue_on_laurent, laurentPointValue_neg h0]
  exact tendsto_nhds_unique (tendsto_spectralValue_of_error h0 x hneg)
    ((tendsto_spectralValue_of_error h0 x hu).congr (fun n => (eq n).symm))

theorem spectralValue_add_le (h0 : a ≠ 0) (x : DiscSpectralAnnulus a)
    (y z : AnnulusAlgebra a) :
    spectralValue h0 x (y + z) ≤ max (spectralValue h0 x y) (spectralValue h0 x z) := by
  let u n := annulusLaurentInclude h0 (spectralApproximation h0 y n)
  let v n := annulusLaurentInclude h0 (spectralApproximation h0 z n)
  have hu : Tendsto (fun n => ‖u n - y‖) atTop (𝓝 0) := spectralApproximation_error h0 y
  have hv : Tendsto (fun n => ‖v n - z‖) atTop (𝓝 0) := spectralApproximation_error h0 z
  have hadd : Tendsto (fun n => ‖u n + v n - (y + z)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => norm_nonneg (u n + v n - (y + z))) ?_ (by simpa using hu.add hv)
    intro n
    simpa only [sub_add_sub_comm] using norm_add_le (u n - y) (v n - z)
  have hle (n : ℕ) : spectralValue h0 x (u n + v n) ≤ max (spectralValue h0 x (u n)) (spectralValue h0 x (v n)) := by
    simpa only [u, v, ← map_add, spectralValue_on_laurent] using
      laurentPointValue_add_le h0 x (spectralApproximation h0 y n) (spectralApproximation h0 z n)
  exact le_of_tendsto_of_tendsto (tendsto_spectralValue_of_error h0 x hadd)
    ((tendsto_spectralValue_of_error h0 x hu).max (tendsto_spectralValue_of_error h0 x hv))
    (Eventually.of_forall hle)

theorem spectralValue_scalar (h0 : a ≠ 0) (x : DiscSpectralAnnulus a) (c : K) :
    spectralValue h0 x (algebraMap K (AnnulusAlgebra a) c) = ‖c‖ := by
  rw [← annulusLaurentInclude_C h0, spectralValue_on_laurent, ← Polynomial.toLaurent_C,
    laurentPointValue_polynomial h0, discPolynomialSeminorm_C]

theorem spectralValue_le_norm (h0 : a ≠ 0) (x : DiscSpectralAnnulus a) (y : AnnulusAlgebra a) :
    spectralValue h0 x y ≤ ‖y‖ := by
  have h := spectralValue_le_approximation h0 x y (LaurentPolynomial.C 0)
  rw [← Polynomial.toLaurent_C, laurentPointValue_polynomial h0, discPolynomialSeminorm_C,
    Polynomial.toLaurent_C, annulusLaurentInclude_C h0, map_zero, norm_zero, zero_add, sub_zero] at h
  exact h

theorem spectralValue_nonneg (h0 : a ≠ 0) (x : DiscSpectralAnnulus a) (y : AnnulusAlgebra a) :
    0 ≤ spectralValue h0 x y :=
  by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨p, rfl⟩
    exact add_nonneg (laurentPointValue_nonneg h0 x p) (norm_nonneg _)

/-- The extension gives a bounded annulus point. -/
noncomputable def extendDiscPoint (h0 : a ≠ 0) (x : DiscSpectralAnnulus a) : AnnulusPoint a where
  seminorm :=
    { toFun := spectralValue h0 x
      map_zero' := by rw [← map_zero (algebraMap K (AnnulusAlgebra a)), spectralValue_scalar, norm_zero]
      map_one' := by rw [← map_one (algebraMap K (AnnulusAlgebra a)), spectralValue_scalar, norm_one]
      neg' := spectralValue_neg h0 x
      map_mul' := spectralValue_mul h0 x
      add_le' y z := (spectralValue_add_le h0 x y z).trans
        (max_le_add_of_nonneg (spectralValue_nonneg h0 x y) (spectralValue_nonneg h0 x z)) }
  isNonarchimedean := spectralValue_add_le h0 x
  extends_norm := spectralValue_scalar h0 x
  bounded := ⟨1, zero_lt_one, fun y => by simpa only [one_mul] using spectralValue_le_norm h0 x y⟩

theorem extendDiscPoint_apply (h0 : a ≠ 0) (x : DiscSpectralAnnulus a) (y : AnnulusAlgebra a) :
    extendDiscPoint h0 x y = spectralValue h0 x y :=
  rfl

end MathLibrary.NonarchimedeanGeometry.Annulus
