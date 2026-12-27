import MathLibrary.NonarchimedeanGeometry.Annulus.Radial.LaurentInAnnulus
import MathLibrary.NonarchimedeanGeometry.BoundedSeminorm

/-!
# Radial Gauss points of the annulus

The finite Laurent Gauss theorem extends by approximation in the quotient
norm. The resulting multiplicative norms give bounded Berkovich points,
including the two endpoint norms whose maximum is the quotient norm.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {a : K} [small : Fact (‖a‖ < 1)]

-- Use the exact normed ring constructed from the axis representatives in
-- every seminorm and norm inequality in this module.
noncomputable local instance : SeminormedCommRing (AnnulusAlgebra a) :=
  NormedCommRing.toSeminormedCommRing

noncomputable local instance : SeminormedAddCommGroup (AnnulusAlgebra a) :=
  (inferInstance : NormedAddCommGroup (AnnulusAlgebra a)).toSeminormedAddCommGroup

private theorem positive_error_radius (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) :=
  one_div_pos.mpr ((Nat.cast_nonneg n).trans_lt (lt_add_one (n : ℝ)))

private noncomputable def approximant (h0 : a ≠ 0) (x : AnnulusAlgebra a) (n : ℕ) :
    LaurentPolynomial K :=
  Classical.choose (exists_laurent_annulus_approximation h0 x (positive_error_radius n))

private theorem approximant_error (h0 : a ≠ 0) (x : AnnulusAlgebra a) :
    Tendsto (fun n : ℕ => ‖annulusLaurentInclude h0 (approximant h0 x n) - x‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => norm_nonneg (annulusLaurentInclude h0 (approximant h0 x n) - x))
    ?_ tendsto_one_div_add_atTop_nhds_zero_nat
  intro n
  rw [norm_sub_rev]
  exact (Classical.choose_spec (exists_laurent_annulus_approximation h0 x (positive_error_radius n))).le

private theorem radialGauss_tendsto_of_error (h0 : a ≠ 0) (r : Radius a)
    {v : ℕ → AnnulusAlgebra a} {x : AnnulusAlgebra a}
    (hv : Tendsto (fun n => ‖v n - x‖) atTop (𝓝 0)) :
    Tendsto (fun n => radialGauss r (v n)) atTop (𝓝 (radialGauss r x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with n hn
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (v n - x))] at hn
  rw [Real.dist_eq]
  exact (radialGauss_abs_sub_le h0 r _ _).trans_lt hn

private theorem norm_mul_diff_bound (v w x y : AnnulusAlgebra a) :
    ‖v * w - x * y‖ ≤ ‖v - x‖ * (‖y‖ + ‖w - y‖) + ‖x‖ * ‖w - y‖ := by
  have identity : v * w - x * y = (v - x) * w + x * (w - y) := by ring
  have bound_w : ‖w‖ ≤ ‖y‖ + ‖w - y‖ := by
    calc
      ‖w‖ = ‖w - y + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - y‖ + ‖y‖ := norm_add_le _ _
      _ = ‖y‖ + ‖w - y‖ := add_comm _ _
  rw [identity]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left bound_w (norm_nonneg _))) (norm_mul_le _ _))

private theorem error_of_product {v w : ℕ → AnnulusAlgebra a} {x y : AnnulusAlgebra a}
    (hv : Tendsto (fun n => ‖v n - x‖) atTop (𝓝 0))
    (hw : Tendsto (fun n => ‖w n - y‖) atTop (𝓝 0)) :
    Tendsto (fun n => ‖v n * w n - x * y‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => norm_nonneg (v n * w n - x * y))
    (fun n => norm_mul_diff_bound (v n) (w n) x y) ?_
  simpa only [add_zero, zero_mul, mul_zero] using
    (hv.mul ((tendsto_const_nhds (x := ‖y‖)).add hw)).add
      ((tendsto_const_nhds (x := ‖x‖)).mul hw)

/-- The radial norm is multiplicative for general analytic functions on the annulus. -/
theorem radialGauss_mul (h0 : a ≠ 0) (r : Radius a) (x y : AnnulusAlgebra a) :
    radialGauss r (x * y) = radialGauss r x * radialGauss r y := by
  let v (n : ℕ) := annulusLaurentInclude h0 (approximant h0 x n)
  let w (n : ℕ) := annulusLaurentInclude h0 (approximant h0 y n)
  have hv : Tendsto (fun n => ‖v n - x‖) atTop (𝓝 0) := approximant_error h0 x
  have hw : Tendsto (fun n => ‖w n - y‖) atTop (𝓝 0) := approximant_error h0 y
  have follows_mul (n : ℕ) : radialGauss r (v n * w n) = radialGauss r (v n) * radialGauss r (w n) := by
    simp only [v, w, ← map_mul, radialGauss_laurent h0, laurentGauss_mul (radialRadius_pos h0 r)]
  exact tendsto_nhds_unique (radialGauss_tendsto_of_error h0 r (error_of_product hv hw))
    (((radialGauss_tendsto_of_error h0 r hv).mul (radialGauss_tendsto_of_error h0 r hw)).congr
      (fun n => (follows_mul n).symm))

/-- The bounded multiplicative seminorm attached to an admissible radius. -/
noncomputable def radialBerkovichPoint (h0 : a ≠ 0) (r : Radius a) :
    BerkovichPoint K (AnnulusAlgebra a) where
  seminorm :=
    { toFun := radialGauss r
      map_zero' := radialGauss_zero r
      add_le' := fun x y => (radialGauss_add_le h0 r x y).trans
        (max_le_add_of_nonneg (radialGauss_nonneg h0 r x) (radialGauss_nonneg h0 r y))
      neg' := radialGauss_neg r
      map_one' := by
        rw [← map_one (algebraMap K (AnnulusAlgebra a)), radialGauss_scalar h0, norm_one]
      map_mul' := radialGauss_mul h0 r }
  isNonarchimedean := radialGauss_add_le h0 r
  extends_norm := radialGauss_scalar h0 r
  bounded := ⟨1, zero_lt_one, fun x => by simpa only [one_mul] using radialGauss_le_quotient h0 r x⟩

theorem radialBerkovichPoint_apply (h0 : a ≠ 0) (r : Radius a) (x : AnnulusAlgebra a) :
    radialBerkovichPoint h0 r x = radialGauss r x := rfl

theorem norm_pow_annulus (h0 : a ≠ 0) (x : AnnulusAlgebra a) (n : ℕ) :
    ‖x ^ n‖ = ‖x‖ ^ n := by
  have hpow (r : Radius a) : radialGauss r (x ^ n) = radialGauss r x ^ n :=
    map_pow (radialBerkovichPoint h0 r).seminorm x n
  rw [norm_eq_max_radialGauss h0 (x ^ n), norm_eq_max_radialGauss h0 x, hpow, hpow]
  rcases le_total (radialGauss (innerRadius a) x) (radialGauss (outerRadius a) x) with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (radialGauss_nonneg h0 _ _) h n)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ (radialGauss_nonneg h0 _ _) h n)]

/--
Math Workspace anchor: #h-81ad9102a506bfed

The radial Gauss point is induced by a multiplicative norm extending the
ground field's absolute value. Its coordinates have the claimed radial
values, and the maximum of the endpoint norms is the quotient norm.
-/
theorem radial_gauss_point (h0 : a ≠ 0) (r : Radius a) :
    (∀ x : AnnulusAlgebra a, radialGauss r x = 0 ↔ x = 0) ∧
      (∀ x y : AnnulusAlgebra a, radialGauss r (x * y) = radialGauss r x * radialGauss r y) ∧
      (∀ c : K, radialGauss r (algebraMap K (AnnulusAlgebra a) c) = ‖c‖) ∧
      radialGauss r (annulusT a) = (r : ℝ) ∧
      radialGauss r (annulusU a) = ‖a‖ / (r : ℝ) ∧
      (∀ x : AnnulusAlgebra a, ‖x‖ = max (radialGauss (innerRadius a) x) (radialGauss (outerRadius a) x)) :=
  ⟨radialGauss_eq_zero_iff h0 r, radialGauss_mul h0 r, radialGauss_scalar h0 r, radialGauss_T h0 r,
    radialGauss_U h0 r, norm_eq_max_radialGauss h0⟩

end MathLibrary.NonarchimedeanGeometry.Annulus
