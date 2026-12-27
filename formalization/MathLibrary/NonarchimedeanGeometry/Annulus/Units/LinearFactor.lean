import MathLibrary.NonarchimedeanGeometry.Annulus.Radial.RadialPoint
import MathLibrary.NonarchimedeanGeometry.Annulus.Evaluation.AnnulusPoints

/-!
# Invertibility of a linear factor on the annulus

Inside or outside the closed radial interval a geometric series gives the
inverse and its exact quotient norm. Evaluation at a point in the closed
interval proves noninvertibility, including at its boundaries.
-/

open Filter
open scoped Topology

namespace MathLibrary.NonarchimedeanGeometry.Annulus

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {a : K} [small : Fact (‖a‖ < 1)]

noncomputable local instance linearFactorSeminormedCommRing : SeminormedCommRing (AnnulusAlgebra a) :=
  NormedCommRing.toSeminormedCommRing

noncomputable local instance linearFactorSeminormedAddGroup : SeminormedAddCommGroup (AnnulusAlgebra a) :=
  (inferInstance : NormedAddCommGroup (AnnulusAlgebra a)).toSeminormedAddCommGroup

private theorem norm_coordinate_T (h0 : a ≠ 0) : ‖annulusT a‖ = 1 := by
  rw [norm_eq_max_radialGauss h0, radialGauss_T h0, radialGauss_T h0]
  exact max_eq_right small.out.le

private theorem norm_coordinate_U (h0 : a ≠ 0) : ‖annulusU a‖ = 1 := by
  rw [norm_eq_max_radialGauss h0, radialGauss_U h0, radialGauss_U h0]
  change max (‖a‖ / ‖a‖) (‖a‖ / 1) = _
  rw [div_self (norm_ne_zero_iff.mpr h0), div_one, max_eq_left small.out.le]

private theorem norm_scalar_mul_annulus (c : K) (y : AnnulusAlgebra a) :
    ‖algebraMap K (AnnulusAlgebra a) c * y‖ = ‖c‖ * ‖y‖ := by
  rw [← Algebra.smul_def]
  change ‖axisEquiv (a := a) small.out (c • y)‖ = ‖c‖ * ‖axisEquiv (a := a) small.out y‖
  rw [map_smul, norm_smul]

private theorem radialGauss_one_sub (h0 : a ≠ 0) (r : Radius a) (z : AnnulusAlgebra a)
    (hz : ‖z‖ < 1) : radialGauss r (1 - z) = 1 := by
  have hsmall := (radialGauss_le_quotient h0 r z).trans_lt hz
  have hone : radialGauss r (1 : AnnulusAlgebra a) = 1 := by
    rw [← map_one (algebraMap K (AnnulusAlgebra a)), radialGauss_scalar h0, norm_one]
  have upper := radialGauss_add_le h0 r 1 (-z)
  rw [← sub_eq_add_neg, hone, radialGauss_neg, max_eq_left hsmall.le] at upper
  have lower := radialGauss_add_le h0 r (1 - z) z
  rw [sub_add_cancel, hone] at lower
  apply le_antisymm upper
  by_contra! h
  exact (not_lt_of_ge lower) (max_lt h hsmall)

private theorem geometric_sum_mul (z : AnnulusAlgebra a) (n : ℕ) :
    (∑ k ∈ Finset.range n, z ^ k) * (1 - z) = 1 - z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

private theorem geometric_inverse (h0 : a ≠ 0) (z : AnnulusAlgebra a) (hz : ‖z‖ < 1) :
    ∃ g : AnnulusAlgebra a, (1 - z) * g = 1 ∧ (∀ r : Radius a, radialGauss r g = 1) ∧
      Tendsto (fun n : ℕ => ‖(∑ k ∈ Finset.range n, z ^ k) - g‖) atTop (𝓝 0) := by
  let g := Ring.inverse (1 - z)
  have unit : IsUnit (1 - z) := isUnit_one_sub_of_norm_lt_one hz
  have inv : (1 - z) * g = 1 := Ring.mul_inverse_cancel _ unit
  refine ⟨g, inv, ?_, ?_⟩
  · intro r
    have mapped := congrArg (radialGauss r) inv
    have hone : radialGauss r (1 : AnnulusAlgebra a) = 1 := by
      rw [← map_one (algebraMap K (AnnulusAlgebra a)), radialGauss_scalar h0, norm_one]
    rw [radialGauss_mul h0, radialGauss_one_sub h0 r z hz, hone, one_mul] at mapped
    exact mapped
  · have error (n : ℕ) : (∑ k ∈ Finset.range n, z ^ k) - g = -(z ^ n * g) := by
      have step := congrArg (fun u : AnnulusAlgebra a => u * g) (geometric_sum_mul z n)
      change ((∑ k ∈ Finset.range n, z ^ k) * (1 - z)) * g = (1 - z ^ n) * g at step
      rw [mul_assoc, inv, mul_one, sub_mul, one_mul] at step
      rw [step]
      abel
    refine squeeze_zero (g := fun n : ℕ => ‖z‖ ^ n * ‖g‖)
      (fun n => norm_nonneg ((∑ k ∈ Finset.range n, z ^ k) - g)) ?_ ?_
    · intro n
      rw [error, norm_neg]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_pow_le _ _) (norm_nonneg g))
    · simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).mul
        (tendsto_const_nhds (x := ‖g‖))

private theorem inverse_from_geometric (h0 : a ≠ 0) (d s z : AnnulusAlgebra a)
    (h : d * s = 1 - z) (hz : ‖z‖ < 1) :
    ∃ g : AnnulusAlgebra a, d * g = 1 ∧ ‖g‖ = ‖s‖ ∧
      Tendsto (fun n : ℕ => ‖(∑ k ∈ Finset.range n, s * z ^ k) - g‖) atTop (𝓝 0) := by
  obtain ⟨w, hw, hradial, ht⟩ := geometric_inverse h0 z hz
  refine ⟨s * w, by rw [← mul_assoc, h, hw], ?_, ?_⟩
  · rw [norm_eq_max_radialGauss h0 (s * w), norm_eq_max_radialGauss h0 s,
      radialGauss_mul h0, radialGauss_mul h0, hradial, hradial, mul_one, mul_one]
  · refine squeeze_zero (g := fun n : ℕ => ‖s‖ * ‖(∑ k ∈ Finset.range n, z ^ k) - w‖)
      (fun n => norm_nonneg ((∑ k ∈ Finset.range n, s * z ^ k) - s * w)) ?_ ?_
    · intro n
      rw [← Finset.mul_sum, ← mul_sub]
      exact norm_mul_le _ _
    · simpa only [mul_zero] using (tendsto_const_nhds (x := ‖s‖)).mul ht

/-- Math Workspace anchor: #h-dc47a5fc4ada8bd0 — the outer inverse series and its quotient norm. -/
theorem inverse_linearFactor_outer (h0 : a ≠ 0) (c : K) (hc : 1 < ‖c‖) :
    ∃ g : AnnulusAlgebra a, (annulusT a - algebraMap K (AnnulusAlgebra a) c) * g = 1 ∧
      ‖g‖ = ‖c‖⁻¹ ∧
      Tendsto (fun n : ℕ => ‖(∑ k ∈ Finset.range n, algebraMap K (AnnulusAlgebra a) (-c⁻¹) *
        (algebraMap K (AnnulusAlgebra a) c⁻¹ * annulusT a) ^ k) - g‖) atTop (𝓝 0) := by
  let s := algebraMap K (AnnulusAlgebra a) (-c⁻¹)
  let z := algebraMap K (AnnulusAlgebra a) c⁻¹ * annulusT a
  have nc : 0 < ‖c‖ := zero_lt_one.trans hc
  have hcc : algebraMap K (AnnulusAlgebra a) c * algebraMap K (AnnulusAlgebra a) c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ (norm_pos_iff.mp nc), map_one]
  have hfactor : (annulusT a - algebraMap K (AnnulusAlgebra a) c) * s = 1 - z := by
    dsimp [s, z]
    rw [map_neg, mul_neg, sub_mul, hcc]
    ring
  have hsmall : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_scalar_mul_annulus, norm_coordinate_T h0, mul_one, norm_inv]
    exact (inv_lt_one₀ nc).mpr hc
  obtain ⟨g, hinv, hnorm, hsum⟩ := inverse_from_geometric h0 _ s z hfactor hsmall
  have hs : ‖s‖ = ‖c‖⁻¹ := by
    dsimp [s]
    rw [norm_algebraMap_annulus, norm_neg, norm_inv]
  exact ⟨g, hinv, hnorm.trans hs, hsum⟩

/-- Math Workspace anchor: #h-dc47a5fc4ada8bd0 — the inner inverse series and its quotient norm. -/
theorem inverse_linearFactor_inner (h0 : a ≠ 0) (c : K) (hc : ‖c‖ < ‖a‖) :
    ∃ g : AnnulusAlgebra a, (annulusT a - algebraMap K (AnnulusAlgebra a) c) * g = 1 ∧
      ‖g‖ = ‖a‖⁻¹ ∧
      Tendsto (fun n : ℕ => ‖(∑ k ∈ Finset.range n,
        (algebraMap K (AnnulusAlgebra a) a⁻¹ * annulusU a) *
        (algebraMap K (AnnulusAlgebra a) (c * a⁻¹) * annulusU a) ^ k) - g‖) atTop (𝓝 0) := by
  let s := algebraMap K (AnnulusAlgebra a) a⁻¹ * annulusU a
  let z := algebraMap K (AnnulusAlgebra a) (c * a⁻¹) * annulusU a
  have hTs : annulusT a * s = 1 := (annulusTUnit h0).val_inv
  have hCs : algebraMap K (AnnulusAlgebra a) c * s = z := by
    dsimp [s, z]
    rw [map_mul, mul_assoc]
  have hfactor : (annulusT a - algebraMap K (AnnulusAlgebra a) c) * s = 1 - z := by
    rw [sub_mul, hTs, hCs]
  have hz : ‖z‖ < 1 := by
    dsimp [z]
    rw [norm_scalar_mul_annulus, norm_coordinate_U h0, mul_one, norm_mul, norm_inv, ← div_eq_mul_inv]
    exact (div_lt_one (norm_pos_iff.mpr h0)).mpr hc
  obtain ⟨g, hinv, hnorm, hsum⟩ := inverse_from_geometric h0 _ s z hfactor hz
  have hs : ‖s‖ = ‖a‖⁻¹ := by
    dsimp [s]
    rw [norm_scalar_mul_annulus, norm_coordinate_U h0, mul_one, norm_inv]
  exact ⟨g, hinv, hnorm.trans hs, hsum⟩

/--
Math Workspace anchor: #h-dc47a5fc4ada8bd0

A linear factor is invertible precisely outside the closed interval of
admissible coordinate norms. The two geometric series and their inverse
norms are given by the inner and outer cases above.
-/
theorem isUnit_linearFactor_iff (h0 : a ≠ 0) (c : K) :
    IsUnit (annulusT a - algebraMap K (AnnulusAlgebra a) c) ↔ ‖c‖ < ‖a‖ ∨ 1 < ‖c‖ := by
  constructor
  · intro hu
    by_contra! hc
    let ev := annulusEvaluation h0 hc.1 hc.2
    have zero : ev (annulusT a - algebraMap K (AnnulusAlgebra a) c) = 0 := by
      change annulusEvaluation h0 hc.1 hc.2 (annulusT a - algebraMap K (AnnulusAlgebra a) c) = 0
      rw [map_sub, annulusEvaluation_T, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
    exact not_isUnit_zero (zero ▸ hu.map ev)
  · rintro (h | h)
    · obtain ⟨g, hg, _, _⟩ := inverse_linearFactor_inner h0 c h
      exact isUnit_iff_exists_inv.mpr ⟨g, hg⟩
    · obtain ⟨g, hg, _, _⟩ := inverse_linearFactor_outer h0 c h
      exact isUnit_iff_exists_inv.mpr ⟨g, hg⟩

end MathLibrary.NonarchimedeanGeometry.Annulus
