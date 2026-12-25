import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FinCases
import MathLibrary.LinearAlgebra.PolarDecomposition
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

/-!
# Positive matrix square roots and Sylvester perturbation

Separate orthonormal spectral coordinates for the left and right coefficients
give an exact inverse and its exponential integral. The resulting estimates
quantify positive-root and inverse-root perturbation. On the singular boundary,
operator monotonicity gives the sharp global one-half Hölder bound.
-/

open Matrix RCLike MeasureTheory Set Function Filter Asymptotics
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology

namespace MathLibrary.LinearAlgebra.MatrixSquareRootPerturbation

noncomputable section

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

scoped instance real_normed_algebra : NormedAlgebra ℝ (Matrix n n 𝕜) where
  norm_smul_le r X := by
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]

/-- The actual Sylvester operator with separate left and right coefficients. -/
def sylvester_map (S T : Matrix n n 𝕜) : Matrix n n 𝕜 →ₗ[ℝ] Matrix n n 𝕜 :=
  LinearMap.mulLeft ℝ S + LinearMap.mulRight ℝ T

@[simp]
theorem sylvester_map_apply (S T X : Matrix n n 𝕜) :
    sylvester_map S T X = S * X + X * T := rfl

private def spectral_coordinates (U V : unitary (Matrix n n 𝕜)) (X : Matrix n n 𝕜) :
    Matrix n n 𝕜 := (star U : unitary _) * X * (V : Matrix n n 𝕜)

private theorem spectral_coordinates_injective (U V : unitary (Matrix n n 𝕜)) :
    Injective (spectral_coordinates U V) := by
  have undo (X : Matrix n n 𝕜) :
      (U : Matrix n n 𝕜) * spectral_coordinates U V X * (star V : unitary _) = X := by
    rw [spectral_coordinates, ← mul_assoc, ← mul_assoc, Unitary.coe_mul_star_self, one_mul,
      mul_assoc, Unitary.coe_mul_star_self, mul_one]
  intro X Y h
  calc X = (U : Matrix n n 𝕜) * spectral_coordinates U V X * (star V : unitary _) := (undo X).symm
    _ = (U : Matrix n n 𝕜) * spectral_coordinates U V Y * (star V : unitary _) := by rw [h]
    _ = Y := undo Y

private theorem spectral_left {S : Matrix n n 𝕜} (hS : S.IsHermitian) :
    (↑(star hS.eigenvectorUnitary) : Matrix n n 𝕜) * S =
      Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) *
        (↑(star hS.eigenvectorUnitary) : Matrix n n 𝕜) := by
  let U := hS.eigenvectorUnitary
  let D : Matrix n n 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues)
  have h : S = (U : Matrix n n 𝕜) * D * (star U : unitary _) := hS.spectral_theorem
  calc
    (↑(star U) : Matrix n n 𝕜) * S = (↑(star U) : Matrix n n 𝕜) * (U * D * (star U : unitary _)) :=
      congrArg ((↑(star U) : Matrix n n 𝕜) * ·) h
    _ = D * (star U : unitary _) := by
      rw [← mul_assoc, ← mul_assoc, Unitary.coe_star, Unitary.coe_star_mul_self, one_mul]

private theorem spectral_right {S : Matrix n n 𝕜} (hS : S.IsHermitian) :
    S * (hS.eigenvectorUnitary : Matrix n n 𝕜) =
      (hS.eigenvectorUnitary : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues) := by
  let U := hS.eigenvectorUnitary
  let D : Matrix n n 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues)
  have h : S = (U : Matrix n n 𝕜) * D * (star U : unitary _) := hS.spectral_theorem
  calc
    S * (U : Matrix n n 𝕜) = (U * D * (star U : unitary _)) * (U : Matrix n n 𝕜) :=
      congrArg (· * (U : Matrix n n 𝕜)) h
    _ = (U : Matrix n n 𝕜) * D := by
      rw [mul_assoc, Unitary.coe_star, Unitary.coe_star_mul_self, mul_one]

private theorem spectral_sylvester {S T : Matrix n n 𝕜} (hS : S.IsHermitian) (hT : T.IsHermitian)
    (X : Matrix n n 𝕜) (i j : n) :
    spectral_coordinates hS.eigenvectorUnitary hT.eigenvectorUnitary (sylvester_map S T X) i j =
      (RCLike.ofReal (hS.eigenvalues i + hT.eigenvalues j) : 𝕜) *
        spectral_coordinates hS.eigenvectorUnitary hT.eigenvectorUnitary X i j := by
  let U := hS.eigenvectorUnitary
  let V := hT.eigenvectorUnitary
  let DS : Matrix n n 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ hS.eigenvalues)
  let DT : Matrix n n 𝕜 := Matrix.diagonal (RCLike.ofReal ∘ hT.eigenvalues)
  let Y := spectral_coordinates U V X
  have hEq : spectral_coordinates U V (sylvester_map S T X) = DS * Y + Y * DT := by
    simp only [spectral_coordinates, sylvester_map_apply, mul_add, add_mul, Y]
    rw [← mul_assoc _ S X, spectral_left hS]
    have hRight : T * (V : Matrix n n 𝕜) = (V : Matrix n n 𝕜) * DT := spectral_right hT
    rw [mul_assoc _ (X * T) _, mul_assoc X T _, hRight]
    change DS * (star U : unitary _) * X * V +
      (star U : unitary _) * (X * (V * DT)) = DS * ((star U : unitary _) * X * V) +
        (star U : unitary _) * X * V * DT
    noncomm_ring
  change spectral_coordinates U V (sylvester_map S T X) i j = _ * Y i j
  rw [hEq, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  change (RCLike.ofReal (hS.eigenvalues i) : 𝕜) * Y i j +
    Y i j * (RCLike.ofReal (hT.eigenvalues j) : 𝕜) = _
  rw [RCLike.ofReal_add, add_mul, mul_comm (Y i j)]

private theorem sylvester_injective {S T : Matrix n n 𝕜} (hS : S.PosDef) (hT : T.PosDef) :
    Injective (sylvester_map S T) := by
  intro X Y hXY
  apply spectral_coordinates_injective hS.1.eigenvectorUnitary hT.1.eigenvectorUnitary
  ext i j
  have h := congrArg (fun M : Matrix n n 𝕜 =>
    spectral_coordinates hS.1.eigenvectorUnitary hT.1.eigenvectorUnitary M i j) hXY
  change spectral_coordinates _ _ (sylvester_map _ _ X) i j =
    spectral_coordinates _ _ (sylvester_map _ _ Y) i j at h
  rw [spectral_sylvester hS.1 hT.1, spectral_sylvester hS.1 hT.1] at h
  exact mul_left_cancel₀
    (RCLike.ofReal_ne_zero.mpr (add_pos (hS.eigenvalues_pos i) (hT.eigenvalues_pos j)).ne') h

/-- The Sylvester solution as a real continuous linear function of the right side. -/
def sylvester_inverse (S T : Matrix n n 𝕜) (hS : S.PosDef) (hT : T.PosDef) :
    Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
  (LinearEquiv.ofInjectiveEndo (sylvester_map S T) (sylvester_injective hS hT)).symm.toLinearMap
    |>.toContinuousLinearMap

/-- Every right side has a uniquely determined Sylvester solution for positive definite
left and right coefficients. -/
theorem sylvester_inverse_spec {S T : Matrix n n 𝕜} (hS : S.PosDef) (hT : T.PosDef)
    (E : Matrix n n 𝕜) :
    sylvester_map S T (sylvester_inverse S T hS hT E) = E ∧
      ∀ X, sylvester_map S T X = E → X = sylvester_inverse S T hS hT E := by
  let L := LinearEquiv.ofInjectiveEndo (sylvester_map S T) (sylvester_injective hS hT)
  have h : sylvester_map S T (sylvester_inverse S T hS hT E) = E := L.apply_symm_apply E
  exact ⟨h, fun X hX => sylvester_injective hS hT (hX.trans h.symm)⟩

/-- The smallest eigenvalue of a Hermitian matrix on a nonempty finite index set. -/
def minimum_eigenvalue [Nonempty n] {S : Matrix n n 𝕜} (hS : S.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hS.eigenvalues

theorem minimum_eigenvalue_le [Nonempty n] {S : Matrix n n 𝕜} (hS : S.IsHermitian) (i : n) :
    minimum_eigenvalue hS ≤ hS.eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem minimum_eigenvalue_attained [Nonempty n] {S : Matrix n n 𝕜} (hS : S.IsHermitian) :
    ∃ i, minimum_eigenvalue hS = hS.eigenvalues i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty : (Finset.univ : Finset n).Nonempty)
    hS.eigenvalues
  exact ⟨i, hi⟩

theorem minimum_eigenvalue_pos [Nonempty n] {S : Matrix n n 𝕜} (hS : S.PosDef) :
    0 < minimum_eigenvalue hS.1 := by
  rw [minimum_eigenvalue, Finset.lt_inf'_iff]
  exact fun i _ => hS.eigenvalues_pos i


private def decay (S : Matrix n n 𝕜) (u : ℝ) : Matrix n n 𝕜 := NormedSpace.exp ((-u) • S)

private theorem decay_spectral {S : Matrix n n 𝕜} (hS : S.IsHermitian) (u : ℝ) :
    decay S u =
      (hS.eigenvectorUnitary : Matrix n n 𝕜) *
        Matrix.diagonal (fun i => (Real.exp ((-u) * hS.eigenvalues i) : 𝕜)) *
        (star hS.eigenvectorUnitary : unitary _) := by
  have hAdj : IsSelfAdjoint ((-u) • S) := by
    change star ((-u) • S) = (-u) • S
    rw [star_smul, star_trivial, hS.isSelfAdjoint.star_eq]
  rw [decay, ← CFC.real_exp_eq_normedSpace_exp hAdj,
    ← cfc_comp_const_mul (-u) Real.exp S Real.continuous_exp.continuousOn hS.isSelfAdjoint,
    hS.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

private theorem decay_norm_le {S : Matrix n n 𝕜} (hS : S.IsHermitian) {s u : ℝ}
    (hs : ∀ i, s ≤ hS.eigenvalues i) (hu : 0 ≤ u) :
    ‖decay S u‖ ≤ Real.exp (-s * u) := by
  rw [decay_spectral hS, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (Real.exp_nonneg _)]
  intro i
  rw [RCLike.norm_ofReal, abs_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  simpa only [neg_mul, mul_comm s u] using mul_le_mul_of_nonpos_left (hs i) (neg_nonpos.mpr hu)

private def integrand (S T E : Matrix n n 𝕜) (u : ℝ) : Matrix n n 𝕜 :=
  decay S u * E * decay T u

private theorem integrand_bound {S T : Matrix n n 𝕜} (hS : S.IsHermitian) (hT : T.IsHermitian)
    {s t u : ℝ} (hs : ∀ i, s ≤ hS.eigenvalues i) (ht : ∀ i, t ≤ hT.eigenvalues i)
    (hu : 0 ≤ u) (E : Matrix n n 𝕜) :
    ‖integrand S T E u‖ ≤ Real.exp (-(s+t) * u) * ‖E‖ := by
  calc
    _ ≤ (‖decay S u‖ * ‖E‖) * ‖decay T u‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (Real.exp (-s*u) * ‖E‖) * Real.exp (-t*u) := by
      gcongr
      · exact decay_norm_le hS hs hu
      · exact decay_norm_le hT ht hu
    _ = _ := by
      rw [mul_right_comm, ← Real.exp_add, show (-s)*u + (-t)*u = -(s+t)*u by ring]

private theorem continuous_integrand (S T E : Matrix n n 𝕜) : Continuous (integrand S T E) := by
  letI : NormedAlgebra ℚ (Matrix n n 𝕜) := NormedAlgebra.restrictScalars ℚ ℝ _
  have h (M : Matrix n n 𝕜) : Continuous (decay M) :=
    NormedSpace.exp_continuous.comp (continuous_neg.smul continuous_const)
  exact ((h S).mul continuous_const).mul (h T)

private theorem integrable_integrand [Nonempty n] {S T : Matrix n n 𝕜}
    (hS : S.PosDef) (hT : T.PosDef) (E : Matrix n n 𝕜) :
    IntegrableOn (integrand S T E) (Ioi (0 : ℝ)) := by
  let s := minimum_eigenvalue hS.1
  let t := minimum_eigenvalue hT.1
  have hst : 0 < s+t := add_pos (minimum_eigenvalue_pos hS) (minimum_eigenvalue_pos hT)
  have h : IntegrableOn (fun u : ℝ => Real.exp (-(s+t) * u) * ‖E‖) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hst) 0).mul_const _
  refine h.mono' (continuous_integrand S T E).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact integrand_bound hS.1 hT.1 (minimum_eigenvalue_le hS.1) (minimum_eigenvalue_le hT.1) hu.le E

private def coordinate_entry (U V : unitary (Matrix n n 𝕜)) (i j : n) :
    Matrix n n 𝕜 →L[ℝ] 𝕜 := by
  let l : Matrix n n 𝕜 →ₗ[ℝ] Matrix n n 𝕜 :=
    LinearMap.mulRight ℝ (V : Matrix n n 𝕜) ∘ₗ
      LinearMap.mulLeft ℝ (↑(star U) : Matrix n n 𝕜)
  let ev : Matrix n n 𝕜 →ₗ[ℝ] 𝕜 :=
    { toFun := fun X => X i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (ev ∘ₗ l).toContinuousLinearMap

@[simp]
private theorem coordinate_entry_apply (U V : unitary (Matrix n n 𝕜)) (i j : n) (X : Matrix n n 𝕜) :
    coordinate_entry U V i j X = spectral_coordinates U V X i j := rfl

private theorem spectral_integrand {S T : Matrix n n 𝕜} (hS : S.IsHermitian) (hT : T.IsHermitian)
    (E : Matrix n n 𝕜) (u : ℝ) (i j : n) :
    spectral_coordinates hS.eigenvectorUnitary hT.eigenvectorUnitary (integrand S T E u) i j =
      Real.exp (-(hS.eigenvalues i + hT.eigenvalues j) * u) •
        spectral_coordinates hS.eigenvectorUnitary hT.eigenvectorUnitary E i j := by
  let U := hS.eigenvectorUnitary
  let V := hT.eigenvectorUnitary
  let DS : Matrix n n 𝕜 := Matrix.diagonal (fun k => (Real.exp ((-u) * hS.eigenvalues k) : 𝕜))
  let DT : Matrix n n 𝕜 := Matrix.diagonal (fun k => (Real.exp ((-u) * hT.eigenvalues k) : 𝕜))
  have hL : (↑(star U) : Matrix n n 𝕜) * decay S u = DS * (star U : unitary _) := by
    rw [decay_spectral hS, ← mul_assoc, ← mul_assoc, Unitary.coe_star, Unitary.coe_star_mul_self, one_mul]
  have hR : decay T u * (V : Matrix n n 𝕜) = (V : Matrix n n 𝕜) * DT := by
    rw [decay_spectral hT, mul_assoc, Unitary.coe_star, Unitary.coe_star_mul_self, mul_one]
  have hEq : spectral_coordinates U V (integrand S T E u) =
      DS * spectral_coordinates U V E * DT := by
    unfold spectral_coordinates integrand
    rw [← mul_assoc _ (decay S u * E) _, ← mul_assoc _ (decay S u) E, hL]
    rw [mul_assoc _ (decay T u) _, hR]
    noncomm_ring
  change spectral_coordinates U V (integrand S T E u) i j = _
  rw [hEq, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [mul_right_comm, ← RCLike.ofReal_mul, ← Real.exp_add,
    show -u * hS.eigenvalues i + -u * hT.eigenvalues j =
      -(hS.eigenvalues i + hT.eigenvalues j) * u by ring,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]

/-- The unique solution equals the actual improper integral of the two matrix exponentials. -/
theorem sylvester_inverse_integral [Nonempty n] {S T : Matrix n n 𝕜}
    (hS : S.PosDef) (hT : T.PosDef) (E : Matrix n n 𝕜) :
    sylvester_inverse S T hS hT E =
      ∫ u in Ioi (0 : ℝ), NormedSpace.exp ((-u) • S) * E * NormedSpace.exp ((-u) • T) := by
  let U := hS.1.eigenvectorUnitary
  let V := hT.1.eigenvectorUnitary
  let J := ∫ u in Ioi (0 : ℝ), integrand S T E u
  change sylvester_inverse S T hS hT E = J
  symm
  apply (sylvester_inverse_spec hS hT E).2
  apply spectral_coordinates_injective U V
  ext i j
  rw [spectral_sylvester hS.1 hT.1]
  let r := hS.1.eigenvalues i + hT.1.eigenvalues j
  have hr : 0 < r := add_pos (hS.eigenvalues_pos i) (hT.eigenvalues_pos j)
  have hInt : (∫ u in Ioi (0 : ℝ), Real.exp (-r*u)) = r⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
    simp
  have hCoord : spectral_coordinates U V J i j =
      r⁻¹ • spectral_coordinates U V E i j := by
    change coordinate_entry U V i j J = _
    rw [show coordinate_entry U V i j J =
      ∫ u in Ioi (0 : ℝ), coordinate_entry U V i j (integrand S T E u) from
      (ContinuousLinearMap.integral_comp_comm (coordinate_entry U V i j) (integrable_integrand hS hT E)).symm]
    simp only [coordinate_entry_apply]
    calc
      _ = ∫ u in Ioi (0 : ℝ), Real.exp (-r*u) • spectral_coordinates U V E i j :=
        integral_congr_ae (Eventually.of_forall fun u => spectral_integrand hS.1 hT.1 E u i j)
      _ = _ := by rw [integral_smul_const, hInt]
  rw [hCoord, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul]
  change (↑r : 𝕜) * ((↑r⁻¹ : 𝕜) * spectral_coordinates U V E i j) = _
  rw [← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hr.ne', RCLike.ofReal_one, one_mul]

/-- The operator norm estimate with the actual smallest left and right eigenvalues. -/
theorem sylvester_inverse_norm_le [Nonempty n] {S T : Matrix n n 𝕜}
    (hS : S.PosDef) (hT : T.PosDef) (E : Matrix n n 𝕜) :
    ‖sylvester_inverse S T hS hT E‖ ≤
      ‖E‖ / (minimum_eigenvalue hS.1 + minimum_eigenvalue hT.1) := by
  let s := minimum_eigenvalue hS.1
  let t := minimum_eigenvalue hT.1
  have hst : 0 < s+t := add_pos (minimum_eigenvalue_pos hS) (minimum_eigenvalue_pos hT)
  rw [sylvester_inverse_integral]
  change ‖∫ u in Ioi (0 : ℝ), integrand S T E u‖ ≤ ‖E‖ / (s+t)
  calc
    _ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-(s+t) * u) * ‖E‖ := by
      apply norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hst) 0).mul_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact integrand_bound hS.1 hT.1 (minimum_eigenvalue_le hS.1) (minimum_eigenvalue_le hT.1) hu.le E
    _ = _ := by
      have h : (∫ u in Ioi (0 : ℝ), Real.exp (-(s+t)*u)) = (s+t)⁻¹ := by
        rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hst)]
        simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]
      rw [integral_mul_const, h, div_eq_mul_inv, mul_comm]

private theorem norm_le_of_sylvester_eq [Nonempty n] {S T : Matrix n n 𝕜}
    (hS : S.PosDef) (hT : T.PosDef) (X E : Matrix n n 𝕜)
    (h : sylvester_map S T X = E) :
    ‖X‖ ≤ ‖E‖ / (minimum_eigenvalue hS.1 + minimum_eigenvalue hT.1) := by
  rw [(sylvester_inverse_spec hS hT E).2 X h]
  exact sylvester_inverse_norm_le hS hT E

private theorem norm_inv_le [Nonempty n] {S : Matrix n n 𝕜} (hS : S.PosDef) :
    ‖S⁻¹‖ ≤ (minimum_eigenvalue hS.1)⁻¹ := by
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hEq : sylvester_map S S S⁻¹ = (2 : ℝ) • (1 : Matrix n n 𝕜) := by
    rw [sylvester_map_apply, Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet, two_smul]
  have h := norm_le_of_sylvester_eq hS hS _ _ hEq
  have hmin := minimum_eigenvalue_pos hS
  rw [norm_smul, norm_one, mul_one, Real.norm_ofNat] at h
  calc
    _ ≤ 2 / (minimum_eigenvalue hS.1 + minimum_eigenvalue hS.1) := h
    _ = _ := by field_simp [hmin.ne']; ring

/-- Two distinct positive roots satisfy the Sylvester equation with their own left and
right coefficients, including noncommuting roots. -/
theorem square_root_difference_sylvester (A B : Matrix n n 𝕜) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    sylvester_map (CFC.sqrt A) (CFC.sqrt B) (CFC.sqrt A - CFC.sqrt B) = A - B := by
  let S := CFC.sqrt A
  let T := CFC.sqrt B
  have hS : S*S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hT : T*T = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  change sylvester_map S T (S - T) = A - B
  rw [sylvester_map_apply, ← hS, ← hT]
  noncomm_ring

/-- The sharp perturbation estimates for the positive root and inverse root. -/
theorem square_root_and_inverse_perturbation [Nonempty n] {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    let S := CFC.sqrt A
    let T := CFC.sqrt B
    let s := minimum_eigenvalue hA.isStrictlyPositive.sqrt.posDef.1
    let t := minimum_eigenvalue hB.isStrictlyPositive.sqrt.posDef.1
    ‖S-T‖ ≤ ‖A-B‖ / (s+t) ∧ ‖S⁻¹-T⁻¹‖ ≤ ‖A-B‖ / (s*t*(s+t)) := by
  intro S T s t
  have hS : S.PosDef := hA.isStrictlyPositive.sqrt.posDef
  have hT : T.PosDef := hB.isStrictlyPositive.sqrt.posDef
  have hs : 0 < s := minimum_eigenvalue_pos hS
  have ht : 0 < t := minimum_eigenvalue_pos hT
  have hFirst : ‖S-T‖ ≤ ‖A-B‖ / (s+t) :=
    norm_le_of_sylvester_eq hS hT _ _ (square_root_difference_sylvester A B hA.posSemidef hB.posSemidef)
  refine ⟨hFirst, ?_⟩
  have hInv : S⁻¹ - T⁻¹ = S⁻¹ * (T-S) * T⁻¹ := by
    have hSdet := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
    have hTdet := (Matrix.isUnit_iff_isUnit_det T).mp hT.isUnit
    rw [mul_sub, sub_mul, mul_assoc S⁻¹ T T⁻¹, Matrix.mul_nonsing_inv T hTdet,
      Matrix.nonsing_inv_mul S hSdet, one_mul, mul_one]
  rw [hInv]
  calc
    _ ≤ (‖S⁻¹‖ * ‖T-S‖) * ‖T⁻¹‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (s⁻¹ * (‖A-B‖ / (s+t))) * t⁻¹ := by
      gcongr
      · exact norm_inv_le hS
      · rw [norm_sub_rev]; exact hFirst
      · exact norm_inv_le hT
    _ = _ := by field_simp [hs.ne', ht.ne', (add_pos hs ht).ne']

/-- The explicit quadratic remainder after subtracting the same-coefficient Sylvester solution. -/
theorem square_root_quadratic_remainder [Nonempty n] {A B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) :
    let S := CFC.sqrt A
    let T := CFC.sqrt B
    let hS := hA.isStrictlyPositive.sqrt.posDef
    let s := minimum_eigenvalue hS.1
    let t := minimum_eigenvalue hB.isStrictlyPositive.sqrt.posDef.1
    ‖T-S-sylvester_inverse S S hS hS (B-A)‖ ≤ ‖B-A‖^2 / (2*s*(s+t)^2) := by
  intro S T hS s t
  have hT : T.PosDef := hB.isStrictlyPositive.sqrt.posDef
  have hs : 0 < s := minimum_eigenvalue_pos hS
  have ht : 0 < t := minimum_eigenvalue_pos hT
  let E := B-A
  let Z := T-S
  let X := sylvester_inverse S S hS hS E
  have hASq : S*S = A := CFC.sqrt_mul_sqrt_self _ hA.posSemidef.nonneg
  have hBSq : T*T = B := CFC.sqrt_mul_sqrt_self _ hB.posSemidef.nonneg
  have hZ : sylvester_map S S Z = E - Z * Z := by
    rw [sylvester_map_apply]
    dsimp only [Z, E]
    rw [← hASq, ← hBSq]
    noncomm_ring
  have hX : sylvester_map S S X = E := (sylvester_inverse_spec hS hS E).1
  have hRem : sylvester_map S S (Z-X) = -(Z*Z) := by
    rw [map_sub, hZ, hX]
    abel
  have hZNorm : ‖Z‖ ≤ ‖E‖/(s+t) := by
    simpa only [Z, E, norm_sub_rev T S, norm_sub_rev B A] using
      (square_root_and_inverse_perturbation hA hB).1
  change ‖Z-X‖ ≤ ‖E‖^2/(2*s*(s+t)^2)
  calc
    _ ≤ ‖Z*Z‖/(s+s) := by
      simpa only [norm_neg] using norm_le_of_sylvester_eq hS hS (Z-X) (-(Z*Z)) hRem
    _ ≤ ((‖E‖/(s+t))^2)/(s+s) := by
      apply div_le_div_of_nonneg_right _ (add_nonneg hs.le hs.le)
      rw [pow_two]
      exact (norm_mul_le _ _).trans (mul_le_mul hZNorm hZNorm (norm_nonneg _) (by positivity))
    _ = _ := by field_simp [(add_pos hs ht).ne', (add_pos hs hs).ne', hs.ne']; ring

/-- The actual positive square root is Fréchet differentiable along the positive-definite
domain. The derivative on the real ambient matrix space is the Sylvester inverse. -/
theorem square_root_hasFDerivWithinAt [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    let S := CFC.sqrt A
    let hS := hA.isStrictlyPositive.sqrt.posDef
    HasFDerivWithinAt CFC.sqrt (sylvester_inverse S S hS hS) {B : Matrix n n 𝕜 | B.PosDef} A := by
  intro S hS
  let s := minimum_eigenvalue hS.1
  have hs : 0 < s := minimum_eigenvalue_pos hS
  rw [hasFDerivWithinAt_iff_isLittleO]
  have hSmall : (fun B : Matrix n n 𝕜 => ‖B-A‖ ^ 2) =o[𝓝[{B | B.PosDef}] A]
      (fun B => B-A) := by
    have h := Asymptotics.isLittleO_norm_pow_id (E' := Matrix n n 𝕜) (n := 2) (by decide)
    have hCont : Continuous (fun B : Matrix n n 𝕜 => B-A) := continuous_id.sub continuous_const
    have hTendsto : Tendsto (fun B : Matrix n n 𝕜 => B-A) (𝓝[{B | B.PosDef}] A) (𝓝 0) := by
      simpa only [ContinuousWithinAt, sub_self] using (hCont.continuousWithinAt (s := {B | B.PosDef}) (x := A))
    exact h.comp_tendsto hTendsto
  apply Asymptotics.IsBigO.trans_isLittleO _ hSmall
  refine Asymptotics.IsBigO.of_bound (1 / (2*s*s^2)) ?_
  filter_upwards [self_mem_nhdsWithin] with B hB
  let t := minimum_eigenvalue hB.isStrictlyPositive.sqrt.posDef.1
  have ht : 0 < t := minimum_eigenvalue_pos hB.isStrictlyPositive.sqrt.posDef
  change ‖CFC.sqrt B - S - sylvester_inverse S S hS hS (B-A)‖ ≤
    (1 / (2*s*s^2)) * ‖‖B-A‖^2‖
  calc
    _ ≤ ‖B-A‖^2/(2*s*(s+t)^2) := square_root_quadratic_remainder hA hB
    _ ≤ ‖B-A‖^2/(2*s*s^2) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      have h : s ≤ s+t := le_add_of_nonneg_right ht.le
      gcongr
    _ = _ := by rw [Real.norm_of_nonneg (sq_nonneg _)]; ring

/-- Fréchet derivative of the actual inverse positive square root, by differentiation
of inversion at the unit positive root. -/
theorem inverse_square_root_hasFDerivWithinAt [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    let S := CFC.sqrt A
    let hS := hA.isStrictlyPositive.sqrt.posDef
    let L := sylvester_inverse S S hS hS
    HasFDerivWithinAt (fun B : Matrix n n 𝕜 => (CFC.sqrt B)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n 𝕜) S⁻¹ S⁻¹).comp L)
      {B : Matrix n n 𝕜 | B.PosDef} A := by
  intro S hS L
  obtain ⟨u, hu⟩ := hS.isUnit
  change (u : Matrix n n 𝕜) = S at hu
  have hInv : (↑u⁻¹ : Matrix n n 𝕜) = S⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu, hInv] at h
  simpa only [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse] using
    h.comp_hasFDerivWithinAt A (square_root_hasFDerivWithinAt hA)

private theorem frobeniusSq_coordinates (U V : unitary (Matrix n n 𝕜)) (X : Matrix n n 𝕜) :
    PolarDecomposition.frobeniusSq (spectral_coordinates U V X) = PolarDecomposition.frobeniusSq X := by
  rw [PolarDecomposition.frobeniusSq_eq_re_trace, PolarDecomposition.frobeniusSq_eq_re_trace]
  have h : (spectral_coordinates U V X)ᴴ * spectral_coordinates U V X =
      (↑(star V) : Matrix n n 𝕜) * (Xᴴ * X) * (V : Matrix n n 𝕜) := by
    unfold spectral_coordinates
    simp only [Unitary.coe_star, ← star_eq_conjTranspose, Matrix.star_mul, star_star]
    have hU : (U : Matrix n n 𝕜) * star (U : Matrix n n 𝕜) = 1 := Unitary.coe_mul_star_self U
    calc
      _ = star (V : Matrix n n 𝕜) * (star X * ((U : Matrix n n 𝕜) * star (U : Matrix n n 𝕜)) * X) * V := by
        noncomm_ring
      _ = _ := by rw [hU, mul_one]
  rw [h, Matrix.trace_mul_comm, ← mul_assoc, Unitary.coe_mul_star_self, one_mul]

private abbrev frobenius_norm (X : Matrix n n 𝕜) : ℝ :=
  @Norm.norm _ (Matrix.frobeniusNormedAddCommGroup (m := n) (n := n) (α := 𝕜)).toNorm X

/-- The same sharp Sylvester estimate in the actual Mathlib Frobenius norm. -/
theorem sylvester_inverse_frobenius_norm_le [Nonempty n] {S T : Matrix n n 𝕜}
    (hS : S.PosDef) (hT : T.PosDef) (E : Matrix n n 𝕜) :
    frobenius_norm (sylvester_inverse S T hS hT E) ≤
      frobenius_norm E / (minimum_eigenvalue hS.1 + minimum_eigenvalue hT.1) := by
  let U := hS.1.eigenvectorUnitary
  let V := hT.1.eigenvectorUnitary
  let X := sylvester_inverse S T hS hT E
  let r := minimum_eigenvalue hS.1 + minimum_eigenvalue hT.1
  have hr : 0 < r := add_pos (minimum_eigenvalue_pos hS) (minimum_eigenvalue_pos hT)
  have hEq := (sylvester_inverse_spec hS hT E).1
  have hEntry (i j : n) : r * ‖spectral_coordinates U V X i j‖ ≤ ‖spectral_coordinates U V E i j‖ := by
    have h := spectral_sylvester hS.1 hT.1 X i j
    change spectral_coordinates U V (sylvester_map S T X) i j = _ at h
    rw [hEq] at h
    rw [h, norm_mul, RCLike.norm_ofReal,
      abs_of_pos (add_pos (hS.eigenvalues_pos i) (hT.eigenvalues_pos j))]
    exact mul_le_mul_of_nonneg_right
      (add_le_add (minimum_eigenvalue_le hS.1 i) (minimum_eigenvalue_le hT.1 j)) (norm_nonneg _)
  have hSq : r^2 * PolarDecomposition.frobeniusSq X ≤ PolarDecomposition.frobeniusSq E := by
    rw [← frobeniusSq_coordinates U V X, ← frobeniusSq_coordinates U V E]
    simp only [PolarDecomposition.frobeniusSq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [← mul_pow]
      exact (sq_le_sq₀ (mul_nonneg hr.le (norm_nonneg _)) (norm_nonneg _)).mpr (hEntry i j)
  have hNorm (B : Matrix n n 𝕜) : PolarDecomposition.frobeniusSq B = frobenius_norm B ^ 2 :=
    PolarDecomposition.frobeniusSq_eq_norm_sq B
  have hNonneg (B : Matrix n n 𝕜) : 0 ≤ frobenius_norm B :=
    @norm_nonneg _
      ((Matrix.frobeniusNormedAddCommGroup (m := n) (n := n) (α := 𝕜)).toSeminormedAddCommGroup.toSeminormedAddGroup) B
  change frobenius_norm X ≤ frobenius_norm E / r
  apply (le_div_iff₀ hr).mpr
  rw [mul_comm]
  apply (sq_le_sq₀ (mul_nonneg hr.le (hNonneg X)) (hNonneg E)).mp
  rwa [mul_pow, ← hNorm, ← hNorm]

private def quadratic_eval (v : n → 𝕜) : Matrix n n 𝕜 →L[ℝ] ℝ :=
  ({ toFun := fun X => RCLike.re (star v ⬝ᵥ (X *ᵥ v))
     map_add' := by intro X Y; simp [Matrix.add_mulVec, dotProduct_add]
     map_smul' := by intro r X; simp [Matrix.smul_mulVec, dotProduct_smul, RCLike.smul_re] } :
    Matrix n n 𝕜 →ₗ[ℝ] ℝ).toContinuousLinearMap

omit [DecidableEq n] in
@[simp]
private theorem quadratic_eval_apply (v : n → 𝕜) (X : Matrix n n 𝕜) :
    quadratic_eval v X = RCLike.re (star v ⬝ᵥ (X *ᵥ v)) := rfl

private theorem decay_hermitian {S : Matrix n n 𝕜} (hS : S.IsHermitian) (u : ℝ) :
    (decay S u).IsHermitian := by
  have hAdj : IsSelfAdjoint ((-u) • S) := by
    change star ((-u) • S) = (-u) • S
    rw [star_smul, star_trivial, hS.isSelfAdjoint.star_eq]
  exact hAdj.exp

private theorem integrand_self_posSemidef {S E : Matrix n n 𝕜}
    (hS : S.IsHermitian) (hE : E.PosSemidef) (u : ℝ) : (integrand S S E u).PosSemidef := by
  simpa only [integrand, (decay_hermitian hS u).eq] using hE.conjTranspose_mul_mul_same (decay S u)

private theorem integrand_self_posDef {S E : Matrix n n 𝕜}
    (hS : S.IsHermitian) (hE : E.PosDef) (u : ℝ) : (integrand S S E u).PosDef := by
  letI : NormedAlgebra ℚ (Matrix n n 𝕜) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hU : IsUnit (decay S u) := NormedSpace.isUnit_exp _
  have hB := hE.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hU)
  simpa only [integrand, (decay_hermitian hS u).eq] using hB

private theorem sylvester_inverse_hermitian {S E : Matrix n n 𝕜}
    (hS : S.PosDef) (hE : E.IsHermitian) : (sylvester_inverse S S hS hS E).IsHermitian := by
  let X := sylvester_inverse S S hS hS E
  have h := congrArg Matrix.conjTranspose (sylvester_inverse_spec hS hS E).1
  change (sylvester_map S S X)ᴴ = Eᴴ at h
  simp only [sylvester_map_apply, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    hS.1.eq, hE.eq] at h
  have h' : sylvester_map S S Xᴴ = E := by rw [sylvester_map_apply, add_comm]; exact h
  exact (sylvester_inverse_spec hS hS E).2 Xᴴ h'

private theorem quadratic_eval_sylvester_integral [Nonempty n] {S E : Matrix n n 𝕜}
    (hS : S.PosDef) (v : n → 𝕜) :
    quadratic_eval v (sylvester_inverse S S hS hS E) =
      ∫ u in Ioi (0 : ℝ), quadratic_eval v (integrand S S E u) := by
  rw [sylvester_inverse_integral]
  exact (ContinuousLinearMap.integral_comp_comm (quadratic_eval v) (integrable_integrand hS hS E)).symm

/-- Positive semidefinite input directions yield positive semidefinite Sylvester solutions. -/
theorem sylvester_inverse_posSemidef [Nonempty n] {S E : Matrix n n 𝕜} (hS : S.PosDef) (hE : E.PosSemidef) :
    (sylvester_inverse S S hS hS E).PosSemidef := by
  let X := sylvester_inverse S S hS hS E
  have hAdj := sylvester_inverse_hermitian hS hE.1
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hAdj
  intro v
  apply RCLike.nonneg_iff.mpr
  refine ⟨?_, hAdj.im_star_dotProduct_mulVec_self v⟩
  change 0 ≤ quadratic_eval v X
  rw [quadratic_eval_sylvester_integral hS]
  exact integral_nonneg fun u => (integrand_self_posSemidef hS.1 hE u).re_dotProduct_nonneg v

/-- Strictly positive directions yield strictly positive solutions without a commutation
hypothesis, since every exponential congruence is invertible. -/
theorem sylvester_inverse_posDef [Nonempty n] {S E : Matrix n n 𝕜} (hS : S.PosDef) (hE : E.PosDef) :
    (sylvester_inverse S S hS hS E).PosDef := by
  let X := sylvester_inverse S S hS hS E
  have hAdj := sylvester_inverse_hermitian hS hE.1
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hAdj
  intro v hv
  apply RCLike.pos_iff.mpr
  refine ⟨?_, hAdj.im_star_dotProduct_mulVec_self v⟩
  change 0 < quadratic_eval v X
  rw [quadratic_eval_sylvester_integral hS]
  let f := fun u => quadratic_eval v (integrand S S E u)
  have hp (u : ℝ) : 0 < f u := (integrand_self_posDef hS.1 hE u).re_dotProduct_pos hv
  have hi : IntegrableOn f (Ioi (0 : ℝ)) :=
    (quadratic_eval v).integrable_comp (integrable_integrand hS hS E)
  apply (integral_pos_iff_support_of_nonneg (fun u => (hp u).le) hi).mpr
  have hSupp : Function.support f = univ := Set.eq_univ_of_forall fun u => (hp u).ne'
  rw [hSupp, Measure.restrict_apply_univ]
  rw [Real.volume_Ioi]
  exact ENNReal.zero_lt_top


/-- Away from zero the scalar divided difference agrees with the Sylvester denominator. -/
theorem square_root_divided_difference (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    (Real.sqrt a - Real.sqrt b) / (a-b) = (Real.sqrt a + Real.sqrt b)⁻¹ := by
  have h : 0 < Real.sqrt a + Real.sqrt b := add_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)
  field_simp [sub_ne_zero.mpr hab, h.ne']
  nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

private def example_input : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
private def example_root : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
private def example_direction : Matrix (Fin 2) (Fin 2) ℝ := !![1, 4; 4, -2]
private def example_derivative : Matrix (Fin 2) (Fin 2) ℝ := !![1/4, 4/5; 4/5, -1/3]

private theorem example_input_posDef : example_input.PosDef := by
  apply Matrix.posDef_diagonal_iff.mpr
  intro i
  fin_cases i <;> norm_num

private theorem example_root_eq : CFC.sqrt example_input = example_root := by
  have hP : example_root.PosSemidef := by
    apply Matrix.posSemidef_diagonal_iff.mpr
    intro i
    fin_cases i <;> norm_num
  apply CFC.sqrt_unique _ hP.nonneg
  rw [example_input, example_root, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> norm_num

private theorem example_sylvester_eq :
    sylvester_map example_root example_root example_derivative = example_direction := by
  rw [sylvester_map_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [example_root, example_derivative, example_direction,
    Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.vecMul, dotProduct]

private theorem example_derivative_eq :
    sylvester_inverse (CFC.sqrt example_input) (CFC.sqrt example_input)
      example_input_posDef.isStrictlyPositive.sqrt.posDef
      example_input_posDef.isStrictlyPositive.sqrt.posDef example_direction = example_derivative := by
  symm
  apply (sylvester_inverse_spec _ _ _).2
  rw [example_root_eq]
  exact example_sylvester_eq

/-- On the specified direction the positive-root derivative has the four textbook entries,
and substitution into the actual Sylvester equation recovers the direction. -/
theorem concrete_square_root_derivative :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![1, 4; 4, -2]
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![1/4, 4/5; 4/5, -1/3]
    CFC.sqrt A = Matrix.diagonal ![2, 3] ∧
      sylvester_map (CFC.sqrt A) (CFC.sqrt A) X = E ∧
      ∃ L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
        HasFDerivWithinAt CFC.sqrt L {B : Matrix (Fin 2) (Fin 2) ℝ | B.PosDef} A ∧ L E = X := by
  change CFC.sqrt example_input = example_root ∧
    sylvester_map (CFC.sqrt example_input) (CFC.sqrt example_input) example_derivative =
      example_direction ∧ _
  refine ⟨example_root_eq, ?_, _, square_root_hasFDerivWithinAt example_input_posDef, example_derivative_eq⟩
  rw [example_root_eq]
  exact example_sylvester_eq

/-- The inverse-root derivative for the same direction, including its off-diagonal
divided-difference check. -/
theorem concrete_inverse_square_root_derivative :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 9]
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![1, 4; 4, -2]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![-1/16, -2/15; -2/15, 1/27]
    Y 0 1 = ((1/2 - 1/3 : ℝ) / (4-9)) * E 0 1 ∧
      ∃ L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ,
        HasFDerivWithinAt (fun B => (CFC.sqrt B)⁻¹) L {B : Matrix (Fin 2) (Fin 2) ℝ | B.PosDef} A ∧
        L E = Y := by
  intro A E Y
  refine ⟨by norm_num [E, Y], _, inverse_square_root_hasFDerivWithinAt example_input_posDef, ?_⟩
  change -((CFC.sqrt example_input)⁻¹ * (sylvester_inverse (CFC.sqrt example_input)
    (CFC.sqrt example_input) example_input_posDef.isStrictlyPositive.sqrt.posDef
      example_input_posDef.isStrictlyPositive.sqrt.posDef example_direction) *
    (CFC.sqrt example_input)⁻¹) = Y
  have hInv : example_root⁻¹ = Matrix.diagonal ![1/2, 1/3] := by
    apply Matrix.inv_eq_right_inv
    rw [example_root, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> norm_num
  rw [example_derivative_eq, example_root_eq, hInv]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Y, example_derivative, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two]

/-- The Fréchet derivative preserves both the closed and the open positive cone of directions. -/
theorem square_root_derivative_preserves_positivity [Nonempty n] {A : Matrix n n 𝕜} (hA : A.PosDef) :
    let S := CFC.sqrt A
    let hS := hA.isStrictlyPositive.sqrt.posDef
    let L := sylvester_inverse S S hS hS
    HasFDerivWithinAt CFC.sqrt L {B : Matrix n n 𝕜 | B.PosDef} A ∧
      (∀ E, E.PosSemidef → (L E).PosSemidef) ∧ (∀ E, E.PosDef → (L E).PosDef) := by
  intro S hS L
  exact ⟨square_root_hasFDerivWithinAt hA,
    fun _ hE => sylvester_inverse_posSemidef hS hE,
    fun _ hE => sylvester_inverse_posDef hS hE⟩

scoped instance complex_cstar_algebra : CStarAlgebra (Matrix n n ℂ) where


private abbrev complexify (X : Matrix n n ℝ) : Matrix n n ℂ :=
  Complex.ofRealHom.mapMatrix X

private theorem ofReal_commutes_star : Function.Semiconj Complex.ofRealHom star star := by
  intro x
  change ((star x : ℝ) : ℂ) = star (x : ℂ)
  simp [RCLike.star_def]

private theorem complexify_posSemidef_iff (X : Matrix n n ℝ) :
    (complexify X).PosSemidef ↔ X.PosSemidef := by
  constructor
  · intro hX
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((Matrix.isHermitian_map_iff ofReal_commutes_star Complex.ofReal_injective).mp hX.1)
    intro v
    have hV := hX.dotProduct_mulVec_nonneg (Complex.ofRealHom ∘ v)
    have hDot : Complex.ofRealHom (star v ⬝ᵥ (X *ᵥ v)) =
        star (Complex.ofRealHom ∘ v) ⬝ᵥ (complexify X *ᵥ (Complex.ofRealHom ∘ v)) := by
      rw [RingHom.map_dotProduct]
      congr 1
      · funext i
        exact ofReal_commutes_star (v i)
      · funext i
        exact RingHom.map_mulVec Complex.ofRealHom X v i
    rw [← hDot] at hV
    exact RCLike.ofReal_nonneg.mp hV
  · intro hX
    obtain ⟨Y, hY⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
    rw [hY, star_eq_conjTranspose]
    change (Complex.ofRealHom.mapMatrix (Yᴴ * Y)).PosSemidef
    rw [map_mul]
    change ((Yᴴ).map Complex.ofRealHom * Y.map Complex.ofRealHom).PosSemidef
    rw [Matrix.conjTranspose_map _ ofReal_commutes_star]
    exact Matrix.posSemidef_conjTranspose_mul_self _

private theorem complexify_sqrt (X : Matrix n n ℝ) (hX : X.PosSemidef) :
    CFC.sqrt (complexify X) = complexify (CFC.sqrt X) := by
  apply CFC.sqrt_unique _
    ((complexify_posSemidef_iff _).mpr (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg X))).nonneg
  rw [← map_mul, CFC.sqrt_mul_sqrt_self X hX.nonneg]

/-- The operator monotonicity of the positive square root on real symmetric
positive semidefinite matrices follows by their real-to-complex inclusion. -/
theorem real_square_root_monotone {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hAB : A ≤ B) :
    CFC.sqrt A ≤ CFC.sqrt B := by
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (hA.nonneg.trans hAB)
  have hC : complexify A ≤ complexify B := by
    apply Matrix.le_iff.mpr
    rw [← map_sub]
    exact (complexify_posSemidef_iff _).mpr (Matrix.le_iff.mp hAB)
  have h := CFC.sqrt_le_sqrt _ _ hC
  rw [complexify_sqrt A hA, complexify_sqrt B hB, Matrix.le_iff, ← map_sub] at h
  exact Matrix.le_iff.mpr ((complexify_posSemidef_iff _).mp h)

private theorem norm_le_of_order_bounds {D : Matrix n n 𝕜} (hD : IsSelfAdjoint D) {r : ℝ}
    (hr : 0 ≤ r) (hlo : -(algebraMap ℝ (Matrix n n 𝕜) r) ≤ D)
    (hhi : D ≤ algebraMap ℝ (Matrix n n 𝕜) r) : ‖D‖ ≤ r := by
  let H := hD.isHermitian
  have hlo' : algebraMap ℝ (Matrix n n 𝕜) (-r) ≤ D := by simpa only [map_neg] using hlo
  have hlow := (algebraMap_le_iff_le_spectrum hD).mp hlo'
  have hhigh := (le_algebraMap_iff_spectrum_le hD).mp hhi
  have hnorm : ‖D‖ = ‖(Matrix.diagonal (RCLike.ofReal ∘ H.eigenvalues) : Matrix n n 𝕜)‖ := by
    let U := H.eigenvectorUnitary
    calc
      _ = ‖(U : Matrix n n 𝕜) * Matrix.diagonal (RCLike.ofReal ∘ H.eigenvalues) *
          (↑(star U) : Matrix n n 𝕜)‖ := congrArg norm H.spectral_theorem
      _ = _ := by rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  rw [hnorm, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hr]
  intro i
  change ‖(RCLike.ofReal (H.eigenvalues i) : 𝕜)‖ ≤ _
  rw [RCLike.norm_ofReal, abs_le]
  exact ⟨hlow _ (H.eigenvalues_mem_spectrum_real i), hhigh _ (H.eigenvalues_mem_spectrum_real i)⟩

private theorem sqrt_add_scalar_le
    (mono : ∀ {X Y : Matrix n n 𝕜}, 0 ≤ X → X ≤ Y → CFC.sqrt X ≤ CFC.sqrt Y) (B : Matrix n n 𝕜) (hB : 0 ≤ B) (δ : ℝ) (hδ : 0 ≤ δ) :
    CFC.sqrt (B + algebraMap ℝ _ δ) ≤ CFC.sqrt B + algebraMap ℝ _ (Real.sqrt δ) := by
  let S := CFC.sqrt B
  let r := Real.sqrt δ
  let R : Matrix n n 𝕜 := algebraMap ℝ _ r
  have hS : 0 ≤ S := CFC.sqrt_nonneg B
  have hr : 0 ≤ r := Real.sqrt_nonneg δ
  have hR : 0 ≤ R := by
    simpa only [R, Algebra.algebraMap_eq_smul_one] using
      smul_nonneg hr (zero_le_one : (0 : Matrix n n 𝕜) ≤ 1)
  have hSR : 0 ≤ S + R := add_nonneg hS hR
  have hSquare : S * S = B := CFC.sqrt_mul_sqrt_self B hB
  have hScalarSquare : R * R = algebraMap ℝ (Matrix n n 𝕜) δ := by
    change algebraMap ℝ _ r * algebraMap ℝ _ r = _
    rw [← map_mul, ← sq, Real.sq_sqrt hδ]
  have hCommute : R * S = S * R := Algebra.commutes r S
  have hCross : 0 ≤ R * S := by
    simpa only [R, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] using smul_nonneg hr hS
  have hExpand : (S + R) * (S + R) = B + algebraMap ℝ _ δ + (R * S + R * S) := by
    rw [add_mul, mul_add, mul_add, hSquare, hScalarSquare, ← hCommute]
    abel
  have hLe : B + algebraMap ℝ _ δ ≤ (S + R) * (S + R) := by
    rw [hExpand]
    exact le_add_of_nonneg_right (add_nonneg hCross hCross)
  have hδMat : 0 ≤ algebraMap ℝ (Matrix n n 𝕜) δ := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      smul_nonneg hδ (zero_le_one : (0 : Matrix n n 𝕜) ≤ 1)
  have hMono := mono (add_nonneg hB hδMat) hLe
  have hRoot : CFC.sqrt ((S + R) * (S + R)) = S + R := CFC.sqrt_unique rfl hSR
  rw [hRoot] at hMono
  exact hMono

private theorem sqrt_sub_norm_le_sqrt_norm_sub_of_mono
    (mono : ∀ {X Y : Matrix n n 𝕜}, 0 ≤ X → X ≤ Y → CFC.sqrt X ≤ CFC.sqrt Y)
    (A B : Matrix n n 𝕜) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ Real.sqrt ‖A - B‖ := by
  let δ := ‖A - B‖
  have hδ : 0 ≤ δ := norm_nonneg _
  have upper {X Y : Matrix n n 𝕜} (hX : X.PosSemidef) (hY : Y.PosSemidef)
      (he : ‖X - Y‖ = δ) :
      CFC.sqrt X - CFC.sqrt Y ≤ algebraMap ℝ (Matrix n n 𝕜) (Real.sqrt δ) := by
    have hAdj : IsSelfAdjoint (X - Y) := hX.1.isSelfAdjoint.sub hY.1.isSelfAdjoint
    have hXY : X ≤ Y + algebraMap ℝ (Matrix n n 𝕜) δ := by
      by_cases hn : Nonempty n
      · letI := hn
        rw [← sub_le_iff_le_add', ← he]
        exact (le_algebraMap_iff_spectrum_le hAdj).mpr fun a ha =>
          (Real.le_norm_self a).trans (spectrum.norm_le_norm_of_mem ha)
      · letI : IsEmpty n := not_nonempty_iff.mp hn
        exact le_of_eq (Subsingleton.elim _ _)
    rw [sub_le_iff_le_add']
    exact (mono hX.nonneg hXY).trans (sqrt_add_scalar_le mono Y hY.nonneg δ hδ)
  have hu := upper hA hB rfl
  have hl := upper hB hA (norm_sub_rev B A)
  have hD : IsSelfAdjoint (CFC.sqrt A - CFC.sqrt B) :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).sub (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B))
  refine norm_le_of_order_bounds hD (Real.sqrt_nonneg δ) ?_ hu
  rw [neg_le, neg_sub]
  exact hl

/-- The sharp half-order operator-norm bound on complex positive semidefinite matrices. -/
theorem sqrt_sub_norm_le_sqrt_norm_sub (A B : Matrix n n ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ Real.sqrt ‖A - B‖ :=
  sqrt_sub_norm_le_sqrt_norm_sub_of_mono (fun _ h => CFC.sqrt_le_sqrt _ _ h) A B hA hB

/-- The sharp half-order operator-norm bound on real positive semidefinite matrices. -/
theorem real_sqrt_sub_norm_le_sqrt_norm_sub (A B : Matrix n n ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ‖CFC.sqrt A - CFC.sqrt B‖ ≤ Real.sqrt ‖A - B‖ :=
  sqrt_sub_norm_le_sqrt_norm_sub_of_mono
    (fun h hAB => real_square_root_monotone (Matrix.nonneg_iff_posSemidef.mp h) hAB) A B hA hB

private theorem sqrt_real_diagonal (d : n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i => Real.sqrt (d i)) := by
  have hPos : (Matrix.diagonal (fun i => Real.sqrt (d i))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun _ => Real.sqrt_nonneg _
  apply CFC.sqrt_unique _ hPos.nonneg
  rw [Matrix.diagonal_mul_diagonal]
  congr
  funext i
  rw [← sq, Real.sq_sqrt (hd i)]

private theorem lower_scalar_iff_minimum [Nonempty n] {S : Matrix n n 𝕜}
    (hS : S.IsHermitian) (x : ℝ) :
    algebraMap ℝ (Matrix n n 𝕜) x ≤ S ↔ x ≤ minimum_eigenvalue hS := by
  rw [algebraMap_le_iff_le_spectrum hS.isSelfAdjoint, hS.spectrum_real_eq_range_eigenvalues,
    minimum_eigenvalue, Finset.le_inf'_iff]
  simp

private theorem lower_scalar_iff_diagonal {d : Fin 2 → ℝ} (x : ℝ) :
    algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) x ≤ Matrix.diagonal d ↔ ∀ i, x ≤ d i := by
  have hx : algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) x = Matrix.diagonal (fun _ => x) := by
    rw [Algebra.algebraMap_eq_smul_one, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1
    funext i
    exact mul_one x
  rw [hx, Matrix.le_iff, Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
  exact forall_congr' (fun _ => sub_nonneg)

/-- The ordered diagonal example has least positive-root eigenvalue equal to the square
 root of its first diagonal entry. -/
theorem diagonal_square_root_minimum (a c : ℝ) (ha : 0 < a) (hac : a ≤ c) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a,c]
    ∃ hS : (CFC.sqrt A).PosDef, minimum_eigenvalue hS.1 = Real.sqrt a := by
  intro A
  have hc := ha.trans_le hac
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i => by
    fin_cases i
    · exact ha
    · exact hc
  have hS := hA.isStrictlyPositive.sqrt.posDef
  have hDiag : CFC.sqrt A = Matrix.diagonal ![Real.sqrt a, Real.sqrt c] := by
    change CFC.sqrt (Matrix.diagonal ![a,c]) = _
    rw [sqrt_real_diagonal]
    · congr; funext i; fin_cases i <;> rfl
    · intro i; fin_cases i
      · exact ha.le
      · exact hc.le
  refine ⟨hS, le_antisymm ?_ ?_⟩
  · have h := (lower_scalar_iff_minimum hS.1 _).mpr le_rfl
    exact (lower_scalar_iff_diagonal _).mp (h.trans_eq hDiag) 0
  · apply (lower_scalar_iff_minimum hS.1 _).mp
    rw [hDiag, lower_scalar_iff_diagonal]
    intro i
    fin_cases i
    · exact le_rfl
    · exact Real.sqrt_le_sqrt hac

/-- Both perturbation estimates attain equality for the two prescribed positive diagonals. -/
theorem diagonal_perturbation_attains_bounds (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ c) (hbc : b ≤ c) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, c]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![b, c]
    let S := CFC.sqrt A
    let T := CFC.sqrt B
    ‖A - B‖ = |a - b| ∧
      ‖S - T‖ = ‖A - B‖ / (Real.sqrt a + Real.sqrt b) ∧
      ‖S⁻¹ - T⁻¹‖ =
        ‖A - B‖ / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
  intro A B S T
  have hc := ha.trans_le hac
  have hA : S = Matrix.diagonal ![Real.sqrt a, Real.sqrt c] := by
    change CFC.sqrt (Matrix.diagonal ![a, c]) = _
    rw [sqrt_real_diagonal]
    · congr; funext i; fin_cases i <;> rfl
    · intro i; fin_cases i
      · exact ha.le
      · exact hc.le
  have hB : T = Matrix.diagonal ![Real.sqrt b, Real.sqrt c] := by
    change CFC.sqrt (Matrix.diagonal ![b, c]) = _
    rw [sqrt_real_diagonal]
    · congr; funext i; fin_cases i <;> rfl
    · intro i; fin_cases i
      · exact hb.le
      · exact (hb.trans_le hbc).le
  have normDiff (x y z : ℝ) :
      ‖(Matrix.diagonal ![x, z] : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.diagonal ![y, z]‖ = |x-y| := by
    rw [Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr ?_) ?_
    · intro i
      fin_cases i
      · exact le_rfl
      · simp [abs_nonneg]
    · exact norm_le_pi_norm (fun i : Fin 2 => ![x,z] i - ![y,z] i) (0 : Fin 2)
  have hNorm : ‖A-B‖ = |a-b| := normDiff a b c
  have ha' : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hb' : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hSum : 0 < Real.sqrt a + Real.sqrt b := add_pos ha' hb'
  have hFactor :
      (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a-b := by
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  have hFirst : |Real.sqrt a - Real.sqrt b| = |a-b| / (Real.sqrt a + Real.sqrt b) := by
    apply (eq_div_iff hSum.ne').mpr
    rw [← abs_of_pos hSum, ← abs_mul, hFactor]
  have hInv (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
      (Matrix.diagonal ![x,y] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = Matrix.diagonal ![x⁻¹,y⁻¹] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp [hx, hy]
  have hSecond :
      |(Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹| =
        |a-b| / (Real.sqrt a * Real.sqrt b * (Real.sqrt a + Real.sqrt b)) := by
    rw [show (Real.sqrt a)⁻¹ - (Real.sqrt b)⁻¹ =
      -(Real.sqrt a - Real.sqrt b) / (Real.sqrt a * Real.sqrt b) by
      field_simp [ha'.ne', hb'.ne']; ring, abs_div, abs_neg, abs_of_pos (mul_pos ha' hb'), hFirst]
    rw [div_div, mul_comm (Real.sqrt a + Real.sqrt b)]
  refine ⟨hNorm, ?_, ?_⟩
  · rw [hA, hB, hNorm, normDiff, hFirst]
  · rw [hA, hB, hInv _ _ ha'.ne' (Real.sqrt_pos.2 hc).ne',
      hInv _ _ hb'.ne' (Real.sqrt_pos.2 hc).ne', hNorm, normDiff, hSecond]


/-- The one-dimensional positive matrices attain the half-order estimate at every small scale. -/
theorem scalar_half_order_equality (δ : ℝ) (hδ : 0 ≤ δ) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => δ)
    A.PosSemidef ∧ ‖A‖ = δ ∧ ‖CFC.sqrt A - CFC.sqrt (0 : Matrix (Fin 1) (Fin 1) ℝ)‖ = Real.sqrt δ := by
  intro A
  refine ⟨Matrix.posSemidef_diagonal_iff.mpr fun _ => hδ, ?_, ?_⟩
  · rw [show A = Matrix.diagonal (fun _ => δ) from rfl, Matrix.l2_opNorm_diagonal, pi_norm_const,
      Real.norm_eq_abs, abs_of_nonneg hδ]
  · rw [show A = Matrix.diagonal (fun _ => δ) from rfl, sqrt_real_diagonal _ (fun _ => hδ),
      CFC.sqrt_zero, sub_zero, Matrix.l2_opNorm_diagonal, pi_norm_const, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]

private theorem scalar_counterexample (α C : ℝ) (hα : 1 / 2 < α) :
    ∃ δ : ℝ, δ ∈ Ioc 0 1 ∧ C * δ ^ α < Real.sqrt δ := by
  let β := α - 1/2
  let M := max C 0 + 1
  have hβ : 0 < β := by dsimp [β]; linarith
  have hM : 0 < M := by dsimp [M]; positivity
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [le_max_right C 0]
  have hCM : C < M := by
    calc C ≤ max C 0 := le_max_left _ _
      _ < M := by dsimp [M]; linarith
  let δ := M⁻¹ ^ β⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos (inv_pos.mpr hM) _
  have hδ1 : δ ≤ 1 := by
    have h := Real.rpow_le_rpow (inv_nonneg.mpr hM.le) ((inv_le_one₀ hM).mpr hM1) (inv_nonneg.mpr hβ.le)
    exact h.trans_eq (Real.one_rpow _)
  refine ⟨δ, ⟨hδ, hδ1⟩, ?_⟩
  have hpow : δ ^ β = M⁻¹ := by
    dsimp [δ]
    rw [← Real.rpow_mul (inv_nonneg.mpr hM.le), inv_mul_cancel₀ hβ.ne', Real.rpow_one]
  have hFactor : δ ^ α = Real.sqrt δ * M⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← hpow, ← Real.rpow_add hδ]
    congr 1
    dsimp [β]
    ring
  calc
    _ = (C / M) * Real.sqrt δ := by rw [hFactor]; ring
    _ < 1 * Real.sqrt δ := mul_lt_mul_of_pos_right ((div_lt_one hM).mpr hCM) (Real.sqrt_pos.2 hδ)
    _ = _ := one_mul _

/-- No larger exponent with a fixed constant works even on positive scalar matrices
of operator norm at most one. -/
theorem no_higher_uniform_half_order (α C : ℝ) (hα : 1 / 2 < α) :
    ∃ A : Matrix (Fin 1) (Fin 1) ℝ, A.PosSemidef ∧ 0 < ‖A‖ ∧ ‖A‖ ≤ 1 ∧
      C * ‖A - 0‖ ^ α < ‖CFC.sqrt A - CFC.sqrt (0 : Matrix (Fin 1) (Fin 1) ℝ)‖ := by
  obtain ⟨δ, hδ, hFail⟩ := scalar_counterexample α C hα
  obtain ⟨hPos, hNorm, hRootNorm⟩ := scalar_half_order_equality δ hδ.1.le
  exact ⟨Matrix.diagonal fun _ => δ, hPos, by rw [hNorm]; exact hδ.1, by rw [hNorm]; exact hδ.2, by
    rw [sub_zero, hNorm, hRootNorm]
    exact hFail⟩

end
end MathLibrary.LinearAlgebra.MatrixSquareRootPerturbation
