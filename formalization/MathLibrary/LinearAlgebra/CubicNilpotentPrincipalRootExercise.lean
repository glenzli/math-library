import MathLibrary.LinearAlgebra.PrincipalSquareRootExistenceUniqueness
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Tactic.NoncommRing

namespace MathLibrary.LinearAlgebra

open Polynomial

private theorem quadratic_truncation_error (a b : ℝ) :
    (1 + C a * X + C b * X ^ 2) ^ 2 - (1 + X) =
      C (2 * a - 1) * X + C (a ^ 2 + 2 * b) * X ^ 2 +
        X ^ 3 * (C (2 * a * b) + C (b ^ 2) * X) := by
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℂ

private theorem spectrum_scalar_add_cube_zero (s : ℂ) (R : M) (hR : R ^ 3 = 0)
    {z : ℂ} (hz : z ∈ spectrum ℂ ((algebraMap ℂ M) s + R)) : z = s := by
  have hShift : z - s + s ∈ spectrum ℂ ((algebraMap ℂ M) s + R) := by
    simpa only [sub_add_cancel] using hz
  rw [spectrum.add_mem_iff] at hShift
  have hzR : z - s ∈ spectrum ℂ R := by
    simpa only [← add_assoc, neg_add_cancel, zero_add] using hShift
  have hPow : (z - s) ^ 3 ∈ spectrum ℂ (0 : M) := hR ▸ spectrum.pow_mem_pow R 3 hzR
  have hZero : (z - s) ^ 3 = 0 := by
    by_contra hn
    have hu := (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ M)
    exact (spectrum.mem_iff.mp hPow) (by simpa only [sub_zero] using hu)
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hZero)

/-- The unique quadratic truncation with constant term one is
(1+z/2-z^2/8). For a cubic-nilpotent perturbation of a scalar matrix,
evaluating this truncation gives the principal square root.
Math Workspace anchor: h-c0adedc41186f18d -/
theorem cubic_nilpotent_principal_root (l : ℂ) (N : M)
    (hl : l ∈ Complex.slitPlane) (hN : N ^ 3 = 0) :
    let q : ℝ[X] := 1 + C (1 / 2) * X - C (1 / 8) * X ^ 2
    let A := l • (1 : M) + N
    let s := l.sqrt
    let S := s • (1 + (2 * l)⁻¹ • N - (8 * l ^ 2)⁻¹ • N ^ 2)
    (X ^ 3 ∣ q ^ 2 - (1 + X)) ∧
      (∀ a b : ℝ, X ^ 3 ∣ (1 + C a * X + C b * X ^ 2) ^ 2 - (1 + X) →
        a = 1 / 2 ∧ b = -(1 / 8)) ∧
      s ^ 2 = l ∧ 0 < s.re ∧ S ^ 2 = A ∧ (∀ z ∈ spectrum ℂ S, z = s) ∧
      (∀ z ∈ spectrum ℂ S, 0 < z.re) ∧
        ∀ T : M, (T ^ 2 = A ∧ ∀ z ∈ spectrum ℂ T, 0 < z.re) → T = S := by
  intro q A s S
  have hQ : X ^ 3 ∣ q ^ 2 - (1 + X) := by
    have hForm : q = 1 + C (1 / 2) * X + C (-(1 / 8)) * X ^ 2 := by
      simp only [q, map_neg, neg_mul, sub_eq_add_neg]
    refine ⟨C (2 * (1 / 2) * -(1 / 8)) + C ((-(1 / 8) : ℝ) ^ 2) * X, ?_⟩
    rw [hForm, quadratic_truncation_error]
    norm_num
  have hCoefficients (a b : ℝ)
      (h : X ^ 3 ∣ (1 + C a * X + C b * X ^ 2) ^ 2 - (1 + X)) :
      a = 1 / 2 ∧ b = -(1 / 8) := by
    have hOne := (X_pow_dvd_iff.mp h) 1 (by decide)
    have hTwo := (X_pow_dvd_iff.mp h) 2 (by decide)
    rw [quadratic_truncation_error] at hOne hTwo
    simp only [coeff_add, coeff_C_mul_X, coeff_C_mul_X_pow, coeff_X_pow_mul'] at hOne hTwo
    norm_num at hOne hTwo
    have ha : a = 1 / 2 := by linarith
    rw [ha] at hTwo
    exact ⟨ha, by linarith⟩
  have hsSq : s ^ 2 = l := by
    change (l ^ (2⁻¹ : ℂ)) ^ (2 : ℕ) = l
    rw [← Complex.cpow_ofNat_mul l 2, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
      Complex.cpow_one]
  have hsPos : 0 < s.re := by
    have hNonneg : 0 ≤ s.re := by
      change 0 ≤ (l ^ (2⁻¹ : ℂ)).re
      rw [Complex.cpow_inv_two_re]
      exact Real.sqrt_nonneg _
    by_contra! hn
    have hZero := le_antisymm hn hNonneg
    have him : l.im = 0 := by rw [← hsSq, pow_two, Complex.mul_im, hZero]; simp
    have hre : l.re ≤ 0 := by
      rw [← hsSq, pow_two, Complex.mul_re, hZero]
      nlinarith [sq_nonneg s.im]
    exact (Complex.mem_slitPlane_iff.mp hl).elim (not_lt.mpr hre) (fun h => h him)
  let K : M := l⁻¹ • N
  have hK : K ^ 3 = 0 := by rw [show K = l⁻¹ • N from rfl, smul_pow, hN, smul_zero]
  have hEvalSq : (Polynomial.aeval K q) ^ 2 = 1 + K := by
    obtain ⟨r, hr⟩ := hQ
    have h := congrArg (Polynomial.aeval K) hr
    simp only [map_sub, map_pow, map_add, map_one, aeval_X, map_mul, hK, zero_mul] at h
    exact sub_eq_zero.mp h
  have hHalf : (algebraMap ℝ ℂ) (1 / 2) * l⁻¹ = (2 * l)⁻¹ := by
    simp [one_div, mul_inv_rev, mul_comm]
  have hEighth : (algebraMap ℝ ℂ) (1 / 8) * l⁻¹ ^ 2 = (8 * l ^ 2)⁻¹ := by
    simp [one_div, mul_inv_rev, mul_comm, inv_pow]
  have hEval : Polynomial.aeval K q = 1 + (2 * l)⁻¹ • N - (8 * l ^ 2)⁻¹ • N ^ 2 := by
    simp only [q, map_sub, map_add, map_one, map_mul, map_pow, aeval_C, aeval_X,
      ← Algebra.smul_def]
    rw [← IsScalarTower.algebraMap_smul ℂ (1 / 2 : ℝ) K,
      ← IsScalarTower.algebraMap_smul ℂ (1 / 8 : ℝ) (K ^ 2)]
    simp only [K, smul_pow, smul_smul, hHalf, hEighth]
  have hSquare : S ^ 2 = A := by
    change (s • _) ^ 2 = l • (1 : M) + N
    rw [smul_pow, hsSq, ← hEval, hEvalSq]
    simp only [K, smul_add, smul_smul, mul_inv_cancel₀ (Complex.slitPlane_ne_zero hl), one_smul]
  let Q : M := s • ((2 * l)⁻¹ • (1 : M) - (8 * l ^ 2)⁻¹ • N)
  have hSForm : S = (algebraMap ℂ M) s + N * Q := by
    simp only [S, Q, Algebra.algebraMap_eq_smul_one, smul_sub, smul_add, mul_sub,
      Matrix.mul_smul, mul_one, pow_two, add_sub_assoc]
  have hComm : Commute N Q := by
    change N * Q = Q * N
    simp only [Q, Matrix.smul_mul, Matrix.mul_smul, mul_sub, sub_mul, one_mul, mul_one]
  have hTail : (N * Q) ^ 3 = 0 := by rw [hComm.mul_pow, hN, zero_mul]
  have hSpectrum (z : ℂ) (hz : z ∈ spectrum ℂ S) : z = s := by
    rw [hSForm] at hz
    exact spectrum_scalar_add_cube_zero s (N * Q) hTail hz
  have hPositive (z : ℂ) (hz : z ∈ spectrum ℂ S) : 0 < z.re := hSpectrum z hz ▸ hsPos
  have hAxis : Disjoint (spectrum ℂ A) {z : ℂ | z.im = 0 ∧ z.re ≤ 0} := by
    apply Set.disjoint_left.mpr
    intro z hz hBad
    have hz' : z ∈ spectrum ℂ ((algebraMap ℂ M) l + N) := by
      simpa only [A, Algebra.algebraMap_eq_smul_one] using hz
    have heq := spectrum_scalar_add_cube_zero l N hN hz'
    rw [heq] at hBad
    exact (Complex.mem_slitPlane_iff.mp hl).elim (not_lt.mpr hBad.2) (fun h => h hBad.1)
  obtain ⟨V, _, hUnique⟩ := principal_square_root_exists_unique A hAxis
  exact ⟨hQ, hCoefficients, hsSq, hsPos, hSquare, hSpectrum, hPositive,
    fun T hT => (hUnique T hT).trans (hUnique S ⟨hSquare, hPositive⟩).symm⟩

end MathLibrary.LinearAlgebra
