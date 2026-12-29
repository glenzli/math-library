import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Tactic.Ring

/-! # Elementary symmetric functions of the shape operator -/

open Module Polynomial
open scoped BigOperators

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem tubeCharpoly_roots_of_eigenbasis {ι : Type*} [Fintype ι]
    (S : V →ₗ[ℝ] V) (b : Basis ι ℝ V) (κ : ι → ℝ)
    (heigen : ∀ i, S (b i) = κ i • b i) :
    S.charpoly.roots = Finset.univ.val.map κ := by
  classical
  have hdiag : LinearMap.toMatrix b b S = Matrix.diagonal κ := by
    ext i j
    rw [LinearMap.toMatrix_apply, heigen, map_smul, Finsupp.smul_apply, Basis.repr_self]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  rw [← LinearMap.charpoly_toMatrix S b, hdiag, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- Elementary symmetric function of the characteristic roots with multiplicity. -/
def tubeCurvatureSigma (S : V →ₗ[ℝ] V) (j : ℕ) : ℝ :=
  S.charpoly.roots.esymm j

theorem tube_curvature_sigma_eq_principal_curvatures {S : V →ₗ[ℝ] V}
    (hS : S.IsSymmetric) {m : ℕ} (hm : Module.finrank ℝ V = m) (j : ℕ) :
    tubeCurvatureSigma S j = (Finset.univ.val.map (hS.eigenvalues hm)).esymm j := by
  unfold tubeCurvatureSigma
  rw [tubeCharpoly_roots_of_eigenbasis S (hS.eigenvectorBasis hm).toBasis
    (hS.eigenvalues hm) (hS.apply_eigenvectorBasis hm)]

theorem tube_curvature_sigma_smul {S : V →ₗ[ℝ] V}
    (hS : S.IsSymmetric) (c : ℝ) (j : ℕ) :
    tubeCurvatureSigma (c • S) j = c ^ j * tubeCurvatureSigma S j := by
  let m := Module.finrank ℝ V
  let b := (hS.eigenvectorBasis (n := m) rfl).toBasis
  let κ := hS.eigenvalues (n := m) rfl
  have hb : ∀ i, S (b i) = κ i • b i := hS.apply_eigenvectorBasis rfl
  have hcb : ∀ i, (c • S) (b i) = (c * κ i) • b i := by
    intro i
    rw [LinearMap.smul_apply, hb, smul_smul]
  unfold tubeCurvatureSigma
  rw [tubeCharpoly_roots_of_eigenbasis (c • S) b (fun i => c * κ i) hcb,
    tubeCharpoly_roots_of_eigenbasis S b κ hb]
  simpa only [Multiset.map_map, Function.comp_apply, smul_eq_mul] using
    (Multiset.pow_smul_esymm c j (Finset.univ.val.map κ)).symm

/-- Area and degree-j curvature scaling give the exponent m-j. -/
theorem tube_curvature_area_scale {s : ℝ} (hs : 0 < s) {m j : ℕ} (hj : j ≤ m) :
    s ^ m * (s⁻¹) ^ j = s ^ (m - j) := by
  rw [pow_sub₀ s hs.ne' hj, inv_pow]

/-- Ambient volume and radius scaling agree with the geometric scaling
in each degree of the two-sided tube. -/
theorem tube_curvature_term_scale {s : ℝ} (hs : 0 < s) {m j : ℕ} (hj : j ≤ m)
    (ε C : ℝ) :
    2 * ε ^ (j + 1) / ((j : ℝ) + 1) * (s ^ (m - j) * C) =
      s ^ (m + 1) * (2 * (ε / s) ^ (j + 1) / ((j : ℝ) + 1) * C) := by
  have hp := pow_sub₀ s hs.ne' (Nat.succ_le_succ hj)
  rw [Nat.succ_sub_succ_eq_sub] at hp
  simp only [Nat.succ_eq_add_one] at hp
  rw [hp, div_pow, div_eq_mul_inv _ (s ^ (j + 1))]
  ring

end MathLibrary.GeometricMeasureTheory
