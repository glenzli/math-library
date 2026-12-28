import MathLibrary.LinearAlgebra.BrauerSpectralInclusion
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Matrix Set
open scoped BigOperators

/-- Ordinary strict row dominance implies the pairwise condition, which already suffices
for invertibility in dimension at least two.
Math Workspace anchor: h-9410b5eb9ddf3c57 -/
theorem brauer_pairwise_dominance_invertibility {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    let r (i : Fin n) : ℝ := ∑ k ∈ Finset.univ.erase i, ‖A i k‖
    ((∀ i, r i < ‖A i i‖) → ∀ i j, i < j → r i * r j < ‖A i i‖ * ‖A j j‖) ∧
      ((∀ i j, i < j → r i * r j < ‖A i i‖ * ‖A j j‖) → IsUnit A) := by
  intro r
  constructor
  · intro h i j _
    have hi : 0 ≤ r i := Finset.sum_nonneg fun k _ => norm_nonneg (A i k)
    have hj : 0 ≤ r j := Finset.sum_nonneg fun k _ => norm_nonneg (A j k)
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (h i).le (h j) hj (hi.trans_lt (h i))
  · intro hPairs
    apply spectrum.isUnit_of_zero_notMem ℂ
    intro hz
    have hRoot := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    have hEig := (Module.End.hasEigenvalue_iff_isRoot_charpoly A.toLin' (0 : ℂ)).mpr
      (by simpa only [Matrix.charpoly_toLin'] using hRoot)
    obtain ⟨i, j, hij, hBound⟩ := brauer_spectral_inclusion hn hEig
    simp only [zero_sub, norm_neg] at hBound
    exact (not_le_of_gt (hPairs i j hij)) hBound

/-- The real off-diagonal row sums after conjugation by a positive real diagonal.
Math Workspace anchor: h-b284c1a66cd4efc6 -/
noncomputable def brauer_weighted_row_radius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * w k / w i

/-- Conjugation by any positive diagonal preserves the diagonal entries, replaces the
row radii by their weighted form, and gives Brauer inclusion for the original spectrum.
Since the weights are arbitrary, each spectral point lies in the intersection of the
resulting unions of ovals.
Math Workspace anchor: h-b284c1a66cd4efc6 -/
theorem weighted_brauer_spectral_localization {n : ℕ} (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => (w i : ℂ)
    let B := D⁻¹ * A * D
    (∀ i, B i i = A i i ∧
      (∑ k ∈ Finset.univ.erase i, ‖B i k‖) = brauer_weighted_row_radius A w i) ∧
    spectrum ℂ B = spectrum ℂ A ∧
    spectrum ℂ A ⊆ {z | ∃ i j : Fin n, i < j ∧
      ‖z - A i i‖ * ‖z - A j j‖ ≤ brauer_weighted_row_radius A w i *
        brauer_weighted_row_radius A w j} := by
  intro D B
  have hwC (i : Fin n) : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i).ne'
  have hUnit : IsUnit D := Matrix.isUnit_diagonal.mpr <|
    Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (hwC i)
  have hDInv : D⁻¹ = diagonal fun i => (w i : ℂ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    change (diagonal fun i => (w i : ℂ)) * (diagonal fun i => (w i : ℂ)⁻¹) = 1
    have hOne : (fun i => (w i : ℂ) * (w i : ℂ)⁻¹) = fun _ => (1 : ℂ) :=
      funext fun i => mul_inv_cancel₀ (hwC i)
    rw [Matrix.diagonal_mul_diagonal, hOne, Matrix.diagonal_one]
  have hEntry (i j : Fin n) : B i j = (w i : ℂ)⁻¹ * A i j * (w j : ℂ) := by
    change (D⁻¹ * A * diagonal (fun k => (w k : ℂ))) i j = _
    rw [hDInv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hDiag (i : Fin n) : B i i = A i i := by
    rw [hEntry, mul_comm ((w i : ℂ)⁻¹) (A i i), mul_assoc, inv_mul_cancel₀ (hwC i), mul_one]
  have hRadius (i : Fin n) : (∑ k ∈ Finset.univ.erase i, ‖B i k‖) =
      brauer_weighted_row_radius A w i := by
    unfold brauer_weighted_row_radius
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hEntry, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hw i).le, Real.norm_of_nonneg (hw j).le, div_eq_mul_inv]
    ring
  have hSpec : spectrum ℂ B = spectrum ℂ A := by
    change spectrum ℂ (D⁻¹ * A * D) = spectrum ℂ A
    rw [← hUnit.unit_spec, ← Matrix.coe_units_inv]
    exact spectrum.units_conjugate'
  refine ⟨fun i => ⟨hDiag i, hRadius i⟩, hSpec, ?_⟩
  intro z hz
  have hzB : z ∈ spectrum ℂ B := hSpec.symm ▸ hz
  have hRoot := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hzB
  have hEig := (Module.End.hasEigenvalue_iff_isRoot_charpoly B.toLin' z).mpr
    (by simpa only [Matrix.charpoly_toLin'] using hRoot)
  obtain ⟨i, j, hij, hBound⟩ := brauer_spectral_inclusion hn hEig
  rw [hDiag i, hDiag j, hRadius i, hRadius j] at hBound
  exact ⟨i, j, hij, hBound⟩

/-- For a two-by-two matrix the product of the two weighted radii is independent of the
positive diagonal scaling, so the only Cassini oval stays the same.
Math Workspace anchor: h-b284c1a66cd4efc6 -/
theorem brauer_weighted_two_row_product (A : Matrix (Fin 2) (Fin 2) ℂ)
    (w : Fin 2 → ℝ) (hw : ∀ i, 0 < w i) :
    brauer_weighted_row_radius A w 0 * brauer_weighted_row_radius A w 1 = ‖A 0 1 * A 1 0‖ := by
  have h0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have h1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [brauer_weighted_row_radius, brauer_weighted_row_radius, h0, h1, Finset.sum_singleton,
    Finset.sum_singleton, norm_mul]
  field_simp [(hw 0).ne', (hw 1).ne']

/-- The textbook two-by-two matrix satisfies the pairwise test, although its first row
fails ordinary strict diagonal dominance.
Math Workspace anchor: h-9410b5eb9ddf3c57 -/
theorem brauer_pairwise_dominance_not_ordinary :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 3; 1, 2]
    let r (i : Fin 2) : ℝ := ∑ k ∈ Finset.univ.erase i, ‖A i k‖
    (∀ i j, i < j → r i * r j < ‖A i i‖ * ‖A j j‖) ∧ ¬ (∀ i, r i < ‖A i i‖) := by
  intro A r
  have h0 : r 0 = 3 := by
    change (∑ k ∈ Finset.univ.erase (0 : Fin 2), ‖A 0 k‖) = 3
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
    norm_num [A]
  have h1 : r 1 = 1 := by
    change (∑ k ∈ Finset.univ.erase (1 : Fin 2), ‖A 1 k‖) = 1
    rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
    norm_num [A]
  constructor
  · intro i j hij
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i
    subst j
    norm_num [h0, h1, A]
  · intro h
    have hfirst := h 0
    norm_num [h0, A] at hfirst

/-- A three-by-three matrix whose union of Cassini ovals changes under positive diagonal
scaling: 2 belongs with the weights (1, 1, 2) and does not belong with unit weights.
Math Workspace anchor: h-b284c1a66cd4efc6 -/
theorem brauer_weighted_three_oval_changes :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 1; 0, 0, 0]
    let w : Fin 3 → ℝ := ![1, 1, 2]
    let covered (v : Fin 3 → ℝ) := ∃ i j : Fin 3, i < j ∧
      ‖(2 : ℂ) - A i i‖ * ‖(2 : ℂ) - A j j‖ ≤
        brauer_weighted_row_radius A v i * brauer_weighted_row_radius A v j
    (∀ i, 0 < w i) ∧ covered w ∧ ¬ covered (fun _ => 1) := by
  intro A w covered
  have hDiag (i : Fin 3) : A i i = 0 := by
    fin_cases i <;> rfl
  have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  have hR0 (v : Fin 3 → ℝ) : brauer_weighted_row_radius A v 0 = v 2 / v 0 := by
    rw [brauer_weighted_row_radius, h0, Finset.sum_pair (by decide),
      show A 0 1 = 0 by rfl, show A 0 2 = 1 by rfl]
    simp
  have hR1 (v : Fin 3 → ℝ) : brauer_weighted_row_radius A v 1 = v 2 / v 1 := by
    rw [brauer_weighted_row_radius, h1, Finset.sum_pair (by decide),
      show A 1 0 = 0 by rfl, show A 1 2 = 1 by rfl]
    simp
  have hR2 (v : Fin 3 → ℝ) : brauer_weighted_row_radius A v 2 = 0 := by
    rw [brauer_weighted_row_radius, h2, Finset.sum_pair (by decide),
      show A 2 0 = 0 by rfl, show A 2 1 = 0 by rfl]
    simp
  have hOne (i : Fin 3) : brauer_weighted_row_radius A (fun _ => 1) i ≤ 1 := by
    fin_cases i
    · change brauer_weighted_row_radius A (fun _ => 1) 0 ≤ 1
      rw [hR0]
      norm_num
    · change brauer_weighted_row_radius A (fun _ => 1) 1 ≤ 1
      rw [hR1]
      norm_num
    · change brauer_weighted_row_radius A (fun _ => 1) 2 ≤ 1
      rw [hR2]
      norm_num
  have hNonneg (i : Fin 3) : 0 ≤ brauer_weighted_row_radius A (fun _ => 1) i := by
    unfold brauer_weighted_row_radius
    exact Finset.sum_nonneg fun k _ => by positivity
  refine ⟨fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> norm_num [w]
  · refine ⟨0, 1, by decide, ?_⟩
    rw [hDiag 0, hDiag 1, hR0, hR1]
    change ‖(2 : ℂ) - 0‖ * ‖(2 : ℂ) - 0‖ ≤ ((2 : ℝ) / 1) * (2 / 1)
    norm_num
  · rintro ⟨i, j, _, hCover⟩
    have hProduct : brauer_weighted_row_radius A (fun _ => 1) i *
        brauer_weighted_row_radius A (fun _ => 1) j ≤ 1 := by
      simpa only [one_mul] using mul_le_mul (hOne i) (hOne j) (hNonneg j) zero_le_one
    have hImpossible := hCover.trans hProduct
    norm_num [hDiag] at hImpossible

end MathLibrary.LinearAlgebra
