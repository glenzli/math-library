import MathLibrary.LinearAlgebra.BrauerWeightedLocalization
import MathLibrary.LinearAlgebra.GershgorinIsolatedDiskCount

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Classical Matrix Polynomial Set
open scoped BigOperators

/-- Positive diagonal similarity transports Gershgorin inclusion and the algebraic root
counts of separated disk groups. The weighted strict row inequality implies invertibility.
Math Workspace anchor: h-f2a6bf1d9ef98757 -/
theorem weighted_gershgorin_counts {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) :
    let W := diagonal fun i => (w i : ℂ)
    let B := W⁻¹ * A * W
    let r := brauer_weighted_row_radius A w
    let D (i : Fin n) := Metric.closedBall (A i i) (r i)
    let U (J : Finset (Fin n)) := ⋃ i ∈ J, D i
    B.charpoly = A.charpoly ∧ (∀ i j, B i j = A i j * ((w j : ℂ) / (w i : ℂ))) ∧
      spectrum ℂ A ⊆ (⋃ i, D i) ∧
      (∀ I : Finset (Fin n), Disjoint (U I) (U Iᶜ) →
        (A.charpoly.roots.filter fun z => z ∈ U I).card = I.card ∧
        (A.charpoly.roots.filter fun z => z ∈ U Iᶜ).card = n - I.card) ∧
      ((∀ i, (∑ j ∈ Finset.univ.erase i, ‖A i j‖ * w j) < ‖A i i‖ * w i) → IsUnit A) := by
  classical
  intro W B r D U
  have hwi (i : Fin n) : (w i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw i).ne'
  have hWUnit : IsUnit W := Matrix.isUnit_diagonal.mpr <|
    Pi.isUnit_iff.mpr fun i => isUnit_iff_ne_zero.mpr (hwi i)
  have hInv : W⁻¹ = diagonal fun i => (w i : ℂ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    change (diagonal fun i => (w i : ℂ)) * (diagonal fun i => (w i : ℂ)⁻¹) = 1
    have hOne : (fun i => (w i : ℂ) * (w i : ℂ)⁻¹) = fun _ => (1 : ℂ) :=
      funext fun i => mul_inv_cancel₀ (hwi i)
    rw [Matrix.diagonal_mul_diagonal, hOne, Matrix.diagonal_one]
  have hEntry (i j : Fin n) : B i j = A i j * ((w j : ℂ) / (w i : ℂ)) := by
    change (W⁻¹ * A * diagonal (fun k => (w k : ℂ))) i j = _
    rw [hInv, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv]
    ring
  have hDiag (i : Fin n) : B i i = A i i := by rw [hEntry, div_self (hwi i), mul_one]
  have hRadius (i : Fin n) : (∑ k ∈ Finset.univ.erase i, ‖B i k‖) = r i := by
    change (∑ k ∈ Finset.univ.erase i, ‖B i k‖) = ∑ k ∈ Finset.univ.erase i, ‖A i k‖ * w k / w i
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hEntry, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hw i).le,
      Real.norm_of_nonneg (hw j).le, mul_div_assoc]
  have hPoly : B.charpoly = A.charpoly := by
    change (W⁻¹ * A * W).charpoly = A.charpoly
    rw [← hWUnit.unit_spec, ← Matrix.coe_units_inv]
    exact Matrix.charpoly_units_conj' hWUnit.unit A
  have hInclude : spectrum ℂ A ⊆ (⋃ i, D i) := by
    intro z hz
    have hRoot : B.charpoly.IsRoot z := hPoly.symm ▸ Matrix.mem_spectrum_iff_isRoot_charpoly.mp hz
    have hzB : Module.End.HasEigenvalue B.toLin' z := by
      apply Module.End.hasEigenvalue_iff_mem_spectrum.mpr
      rw [Matrix.spectrum_toLin']
      exact Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hRoot
    obtain ⟨i, hi⟩ := eigenvalue_mem_ball hzB
    rw [hDiag, hRadius] at hi
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hCount (I : Finset (Fin n)) (hd : Disjoint (U I) (U Iᶜ)) :
      (A.charpoly.roots.filter fun z => z ∈ U I).card = I.card ∧
      (A.charpoly.roots.filter fun z => z ∈ U Iᶜ).card = n - I.card := by
    let V (J : Finset (Fin n)) :=
      ⋃ i ∈ J, Metric.closedBall (B i i) (∑ k ∈ Finset.univ.erase i, ‖B i k‖)
    have hSet (J : Finset (Fin n)) : V J = U J := by simp only [V, U, D, hDiag, hRadius]
    have hDis : Disjoint (V I) (V Iᶜ) := by rwa [hSet, hSet]
    have hKnown := gershgorin_isolated_disk_count B I hDis
    change (B.charpoly.roots.filter fun z => z ∈ V I).card = I.card ∧
      (B.charpoly.roots.filter fun z => z ∈ V Iᶜ).card = n - I.card at hKnown
    rwa [hPoly, hSet, hSet] at hKnown
  refine ⟨hPoly, hEntry, hInclude, hCount, ?_⟩
  intro hStrict
  apply spectrum.isUnit_of_zero_notMem ℂ
  intro hz
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hInclude hz)
  have hRad : r i < ‖A i i‖ := by
    change (∑ k ∈ Finset.univ.erase i, ‖A i k‖ * w k / w i) < ‖A i i‖
    rw [← Finset.sum_div, div_lt_iff₀ (hw i)]
    exact hStrict i
  change (0 : ℂ) ∈ Metric.closedBall (A i i) (r i) at hi
  rw [Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at hi
  exact (not_lt_of_ge hi) hRad

end MathLibrary.LinearAlgebra
