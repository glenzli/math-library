import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Gershgorin

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Matrix Metric Polynomial Set
open scoped BigOperators

noncomputable section

private def gershgorinPositiveMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![4, -1, 1; -1, 3, 1; 1, 1, 5]

private def gershgorinPositiveRadius (i : Fin 3) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, ‖gershgorinPositiveMatrix i k‖

private theorem gershgorinPositiveRadius_eq (i : Fin 3) : gershgorinPositiveRadius i = 2 := by
  fin_cases i
  · change (∑ k ∈ Finset.univ.erase (0 : Fin 3), ‖gershgorinPositiveMatrix 0 k‖) = 2
    rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide, Finset.sum_pair (by decide)]
    change ‖(-1 : ℝ)‖ + ‖(1 : ℝ)‖ = 2
    norm_num [Real.norm_eq_abs]
  · change (∑ k ∈ Finset.univ.erase (1 : Fin 3), ‖gershgorinPositiveMatrix 1 k‖) = 2
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.sum_pair (by decide)]
    change ‖(-1 : ℝ)‖ + ‖(1 : ℝ)‖ = 2
    norm_num [Real.norm_eq_abs]
  · change (∑ k ∈ Finset.univ.erase (2 : Fin 3), ‖gershgorinPositiveMatrix 2 k‖) = 2
    rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide, Finset.sum_pair (by decide)]
    change ‖(1 : ℝ)‖ + ‖(1 : ℝ)‖ = 2
    norm_num [Real.norm_eq_abs]

/-- Math Workspace anchor: h-c49a114d823479c5
The real symmetric example has its entire complex spectrum in the real
interval [1, 7] by Gershgorin, and is positive definite. -/
theorem gershgorin_positive_definite_exercise :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![4, -1, 1; -1, 3, 1; 1, 1, 5]
    let B := A.map Complex.ofReal
    let r (i : Fin 3) : ℝ := ∑ k ∈ Finset.univ.erase i, ‖A i k‖
    let D (i : Fin 3) := closedBall ((A i i : ℝ) : ℂ) (r i)
    let R (i : Fin 3) := Complex.ofReal ⁻¹' D i
    A.IsSymm ∧ (∀ i, r i = 2) ∧
    D 0 = closedBall (4 : ℂ) 2 ∧ D 1 = closedBall (3 : ℂ) 2 ∧ D 2 = closedBall (5 : ℂ) 2 ∧
    R 0 = Icc 2 6 ∧ R 1 = Icc 1 5 ∧ R 2 = Icc 3 7 ∧ (⋃ i, R i) = Icc 1 7 ∧
    spectrum ℂ B ⊆ Complex.ofReal '' Icc (1 : ℝ) 7 ∧ spectrum ℝ A ⊆ Icc (1 : ℝ) 7 ∧ A.PosDef := by
  intro A B r D R
  have hSymm : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hHermitianReal : A.IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hSymm
  have hHermitianComplex : B.IsHermitian := by
    refine hHermitianReal.map Complex.ofReal ?_
    intro t
    simp
  have hRadii (i : Fin 3) : r i = 2 := gershgorinPositiveRadius_eq i
  have hD0 : D 0 = closedBall (4 : ℂ) 2 := by
    change closedBall (4 : ℂ) (r 0) = _
    rw [hRadii]
  have hD1 : D 1 = closedBall (3 : ℂ) 2 := by
    change closedBall (3 : ℂ) (r 1) = _
    rw [hRadii]
  have hD2 : D 2 = closedBall (5 : ℂ) 2 := by
    change closedBall (5 : ℂ) (r 2) = _
    rw [hRadii]
  have hRealSections (i : Fin 3) : R i = Icc (A i i - r i) (A i i + r i) := by
    change Complex.ofReal ⁻¹' closedBall ((A i i : ℝ) : ℂ) (r i) = _
    rw [Complex.isometry_ofReal.preimage_closedBall, Real.closedBall_eq_Icc]
  have hR0 : R 0 = Icc 2 6 := by
    rw [hRealSections, hRadii]
    change Icc ((4 : ℝ) - 2) (4 + 2) = _
    norm_num
  have hR1 : R 1 = Icc 1 5 := by
    rw [hRealSections, hRadii]
    change Icc ((3 : ℝ) - 2) (3 + 2) = _
    norm_num
  have hR2 : R 2 = Icc 3 7 := by
    rw [hRealSections, hRadii]
    change Icc ((5 : ℝ) - 2) (5 + 2) = _
    norm_num
  have hUnion : (⋃ i, R i) = Icc 1 7 := by
    ext t
    constructor
    · intro ht
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ht
      fin_cases i
      · change t ∈ R 0 at hi
        rw [hR0] at hi
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      · change t ∈ R 1 at hi
        rw [hR1] at hi
        exact ⟨hi.1, by linarith [hi.2]⟩
      · change t ∈ R 2 at hi
        rw [hR2] at hi
        exact ⟨by linarith [hi.1], hi.2⟩
    · intro ht
      by_cases h : t ≤ 5
      · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
        rw [hR1]
        exact ⟨ht.1, h⟩
      · refine Set.mem_iUnion.mpr ⟨2, ?_⟩
        rw [hR2]
        exact ⟨by linarith, ht.2⟩
  have hComplexSpectrum : spectrum ℂ B ⊆ Complex.ofReal '' Icc (1 : ℝ) 7 := by
    intro z hz
    obtain ⟨t, _, rfl⟩ := hHermitianComplex.spectrum_eq_image_range ▸ hz
    have hEig : Module.End.HasEigenvalue B.toLin' (t : ℂ) := by
      rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin']
      exact hz
    obtain ⟨i, hi⟩ := eigenvalue_mem_ball hEig
    have hiSection : t ∈ R i := by
      change (t : ℂ) ∈ closedBall ((A i i : ℝ) : ℂ) (r i)
      simpa only [B, r, Matrix.map_apply, Complex.norm_real] using hi
    refine ⟨t, ?_, rfl⟩
    rw [← hUnion]
    exact Set.mem_iUnion.mpr ⟨i, hiSection⟩
  have hRealSpectrum : spectrum ℝ A ⊆ Icc (1 : ℝ) 7 := by
    intro t ht
    have htComplex : (t : ℂ) ∈ spectrum ℂ B := by
      apply Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      change (A.map Complex.ofRealHom).charpoly.IsRoot (Complex.ofRealHom t)
      rw [Matrix.charpoly_map]
      exact (Matrix.mem_spectrum_iff_isRoot_charpoly.mp ht).map
    obtain ⟨x, hx, hxt⟩ := hComplexSpectrum htComplex
    rwa [← Complex.ofReal_injective hxt]
  have hPos : A.PosDef := hHermitianReal.posDef_iff_eigenvalues_pos.mpr fun i =>
    zero_lt_one.trans_le (hRealSpectrum (hHermitianReal.eigenvalues_mem_spectrum_real i)).1
  exact ⟨hSymm, hRadii, hD0, hD1, hD2, hR0, hR1, hR2, hUnion,
    hComplexSpectrum, hRealSpectrum, hPos⟩

end

end MathLibrary.LinearAlgebra
