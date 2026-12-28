import MathLibrary.LinearAlgebra.BrauerOvalRootCount
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

set_option autoImplicit false
set_option warningAsError true

namespace MathLibrary.LinearAlgebra

open Classical Matrix Metric Polynomial Set
open scoped BigOperators

noncomputable section

private def boundaryMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 3, 4]

private def boundaryRadius (i : Fin 2) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, ‖boundaryMatrix i k‖

private def boundaryDistance (z : ℂ) : ℝ := ‖z - 1‖ * ‖z - 4‖

private def boundaryLower : ℝ := (5 - Real.sqrt 33) / 2

private def boundaryUpper : ℝ := (5 + Real.sqrt 33) / 2

private theorem boundaryRadius_zero : boundaryRadius 0 = 2 := by
  unfold boundaryRadius
  rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
  change ‖(2 : ℂ)‖ = 2
  norm_num

private theorem boundaryRadius_one : boundaryRadius 1 = 3 := by
  unfold boundaryRadius
  rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
  change ‖(3 : ℂ)‖ = 3
  norm_num

private theorem boundaryCassini_eq :
    brauer_cassini_union boundaryMatrix = {z | boundaryDistance z ≤ 6} := by
  ext z
  change (∃ i j : Fin 2, i < j ∧
    ‖z - boundaryMatrix i i‖ * ‖z - boundaryMatrix j j‖ ≤
      boundaryRadius i * boundaryRadius j) ↔ _
  constructor
  · rintro ⟨i, j, hij, hz⟩
    fin_cases i <;> fin_cases j <;> norm_num [boundaryRadius_zero, boundaryRadius_one,
      boundaryMatrix, boundaryDistance] at *
    exact hz
  · intro hz
    refine ⟨0, 1, by decide, ?_⟩
    norm_num [boundaryRadius_zero, boundaryRadius_one, boundaryMatrix, boundaryDistance] at hz ⊢
    exact hz

private theorem boundaryCharpoly : boundaryMatrix.charpoly = X ^ 2 - 5 * X - 2 := by
  have hTrace : boundaryMatrix.trace = 5 := by norm_num [boundaryMatrix, Matrix.trace_fin_two]
  have hDet : boundaryMatrix.det = -2 := by norm_num [boundaryMatrix, Matrix.det_fin_two]
  rw [Matrix.charpoly_fin_two, hTrace, hDet]
  simp [Polynomial.C_ofNat, sub_eq_add_neg]

private theorem boundaryPosition : boundaryLower < 1 ∧ 4 < boundaryUpper := by
  have hsqrt : (3 : ℝ) < Real.sqrt 33 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold boundaryLower boundaryUpper
  constructor <;> linarith

private theorem boundaryRoots :
    boundaryMatrix.charpoly.roots = {((boundaryLower : ℝ) : ℂ)} + {((boundaryUpper : ℝ) : ℂ)} := by
  have hSumR : boundaryLower + boundaryUpper = 5 := by
    unfold boundaryLower boundaryUpper
    ring
  have hProdR : boundaryLower * boundaryUpper = -2 := by
    unfold boundaryLower boundaryUpper
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)]
  have hSum : (boundaryLower : ℂ) + (boundaryUpper : ℂ) = 5 := by exact_mod_cast hSumR
  have hProd : (boundaryLower : ℂ) * (boundaryUpper : ℂ) = -2 := by exact_mod_cast hProdR
  have hFactor : boundaryMatrix.charpoly =
      (X - C (boundaryLower : ℂ)) * (X - C (boundaryUpper : ℂ)) := by
    rw [boundaryCharpoly]
    apply Polynomial.funext
    intro z
    simp
    linear_combination z * hSum - hProd
  rw [hFactor, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C]

private theorem boundaryDistance_real {t : ℝ} (ht : t ≤ 1 ∨ 4 ≤ t) :
    boundaryDistance (t : ℂ) = (t - 1) * (t - 4) := by
  have hOne : ‖(t : ℂ) - 1‖ = |t - 1| := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one, Real.norm_eq_abs] using
      (Complex.norm_real (t - 1))
  have hFour : ‖(t : ℂ) - 4‖ = |t - 4| := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_ofNat, Real.norm_eq_abs] using
      (Complex.norm_real (t - 4))
  unfold boundaryDistance
  rw [hOne, hFour]
  rcases ht with h | h
  · rw [abs_of_nonpos (by linarith : t - 1 ≤ 0), abs_of_nonpos (by linarith : t - 4 ≤ 0)]
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ t - 1), abs_of_nonneg (by linarith : 0 ≤ t - 4)]

private theorem boundaryDistance_eq :
    boundaryDistance (boundaryLower : ℂ) = 6 ∧ boundaryDistance (boundaryUpper : ℂ) = 6 := by
  constructor
  · rw [boundaryDistance_real (Or.inl boundaryPosition.1.le)]
    unfold boundaryLower
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)]
  · rw [boundaryDistance_real (Or.inr boundaryPosition.2.le)]
    unfold boundaryUpper
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 33 by norm_num)]

private theorem boundaryDistance_left {x y : ℝ} (hxy : x < y) (hy : y ≤ 1) :
    boundaryDistance (y : ℂ) < boundaryDistance (x : ℂ) := by
  rw [boundaryDistance_real (Or.inl hy), boundaryDistance_real (Or.inl (hxy.le.trans hy))]
  have hPos : 0 < (y - x) * (5 - x - y) := mul_pos (by linarith) (by linarith)
  nlinarith only [hPos]

private theorem boundaryDistance_right {x y : ℝ} (hxy : x < y) (hx : 4 ≤ x) :
    boundaryDistance (x : ℂ) < boundaryDistance (y : ℂ) := by
  rw [boundaryDistance_real (Or.inr hx), boundaryDistance_real (Or.inr (hx.trans hxy.le))]
  have hPos : 0 < (y - x) * (x + y - 5) := mul_pos (by linarith) (by linarith)
  nlinarith only [hPos]

private theorem boundaryDistance_nearby {x : ℝ} (hx : x < 1 ∨ 4 < x)
    (hEq : boundaryDistance (x : ℂ) = 6) {ε : ℝ} (hε : 0 < ε) :
    (∃ z : ℂ, dist z (x : ℂ) < ε ∧ boundaryDistance z < 6) ∧
      (∃ z : ℂ, dist z (x : ℂ) < ε ∧ 6 < boundaryDistance z) := by
  have hNear {d : ℝ} (hd : 0 < d) (hdε : d < ε) :
      dist ((x + d : ℝ) : ℂ) (x : ℂ) < ε ∧ dist ((x - d : ℝ) : ℂ) (x : ℂ) < ε := by
    constructor
    · rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, show x + d - x = d by ring, abs_of_pos hd]
      exact hdε
    · rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, show x - d - x = -d by ring,
        abs_neg, abs_of_pos hd]
      exact hdε
  rcases hx with hx | hx
  · let d := min (ε / 2) ((1 - x) / 2)
    have hd : 0 < d := lt_min (by linarith) (by linarith)
    have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
    have hdGap : d ≤ (1 - x) / 2 := min_le_right _ _
    have hNearBoth := hNear hd hdε
    exact ⟨⟨((x + d : ℝ) : ℂ), hNearBoth.1,
      (boundaryDistance_left (by linarith : x < x + d) (by linarith)).trans_eq hEq⟩,
      ⟨((x - d : ℝ) : ℂ), hNearBoth.2,
        hEq.symm.trans_lt (boundaryDistance_left (by linarith : x - d < x) hx.le)⟩⟩
  · let d := min (ε / 2) ((x - 4) / 2)
    have hd : 0 < d := lt_min (by linarith) (by linarith)
    have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
    have hdGap : d ≤ (x - 4) / 2 := min_le_right _ _
    have hNearBoth := hNear hd hdε
    exact ⟨⟨((x - d : ℝ) : ℂ), hNearBoth.2,
      (boundaryDistance_right (by linarith : x - d < x) (by linarith)).trans_eq hEq⟩,
      ⟨((x + d : ℝ) : ℂ), hNearBoth.1,
        hEq.symm.trans_lt (boundaryDistance_right (by linarith : x < x + d) hx.le)⟩⟩

private theorem boundary_mem_frontier {x : ℝ} (hx : x < 1 ∨ 4 < x)
    (hEq : boundaryDistance (x : ℂ) = 6) :
    (x : ℂ) ∈ frontier (brauer_cassini_union boundaryMatrix) := by
  rw [boundaryCassini_eq, frontier_eq_closure_inter_closure]
  constructor
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨z, hNear, hIn⟩ := (boundaryDistance_nearby hx hEq hε).1
    exact ⟨z, hIn.le, by rwa [dist_comm]⟩
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨z, hNear, hOut⟩ := (boundaryDistance_nearby hx hEq hε).2
    exact ⟨z, not_le.mpr hOut, by rwa [dist_comm]⟩

/-- Math Workspace anchor: h-ed45903a2622aca1
For the concrete matrix, the exact two distinct roots of the characteristic
polynomial both lie on the actual frontier of its Cassini oval. -/
theorem brauer_oval_boundary_exercise :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 3, 4]
    let radius (i : Fin 2) := ∑ k ∈ Finset.univ.erase i, ‖A i k‖
    let lo : ℝ := (5 - Real.sqrt 33) / 2
    let hi : ℝ := (5 + Real.sqrt 33) / 2
    let P (z : ℂ) := ‖z - 1‖ * ‖z - 4‖
    let K := brauer_cassini_union A
    A.charpoly = (X - 1) * (X - 4) - 6 ∧ A.charpoly = X ^ 2 - 5 * X - 2 ∧
    A.charpoly.roots = {((lo : ℝ) : ℂ)} + {((hi : ℝ) : ℂ)} ∧
    lo < 1 ∧ 4 < hi ∧ lo < hi ∧ radius 0 = 2 ∧ radius 1 = 3 ∧
    K = {z | P z ≤ 6} ∧ P (lo : ℂ) = 6 ∧ P (hi : ℂ) = 6 ∧
    (lo : ℂ) ∈ frontier K ∧ (hi : ℂ) ∈ frontier K := by
  intro A radius lo hi P K
  have hOrdered : boundaryLower < boundaryUpper :=
    boundaryPosition.1.trans ((show (1 : ℝ) < 4 by norm_num).trans boundaryPosition.2)
  exact ⟨boundaryCharpoly.trans (by ring), boundaryCharpoly, boundaryRoots, boundaryPosition.1,
    boundaryPosition.2, hOrdered,
    boundaryRadius_zero, boundaryRadius_one, boundaryCassini_eq, boundaryDistance_eq.1,
    boundaryDistance_eq.2, boundary_mem_frontier (Or.inl boundaryPosition.1) boundaryDistance_eq.1,
    boundary_mem_frontier (Or.inr boundaryPosition.2) boundaryDistance_eq.2⟩

end

end MathLibrary.LinearAlgebra
