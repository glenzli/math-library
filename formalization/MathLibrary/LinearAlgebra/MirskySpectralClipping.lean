import MathLibrary.LinearAlgebra.FixedSingularSpectrumOptimization
import Mathlib.Order.Interval.Set.ProjIcc

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Module InnerProductSpace
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Frobenius

variable {m n : ℕ}

/-- The squared differences of the ordered singular values are bounded by the squared Frobenius distance.
Math Workspace anchor: h-93af3a6680e1c6f9 -/
theorem mirsky_frobenius (A B : Matrix (Fin m) (Fin n) ℂ) :
    (∑ i : Fin (min m n),
        (A.toEuclideanLin.singularValues i - B.toEuclideanLin.singularValues i) ^ 2)
      ≤ ‖A - B‖ ^ 2 := by
  have hTrace := (Complex.re_le_norm (Aᴴ * B).trace).trans (von_neumann_trace_inequality A B)
  rw [frobenius_distance_sq_eq_singular_sums]
  calc
    _ = ∑ i : Fin (min m n), (A.toEuclideanLin.singularValues i ^ 2 +
        B.toEuclideanLin.singularValues i ^ 2 -
          2 * (A.toEuclideanLin.singularValues i * B.toEuclideanLin.singularValues i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    _ = (∑ i : Fin (min m n), A.toEuclideanLin.singularValues i ^ 2) +
        (∑ i : Fin (min m n), B.toEuclideanLin.singularValues i ^ 2) -
        2 * (∑ i : Fin (min m n), A.toEuclideanLin.singularValues i *
          B.toEuclideanLin.singularValues i) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith only [hTrace]

/-- Rectangular matrices with every intrinsic singular value in the specified interval.
Math Workspace anchor: h-484ab51467e263d3 -/
def matrices_with_singular_interval (lower upper : ℝ) : Set (Matrix (Fin m) (Fin n) ℂ) :=
  {B | ∀ i : Fin (min m n), B.toEuclideanLin.singularValues i ∈ Set.Icc lower upper}

/-- Project the ordered singular values onto the interval by clipping at its endpoints.
Math Workspace anchor: h-484ab51467e263d3 -/
noncomputable def clipped_singular_values (A : Matrix (Fin m) (Fin n) ℂ)
    (lower upper : ℝ) (i : Fin (min m n)) : ℝ :=
  min upper (max lower (A.toEuclideanLin.singularValues i))

private theorem clipped_values_eq_projection (A : Matrix (Fin m) (Fin n) ℂ)
    {lower upper : ℝ} (hBounds : lower ≤ upper) (i : Fin (min m n)) :
    clipped_singular_values A lower upper i =
      (Set.projIcc lower upper hBounds (A.toEuclideanLin.singularValues i) : ℝ) := by
  rw [clipped_singular_values, Set.coe_projIcc, max_min_distrib_left, max_eq_right hBounds]

private theorem clipped_values_spec (A : Matrix (Fin m) (Fin n) ℂ)
    {lower upper : ℝ} (hBounds : lower ≤ upper) :
    Antitone (clipped_singular_values A lower upper) ∧
      ∀ i, clipped_singular_values A lower upper i ∈ Set.Icc lower upper := by
  constructor
  · intro i j h
    exact min_le_min_left upper (max_le_max_left lower
      (A.toEuclideanLin.singularValues_antitone (show i.val ≤ j.val from h)))
  · intro i
    rw [clipped_values_eq_projection A hBounds i]
    exact (Set.projIcc lower upper hBounds _).prop

private theorem interval_projection_sq_le {lower upper s y : ℝ} (hBounds : lower ≤ upper)
    (hy : y ∈ Set.Icc lower upper) :
    (s - (Set.projIcc lower upper hBounds s : ℝ)) ^ 2 ≤ (s - y) ^ 2 := by
  rcases le_or_gt s lower with hLow | hLow
  · rw [Set.projIcc_of_le_left hBounds hLow]
    change (s - lower) ^ 2 ≤ (s - y) ^ 2
    calc
      (s - lower) ^ 2 = (lower - s) ^ 2 := by ring
      _ ≤ (y - s) ^ 2 := (sq_le_sq₀ (sub_nonneg.mpr hLow)
        (sub_nonneg.mpr (hLow.trans hy.1))).mpr (sub_le_sub_right hy.1 s)
      _ = (s - y) ^ 2 := by ring
  · rcases le_or_gt upper s with hHigh | hHigh
    · rw [Set.projIcc_of_right_le hBounds hHigh]
      exact (sq_le_sq₀ (sub_nonneg.mpr hHigh)
        (sub_nonneg.mpr (hy.2.trans hHigh))).mpr (sub_le_sub_left hy.2 s)
    · rw [Set.projIcc_of_mem hBounds ⟨hLow.le, hHigh.le⟩]
      change (s - s) ^ 2 ≤ (s - y) ^ 2
      rw [sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _

private theorem clipping_error_lb (A : Matrix (Fin m) (Fin n) ℂ)
    {lower upper : ℝ} (hBounds : lower ≤ upper)
    {B : Matrix (Fin m) (Fin n) ℂ} (hB : B ∈ matrices_with_singular_interval lower upper) :
    (∑ i : Fin (min m n),
      (A.toEuclideanLin.singularValues i - clipped_singular_values A lower upper i) ^ 2)
      ≤ ‖A - B‖ ^ 2 := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (mirsky_frobenius A B)
  rw [clipped_values_eq_projection A hBounds i]
  exact interval_projection_sq_le hBounds (hB i)

/-- Clipping within a chosen thin singular frame produces the clipped spectrum and attains the Frobenius optimum.
Math Workspace anchor: h-484ab51467e263d3 -/
theorem spectral_clipping_in_singular_frame {A : Matrix (Fin m) (Fin n) ℂ}
    {lower upper : ℝ} (hlow : 0 ≤ lower) (hBounds : lower ≤ upper)
    {u : Fin (min m n) → EuclideanSpace ℂ (Fin m)}
    {v : Fin (min m n) → EuclideanSpace ℂ (Fin n)}
    (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v)
    (hA : A = ∑ i : Fin (min m n), (A.toEuclideanLin.singularValues i : ℂ) •
      Matrix.vecMulVec (u i : Fin m → ℂ) (star (v i : Fin n → ℂ))) :
    let B₀ := ∑ i : Fin (min m n), (clipped_singular_values A lower upper i : ℂ) •
      Matrix.vecMulVec (u i : Fin m → ℂ) (star (v i : Fin n → ℂ))
    B₀ ∈ matrices_with_singular_interval lower upper ∧
      B₀ ∈ matrices_with_singular_values (clipped_singular_values A lower upper) ∧
      ‖A - B₀‖ ^ 2 = (∑ i : Fin (min m n),
        (A.toEuclideanLin.singularValues i - clipped_singular_values A lower upper i) ^ 2) ∧
      ∀ B ∈ matrices_with_singular_interval lower upper, ‖A - B₀‖ ^ 2 ≤ ‖A - B‖ ^ 2 := by
  obtain ⟨hc, hIn⟩ := clipped_values_spec A hBounds
  obtain ⟨hB, _, hDist⟩ :=
    fixed_singular_spectrum_alignment hc (fun i => hlow.trans (hIn i).1) hu hv hA
  refine ⟨fun i => ?_, hB, hDist, fun B hFeasible => ?_⟩
  · rw [hB i]
    exact hIn i
  · rw [hDist]
    exact clipping_error_lb A hBounds hFeasible

/-- The least squared Frobenius distance to the spectral interval is attained at the scalar clipping error.
Math Workspace anchor: h-484ab51467e263d3 -/
theorem spectral_clipping_frobenius_optimum (A : Matrix (Fin m) (Fin n) ℂ)
    {lower upper : ℝ} (hlow : 0 ≤ lower) (hBounds : lower ≤ upper) :
    IsLeast ((fun B => ‖A - B‖ ^ 2) '' matrices_with_singular_interval lower upper)
      (∑ i : Fin (min m n),
        (A.toEuclideanLin.singularValues i - clipped_singular_values A lower upper i) ^ 2) := by
  obtain ⟨hc, hIn⟩ := clipped_values_spec A hBounds
  obtain ⟨_, hLeast⟩ := fixed_singular_spectrum_optima A hc (fun i => hlow.trans (hIn i).1)
  obtain ⟨B, hB, hDist⟩ := hLeast.1
  refine ⟨⟨B, fun i => ?_, hDist⟩, ?_⟩
  · rw [hB i]
    exact hIn i
  · rintro _ ⟨C, hC, rfl⟩
    exact clipping_error_lb A hBounds hC

end MathLibrary.LinearAlgebra
