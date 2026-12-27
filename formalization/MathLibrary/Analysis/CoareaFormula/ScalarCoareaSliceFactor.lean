import MathLibrary.Analysis.Area.LinearHausdorffArea
import MathLibrary.Analysis.CoareaFormula.ScalarHeightCoordinates
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace MathLibrary.Analysis

open Function Matrix
open scoped Gradient Matrix

noncomputable section

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

variable {d : ℕ}

/-- The inverse of the linear height chart when the selected partial is nonzero. -/
def scalar_chart_linear_inverse (i : Fin (d + 1)) (D : Space[d + 1] →L[ℝ] ℝ) :
    Space[d + 1] →L[ℝ] Space[d + 1] :=
  ContinuousLinearMap.id ℝ Space[d + 1] +
    ((D (EuclideanSpace.single i 1))⁻¹ • (EuclideanSpace.proj (𝕜 := ℝ) i - D)).smulRight
      (EuclideanSpace.single i 1)

theorem scalar_chart_linear_inverse_pivot
    (i : Fin (d + 1)) (D : Space[d + 1] →L[ℝ] ℝ) (z : Space[d + 1]) :
    scalar_chart_linear_inverse i D z i =
      z i + (z i - D z) / D (EuclideanSpace.single i 1) := by
  simp [scalar_chart_linear_inverse, div_eq_mul_inv, mul_comm]

theorem scalar_chart_linear_inverse_horizontal
    (i : Fin (d + 1)) (D : Space[d + 1] →L[ℝ] ℝ) (z : Space[d + 1]) (k : Fin d) :
    scalar_chart_linear_inverse i D z (i.succAbove k) = z (i.succAbove k) := by
  simp [scalar_chart_linear_inverse, Fin.succAbove_ne]

theorem scalar_chart_linear_inverse_pair
    (i : Fin (d + 1)) {D : Space[d + 1] →L[ℝ] ℝ}
    (hi : D (EuclideanSpace.single i 1) ≠ 0) :
    LeftInverse (scalar_chart_linear_inverse i D) (scalar_chart_linear i D) ∧
      RightInverse (scalar_chart_linear_inverse i D) (scalar_chart_linear i D) := by
  have hHeight (z : Space[d + 1]) : D (scalar_chart_linear_inverse i D z) = z i := by
    simp only [scalar_chart_linear_inverse, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, map_add, map_smul, smul_eq_mul]
    change D z + ((D (EuclideanSpace.single i 1))⁻¹ * (z i - D z)) *
      D (EuclideanSpace.single i 1) = z i
    field_simp
    ring
  have hRight : RightInverse (scalar_chart_linear_inverse i D)
      (scalar_chart_linear i D) := by
    intro z
    apply PiLp.ext
    intro j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · rw [scalar_chart_linear_apply, scalar_chart_replace_same, hHeight]
    · rw [scalar_chart_linear_apply, scalar_chart_replace_other (Fin.succAbove_ne i k),
        scalar_chart_linear_inverse_horizontal]
  have hInj := scalar_chart_linear_injective i hi
  exact ⟨fun x => hInj (hRight (scalar_chart_linear i D x)), hRight⟩

private def scalar_slice_graph_matrix (i : Fin (d + 1)) (b : Fin d → ℝ) :
    Matrix (Fin (d + 1)) (Fin d) ℝ :=
  Matrix.of fun j k => Fin.insertNth (α := fun _ => ℝ) i
    (b k) (fun l => (1 : Matrix (Fin d) (Fin d) ℝ) l k) j

/-- Insert a row given by the graph slope among the orthonormal horizontal coordinates. -/
def scalar_slice_graph_linear (i : Fin (d + 1)) (b : Fin d → ℝ) :
    Space[d] →L[ℝ] Space[d + 1] :=
  (scalar_slice_graph_matrix i b).toEuclideanLin.toContinuousLinearMap

private theorem scalar_slice_graph_apply_coord (i : Fin (d + 1)) (b : Fin d → ℝ)
    (v : Space[d]) (j : Fin (d + 1)) :
    scalar_slice_graph_linear i b v j =
      (scalar_slice_graph_matrix i b *ᵥ WithLp.ofLp v) j := rfl

theorem scalar_slice_graph_linear_pivot (i : Fin (d + 1)) (b : Fin d → ℝ) (v : Space[d]) :
    scalar_slice_graph_linear i b v i = ∑ k, b k * v k := by
  simp [scalar_slice_graph_apply_coord, Matrix.mulVec, dotProduct, scalar_slice_graph_matrix]

theorem scalar_slice_graph_linear_horizontal (i : Fin (d + 1)) (b : Fin d → ℝ)
    (v : Space[d]) (k : Fin d) : scalar_slice_graph_linear i b v (i.succAbove k) = v k := by
  rw [scalar_slice_graph_apply_coord]
  simp [Matrix.mulVec, dotProduct, scalar_slice_graph_matrix, Matrix.one_apply]

theorem isometry_scalar_slice_graph_zero (i : Fin (d + 1)) :
    Isometry (scalar_slice_graph_linear i (0 : Fin d → ℝ)) := by
  have hNorm (v : Space[d]) : ‖scalar_slice_graph_linear i (0 : Fin d → ℝ) v‖ = ‖v‖ := by
    have hSq : ‖scalar_slice_graph_linear i (0 : Fin d → ℝ) v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove _ i]
      simp [scalar_slice_graph_linear_pivot, scalar_slice_graph_linear_horizontal]
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hSq
  apply Isometry.of_dist_eq
  intro v w
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, hNorm]

/-- The slope of the inverse chart with the height held fixed. -/
def scalar_slice_slope (i : Fin (d + 1)) (D : Space[d + 1] →L[ℝ] ℝ) (k : Fin d) : ℝ :=
  -D (EuclideanSpace.single (i.succAbove k) 1) / D (EuclideanSpace.single i 1)

/-- The differential of the fixed-height graph determined by the derivative
of the height function. -/
def scalar_slice_graph_derivative (i : Fin (d + 1)) (D : Space[d + 1] →L[ℝ] ℝ) :
    Space[d] →L[ℝ] Space[d + 1] :=
  scalar_slice_graph_linear i (scalar_slice_slope i D)

private theorem scalar_form_apply_sum (D : Space[d + 1] →L[ℝ] ℝ) (v : Space[d + 1]) :
    D v = ∑ j, v j * D (EuclideanSpace.single j 1) := by
  have h := congrArg D ((EuclideanSpace.basisFun (Fin (d + 1)) ℝ).sum_repr v)
  simpa only [map_sum, map_smul, smul_eq_mul, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr] using h.symm

theorem scalar_slice_derivative_annihilated
    (i : Fin (d + 1)) {D : Space[d + 1] →L[ℝ] ℝ}
    (hi : D (EuclideanSpace.single i 1) ≠ 0) (v : Space[d]) :
    D (scalar_slice_graph_derivative i D v) = 0 := by
  rw [scalar_form_apply_sum, Fin.sum_univ_succAbove _ i]
  simp only [scalar_slice_graph_derivative, scalar_slice_graph_linear_pivot,
    scalar_slice_graph_linear_horizontal]
  calc
    _ = ∑ k, (scalar_slice_slope i D k * v k * D (EuclideanSpace.single i 1) +
        v k * D (EuclideanSpace.single (i.succAbove k) 1)) := by
      rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      unfold scalar_slice_slope
      field_simp
      ring

/-- With the height held fixed, the inverse of the linear height chart is the
graph map with slope obtained by solving the scalar derivative equation. -/
theorem scalar_slice_graph_derivative_eq_inverse
    (i : Fin (d + 1)) {D : Space[d + 1] →L[ℝ] ℝ}
    (hi : D (EuclideanSpace.single i 1) ≠ 0) (v : Space[d]) :
    scalar_slice_graph_derivative i D v =
      scalar_chart_linear_inverse i D (scalar_slice_graph_linear i (0 : Fin d → ℝ) v) := by
  have hChart : scalar_chart_linear i D (scalar_slice_graph_derivative i D v) =
      scalar_slice_graph_linear i (0 : Fin d → ℝ) v := by
    apply PiLp.ext
    intro j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · rw [scalar_chart_linear_apply, scalar_chart_replace_same,
        scalar_slice_derivative_annihilated i hi, scalar_slice_graph_linear_pivot]
      simp
    · rw [scalar_chart_linear_apply, scalar_chart_replace_other (Fin.succAbove_ne i k),
        scalar_slice_graph_derivative, scalar_slice_graph_linear_horizontal,
        scalar_slice_graph_linear_horizontal]
  calc
    _ = scalar_chart_linear_inverse i D
        (scalar_chart_linear i D (scalar_slice_graph_derivative i D v)) :=
      ((scalar_chart_linear_inverse_pair i hi).1 _).symm
    _ = _ := congrArg (scalar_chart_linear_inverse i D) hChart

/-- A derivative that is a right inverse to the linear height chart restricts
to the same graph derivative along the height-zero directions. -/
theorem scalar_slice_graph_derivative_eq_comp_of_chart_inverse
    (i : Fin (d + 1)) {D : Space[d + 1] →L[ℝ] ℝ} {G : Space[d + 1] →L[ℝ] Space[d + 1]}
    (hi : D (EuclideanSpace.single i 1) ≠ 0)
    (hInverse : (scalar_chart_linear i D).comp G = ContinuousLinearMap.id ℝ Space[d + 1]) :
    scalar_slice_graph_derivative i D = G.comp (scalar_slice_graph_linear i (0 : Fin d → ℝ)) := by
  apply ContinuousLinearMap.ext
  intro v
  let w := scalar_slice_graph_linear i (0 : Fin d → ℝ) v
  have hw : scalar_chart_linear i D (G w) = w :=
    congrArg (fun H : Space[d + 1] →L[ℝ] Space[d + 1] => H w) hInverse
  calc
    _ = scalar_chart_linear_inverse i D w :=
      scalar_slice_graph_derivative_eq_inverse i hi v
    _ = scalar_chart_linear_inverse i D (scalar_chart_linear i D (G w)) :=
      congrArg (scalar_chart_linear_inverse i D) hw.symm
    _ = _ := (scalar_chart_linear_inverse_pair i hi).1 (G w)

private theorem scalar_chart_parameter_eq_linear_add
    (i : Fin (d + 1)) (t : ℝ) (v : Space[d]) :
    scalar_chart_parameter i t v =
      t • EuclideanSpace.single i 1 + scalar_slice_graph_linear i (0 : Fin d → ℝ) v := by
  apply PiLp.ext
  intro j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simp [scalar_slice_graph_linear_pivot]
  · simp [scalar_slice_graph_linear_horizontal, Fin.succAbove_ne]

/-- The fixed-height affine parameter has the isometric linear insertion
as its derivative. -/
theorem hasFDerivAt_scalar_chart_parameter
    (i : Fin (d + 1)) (t : ℝ) (v : Space[d]) :
    HasFDerivAt (scalar_chart_parameter i t) (scalar_slice_graph_linear i (0 : Fin d → ℝ)) v := by
  rw [funext (scalar_chart_parameter_eq_linear_add i t)]
  exact (scalar_slice_graph_linear i (0 : Fin d → ℝ)).hasFDerivAt.const_add _

/-- At a point where an inverse chart has a derivative satisfying the
inverse relation, its actual fixed-height slice has the graph derivative. -/
theorem hasFDerivAt_scalar_inverse_slice
    (i : Fin (d + 1)) (t : ℝ) {g : Space[d + 1] → Space[d + 1]} {v : Space[d]}
    {D : Space[d + 1] →L[ℝ] ℝ} {G : Space[d + 1] →L[ℝ] Space[d + 1]}
    (hi : D (EuclideanSpace.single i 1) ≠ 0)
    (hg : HasFDerivAt g G (scalar_chart_parameter i t v))
    (hInverse : (scalar_chart_linear i D).comp G = ContinuousLinearMap.id ℝ Space[d + 1]) :
    HasFDerivAt (g ∘ scalar_chart_parameter i t) (scalar_slice_graph_derivative i D) v := by
  rw [scalar_slice_graph_derivative_eq_comp_of_chart_inverse i hi hInverse]
  exact hg.comp v (hasFDerivAt_scalar_chart_parameter i t v)

private theorem scalar_slice_graph_matrix_gram (i : Fin (d + 1)) (b : Fin d → ℝ) :
    (scalar_slice_graph_matrix i b).transpose * scalar_slice_graph_matrix i b =
      1 + Matrix.vecMulVec b b := by
  ext k l
  have hSum : (∑ j : Fin d,
      (1 : Matrix (Fin d) (Fin d) ℝ) j k * (1 : Matrix (Fin d) (Fin d) ℝ) j l) =
      (1 : Matrix (Fin d) (Fin d) ℝ) k l := by
    change ((1 : Matrix (Fin d) (Fin d) ℝ).transpose * (1 : Matrix (Fin d) (Fin d) ℝ)) k l = _
    simp
  rw [Matrix.mul_apply, Fin.sum_univ_succAbove _ i]
  simp only [Matrix.transpose_apply, scalar_slice_graph_matrix, Matrix.of_apply,
    Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Matrix.add_apply, Matrix.vecMulVec_apply]
  rw [hSum, add_comm]

/-- The Gram factor of a graph is the square root of one plus the sum
of squares of its slopes, including the zero-dimensional graph. -/
theorem rectangular_gram_jacobian_scalar_slice_graph (i : Fin (d + 1)) (b : Fin d → ℝ) :
    rectangular_gram_jacobian (scalar_slice_graph_linear i b) =
      Real.sqrt (1 + ∑ k, b k ^ 2) := by
  have hMatrix : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
      (scalar_slice_graph_linear i b).toLinearMap = scalar_slice_graph_matrix i b := by
    simp [scalar_slice_graph_linear, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  unfold rectangular_gram_jacobian
  rw [hMatrix]
  change Real.sqrt (((scalar_slice_graph_matrix i b).transpose * scalar_slice_graph_matrix i b).det) = _
  rw [scalar_slice_graph_matrix_gram, Matrix.vecMulVec_eq Unit,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, pow_two]

/-- The Gram factor of a fixed-height slice is the norm of the height
derivative divided by the absolute value of its selected partial. -/
theorem rectangular_gram_jacobian_scalar_slice_derivative
    (i : Fin (d + 1)) {D : Space[d + 1] →L[ℝ] ℝ}
    (hi : D (EuclideanSpace.single i 1) ≠ 0) :
    rectangular_gram_jacobian (scalar_slice_graph_derivative i D) =
      ‖D‖ / |D (EuclideanSpace.single i 1)| := by
  have hNorm : ‖D‖ ^ 2 = D (EuclideanSpace.single i 1) ^ 2 +
      ∑ k : Fin d, D (EuclideanSpace.single (i.succAbove k) 1) ^ 2 := by
    have h := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).norm_dual D
    rw [Fin.sum_univ_succAbove _ i] at h
    simpa only [EuclideanSpace.basisFun_apply] using h
  have hSlope : (∑ k, scalar_slice_slope i D k ^ 2) =
      (∑ k : Fin d, D (EuclideanSpace.single (i.succAbove k) 1) ^ 2) /
        D (EuclideanSpace.single i 1) ^ 2 := by
    rw [Finset.sum_div]
    simp only [scalar_slice_slope, div_pow, neg_sq]
  have hRatio : 1 + (∑ k, scalar_slice_slope i D k ^ 2) =
      (‖D‖ / |D (EuclideanSpace.single i 1)|) ^ 2 := by
    rw [hSlope, div_pow, sq_abs, hNorm]
    field_simp
  rw [scalar_slice_graph_derivative, rectangular_gram_jacobian_scalar_slice_graph, hRatio,
    Real.sqrt_sq (div_nonneg (norm_nonneg _) (abs_nonneg _))]

theorem scalar_derivative_coordinate_eq_gradient
    {m : ℕ} {u : Space[m] → ℝ} {D : Space[m] →L[ℝ] ℝ} {x : Space[m]}
    (hD : HasFDerivAt u D x) (j : Fin m) :
    D (EuclideanSpace.single j 1) = (∇ u x) j := by
  have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
    (x := EuclideanSpace.single j 1) (y := D)
  rw [gradient, hD.fderiv, ← h]
  simpa only [EuclideanSpace.basisFun_apply] using
    EuclideanSpace.inner_basisFun_real (Fin m) ((InnerProductSpace.toDual ℝ Space[m]).symm D) j

/-- The horizontal slope of the fixed-height graph in terms of the
actual gradient of the height function. -/
theorem scalar_slice_slope_eq_gradient
    (i : Fin (d + 1)) {u : Space[d + 1] → ℝ} {D : Space[d + 1] →L[ℝ] ℝ}
    {x : Space[d + 1]} (hD : HasFDerivAt u D x) (k : Fin d) :
    scalar_slice_slope i D k = -(∇ u x) (i.succAbove k) / (∇ u x) i := by
  rw [scalar_slice_slope, scalar_derivative_coordinate_eq_gradient hD,
    scalar_derivative_coordinate_eq_gradient hD]

/-- The algebraic fixed-height factor for an actual Fréchet derivative,
with the selected column represented by its gradient coordinate. -/
theorem rectangular_gram_jacobian_scalar_slice_of_hasFDerivAt
    (i : Fin (d + 1)) {u : Space[d + 1] → ℝ} {D : Space[d + 1] →L[ℝ] ℝ}
    {x : Space[d + 1]} (hD : HasFDerivAt u D x) (hi : (∇ u x) i ≠ 0) :
    rectangular_gram_jacobian (scalar_slice_graph_derivative i D) =
      ‖∇ u x‖ / |(∇ u x) i| := by
  have hNonzero : D (EuclideanSpace.single i 1) ≠ 0 := by
    rwa [scalar_derivative_coordinate_eq_gradient hD]
  have hNorm : ‖∇ u x‖ = ‖D‖ := by
    simp [gradient, hD.fderiv]
  rw [rectangular_gram_jacobian_scalar_slice_derivative i hNonzero,
    scalar_derivative_coordinate_eq_gradient hD, hNorm]

/-- The horizontal gradient coordinates of the selected component of an
actual inverse slice are its computed graph slopes. -/
theorem scalar_inverse_slice_component_gradient
    (i : Fin (d + 1)) (t : ℝ) {g : Space[d + 1] → Space[d + 1]} {v : Space[d]}
    {D : Space[d + 1] →L[ℝ] ℝ} {G : Space[d + 1] →L[ℝ] Space[d + 1]}
    (hi : D (EuclideanSpace.single i 1) ≠ 0)
    (hg : HasFDerivAt g G (scalar_chart_parameter i t v))
    (hInverse : (scalar_chart_linear i D).comp G = ContinuousLinearMap.id ℝ Space[d + 1])
    (k : Fin d) :
    (∇ (fun y => g (scalar_chart_parameter i t y) i) v) k = scalar_slice_slope i D k := by
  have hComp : HasFDerivAt (fun y => g (scalar_chart_parameter i t y) i)
      ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (scalar_slice_graph_derivative i D)) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp v
      (hasFDerivAt_scalar_inverse_slice i t hi hg hInverse)
  rw [← scalar_derivative_coordinate_eq_gradient hComp]
  change scalar_slice_graph_derivative i D (EuclideanSpace.single k 1) i = scalar_slice_slope i D k
  rw [scalar_slice_graph_derivative, scalar_slice_graph_linear_pivot]
  simp

/-- Given the actual derivatives and their inverse relation, both the Gram
factor and the selected inverse component's gradient formula give the same
fixed-height area factor at the corresponding source point. -/
theorem scalar_inverse_slice_factors
    (i : Fin (d + 1)) (t : ℝ) {u : Space[d + 1] → ℝ}
    {g : Space[d + 1] → Space[d + 1]} {v : Space[d]}
    {D : Space[d + 1] →L[ℝ] ℝ} {G : Space[d + 1] →L[ℝ] Space[d + 1]}
    (hu : HasFDerivAt u D (g (scalar_chart_parameter i t v)))
    (hi : (∇ u (g (scalar_chart_parameter i t v))) i ≠ 0)
    (hg : HasFDerivAt g G (scalar_chart_parameter i t v))
    (hInverse : (scalar_chart_linear i D).comp G = ContinuousLinearMap.id ℝ Space[d + 1]) :
    rectangular_gram_jacobian (fderiv ℝ (g ∘ scalar_chart_parameter i t) v) =
      ‖∇ u (g (scalar_chart_parameter i t v))‖ / |(∇ u (g (scalar_chart_parameter i t v))) i| ∧
    Real.sqrt (1 + ‖∇ (fun y => g (scalar_chart_parameter i t y) i) v‖ ^ 2) =
      ‖∇ u (g (scalar_chart_parameter i t v))‖ / |(∇ u (g (scalar_chart_parameter i t v))) i| := by
  have hNonzero : D (EuclideanSpace.single i 1) ≠ 0 := by
    rwa [scalar_derivative_coordinate_eq_gradient hu]
  have hFactor := rectangular_gram_jacobian_scalar_slice_of_hasFDerivAt i hu hi
  constructor
  · rw [(hasFDerivAt_scalar_inverse_slice i t hNonzero hg hInverse).fderiv]
    exact hFactor
  · rw [EuclideanSpace.real_norm_sq_eq]
    simp_rw [scalar_inverse_slice_component_gradient i t hNonzero hg hInverse]
    rw [← rectangular_gram_jacobian_scalar_slice_graph i (scalar_slice_slope i D)]
    exact hFactor

end

end MathLibrary.Analysis
