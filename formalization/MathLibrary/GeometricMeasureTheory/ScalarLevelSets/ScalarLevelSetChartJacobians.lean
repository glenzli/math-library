import MathLibrary.GeometricMeasureTheory.ScalarLevelSets.ScalarLevelSetCharts
import MathLibrary.Analysis.CoareaFormula.ScalarChartJacobianChange
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

open Filter Function MeasureTheory Set
open scoped Gradient Topology

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

namespace ScalarLevelSetChart

variable {m : ℕ} {u : 𝔼[m + 1] → ℝ} {U : Set 𝔼[m + 1]} (C : ScalarLevelSetChart u U)

private theorem scalar_hasFDerivAt_source {x : 𝔼[m + 1]} (hx : x ∈ C.chart.source) :
    HasFDerivAt u (fderiv ℝ u x) x :=
  ((C.scalar_smooth.contDiffAt (C.chart.open_source.mem_nhds hx)).differentiableAt
    (by norm_num)).hasFDerivAt

private theorem inverse_hasFDerivAt_target {z : 𝔼[m + 1]} (hz : z ∈ C.chart.target) :
    HasFDerivAt C.chart.symm (fderiv ℝ C.chart.symm z) z :=
  ((C.inverse_smooth.contDiffAt (C.chart.open_target.mem_nhds hz)).differentiableAt
    (by norm_num)).hasFDerivAt

/-- The forward chart determinant is the actual selected partial derivative.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem det_fderiv_forward {x : 𝔼[m + 1]} (hx : x ∈ C.chart.source) :
    (fderiv ℝ C.chart x).det = (∇ u x) C.pivot := by
  rw [C.forward_eq, fderiv_scalar_chart_replace C.pivot
    (C.scalar_hasFDerivAt_source hx).differentiableAt, det_scalar_chart_linear]
  exact scalar_derivative_coordinate_eq_gradient (C.scalar_hasFDerivAt_source hx) C.pivot

/-- The genuine inverse derivative is a right inverse to the genuine linear
coordinate replacement at every point of the open chart target.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem scalar_chart_linear_comp_fderiv_inverse {z : 𝔼[m + 1]} (hz : z ∈ C.chart.target) :
    (scalar_chart_linear C.pivot (fderiv ℝ u (C.chart.symm z))).comp
      (fderiv ℝ C.chart.symm z) = ContinuousLinearMap.id ℝ 𝔼[m + 1] := by
  have hf := has_fderiv_at_scalar_chart_replace C.pivot
    (C.scalar_hasFDerivAt_source (C.chart.map_target hz))
  have hComp := hf.comp z (C.inverse_hasFDerivAt_target hz)
  have hId : (scalar_chart_replace C.pivot u ∘ C.chart.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [C.chart.open_target.mem_nhds hz] with w hw
    rw [Function.comp_apply, ← C.forward_eq]
    exact C.chart.right_inv hw
  exact hComp.unique ((hasFDerivAt_id z).congr_of_eventuallyEq hId)

private theorem fderiv_inverse_eq_linear_inverse {z : 𝔼[m + 1]} (hz : z ∈ C.chart.target) :
    fderiv ℝ C.chart.symm z = scalar_chart_linear_inverse C.pivot (fderiv ℝ u (C.chart.symm z)) := by
  let D := fderiv ℝ u (C.chart.symm z)
  have hne : D (EuclideanSpace.single C.pivot 1) ≠ 0 := by
    rw [scalar_derivative_coordinate_eq_gradient (C.scalar_hasFDerivAt_source (C.chart.map_target hz))]
    exact C.pivot_nonzero _ (C.chart.map_target hz)
  have hLeft := (scalar_chart_linear_inverse_pair C.pivot hne).1
  apply ContinuousLinearMap.ext
  intro v
  have h := congrArg (fun L : 𝔼[m + 1] →L[ℝ] 𝔼[m + 1] => L v)
    (C.scalar_chart_linear_comp_fderiv_inverse hz)
  calc
    _ = scalar_chart_linear_inverse C.pivot D
        (scalar_chart_linear C.pivot D (fderiv ℝ C.chart.symm z v)) := (hLeft _).symm
    _ = _ := congrArg (scalar_chart_linear_inverse C.pivot D) h

/-- The determinant of the inverse in Euclidean chart coordinates is the
reciprocal of the selected partial derivative.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem det_fderiv_inverse {z : 𝔼[m + 1]} (hz : z ∈ C.chart.target) :
    (fderiv ℝ C.chart.symm z).det = 1 / (∇ u (C.chart.symm z)) C.pivot := by
  have hdet := congrArg (fun A : 𝔼[m + 1] →L[ℝ] 𝔼[m + 1] => A.det)
    (C.scalar_chart_linear_comp_fderiv_inverse hz)
  change LinearMap.det ((scalar_chart_linear C.pivot (fderiv ℝ u (C.chart.symm z))).toLinearMap.comp
    (fderiv ℝ C.chart.symm z).toLinearMap) = LinearMap.det (LinearMap.id : 𝔼[m + 1] →ₗ[ℝ] 𝔼[m + 1]) at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  change (scalar_chart_linear C.pivot (fderiv ℝ u (C.chart.symm z))).det *
    (fderiv ℝ C.chart.symm z).det = 1 at hdet
  rw [det_scalar_chart_linear,
    scalar_derivative_coordinate_eq_gradient (C.scalar_hasFDerivAt_source (C.chart.map_target hz))] at hdet
  exact (eq_div_iff (C.pivot_nonzero _ (C.chart.map_target hz))).2 (by simpa only [mul_comm] using hdet)

private theorem hasDerivAt_level_parameter (i : Fin (m + 1)) (y : 𝔼[m]) (t : ℝ) :
    HasDerivAt (fun s => scalar_chart_parameter i s y) (EuclideanSpace.single i 1) t := by
  have h (s : ℝ) : scalar_chart_parameter i s y =
      scalar_chart_parameter i 0 y + s • EuclideanSpace.single i 1 := by
    apply PiLp.ext
    intro j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · simp
    · simp [Fin.succAbove_ne]
  rw [funext h]
  simpa only [one_smul] using (hasDerivAt_id' (x := t)).smul_const
    (EuclideanSpace.single i (1 : ℝ)) |>.const_add (scalar_chart_parameter i 0 y)

/-- Differentiating the actual height component of the inverse in its height
variable gives the reciprocal selected partial derivative.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem deriv_height {y : 𝔼[m]} {t : ℝ} (hy : y ∈ C.sliceDomain t) :
    deriv (C.height y) t = 1 / (∇ u (C.productChart.symm (y, t))) C.pivot := by
  let z := scalar_chart_parameter C.pivot t y
  have hz : z ∈ C.chart.target := (C.mem_productChart_target_iff y t).mp hy
  let D := fderiv ℝ u (C.chart.symm z)
  have hEq : D (EuclideanSpace.single C.pivot 1) = (∇ u (C.chart.symm z)) C.pivot :=
    scalar_derivative_coordinate_eq_gradient (C.scalar_hasFDerivAt_source (C.chart.map_target hz)) _
  have hne : D (EuclideanSpace.single C.pivot 1) ≠ 0 :=
    fun h => C.pivot_nonzero _ (C.chart.map_target hz) (hEq.symm.trans h)
  have hD := (EuclideanSpace.proj (𝕜 := ℝ) C.pivot).hasFDerivAt.comp_hasDerivAt t
    ((C.inverse_hasFDerivAt_target hz).comp_hasDerivAt t (hasDerivAt_level_parameter C.pivot y t))
  change HasDerivAt (C.height y) (fderiv ℝ C.chart.symm z (EuclideanSpace.single C.pivot 1) C.pivot) t at hD
  rw [hD.deriv, C.fderiv_inverse_eq_linear_inverse hz, scalar_chart_linear_inverse_pivot,
    C.productChart_symm_apply]
  change EuclideanSpace.single C.pivot (1 : ℝ) C.pivot +
    (EuclideanSpace.single C.pivot (1 : ℝ) C.pivot - D (EuclideanSpace.single C.pivot 1)) /
      D (EuclideanSpace.single C.pivot 1) = 1 / (∇ u (C.chart.symm z)) C.pivot
  rw [← hEq]
  have hSingle : EuclideanSpace.single C.pivot (1 : ℝ) C.pivot = 1 := by simp
  rw [hSingle]
  field_simp [hne]
  ring

/-- The gradient of the actual fixed-height graph has the horizontal
implicit differentiation formula in every retained coordinate.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem gradient_height {y : 𝔼[m]} {t : ℝ} (hy : y ∈ C.sliceDomain t) (k : Fin m) :
    (∇ (fun v => C.height v t) y) k =
      -(∇ u (C.productChart.symm (y, t))) (C.pivot.succAbove k) /
        (∇ u (C.productChart.symm (y, t))) C.pivot := by
  let z := scalar_chart_parameter C.pivot t y
  have hz : z ∈ C.chart.target := (C.mem_productChart_target_iff y t).mp hy
  have hu := C.scalar_hasFDerivAt_source (C.chart.map_target hz)
  have hne : fderiv ℝ u (C.chart.symm z) (EuclideanSpace.single C.pivot 1) ≠ 0 := by
    rw [scalar_derivative_coordinate_eq_gradient hu]
    exact C.pivot_nonzero _ (C.chart.map_target hz)
  exact (scalar_inverse_slice_component_gradient C.pivot t hne (C.inverse_hasFDerivAt_target hz)
    (C.scalar_chart_linear_comp_fderiv_inverse hz) k).trans (scalar_slice_slope_eq_gradient C.pivot hu k)

private theorem productCoordinate_fderiv_det_eq_inverse_det (y : 𝔼[m]) (t : ℝ)
    (hy : y ∈ C.sliceDomain t) :
    (fderiv ℝ (fun p : 𝔼[m] × ℝ => (p.1, C.height p.1 p.2)) (y, t)).det =
      (fderiv ℝ C.chart.symm (scalar_chart_parameter C.pivot t y)).det := by
  let e := scalarLevelCoordinates C.pivot
  let p := (y, t)
  let z := scalar_chart_parameter C.pivot t y
  let G := fderiv ℝ C.chart.symm z
  have hz : z ∈ C.chart.target := (C.mem_productChart_target_iff y t).mp hy
  have hInverse : HasFDerivAt C.chart.symm G (e.symm p) := C.inverse_hasFDerivAt_target hz
  have hComp := e.toContinuousLinearMap.hasFDerivAt.comp p
    (hInverse.comp p e.symm.toContinuousLinearMap.hasFDerivAt)
  have heq : (fun q : 𝔼[m] × ℝ => (q.1, C.height q.1 q.2)) =ᶠ[𝓝 p] e ∘ C.chart.symm ∘ e.symm := by
    filter_upwards [C.productChart.open_target.mem_nhds hy] with q hq
    obtain ⟨v, r⟩ := q
    have hG := (C.productChart_inverse_graph hq).1
    change (v, C.height v r) = e (C.productChart.symm (v, r))
    rw [hG]
    exact (e.apply_symm_apply (v, C.height v r)).symm
  rw [(hComp.congr_of_eventuallyEq heq).fderiv]
  exact LinearMap.det_conj G.toLinearMap e.toLinearEquiv

/-- The absolute determinant of the genuine product-coordinate inverse
`(y,t) ↦ (y, φ(y,t))` is the reciprocal absolute selected partial.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem productInverse_abs_det {y : 𝔼[m]} {t : ℝ} (hy : y ∈ C.sliceDomain t) :
    |(fderiv ℝ (fun p : 𝔼[m] × ℝ => (p.1, C.height p.1 p.2)) (y, t)).det| =
      1 / |(∇ u (C.productChart.symm (y, t))) C.pivot| := by
  have hz := (C.mem_productChart_target_iff y t).mp hy
  rw [C.productCoordinate_fderiv_det_eq_inverse_det y t hy, C.det_fderiv_inverse hz,
    C.productChart_symm_apply, abs_div, abs_one]

/-- The actual level slice has both the graph-area factor and its equivalent
horizontal-gradient expression from (9.1).

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem slice_area_factors {y : 𝔼[m]} {t : ℝ} (hy : y ∈ C.sliceDomain t) :
    rectangular_gram_jacobian (fderiv ℝ (fun v => C.productChart.symm (v, t)) y) =
      ‖∇ u (C.productChart.symm (y, t))‖ / |(∇ u (C.productChart.symm (y, t))) C.pivot| ∧
    Real.sqrt (1 + ‖∇ (fun v => C.height v t) y‖ ^ 2) =
      ‖∇ u (C.productChart.symm (y, t))‖ / |(∇ u (C.productChart.symm (y, t))) C.pivot| := by
  let z := scalar_chart_parameter C.pivot t y
  have hz : z ∈ C.chart.target := (C.mem_productChart_target_iff y t).mp hy
  exact scalar_inverse_slice_factors C.pivot t (C.scalar_hasFDerivAt_source (C.chart.map_target hz))
    (C.pivot_nonzero _ (C.chart.map_target hz)) (C.inverse_hasFDerivAt_target hz)
    (C.scalar_chart_linear_comp_fderiv_inverse hz)

/-- Multiplying the volume Jacobian by the ambient gradient norm gives
the fixed-height area factor on that same chart.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem productInverse_gradient_mul_abs_det {y : 𝔼[m]} {t : ℝ} (hy : y ∈ C.sliceDomain t) :
    ‖∇ u (C.productChart.symm (y, t))‖ *
      |(fderiv ℝ (fun p : 𝔼[m] × ℝ => (p.1, C.height p.1 p.2)) (y, t)).det| =
      Real.sqrt (1 + ‖∇ (fun v => C.height v t) y‖ ^ 2) := by
  rw [C.productInverse_abs_det hy, (C.slice_area_factors hy).2, one_div, div_eq_mul_inv]

end ScalarLevelSetChart

end MathLibrary.GeometricMeasureTheory
