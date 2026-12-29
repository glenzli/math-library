import MathLibrary.Analysis.CoareaFormula.ScalarCoareaSliceFactor
import MathLibrary.Analysis.SmoothSard.SardEuclideanCoordinateTransport
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

open Filter Function MeasureTheory Set
open scoped ContDiff ENat Gradient Topology

namespace MathLibrary.GeometricMeasureTheory

open MathLibrary.Analysis

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

/-- A differentiable scalar level chart on an actual open neighborhood of a
noncritical parameter point. The height replaces the selected coordinate.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
structure ScalarLevelSetChart {m : ℕ} (u : 𝔼[m + 1] → ℝ) (U : Set 𝔼[m + 1]) where
  pivot : Fin (m + 1)
  chart : OpenPartialHomeomorph 𝔼[m + 1] 𝔼[m + 1]
  forward_eq : (chart : 𝔼[m + 1] → 𝔼[m + 1]) = scalar_chart_replace pivot u
  source_subset : chart.source ⊆ U
  scalar_smooth : ContDiffOn ℝ 1 u chart.source
  pivot_nonzero : ∀ x ∈ chart.source, (∇ u x) pivot ≠ 0
  inverse_smooth : ContDiffOn ℝ 1 chart.symm chart.target

private theorem scalar_chart_replace_contDiffOn_one {m : ℕ} {u : 𝔼[m + 1] → ℝ}
    {U : Set 𝔼[m + 1]} (i : Fin (m + 1)) (hu : ContDiffOn ℝ 1 u U) :
    ContDiffOn ℝ 1 (scalar_chart_replace i u) U := by
  let l : 𝔼[m + 1] →L[ℝ] ℝ := EuclideanSpace.proj i
  have hl : ContDiffOn ℝ 1 l U := l.contDiff.contDiffOn
  exact contDiff_id.contDiffOn.add ((hu.sub hl).smul contDiffOn_const)

private noncomputable def scalarChartLinearEquiv {m : ℕ} (i : Fin (m + 1))
    (L : 𝔼[m + 1] →L[ℝ] ℝ) (hL : L (EuclideanSpace.single i 1) ≠ 0) :
    𝔼[m + 1] ≃L[ℝ] 𝔼[m + 1] :=
  ContinuousLinearEquiv.ofBijective (scalar_chart_linear i L)
    (LinearMap.ker_eq_bot.mpr (scalar_chart_linear_injective i hL))
    (LinearMap.range_eq_top.mpr (scalar_chart_linear_inverse_pair i hL).2.surjective)

private theorem scalarChartLinearEquiv_coe {m : ℕ} (i : Fin (m + 1))
    (L : 𝔼[m + 1] →L[ℝ] ℝ) (hL : L (EuclideanSpace.single i 1) ≠ 0) :
    (scalarChartLinearEquiv i L hL : 𝔼[m + 1] →L[ℝ] 𝔼[m + 1]) = scalar_chart_linear i L := by
  rw [scalarChartLinearEquiv, ContinuousLinearEquiv.coe_ofBijective]

/-- A chosen nonzero partial derivative gives a genuine open local chart,
with its inverse continuously differentiable throughout the target.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem exists_scalarLevelSetChart_at_pivot {m : ℕ} {u : 𝔼[m + 1] → ℝ} {U : Set 𝔼[m + 1]}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) {a : 𝔼[m + 1]} (ha : a ∈ U)
    (i : Fin (m + 1)) (hi : (∇ u a) i ≠ 0) :
    ∃ C : ScalarLevelSetChart u U, C.pivot = i ∧ a ∈ C.chart.source := by
  let Φ := scalar_chart_replace i u
  let p := EuclideanSpace.single i (1 : ℝ)
  let V := {x ∈ U | fderiv ℝ u x p ≠ 0}
  have hΦ : ContDiffOn ℝ 1 Φ U := scalar_chart_replace_contDiffOn_one i hu
  have hd (x : 𝔼[m + 1]) (hx : x ∈ U) : DifferentiableAt ℝ u x :=
    ((hu.differentiableOn (by norm_num)) x hx).differentiableAt (hU.mem_nhds hx)
  have hPartialContinuous : ContinuousOn (fun x => fderiv ℝ u x p) U :=
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hV : IsOpen V := hPartialContinuous.isOpen_inter_preimage hU isOpen_compl_singleton
  have haV : a ∈ V := ⟨ha, (scalar_derivative_coordinate_eq_gradient (hd a ha).hasFDerivAt i).symm ▸ hi⟩
  have hDiffEquiv (x : 𝔼[m + 1]) (hx : x ∈ V) :
      ∃ D : 𝔼[m + 1] ≃L[ℝ] 𝔼[m + 1], HasFDerivAt Φ D.toContinuousLinearMap x := by
    refine ⟨scalarChartLinearEquiv i (fderiv ℝ u x) hx.2, ?_⟩
    rw [scalarChartLinearEquiv_coe]
    exact has_fderiv_at_scalar_chart_replace i (hd x hx.1).hasFDerivAt
  obtain ⟨D₀, hD₀⟩ := hDiffEquiv a haV
  have hΦ₀ := hΦ.contDiffAt (hU.mem_nhds ha)
  have hOne : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  let e₀ := hΦ₀.toOpenPartialHomeomorph Φ hD₀ hOne
  let e := e₀.restrOpen V hV
  have hSource : e.source = e₀.source ∩ V := e₀.restrOpen_source V hV
  have hSourceV : e.source ⊆ V := hSource ▸ inter_subset_right
  have hSourceU : e.source ⊆ U := fun _ hx => (hSourceV hx).1
  have haSource : a ∈ e.source := by
    rw [hSource]
    exact ⟨hΦ₀.mem_toOpenPartialHomeomorph_source hD₀ hOne, haV⟩
  have he : (e : 𝔼[m + 1] → 𝔼[m + 1]) = Φ := rfl
  have hInverse : ContDiffOn ℝ 1 e.symm e.target := by
    intro z hz
    have hx := e.map_target hz
    obtain ⟨D, hD⟩ := hDiffEquiv (e.symm z) (hSourceV hx)
    have hED : HasFDerivAt e D.toContinuousLinearMap (e.symm z) := by
      rw [he]
      exact hD
    have hECont : ContDiffAt ℝ 1 e (e.symm z) := by
      rw [he]
      exact hΦ.contDiffAt (hU.mem_nhds (hSourceU hx))
    exact (e.contDiffAt_symm hz hED hECont).contDiffWithinAt
  have hP (x : 𝔼[m + 1]) (hx : x ∈ e.source) : (∇ u x) i ≠ 0 := by
    rw [← scalar_derivative_coordinate_eq_gradient (hd x (hSourceU hx)).hasFDerivAt]
    exact (hSourceV hx).2
  exact ⟨⟨i, e, he, hSourceU, hu.mono hSourceU, hP, hInverse⟩, rfl, haSource⟩

/-- Every noncritical point admits one of the scalar level-set charts.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem exists_scalarLevelSetChart {m : ℕ} {u : 𝔼[m + 1] → ℝ} {U : Set 𝔼[m + 1]}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) {a : 𝔼[m + 1]} (ha : a ∈ U)
    (hgrad : ∇ u a ≠ 0) :
    ∃ C : ScalarLevelSetChart u U, a ∈ C.chart.source := by
  have hD : fderiv ℝ u a ≠ 0 := by
    intro hzero
    apply hgrad
    simp [gradient, hzero]
  obtain ⟨i, hi⟩ := exists_nonzero_scalar_partial hD
  have hd := ((hu.differentiableOn (by norm_num)) a ha).differentiableAt (hU.mem_nhds ha)
  rw [scalar_derivative_coordinate_eq_gradient hd.hasFDerivAt] at hi
  obtain ⟨C, _, haC⟩ := exists_scalarLevelSetChart_at_pivot hU hu ha i hi
  exact ⟨C, haC⟩

namespace ScalarLevelSetChart

variable {m : ℕ} {u : 𝔼[m + 1] → ℝ} {U : Set 𝔼[m + 1]} (C : ScalarLevelSetChart u U)

/-- The coordinate equivalence puts the deleted coordinate last, with the
remaining coordinates in their original order.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
noncomputable def scalarLevelCoordinates (i : Fin (m + 1)) : 𝔼[m + 1] ≃L[ℝ] (𝔼[m] × ℝ) :=
  (euclidean_pivot_prod i).trans (ContinuousLinearEquiv.prodComm ℝ ℝ 𝔼[m])

/-- The coordinate split carries Euclidean volume to the product of horizontal
Lebesgue measure and height Lebesgue measure.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem scalarLevelCoordinates_measurePreserving (i : Fin (m + 1)) :
    MeasurePreserving (scalarLevelCoordinates i) volume volume :=
  (Measure.measurePreserving_swap
    (μ := (volume : Measure ℝ)) (ν := (volume : Measure 𝔼[m]))).comp
    (measurePreserving_euclidean_pivot_prod i)

/-- The same chart with the retained coordinates first and the height last,
on the actual open product-coordinate target.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
noncomputable def productChart : OpenPartialHomeomorph 𝔼[m + 1] (𝔼[m] × ℝ) :=
  C.chart.trans (scalarLevelCoordinates C.pivot).toHomeomorph.toOpenPartialHomeomorph

theorem productChart_source_eq : C.productChart.source = C.chart.source := by
  simp [productChart]

theorem mem_productChart_target_iff (y : 𝔼[m]) (t : ℝ) :
    (y, t) ∈ C.productChart.target ↔ scalar_chart_parameter C.pivot t y ∈ C.chart.target := by
  simp [productChart, scalarLevelCoordinates]

/-- The inverse product chart is the Euclidean inverse evaluated on the
vector obtained by inserting the height.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem productChart_symm_apply (y : 𝔼[m]) (t : ℝ) :
    C.productChart.symm (y, t) = C.chart.symm (scalar_chart_parameter C.pivot t y) :=
  rfl

/-- The forward map has the source's retained coordinates and the value `u x`.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem productChart_apply (x : 𝔼[m + 1]) :
    C.productChart x = ((euclidean_pivot_prod C.pivot x).2, u x) := by
  change (WithLp.toLp 2 (C.pivot.removeNth (C.chart x).ofLp), C.chart x C.pivot) = _
  rw [C.forward_eq]
  refine Prod.ext (PiLp.ext fun j => ?_) (scalar_chart_replace_same _ _ _)
  exact scalar_chart_replace_other (C.pivot.succAbove_ne j) u x

theorem smooth_forward : ContDiffOn ℝ 1 C.chart C.chart.source := by
  rw [C.forward_eq]
  exact scalar_chart_replace_contDiffOn_one C.pivot C.scalar_smooth

/-- The product-coordinate map and its inverse are both C¹ on their actual
open source and target.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem productChart_smooth :
    ContDiffOn ℝ 1 C.productChart C.productChart.source ∧
      ContDiffOn ℝ 1 C.productChart.symm C.productChart.target := by
  let e := scalarLevelCoordinates C.pivot
  constructor
  · change ContDiffOn ℝ 1 (e ∘ C.chart) C.productChart.source
    rw [C.productChart_source_eq]
    exact e.toContinuousLinearMap.contDiff.comp_contDiffOn C.smooth_forward
  · change ContDiffOn ℝ 1 (C.chart.symm ∘ e.symm) C.productChart.target
    refine C.inverse_smooth.comp e.symm.toContinuousLinearMap.contDiff.contDiffOn ?_
    rintro ⟨y, t⟩ hyt
    exact (C.mem_productChart_target_iff y t).mp hyt

/-- The open horizontal domain of the fixed-height graph.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
def sliceDomain (t : ℝ) : Set 𝔼[m] :=
  {y | (y, t) ∈ C.productChart.target}

theorem isOpen_sliceDomain (t : ℝ) : IsOpen (C.sliceDomain t) :=
  C.productChart.open_target.preimage (continuous_id.prodMk continuous_const)

/-- The missing source coordinate of the inverse chart at retained coordinate
`y` and height `t`.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
noncomputable def height (y : 𝔼[m]) (t : ℝ) : ℝ :=
  C.chart.symm (scalar_chart_parameter C.pivot t y) C.pivot

/-- In the reordered coordinates, the inverse chart has the form
`(y, φ(y,t))` and its value has exactly level `t`.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem productChart_inverse_graph {t : ℝ} {y : 𝔼[m]} (hy : y ∈ C.sliceDomain t) :
    C.productChart.symm (y, t) = scalar_chart_parameter C.pivot (C.height y t) y ∧
      u (C.productChart.symm (y, t)) = t := by
  have hEq := C.productChart.right_inv hy
  rw [C.productChart_apply] at hEq
  have hRetain := congrArg Prod.fst hEq
  have hHeight := congrArg Prod.snd hEq
  refine ⟨?_, hHeight⟩
  apply PiLp.ext
  intro j
  refine C.pivot.succAboveCases ?_ (fun k => ?_) j
  · rw [scalar_chart_parameter_height, C.productChart_symm_apply]
    rfl
  · rw [scalar_chart_parameter_other]
    exact congrArg (fun y : 𝔼[m] => y k) hRetain

/-- The inverse slice parameterizes the entire actual local level set.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem slice_image_eq_level (t : ℝ) :
    (fun y => C.productChart.symm (y, t)) '' C.sliceDomain t =
      C.chart.source ∩ u ⁻¹' {t} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, (C.productChart_inverse_graph hy).2⟩
    rw [← C.productChart_source_eq]
    exact C.productChart.map_target hy
  · rintro ⟨hx, ht⟩
    have hx' : x ∈ C.productChart.source := by simpa only [C.productChart_source_eq] using hx
    have hh : C.productChart x = ((euclidean_pivot_prod C.pivot x).2, t) := by
      rw [C.productChart_apply, show u x = t from ht]
    refine ⟨(euclidean_pivot_prod C.pivot x).2, ?_, ?_⟩
    · rw [sliceDomain, mem_setOf_eq, ← hh]
      exact C.productChart.map_source hx'
    · change C.productChart.symm ((euclidean_pivot_prod C.pivot x).2, t) = x
      rw [← hh]
      exact C.productChart.left_inv hx'

/-- The missing coordinate is jointly C¹ in the retained coordinates and
the height on the open product target.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem height_contDiffOn_productTarget :
    ContDiffOn ℝ 1 (fun p : 𝔼[m] × ℝ => C.height p.1 p.2) C.productChart.target := by
  simpa only [C.productChart_symm_apply, height] using
    (EuclideanSpace.proj C.pivot : 𝔼[m + 1] →L[ℝ] ℝ).contDiff.comp_contDiffOn C.productChart_smooth.2

/-- The missing coordinate is C¹ in each open fixed-height slice.

Math Workspace anchor: h-20fdd6c81bd25fd1
-/
theorem height_contDiffOn_slice (t : ℝ) : ContDiffOn ℝ 1 (fun y => C.height y t) (C.sliceDomain t) := by
  have hSlice : ContDiffOn ℝ 1 (fun y : 𝔼[m] => C.productChart.symm (y, t)) (C.sliceDomain t) :=
    C.productChart_smooth.2.comp (contDiff_id.contDiffOn.prodMk contDiffOn_const) (fun _ h => h)
  simpa only [C.productChart_symm_apply, height] using
    (EuclideanSpace.proj C.pivot : 𝔼[m + 1] →L[ℝ] ℝ).contDiff.comp_contDiffOn hSlice

end ScalarLevelSetChart

end MathLibrary.GeometricMeasureTheory
