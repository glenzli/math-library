import MathLibrary.Analysis.CoareaFormula.ScalarCoareaChartFactors
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Set

namespace MathLibrary.Analysis

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

/-- Split off the selected Euclidean coordinate. The inverse is the existing
scalar chart parameter, with the real coordinate and the remaining Euclidean
coordinates supplied together. -/
noncomputable def euclidean_pivot_prod {m : ℕ} (i : Fin (m + 1)) :
    Space[m + 1] ≃L[ℝ] (ℝ × Space[m]) :=
  (show Space[m + 1] ≃ₗ[ℝ] (ℝ × Space[m]) from
    { toFun := fun x => (x i, WithLp.toLp 2 (i.removeNth x.ofLp))
      invFun := fun p => scalar_chart_parameter i p.1 p.2
      left_inv := scalar_chart_parameter_remove i
      right_inv := fun p => Prod.ext (scalar_chart_parameter_height i p.1 p.2)
        (PiLp.ext fun j => scalar_chart_parameter_other i p.1 p.2 j)
      map_add' := fun _ _ => Prod.ext rfl (PiLp.ext fun _ => rfl)
      map_smul' := fun _ _ => Prod.ext rfl (PiLp.ext fun _ => rfl) }).toContinuousLinearEquiv

@[simp]
theorem euclidean_pivot_prod_apply {m : ℕ} (i : Fin (m + 1)) (x : Space[m + 1]) :
    euclidean_pivot_prod i x = (x i, WithLp.toLp 2 (i.removeNth x.ofLp)) :=
  rfl

@[simp]
theorem euclidean_pivot_prod_symm_apply {m : ℕ} (i : Fin (m + 1)) (p : ℝ × Space[m]) :
    (euclidean_pivot_prod i).symm p = scalar_chart_parameter i p.1 p.2 :=
  rfl

/-- The selected coordinate axis becomes the first coordinate axis of the product. -/
@[simp]
theorem euclidean_pivot_prod_single {m : ℕ} (i : Fin (m + 1)) :
    euclidean_pivot_prod i (EuclideanSpace.single i 1) = (1, 0) := by
  apply Prod.ext
  · simp
  · apply PiLp.ext
    intro j
    change (EuclideanSpace.single i (1 : ℝ)) (i.succAbove j) = 0
    simp [i.succAbove_ne j]

/-- In these product coordinates, the ambient Euclidean volume is precisely the
product of the two canonical volumes. -/
theorem measurePreserving_euclidean_pivot_prod {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (euclidean_pivot_prod i) volume
      ((volume : Measure ℝ).prod (volume : Measure Space[m])) := by
  let e := (euclidean_pivot_prod i).toHomeomorph.toMeasurableEquiv
  have hInverse : MeasurePreserving e.symm (volume : Measure (ℝ × Space[m])) volume :=
    measurePreserving_scalar_chart_parameter i
  exact MeasurePreserving.symm e.symm hInverse

/-- An invertible real continuous linear change of coordinates preserves and
reflects null sets for additive Haar measures. The measures may have different
normalizations, and the set need not be measurable. -/
theorem addHaar_image_eq_zero_iff_of_continuousLinearEquiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] (e : X ≃L[ℝ] Y)
    (μ : Measure X) (ν : Measure Y) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] (s : Set X) :
    ν (e '' s) = 0 ↔ μ s = 0 := by
  letI : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  let es := e.toHomeomorph.toMeasurableEquiv
  have hMap : μ.map e (e '' s) = μ s := by
    change μ.map es (es '' s) = μ s
    rw [es.map_apply, preimage_image_eq _ es.injective]
  rw [← hMap]
  constructor
  · intro hNull
    exact Measure.absolutelyContinuous_isAddHaarMeasure (μ.map e) ν hNull
  · intro hNull
    exact Measure.absolutelyContinuous_isAddHaarMeasure ν (μ.map e) hNull

end MathLibrary.Analysis
