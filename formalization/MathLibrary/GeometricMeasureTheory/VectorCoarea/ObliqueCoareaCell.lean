import MathLibrary.GeometricMeasureTheory.VectorCoarea.ObliqueLinearCoarea
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set WithLp
open scoped ENNReal Matrix

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

private def euclideanOpenUnitCube (n : ℕ) : Set 𝔼[n] :=
  { u | ∀ i, u i ∈ Ioo (0 : ℝ) 1 }

private theorem euclidean_open_unit_cube_volume (n : ℕ) :
    volume (euclideanOpenUnitCube n) = 1 := by
  let S := Set.pi (univ : Set (Fin n)) (fun _ => Ioo (0 : ℝ) 1)
  have hS : MeasurableSet S :=
    MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioo)
  have hCube : euclideanOpenUnitCube n = (ofLp : 𝔼[n] → Fin n → ℝ) ⁻¹' S := by
    ext u
    exact (mem_univ_pi.symm : (∀ i, u i ∈ Ioo (0 : ℝ) 1) ↔ (ofLp u : Fin n → ℝ) ∈ S)
  rw [hCube, (PiLp.volume_preserving_ofLp (ι := Fin n)).measure_preimage hS.nullMeasurableSet]
  change volume (Set.pi (univ : Set (Fin n)) (fun _ => Ioo (0 : ℝ) 1)) = 1
  rw [Real.volume_pi_Ioo (a := fun _ : Fin n => 0) (b := fun _ : Fin n => 1)]
  simp

/-- The output square consists of the pairs whose two coordinates lie strictly between zero and one. -/
def obliqueCellOutputSquare : Set 𝔼[2] :=
  { t | t 0 ∈ Ioo (0 : ℝ) 1 ∧ t 1 ∈ Ioo (0 : ℝ) 1 }

/-- The oblique open cell has both output coordinates and the original third coordinate in the open unit interval. -/
def obliqueCoareaCell : Set 𝔼[3] :=
  { x | obliqueCoareaMap x ∈ obliqueCellOutputSquare ∧ x 2 ∈ Ioo (0 : ℝ) 1 }

theorem oblique_cell_output_square_isOpen : IsOpen obliqueCellOutputSquare := by
  exact (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1))

theorem oblique_coarea_cell_isOpen : IsOpen obliqueCoareaCell := by
  exact (oblique_cell_output_square_isOpen.preimage obliqueCoareaMap.continuous).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2))

theorem oblique_cell_output_square_volume : volume obliqueCellOutputSquare = 1 := by
  have h : obliqueCellOutputSquare = euclideanOpenUnitCube 2 := by
    ext t
    change (_ ∧ _) ↔ ∀ i : Fin 2, t i ∈ Ioo (0 : ℝ) 1
    refine ⟨?_, fun ht => ⟨ht 0, ht 1⟩⟩
    rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0
    · exact h1
  rw [h, euclidean_open_unit_cube_volume]

private theorem oblique_coarea_cell_coordinates :
    obliqueCoareaCell = obliqueCoareaCoordinates.symm '' euclideanOpenUnitCube 3 := by
  rw [ContinuousLinearEquiv.image_eq_preimage_symm, ContinuousLinearEquiv.symm_symm]
  ext x
  change (_ ∧ _) ∧ _ ↔ ∀ i : Fin 3, obliqueCoareaCoordinates x i ∈ Ioo (0 : ℝ) 1
  rw [oblique_coarea_coordinates_apply]
  refine ⟨?_, fun h => ⟨⟨h 0, h 1⟩, h 2⟩⟩
  rintro ⟨⟨h0, h1⟩, hz⟩ i
  fin_cases i
  · exact h0
  · exact h1
  · exact hz

/-- The actual open cell is the inverse image of the unit box and has volume one half.

Math Workspace anchor: h-686cf05928f4987b
-/
theorem oblique_coarea_cell_volume : volume obliqueCoareaCell = ENNReal.ofReal (1 / 2) := by
  rw [oblique_coarea_cell_coordinates, oblique_coarea_inverse_volume, euclidean_open_unit_cube_volume, mul_one]

/-- The three-dimensional side with the actual row Gram Jacobian has value square root of twenty-one over two. -/
theorem oblique_coarea_cell_volume_lintegral :
    (∫⁻ x in obliqueCoareaCell, ENNReal.ofReal (obliqueCoareaJacobian x) ∂volume) =
      ENNReal.ofReal (Real.sqrt 21 / 2) := by
  simp_rw [oblique_coarea_jacobian_eq]
  rw [setLIntegral_const, oblique_coarea_cell_volume, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  ring

/-- Math Workspace anchor: h-686cf05928f4987b
-/
theorem oblique_coarea_cell_volume_integral :
    (∫ x in obliqueCoareaCell, obliqueCoareaJacobian x ∂volume) = Real.sqrt 21 / 2 := by
  simp_rw [oblique_coarea_jacobian_eq]
  rw [setIntegral_const, Measure.real, oblique_coarea_cell_volume, ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul]
  ring

/-- The actual level set at output `t` intersected with the open cell. -/
def obliqueCoareaCellSlice (t : 𝔼[2]) : Set 𝔼[3] :=
  obliqueCoareaCell ∩ obliqueCoareaMap ⁻¹' {t}

theorem oblique_coarea_cell_slice_measurable (t : 𝔼[2]) : MeasurableSet (obliqueCoareaCellSlice t) :=
  oblique_coarea_cell_isOpen.measurableSet.inter
    ((measurableSet_singleton t).preimage obliqueCoareaMap.continuous.measurable)

theorem oblique_coarea_cell_slice_inside {t : 𝔼[2]} (ht : t ∈ obliqueCellOutputSquare) :
    obliqueCoareaCellSlice t = obliqueCoareaFiber t '' Ioo (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨hx, htx⟩
    obtain ⟨z, rfl⟩ : x ∈ range (obliqueCoareaFiber t) := (oblique_coarea_fiber_range t).symm ▸ htx
    have hz : obliqueCoareaFiber t z 2 ∈ Ioo (0 : ℝ) 1 := hx.2
    exact ⟨z, by simpa [oblique_coarea_fiber_apply, Matrix.cons_val_two] using hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hValue := oblique_coarea_fiber_output t z
    have hz' : obliqueCoareaFiber t z 2 ∈ Ioo (0 : ℝ) 1 := by
      simpa [oblique_coarea_fiber_apply, Matrix.cons_val_two] using hz
    exact ⟨⟨hValue.symm ▸ ht, hz'⟩, mem_singleton_iff.mpr hValue⟩

theorem oblique_coarea_cell_slice_outside {t : 𝔼[2]} (ht : t ∉ obliqueCellOutputSquare) :
    obliqueCoareaCellSlice t = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, htx⟩
  have h : obliqueCoareaMap x = t := mem_singleton_iff.mp htx
  exact ht (h ▸ hx.1)

/-- The fiber length equals the parameter speed on the open output square and is zero everywhere else. -/
theorem oblique_coarea_cell_slice_length :
    (fun t : 𝔼[2] => normalizedHausdorffMeasure 1 (obliqueCoareaCellSlice t)) =
      obliqueCellOutputSquare.indicator (fun _ => ENNReal.ofReal (Real.sqrt 21 / 2)) := by
  funext t
  by_cases ht : t ∈ obliqueCellOutputSquare
  · rw [indicator_of_mem ht, oblique_coarea_cell_slice_inside ht, oblique_coarea_fiber_length, Real.volume_Ioo]
    simp
  · rw [indicator_of_notMem ht, oblique_coarea_cell_slice_outside ht, measure_empty]

theorem oblique_coarea_cell_slice_length_measurable :
    Measurable (fun t : 𝔼[2] => normalizedHausdorffMeasure 1 (obliqueCoareaCellSlice t)) := by
  rw [oblique_coarea_cell_slice_length]
  exact measurable_const.indicator oblique_cell_output_square_isOpen.measurableSet

/-- Integrating the true normalized Hausdorff length over all two-dimensional outputs gives the same value.

Math Workspace anchor: h-634686fb64b0a96a
-/
theorem oblique_coarea_cell_fiber_lintegral :
    (∫⁻ t : 𝔼[2], (∫⁻ _ in obliqueCoareaCellSlice t, 1 ∂(normalizedHausdorffMeasure 1)) ∂volume) =
      ENNReal.ofReal (Real.sqrt 21 / 2) := by
  simp_rw [setLIntegral_one]
  rw [oblique_coarea_cell_slice_length,
    lintegral_indicator_const oblique_cell_output_square_isOpen.measurableSet,
    oblique_cell_output_square_volume, mul_one]

end MathLibrary.GeometricMeasureTheory
