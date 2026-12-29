import MathLibrary.GeometricMeasureTheory.VectorCoareaChart.VectorCoareaSplitCoordinates

/-! # Lebesgue coordinates for a Euclidean parameter and one real displacement -/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

local notation "V[" m "]" => EuclideanSpace ℝ (Fin m)

private def normalDisplacementCoordinate : V[1] ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv :=
    { toFun := fun v => v 0
      invFun := fun t => WithLp.toLp 2 (fun _ => t)
      left_inv := fun v => by
        ext i
        fin_cases i
        rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  norm_map' v := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

/-- Split the actual Euclidean coordinates into the initial parameters and
the final real displacement coordinate. -/
def shortNormalPairCoordinates (m : ℕ) : V[m + 1] ≃L[ℝ] (V[m] × ℝ) :=
  (vectorCoareaSplitCoordinates finSumFinEquiv).trans
    ((ContinuousLinearEquiv.refl ℝ V[m]).prodCongr normalDisplacementCoordinate.toContinuousLinearEquiv)

theorem shortNormalPairCoordinates_preserves_volume (m : ℕ) :
    MeasurePreserving (shortNormalPairCoordinates m) volume
      ((volume : Measure V[m]).prod (volume : Measure ℝ)) :=
  (MeasurePreserving.prod (MeasurePreserving.id volume)
    normalDisplacementCoordinate.measurePreserving).comp
    (vectorCoareaSplitCoordinates_preserves_volume finSumFinEquiv)

@[simp]
theorem shortNormalPairCoordinates_apply_fst {m : ℕ} (z : V[m + 1]) (i : Fin m) :
    (shortNormalPairCoordinates m z).1 i = z (finSumFinEquiv (Sum.inl i)) :=
  rfl

@[simp]
theorem shortNormalPairCoordinates_apply_snd {m : ℕ} (z : V[m + 1]) :
    (shortNormalPairCoordinates m z).2 = z (finSumFinEquiv (Sum.inr 0)) :=
  rfl

end MathLibrary.GeometricMeasureTheory
