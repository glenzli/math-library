import MathLibrary.GeometricMeasureTheory.CompactPartialCouplingCost.CompactPartialCouplingCost
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.Sub

/-! # Weak duality for the actual compact partial transport cost -/

open BoundedContinuousFunction MeasureTheory Set
open scoped NNReal

namespace MathLibrary.GeometricMeasureTheory

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Every bounded Lipschitz test reads at most the cost of every feasible
partial plan on the same compact carrier. -/
theorem partial_transport_test_le_coupling_cost {L : ℝ≥0}
    {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {π : Measure (K × K)}
    (hπ : IsPartialTransportCoupling μ ν π) (f : K →ᵇ ℝ)
    (hfLip : LipschitzWith L f) (hfBound : ∀ x, |f x| ≤ 1) :
    (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤ partialTransportCouplingCost (L : ℝ) μ ν π := by
  letI : IsFiniteMeasure π := partial_transport_coupling_isFinite hπ
  let left := Measure.map Prod.fst π
  let right := Measure.map Prod.snd π
  have hleft : left ≤ μ := hπ.1
  have hright : right ≤ ν := hπ.2
  letI : IsFiniteMeasure left := isFiniteMeasure_of_le μ hleft
  letI : IsFiniteMeasure right := isFiniteMeasure_of_le ν hright
  have hμ : μ - left + left = μ := Measure.sub_add_cancel_of_le hleft
  have hν : ν - right + right = ν := Measure.sub_add_cancel_of_le hright
  have hLeft : left univ = π univ := by
    simp only [left, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]
  have hRight : right univ = π univ := by
    simp only [right, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ]
  have hμMass : (μ - left).real univ = μ.real univ - π.real univ := by
    rw [Measure.real, Measure.sub_apply MeasurableSet.univ hleft,
      ENNReal.toReal_sub_of_le (hleft univ) (measure_ne_top μ univ), hLeft]
    rfl
  have hνMass : (ν - right).real univ = ν.real univ - π.real univ := by
    rw [Measure.real, Measure.sub_apply MeasurableSet.univ hright,
      ENNReal.toReal_sub_of_le (hright univ) (measure_ne_top ν univ), hRight]
    rfl
  have hμSplit : (∫ x, f x ∂μ) = (∫ x, f x ∂(μ - left)) + ∫ z, f z.1 ∂π := by
    have hMap : (∫ x, f x ∂left) = ∫ z, f z.1 ∂π :=
      integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable
    calc
      _ = ∫ x, f x ∂(μ - left + left) := congrArg (fun m => ∫ x, f x ∂m) hμ.symm
      _ = _ := by rw [integral_add_measure (f.integrable _) (f.integrable _), hMap]
  have hνSplit : (∫ x, f x ∂ν) = (∫ x, f x ∂(ν - right)) + ∫ z, f z.2 ∂π := by
    have hMap : (∫ x, f x ∂right) = ∫ z, f z.2 ∂π :=
      integral_map measurable_snd.aemeasurable f.continuous.aestronglyMeasurable
    calc
      _ = ∫ x, f x ∂(ν - right + right) := congrArg (fun m => ∫ x, f x ∂m) hν.symm
      _ = _ := by rw [integral_add_measure (f.integrable _) (f.integrable _), hMap]
  have hμRes : (∫ x, f x ∂(μ - left)) ≤ (μ - left).real univ := by
    calc
      _ ≤ ∫ _ : K, (1 : ℝ) ∂(μ - left) :=
        integral_mono (f.integrable _) (integrable_const _) fun x => (abs_le.mp (hfBound x)).2
      _ = _ := by simp [integral_const]
  have hνRes : -(ν - right).real univ ≤ ∫ x, f x ∂(ν - right) := by
    calc
      _ = ∫ _ : K, (-1 : ℝ) ∂(ν - right) := by simp [integral_const]
      _ ≤ _ :=
        integral_mono (integrable_const _) (f.integrable _) fun x => (abs_le.mp (hfBound x)).1
  have hLeftInt : Integrable (fun z : K × K => f z.1) π :=
    (f.integrable left).comp_measurable measurable_fst
  have hRightInt : Integrable (fun z : K × K => f z.2) π :=
    (f.integrable right).comp_measurable measurable_snd
  have hMoved : (∫ z, f z.1 ∂π) - (∫ z, f z.2 ∂π) ≤ (L : ℝ) * ∫ z, dist z.1 z.2 ∂π := by
    rw [← integral_sub hLeftInt hRightInt, ← integral_const_mul]
    refine integral_mono (hLeftInt.sub hRightInt) ((partial_transport_coupling_integrable_dist hπ).const_mul _) ?_
    intro z
    exact (le_abs_self _).trans (by simpa only [Real.dist_eq] using hfLip.dist_le_mul z.1 z.2)
  rw [hμSplit, hνSplit, partialTransportCouplingCost]
  linarith only [hμMass, hνMass, hμRes, hνRes, hMoved]

end MathLibrary.GeometricMeasureTheory
