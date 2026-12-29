import MathLibrary.GeometricMeasureTheory.CompactTransportWeakFlatConvergence.CompactTransportAtomicResidual

/-! # Finite partial transport tables as measures on the product carrier -/

open Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {I J K V : Type*} [Fintype I] [Fintype J] [MeasurableSpace K]

/-- A finite table supplies the weights of the actual Dirac atoms on the
product. Distinct labels can give the same atom. -/
def compactTransportMatrixPlan (p : I → K) (q : J → K) (z : I → J → ℝ) :
    Measure (K × K) :=
  compactTransportAtomicMeasure (fun k : I × J => (p k.1, q k.2))
    (fun k : I × J => Real.toNNReal (z k.1 k.2))

instance (p : I → K) (q : J → K) (z : I → J → ℝ) :
    IsFiniteMeasure (compactTransportMatrixPlan p q z) := by
  unfold compactTransportMatrixPlan
  infer_instance

theorem compact_transport_matrix_plan_eq_sum (p : I → K) (q : J → K) (z : I → J → ℝ) :
    compactTransportMatrixPlan p q z =
      ∑ i, ∑ j, Real.toNNReal (z i j) • Measure.dirac (p i, q j) :=
  Fintype.sum_prod_type _

private theorem matrixPlan_map_sum {Y : Type*} [MeasurableSpace Y]
    (p : I → K) (q : J → K) (z : I → J → ℝ) {f : K × K → Y} (hf : Measurable f) :
    (compactTransportMatrixPlan p q z).map f =
      ∑ i, ∑ j, Real.toNNReal (z i j) • Measure.dirac (f (p i, q j)) := by
  rw [compact_transport_matrix_plan_eq_sum, ← Measure.mapₗ_apply_of_measurable hf, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Measure.mapₗ_apply_of_measurable hf, Measure.map_smul, Measure.map_dirac' hf]

theorem compact_transport_matrix_plan_map_fst (p : I → K) (q : J → K) (z : I → J → ℝ) :
    (compactTransportMatrixPlan p q z).map Prod.fst =
      compactTransportAtomicMeasure p (fun i => ∑ j, Real.toNNReal (z i j)) := by
  rw [matrixPlan_map_sum p q z measurable_fst, compactTransportAtomicMeasure]
  refine sum_congr rfl fun i _ => ?_
  rw [← Measure.coe_nnreal_smul, ENNReal.coe_finset_sum, sum_smul]
  exact sum_congr rfl fun _ _ => (Measure.coe_nnreal_smul _ _).symm

theorem compact_transport_matrix_plan_map_snd (p : I → K) (q : J → K) (z : I → J → ℝ) :
    (compactTransportMatrixPlan p q z).map Prod.snd =
      compactTransportAtomicMeasure q (fun j => ∑ i, Real.toNNReal (z i j)) := by
  rw [matrixPlan_map_sum p q z measurable_snd, sum_comm, compactTransportAtomicMeasure]
  refine sum_congr rfl fun j _ => ?_
  rw [← Measure.coe_nnreal_smul, ENNReal.coe_finset_sum, sum_smul]
  exact sum_congr rfl fun _ _ => (Measure.coe_nnreal_smul _ _).symm

private theorem atomicMeasure_mono_of_weight_le {A : Type*} [Fintype A] (x : A → K)
    {c d : A → ℝ≥0} (h : ∀ i, c i ≤ d i) :
    compactTransportAtomicMeasure x c ≤ compactTransportAtomicMeasure x d := by
  unfold compactTransportAtomicMeasure
  apply sum_le_sum
  intro i _ s
  change (c i : ℝ≥0∞) * Measure.dirac (x i) s ≤ (d i : ℝ≥0∞) * Measure.dirac (x i) s
  exact mul_le_mul_left (ENNReal.coe_le_coe.mpr (h i)) _

/-- All row and column constraints imply domination of the two actual
pushforward measures, including when endpoint labels are repeated. -/
theorem compact_transport_matrix_plan_is_partial_coupling
    (p : I → K) (q : J → K) (a : I → ℝ≥0) (b : J → ℝ≥0)
    (z : I → J → ℝ) (hz : ∀ i j, 0 ≤ z i j)
    (hRow : ∀ i, ∑ j, z i j ≤ (a i : ℝ)) (hCol : ∀ j, ∑ i, z i j ≤ (b j : ℝ)) :
    IsPartialTransportCoupling (compactTransportAtomicMeasure p a) (compactTransportAtomicMeasure q b)
      (compactTransportMatrixPlan p q z) := by
  rw [IsPartialTransportCoupling, compact_transport_matrix_plan_map_fst,
    compact_transport_matrix_plan_map_snd]
  refine ⟨atomicMeasure_mono_of_weight_le p ?_, atomicMeasure_mono_of_weight_le q ?_⟩
  · intro i
    simpa only [Real.toNNReal_sum_of_nonneg (fun j _ => hz i j), Real.toNNReal_coe] using
      Real.toNNReal_mono (hRow i)
  · intro j
    simpa only [Real.toNNReal_sum_of_nonneg (fun i _ => hz i j), Real.toNNReal_coe] using
      Real.toNNReal_mono (hCol j)

theorem compact_transport_matrix_plan_mass (p : I → K) (q : J → K) (z : I → J → ℝ)
    (hz : ∀ i j, 0 ≤ z i j) :
    (compactTransportMatrixPlan p q z).real univ = ∑ i, ∑ j, z i j := by
  unfold compactTransportMatrixPlan
  rw [compact_transport_atomic_measure_mass, Fintype.sum_prod_type]
  simp only [Real.coe_toNNReal _ (hz _ _)]

section Integrals

variable [MeasurableSingletonClass K] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The actual Bochner integral against a finite weighted atomic measure
is the finite weighted sum of point evaluations. -/
theorem compact_transport_atomic_measure_integral (p : I → K) (a : I → ℝ≥0) (f : K → V) :
    (∫ x, f x ∂compactTransportAtomicMeasure p a) = ∑ i, (a i : ℝ) • f (p i) := by
  rw [compactTransportAtomicMeasure, integral_finset_sum_measure]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure_nnreal

theorem compact_transport_matrix_plan_integral (p : I → K) (q : J → K) (z : I → J → ℝ)
    (hz : ∀ i j, 0 ≤ z i j) (f : K × K → V) :
    (∫ x, f x ∂compactTransportMatrixPlan p q z) = ∑ i, ∑ j, z i j • f (p i, q j) := by
  unfold compactTransportMatrixPlan
  rw [compact_transport_atomic_measure_integral, Fintype.sum_prod_type]
  simp only [Real.coe_toNNReal _ (hz _ _)]

end Integrals

/-- On a finite partial transport table, the cost of the actual product
measure is the total input mass minus the sum of the savings at each entry. -/
theorem partial_transport_coupling_cost_matrix_plan [MetricSpace K] [MeasurableSingletonClass K]
    (p : I → K) (q : J → K) (a : I → ℝ≥0) (b : J → ℝ≥0)
    (z : I → J → ℝ) (hz : ∀ i j, 0 ≤ z i j) (scale : ℝ) :
    partialTransportCouplingCost scale
      (compactTransportAtomicMeasure p a) (compactTransportAtomicMeasure q b)
      (compactTransportMatrixPlan p q z) =
    (∑ i, (a i : ℝ)) + (∑ j, (b j : ℝ)) -
      ∑ i, ∑ j, (2 - scale * dist (p i) (q j)) * z i j := by
  rw [partialTransportCouplingCost, compact_transport_atomic_measure_mass,
    compact_transport_atomic_measure_mass, compact_transport_matrix_plan_mass p q z hz,
    compact_transport_matrix_plan_integral p q z hz]
  simp only [smul_eq_mul]
  have hSavings :
      (∑ i, ∑ j, (2 - scale * dist (p i) (q j)) * z i j) =
        2 * (∑ i, ∑ j, z i j) - scale * (∑ i, ∑ j, z i j * dist (p i) (q j)) := by
    calc
      _ = ∑ i, ∑ j, (2 * z i j - scale * (z i j * dist (p i) (q j))) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
      _ = _ := by simp only [sum_sub_distrib, mul_sum]
  rw [hSavings]
  ring

end MathLibrary.GeometricMeasureTheory
