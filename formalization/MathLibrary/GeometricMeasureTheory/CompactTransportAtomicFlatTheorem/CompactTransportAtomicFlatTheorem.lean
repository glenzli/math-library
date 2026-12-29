import MathLibrary.GeometricMeasureTheory.CompactTransportCompactDuality.CompactTransportFiniteMatrixPlan
import MathLibrary.GeometricMeasureTheory.FiniteTransportDuality.CompactTransportFiniteStrongDuality
import MathLibrary.GeometricMeasureTheory.FiniteTransportDuality.CompactTransportDualPotential
import MathLibrary.GeometricMeasureTheory.CompactTransportLipschitzFlatLower.CompactTransportLipschitzFlatLower
import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportFlatUpper

/-! # The atomic partial transport formula for the Euclidean flat norm -/

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

private def atomicCarrier (p : I → E) (q : J → E) : Set E := range p ∪ range q

private def liftSource (p : I → E) (q : J → E) (i : I) : atomicCarrier p q :=
  ⟨p i, Or.inl (mem_range_self i)⟩

private def liftTarget (p : I → E) (q : J → E) (j : J) : atomicCarrier p q :=
  ⟨q j, Or.inr (mem_range_self j)⟩

/-- The ambient zero-current of the two actual finite lists of point masses. -/
def compactTransportAtomicDifference (p : I → E) (q : J → E)
    (a : I → ℝ≥0) (b : J → ℝ≥0) : EuclideanZeroCurrent E :=
  compactTransportMeasureCurrent (compactTransportAtomicMeasure (liftSource p q) a) -
    compactTransportMeasureCurrent (compactTransportAtomicMeasure (liftTarget p q) b)

/-- The difference of weighted point evaluations on the original lists. -/
def compactTransportAtomicContrast (p : I → E) (q : J → E)
    (a : I → ℝ≥0) (b : J → ℝ≥0) (g : E → ℝ) : ℝ :=
  (∑ i, (a i : ℝ) * g (p i)) - ∑ j, (b j : ℝ) * g (q j)

omit [NormedSpace ℝ E] in
private theorem integral_lifted_atomic_contrast (p : I → E) (q : J → E)
    (a : I → ℝ≥0) (b : J → ℝ≥0) (g : E → ℝ) :
    (∫ x : atomicCarrier p q, g x ∂compactTransportAtomicMeasure (liftSource p q) a) -
      (∫ x : atomicCarrier p q, g x ∂compactTransportAtomicMeasure (liftTarget p q) b) =
        compactTransportAtomicContrast p q a b g := by
  simp only [compact_transport_atomic_measure_integral, smul_eq_mul]
  rfl

/-- The ambient LF current acts by the original weighted point evaluations. -/
theorem compact_transport_atomic_difference_apply (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0)
    (φ : EuclideanZeroTest E) :
    compactTransportAtomicDifference p q a b φ = compactTransportAtomicContrast p q a b φ := by
  rw [compactTransportAtomicDifference, ContinuousLinearMap.sub_apply,
    compact_transport_measure_current_apply, compact_transport_measure_current_apply]
  exact integral_lifted_atomic_contrast p q a b φ

/-- The original matrix cost, charging unmatched mass and the actual distances.

Math Workspace anchor: h-a96664b2635eb02d
-/
def compactTransportAtomicMatrixCost (scale : ℝ) (p : I → E) (q : J → E)
    (a : I → ℝ≥0) (b : J → ℝ≥0) (z : I → J → ℝ) : ℝ :=
  (∑ i, (a i : ℝ)) + (∑ j, (b j : ℝ)) - 2 * (∑ i, ∑ j, z i j) +
    scale * ∑ i, ∑ j, dist (p i) (q j) * z i j

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem matrix_cost_eq_mass_sub_reward (scale : ℝ) (p : I → E) (q : J → E)
    (a : I → ℝ≥0) (b : J → ℝ≥0) (z : I → J → ℝ) :
    compactTransportAtomicMatrixCost scale p q a b z =
      (∑ i, (a i : ℝ)) + (∑ j, (b j : ℝ)) -
        finitePartialTransportReward (fun i j => 2 - scale * dist (p i) (q j)) z := by
  simp only [compactTransportAtomicMatrixCost, finitePartialTransportReward,
    sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  ring

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem matrix_cost_nonneg {scale : ℝ} (hscale : 0 ≤ scale)
    (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0) {z : I → J → ℝ}
    (hz : FinitePartialTransportFeasible (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) z) :
    0 ≤ compactTransportAtomicMatrixCost scale p q a b z := by
  have hRow : (∑ i, ∑ j, z i j) ≤ ∑ i, (a i : ℝ) :=
    Finset.sum_le_sum fun i _ => hz.2.1 i
  have hColumn : (∑ i, ∑ j, z i j) ≤ ∑ j, (b j : ℝ) := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => hz.2.2 j
  have hDistance : 0 ≤ ∑ i, ∑ j, dist (p i) (q j) * z i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg dist_nonneg (hz.1 i j)
  unfold compactTransportAtomicMatrixCost
  linarith only [hRow, hColumn, mul_nonneg hscale hDistance]

omit [NormedSpace ℝ E] in
private theorem lifted_matrix_plan_cost (scale : ℝ) (p : I → E) (q : J → E)
    (a : I → ℝ≥0) (b : J → ℝ≥0) {z : I → J → ℝ} (hz : ∀ i j, 0 ≤ z i j) :
    partialTransportCouplingCost scale (compactTransportAtomicMeasure (liftSource p q) a)
      (compactTransportAtomicMeasure (liftTarget p q) b)
      (compactTransportMatrixPlan (liftSource p q) (liftTarget p q) z) =
        compactTransportAtomicMatrixCost scale p q a b z := by
  calc
    _ = (∑ i, (a i : ℝ)) + (∑ j, (b j : ℝ)) -
        finitePartialTransportReward (fun i j => 2 - scale * dist (p i) (q j)) z :=
      partial_transport_coupling_cost_matrix_plan (liftSource p q) (liftTarget p q) a b z hz scale
    _ = _ := (matrix_cost_eq_mass_sub_reward scale p q a b z).symm

/-- A feasible matrix gives a genuine flat decomposition whose cost is bounded by
the matrix's unmatched mass and transport costs. -/
theorem exists_compact_transport_atomic_matrix_decomposition_cost_le (scale : ℝ) (hscale : 0 ≤ scale)
    (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0) (z : I → J → ℝ)
    (hz : FinitePartialTransportFeasible (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) z) :
    ∃ d : EuclideanFlatDecomposition (compactTransportAtomicDifference p q a b),
      euclideanCurrentMass d.residual + ENNReal.ofReal scale * euclideanCurrentMass d.filling ≤
        ENNReal.ofReal (compactTransportAtomicMatrixCost scale p q a b z) := by
  let s := atomicCarrier p q
  have hs : IsCompact s := (finite_range p).isCompact.union (finite_range q).isCompact
  let μ := compactTransportAtomicMeasure (liftSource p q) a
  let ν := compactTransportAtomicMeasure (liftTarget p q) b
  let π := compactTransportMatrixPlan (liftSource p q) (liftTarget p q) z
  have hπ : IsPartialTransportCoupling μ ν π :=
    compact_transport_matrix_plan_is_partial_coupling (liftSource p q) (liftTarget p q) a b z
      hz.1 hz.2.1 hz.2.2
  letI : IsFiniteMeasure π := partial_transport_coupling_isFinite hπ
  refine ⟨compactTransportPlanFlatDecomposition hs μ ν π hπ, ?_⟩
  exact (compact_transport_plan_flat_decomposition_cost_le hs μ ν π hπ hscale).trans_eq
    (congrArg ENNReal.ofReal (lifted_matrix_plan_cost scale p q a b hz.1))

/-- Every feasible partial pairing bounds the actual scaled flat norm.

Math Workspace anchor: h-7bc197cda8b553a3
-/
theorem euclidean_scaled_flat_norm_le_atomic_matrix_cost_of_feasible (scale : ℝ) (hscale : 0 ≤ scale)
    (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0) (z : I → J → ℝ)
    (hz : FinitePartialTransportFeasible (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) z) :
    euclideanScaledFlatNorm scale (compactTransportAtomicDifference p q a b) ≤
      ENNReal.ofReal (compactTransportAtomicMatrixCost scale p q a b z) := by
  obtain ⟨d, hd⟩ := exists_compact_transport_atomic_matrix_decomposition_cost_le scale hscale p q a b z hz
  exact (euclidean_scaled_flat_norm_le_of_decomposition d).trans hd

theorem euclidean_scaled_flat_norm_toReal_le_atomic_matrix_cost_of_feasible
    (scale : ℝ) (hscale : 0 ≤ scale) (p : I → E) (q : J → E)
    (a : I → ℝ≥0) (b : J → ℝ≥0) (z : I → J → ℝ)
    (hz : FinitePartialTransportFeasible (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) z) :
    (euclideanScaledFlatNorm scale (compactTransportAtomicDifference p q a b)).toReal ≤
      compactTransportAtomicMatrixCost scale p q a b z :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (euclidean_scaled_flat_norm_le_atomic_matrix_cost_of_feasible scale hscale p q a b z hz)).trans_eq
      (ENNReal.toReal_ofReal (matrix_cost_nonneg hscale p q a b hz))

variable [FiniteDimensional ℝ E]

/-- The real minimum matrix cost and the maximum ambient bounded Lipschitz contrast
are attained and equal the scaled flat norm of the original atomic zero-current.

Math Workspace anchor: h-c69e76aef22dad3d
-/
theorem exists_compact_transport_atomic_flat_theorem (L : ℝ≥0) (hL : 0 < L)
    (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0) :
    ∃ (z : I → J → ℝ) (g : E → ℝ),
      FinitePartialTransportFeasible (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) z ∧
      LipschitzWith L g ∧ (∀ x, |g x| ≤ 1) ∧
      euclideanScaledFlatNorm L (compactTransportAtomicDifference p q a b) =
        ENNReal.ofReal (compactTransportAtomicMatrixCost L p q a b z) ∧
      (euclideanScaledFlatNorm L (compactTransportAtomicDifference p q a b)).toReal =
        compactTransportAtomicMatrixCost L p q a b z ∧
      compactTransportAtomicMatrixCost L p q a b z = compactTransportAtomicContrast p q a b g ∧
      (∀ z', FinitePartialTransportFeasible (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) z' →
        compactTransportAtomicMatrixCost L p q a b z ≤ compactTransportAtomicMatrixCost L p q a b z') ∧
      (∀ g' : E → ℝ, LipschitzWith L g' → (∀ x, |g' x| ≤ 1) →
        compactTransportAtomicContrast p q a b g' ≤ compactTransportAtomicContrast p q a b g) := by
  let s := atomicCarrier p q
  have hs : IsCompact s := (finite_range p).isCompact.union (finite_range q).isCompact
  let μ := compactTransportAtomicMeasure (liftSource p q) a
  let ν := compactTransportAtomicMeasure (liftTarget p q) b
  let T := compactTransportAtomicDifference p q a b
  let F := euclideanScaledFlatNorm L T
  let w (i : I) (j : J) : ℝ := 2 - (L : ℝ) * dist (p i) (q j)
  have hw (i : I) (j : J) : w i j ≤ 2 := sub_le_self _ (mul_nonneg L.coe_nonneg dist_nonneg)
  obtain ⟨z, u, v, hz, huv, _, _, hMax, _, hEq⟩ := exists_finite_partial_transport_strong_duality
    (fun i => (a i : ℝ)) (fun j => (b j : ℝ)) w (fun i => (a i).coe_nonneg) (fun j => (b j).coe_nonneg) hw
  let C := compactTransportAtomicMatrixCost L p q a b z
  let g := compactTransportDualPotential L p u
  have hg : LipschitzWith L g := compact_transport_dual_potential_lipschitz L p u
  have hgBound : ∀ x, |g x| ≤ 1 := abs_compact_transport_dual_potential_le_one L p u
  have hUpper : F ≤ ENNReal.ofReal C :=
    euclidean_scaled_flat_norm_le_atomic_matrix_cost_of_feasible L L.coe_nonneg p q a b z hz
  have hTest (f : E → ℝ) (hf : LipschitzWith L f) (hfBound : ∀ x, |f x| ≤ 1) :
      ENNReal.ofReal (compactTransportAtomicContrast p q a b f) ≤ F := by
    have h := ofReal_compact_transport_lipschitz_test_le_flat_norm hs μ ν hL hf hfBound
    change ENNReal.ofReal ((∫ x : atomicCarrier p q, f x ∂μ) -
      (∫ x : atomicCarrier p q, f x ∂ν)) ≤ F at h
    rw [integral_lifted_atomic_contrast p q a b f] at h
    exact h
  have hCostLe : C ≤ compactTransportAtomicContrast p q a b g := by
    have h := compact_transport_dual_potential_weighted_bound L p q u v (fun i => (a i : ℝ))
      (fun j => (b j : ℝ)) huv.1 huv.2.1 huv.2.2 (fun i => (a i).coe_nonneg) (fun j => (b j).coe_nonneg)
    change compactTransportAtomicMatrixCost L p q a b z ≤ compactTransportAtomicContrast p q a b g
    rw [matrix_cost_eq_mass_sub_reward]
    change (∑ i, (a i : ℝ)) + (∑ j, (b j : ℝ)) - finitePartialTransportReward w z ≤ _
    rw [hEq, finitePartialTransportPriceCost]
    unfold compactTransportAtomicContrast
    linarith only [h]
  have hFlat : F = ENNReal.ofReal C :=
    le_antisymm hUpper ((ENNReal.ofReal_le_ofReal hCostLe).trans (hTest g hg hgBound))
  have hReal : F.toReal = C :=
    (congrArg ENNReal.toReal hFlat).trans
      (ENNReal.toReal_ofReal (matrix_cost_nonneg L.coe_nonneg p q a b hz))
  have hFinite : F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hUpper
  have hTestLe (f : E → ℝ) (hf : LipschitzWith L f) (hfBound : ∀ x, |f x| ≤ 1) :
      compactTransportAtomicContrast p q a b f ≤ C :=
    ((ENNReal.ofReal_le_iff_le_toReal hFinite).mp (hTest f hf hfBound)).trans_eq hReal
  have hContrast := le_antisymm hCostLe (hTestLe g hg hgBound)
  refine ⟨z, g, hz, hg, hgBound, hFlat, hReal, hContrast, ?_, ?_⟩
  · intro z' hz'
    rw [matrix_cost_eq_mass_sub_reward, matrix_cost_eq_mass_sub_reward]
    exact sub_le_sub_left (hMax z' hz') _
  · intro f hf hfBound
    exact (hTestLe f hf hfBound).trans_eq hContrast

/-- The optimal matrix yields a genuine flat decomposition that attains the
ambient infimum of residual mass plus scaled filling mass. -/
theorem exists_compact_transport_atomic_flat_minimizing_decomposition (L : ℝ≥0) (hL : 0 < L)
    (p : I → E) (q : J → E) (a : I → ℝ≥0) (b : J → ℝ≥0) :
    ∃ d : EuclideanFlatDecomposition (compactTransportAtomicDifference p q a b),
      euclideanCurrentMass d.residual + ENNReal.ofReal (L : ℝ) * euclideanCurrentMass d.filling =
        euclideanScaledFlatNorm L (compactTransportAtomicDifference p q a b) := by
  obtain ⟨z, _, hz, _, _, hFlat, _, _, _, _⟩ := exists_compact_transport_atomic_flat_theorem L hL p q a b
  obtain ⟨d, hd⟩ :=
    exists_compact_transport_atomic_matrix_decomposition_cost_le L L.coe_nonneg p q a b z hz
  rw [← hFlat] at hd
  exact ⟨d, le_antisymm hd (euclidean_scaled_flat_norm_le_of_decomposition d)⟩

end MathLibrary.GeometricMeasureTheory
