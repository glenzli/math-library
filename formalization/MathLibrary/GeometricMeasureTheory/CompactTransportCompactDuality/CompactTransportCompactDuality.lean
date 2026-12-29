import MathLibrary.GeometricMeasureTheory.CompactTransportCompactDuality.CompactTransportAtomicDuality
import MathLibrary.GeometricMeasureTheory.CompactTransportCompactDuality.CompactTransportCostSublevels
import MathLibrary.GeometricMeasureTheory.CompactTransportCompactDuality.CompactTransportFiniteAtomicPushforward
import MathLibrary.GeometricMeasureTheory.CompactTransportCompactDuality.CompactTransportWeakQuantization
import MathLibrary.GeometricMeasureTheory.CompactPartialTransportAttainment.CompactPartialCouplingMinimum
import MathLibrary.GeometricMeasureTheory.CompactPartialTransportAttainment.CompactPartialTransportTestMaximum
import MathLibrary.GeometricMeasureTheory.CompactTransportFlatQuantization.CompactTransportFiniteQuantization
import MathLibrary.GeometricMeasureTheory.CompactTransportPlanFlatBounds.CompactTransportWeakDuality

/-! # Strong duality for actual partial transport on a compact carrier -/

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

variable {K : Type*} [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]

private def testRead (μ ν : FiniteMeasure K) (f : K →ᵇ ℝ) : ℝ :=
  (∫ x, f x ∂μ.toMeasure) - ∫ x, f x ∂ν.toMeasure

/-- The actual finite-measure partial transport minimum on a compact metric
carrier equals the attained maximum over its genuine bounded Lipschitz tests. -/
theorem exists_compact_transport_plan_test_duality (L : ℝ≥0) (μ ν : FiniteMeasure K) :
    ∃ (π : FiniteMeasure (K × K)) (f : K →ᵇ ℝ),
      IsPartialTransportCoupling μ.toMeasure ν.toMeasure π.toMeasure ∧
      f ∈ partialTransportTests K L ∧
      partialTransportCouplingCost L μ.toMeasure ν.toMeasure π.toMeasure =
        ((∫ x, f x ∂μ.toMeasure) - ∫ x, f x ∂ν.toMeasure) ∧
      (∀ ρ : Measure (K × K), IsPartialTransportCoupling μ.toMeasure ν.toMeasure ρ →
        partialTransportCouplingCost L μ.toMeasure ν.toMeasure π.toMeasure ≤
          partialTransportCouplingCost L μ.toMeasure ν.toMeasure ρ) ∧
      (∀ g ∈ partialTransportTests K L,
        ((∫ x, g x ∂μ.toMeasure) - ∫ x, g x ∂ν.toMeasure) ≤
          ((∫ x, f x ∂μ.toMeasure) - ∫ x, f x ∂ν.toMeasure)) := by
  obtain ⟨π, hπ, hMin⟩ := exists_min_partial_transport_coupling (L : ℝ) μ ν
  obtain ⟨f, hf, hMax⟩ := exists_max_partial_transport_test L μ ν
  refine ⟨π, f, hπ, hf, le_antisymm ?_
    (partial_transport_test_le_coupling_cost hπ f hf.2 hf.1), hMin, hMax⟩
  let ε (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεZero : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose q hq hRange _hIdem hClose _hCells using fun n =>
    exists_compact_transport_finite_quantization (K := K) (hε n)
  have hMove (n : ℕ) (x : K) : dist x (q n x) ≤ ε n :=
    (hClose n x).trans (half_le_self (hε n).le)
  let μq (n : ℕ) := μ.map (q n)
  let νq (n : ℕ) := ν.map (q n)
  have hμq : Tendsto μq atTop (𝓝 μ) := finite_measure_tendsto_map_of_distance_le μ hq hεZero hMove
  have hνq : Tendsto νq atTop (𝓝 ν) := finite_measure_tendsto_map_of_distance_le ν hq hεZero hMove
  have hAtomic (n : ℕ) : ∃ (ρ : FiniteMeasure (K × K)) (g : K →ᵇ ℝ),
      IsPartialTransportCoupling (μq n).toMeasure (νq n).toMeasure ρ.toMeasure ∧
      g ∈ partialTransportTests K L ∧
      partialTransportCouplingCost L (μq n).toMeasure (νq n).toMeasure ρ.toMeasure =
        testRead (μq n) (νq n) g := by
    letI : Fintype ↥(range (q n)) := (hRange n).fintype
    let p : range (q n) → K := Subtype.val
    let a (i : range (q n)) := μq n {(i : K)}
    let b (i : range (q n)) := νq n {(i : K)}
    have hPos : (μq n).toMeasure = compactTransportAtomicMeasure p a :=
      finite_measure_map_eq_compact_transport_atomic_measure μ (hq n) (hRange n)
    have hNeg : (νq n).toMeasure = compactTransportAtomicMeasure p b :=
      finite_measure_map_eq_compact_transport_atomic_measure ν (hq n) (hRange n)
    obtain ⟨ρ, g, hρ, hLip, hBound, hCost⟩ := exists_compact_transport_atomic_plan_and_test L p p a b
    exact ⟨ρ, g, by simpa only [hPos, hNeg] using hρ, ⟨hBound, hLip⟩,
      by simpa only [testRead, hPos, hNeg] using hCost⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let B := μ.toMeasure.real univ + ν.toMeasure.real univ
  have hLimit : Tendsto (fun n => testRead μ ν f + (L : ℝ) * ε n * B) atTop (𝓝 (testRead μ ν f)) := by
    have h : Tendsto (fun n => testRead μ ν f + (L : ℝ) * ε n * B) atTop
        (𝓝 (testRead μ ν f + (L : ℝ) * 0 * B)) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.mul hεZero).mul tendsto_const_nhds)
    simpa only [mul_zero, zero_mul, add_zero] using h
  have hEventually : ∀ᶠ n in atTop, testRead μ ν f + (L : ℝ) * ε n * B < testRead μ ν f + δ :=
    (tendsto_order.mp hLimit).2 _ (lt_add_of_pos_right _ hδ)
  have hPlans : ∀ᶠ n in atTop, ∃ ρ : FiniteMeasure (K × K),
      IsPartialTransportCoupling (μq n).toMeasure (νq n).toMeasure ρ.toMeasure ∧
      partialTransportCouplingCost L (μq n).toMeasure (νq n).toMeasure ρ.toMeasure ≤ testRead μ ν f + δ := by
    filter_upwards [hEventually] with n hn
    obtain ⟨ρ, g, hρ, hg, hCost⟩ := hAtomic n
    refine ⟨ρ, hρ, ?_⟩
    rw [hCost]
    refine le_of_lt ((show testRead (μq n) (νq n) g ≤ testRead μ ν f + (L : ℝ) * ε n * B from ?_).trans_lt hn)
    have hPos := (abs_le.mp (finite_measure_map_lipschitz_integral_error_le μ (hq n) g hg.2 (hMove n))).2
    have hNeg := (abs_le.mp (finite_measure_map_lipschitz_integral_error_le ν (hq n) g hg.2 (hMove n))).1
    have hOnCarrier := hMax g hg
    dsimp only [testRead, μq, νq] at *
    rw [show (L : ℝ) * ε n * B = (L : ℝ) * ε n * μ.toMeasure.real univ +
       (L : ℝ) * ε n * ν.toMeasure.real univ by simp only [B, mul_add]]
    linarith only [hPos, hNeg, hOnCarrier]
  obtain ⟨ρ, hρ, hCost⟩ := exists_partial_transport_coupling_cost_le_of_tendsto hμq hνq
    (fun n => (finite_measure_map_mass_eq μ (hq n)).le)
    (fun n => (finite_measure_map_mass_eq ν (hq n)).le) hPlans
  exact (hMin ρ.toMeasure hρ).trans hCost

end MathLibrary.GeometricMeasureTheory
