import MathLibrary.GeometricMeasureTheory.BallMass.BallMassDistribution
import Mathlib.MeasureTheory.Measure.Dirac

open Metric MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The restriction of a measure concentrated on a measurable set, viewed as
a measure on that subtype, has exactly the original ambient pushforward.

Math Workspace anchor: h-c5a337cd197ebda7
-/
theorem map_subtype_comap_of_concentrated {X : Type*} [MeasurableSpace X] (μ : Measure X) {E : Set X} (hE : MeasurableSet E)
    (hSupport : μ Eᶜ = 0) :
    (μ.comap (Subtype.val : E → X)).map Subtype.val = μ := by
  rw [map_comap_subtype_coe hE]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  exact hSupport

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A continuous map on the compact support that distorts distances from
below by 1/L carries the ball bound A*r^s to A*(2*L)^s*r^s.

Math Workspace anchor: h-c5a337cd197ebda7
-/
theorem closedBallGrowth_map_from_compact (μ : Measure X) {E : Set X}
    (hE : IsCompact E) (hSupport : μ Eᶜ = 0) {A s L : ℝ} (hL : 0 < L)
    (hBall : ∀ x r, 0 < r → μ (closedBall x r) ≤ ENNReal.ofReal (A * r^s))
    (T : E → Y) (hT : Continuous T)
    (hLower : ∀ x x' : E, dist (x : X) x' ≤ L * dist (T x) (T x')) :
    IsCompact (range T) ∧
    ((μ.comap (Subtype.val : E → X)).map T) (range T)ᶜ = 0 ∧
    (((μ.comap (Subtype.val : E → X)).map T) univ = μ univ) ∧
    ∀ y r, 0 < r →
      ((μ.comap (Subtype.val : E → X)).map T) (closedBall y r) ≤
        ENNReal.ofReal ((A * (2*L)^s) * r^s) := by
  let μE := μ.comap (Subtype.val : E → X)
  have hAmbient : μE.map Subtype.val = μ :=
    map_subtype_comap_of_concentrated μ hE.measurableSet hSupport
  have hCompact : IsCompact (range T) := by
    letI : CompactSpace E := isCompact_iff_compactSpace.mp hE
    exact isCompact_range hT
  refine ⟨hCompact, ?_, ?_, ?_⟩
  · have hEmpty : T ⁻¹' (range T)ᶜ = ∅ := by
      apply eq_empty_iff_forall_notMem.2
      exact fun x hx => hx (mem_range_self x)
    rw [Measure.map_apply hT.measurable hCompact.measurableSet.compl, hEmpty, measure_empty]
  · change (μE.map T) univ = μ univ
    rw [Measure.map_apply hT.measurable MeasurableSet.univ, preimage_univ]
    calc
      μE univ = (μE.map (Subtype.val : E → X)) univ := by
        rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ, preimage_univ]
      _ = μ univ := congrArg (fun m : Measure X => m univ) hAmbient
  · intro y r hr
    rw [Measure.map_apply hT.measurable isClosed_closedBall.measurableSet]
    rcases (T ⁻¹' closedBall y r).eq_empty_or_nonempty with hEmpty | ⟨x₀, hx₀⟩
    · rw [hEmpty, measure_empty]
      exact zero_le _
    have hPre : T ⁻¹' closedBall y r ⊆ Subtype.val ⁻¹' closedBall (x₀ : X) (2*L*r) := by
      intro x hx
      have hTriangle : dist (T x) (T x₀) ≤ r + r := calc
        _ ≤ dist (T x) y + dist y (T x₀) := dist_triangle _ _ _
        _ ≤ _ := add_le_add hx (by rw [dist_comm]; exact hx₀)
      change dist (x : X) (x₀ : X) ≤ 2*L*r
      calc
        _ ≤ L * dist (T x) (T x₀) := hLower x x₀
        _ ≤ L * (r+r) := mul_le_mul_of_nonneg_left hTriangle hL.le
        _ = _ := by ring
    calc
      _ ≤ μE (Subtype.val ⁻¹' closedBall (x₀ : X) (2*L*r)) := measure_mono hPre
      _ = μ (closedBall (x₀ : X) (2*L*r)) := by
        rw [← Measure.map_apply continuous_subtype_val.measurable isClosed_closedBall.measurableSet,
          hAmbient]
      _ ≤ ENNReal.ofReal (A * (2*L*r)^s) := hBall _ _ (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ 2*L) hr.le, mul_assoc]

/-- A constant Lipschitz map puts all nonzero mass into one atom and
cannot preserve any ball-growth estimate with a positive exponent.

Math Workspace anchor: h-c5a337cd197ebda7
-/
theorem lipschitzWith_zero_const_and_no_closedBallGrowth {D : Type*}
    [PseudoMetricSpace D] [MeasurableSpace D]
    (μ : Measure D) (hμ : μ ≠ 0) (y : Y) {s : ℝ} (hs : 0 < s) :
    LipschitzWith 0 (fun _ : D => y) ∧
    ¬ ∃ A : ℝ, 0 < A ∧ ∀ z r, 0 < r →
      (μ.map (fun _ : D => y)) (closedBall z r) ≤ ENNReal.ofReal (A*r^s) := by
  refine ⟨LipschitzWith.const y, ?_⟩
  rintro ⟨A,hA,hBound⟩
  let ν := μ.map (fun _ : D => y)
  have hBound' (z : Y) (r : ℝ) (hr : 0 < r) :
      ν (closedBall z r) ≤ ENNReal.ofReal A * (ENNReal.ofReal r)^s := by
    simpa only [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_rpow_of_nonneg hr.le hs.le] using hBound z r hr
  have hAtom : ν {y} = 0 := measure_singleton_eq_zero_of_closedBall_growth ν hs hBound' y
  have hMass : ν {y} = μ univ := by
    rw [Measure.map_apply measurable_const (measurableSet_singleton y)]
    simp
  exact hμ (Measure.measure_univ_eq_zero.1 (hMass.symm.trans hAtom))

end MathLibrary.GeometricMeasureTheory
