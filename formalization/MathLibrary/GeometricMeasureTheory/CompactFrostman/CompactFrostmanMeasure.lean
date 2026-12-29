import MathLibrary.GeometricMeasureTheory.CompactFrostman.DyadicEventualBallGrowth
import MathLibrary.GeometricMeasureTheory.CompactFrostman.ClosedBallGrowthWeakLimit
import MathLibrary.GeometricMeasureTheory.BallMass.BallMassDistribution

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Frostman's compact-set bound with the exact diameter-cost convention:
the measure has mass at least d^(-s/2) times the Hausdorff content and
ball-growth constant 5^d*2^s.

Math Workspace anchor: h-4d74a853257db385
-/
theorem exists_compact_frostman_measure {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) {s : ℝ}
    (hs : 0 < s) (hHausdorff : 0 < μH[s] E) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ Eᶜ = 0 ∧
      ENNReal.ofReal ((d : ℝ)^(-s/2))*hausdorffContent s E ≤ μ E ∧
      ∀ x r, 0 < r → μ (closedBall x r) ≤ ENNReal.ofReal (((5 : ℝ)^d*(2 : ℝ)^s)*r^s) := by
  obtain ⟨q,hRoot⟩ := exists_dyadicEuclideanCube_containing_bounded hE.isBounded
  let A := ENNReal.ofReal ((d : ℝ)^(-s/2))*hausdorffContent s E
  let M := A.toReal
  let C := (5 : ℝ)^d*(2 : ℝ)^s
  have hLower (N : ℕ) : A ≤ ENNReal.ofReal ((DyadicEuclideanCube.partition s).capacity E N q) :=
    dyadic_capacity_ge_scaled_hausdorffContent hd hs q hRoot N
  have hAFinite : A ≠ ∞ := ((hLower 0).trans_lt ENNReal.ofReal_lt_top).ne
  have hContent : hausdorffContent s E ≠ 0 := fun h =>
    hHausdorff.ne' (hausdorffMeasure_eq_zero_of_hausdorffContent_eq_zero hs h)
  have hdPos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hA : A ≠ 0 := mul_ne_zero (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hdPos _)).ne' hContent
  have hM : 0 < M := ENNReal.toReal_pos hA hAFinite
  have hMA : ENNReal.ofReal M = A := ENNReal.ofReal_toReal hAFinite
  have hCap (N : ℕ) : M ≤ (DyadicEuclideanCube.partition s).capacity E N q := by
    have hNonneg := (DyadicEuclideanCube.partition s).capacity_nonneg E N q
    simpa only [M,ENNReal.toReal_ofReal hNonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (hLower N)
  obtain ⟨μN,hTotal,hEventually⟩ := exists_approximate_dyadic_measures hs q hRoot hM.le hCap
  let p (N : ℕ) : ProbabilityMeasure E :=
    ⟨A⁻¹ • μN N, ⟨by
      rw [Measure.smul_apply,smul_eq_mul,hTotal N,hMA,ENNReal.inv_mul_cancel hA hAFinite]⟩⟩
  have hNormalized (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) (hr : 0 < r) :
      ∀ᶠ N in atTop, (p N : Measure E) (Subtype.val ⁻¹' closedBall x r) ≤
        ENNReal.ofReal ((C/M)*r^s) := by
    filter_upwards [hEventually x r hr] with N hN
    change (A⁻¹ • μN N) (Subtype.val ⁻¹' closedBall x r) ≤ _
    rw [Measure.smul_apply,smul_eq_mul]
    calc
      _ ≤ A⁻¹ * ENNReal.ofReal (C*r^s) := mul_le_mul_right hN _
      _ = _ := by
        rw [← hMA,← ENNReal.ofReal_inv_of_pos hM,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hM.le)]
        congr 1
        ring
  obtain ⟨ν,hLimit⟩ := exists_probabilityMeasure_with_eventual_closedBallGrowth hE p hs.le hNormalized
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := A • (ν : Measure E).map Subtype.val
  have hWhole : μ univ = A := by
    change (A • (ν : Measure E).map Subtype.val) univ = A
    rw [Measure.smul_apply,Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ,
      preimage_univ,measure_univ,smul_eq_mul,mul_one]
  have hSupport : μ Eᶜ = 0 := by
    change (A • (ν : Measure E).map Subtype.val) Eᶜ = 0
    have hEmpty : (Subtype.val : E → EuclideanSpace ℝ (Fin d)) ⁻¹' Eᶜ = ∅ :=
      eq_empty_iff_forall_notMem.2 (fun x hx => hx x.property)
    rw [Measure.smul_apply,Measure.map_apply continuous_subtype_val.measurable hE.measurableSet.compl,
      hEmpty,measure_empty,smul_eq_mul,mul_zero]
  have hPositive : μ ≠ 0 := by
    apply Measure.measure_univ_ne_zero.1
    exact hWhole.symm ▸ hA
  have hMass : μ E = A := by
    simpa only [hSupport,add_zero,hWhole] using measure_add_measure_compl (μ := μ) hE.measurableSet
  refine ⟨μ,⟨hWhole.symm ▸ lt_top_iff_ne_top.mpr hAFinite⟩,hPositive,hSupport,hMass.ge,?_⟩
  intro x r hr
  change (A • (ν : Measure E).map Subtype.val) (closedBall x r) ≤ ENNReal.ofReal (C*r^s)
  rw [Measure.smul_apply,Measure.map_apply continuous_subtype_val.measurable
      isClosed_closedBall.measurableSet,smul_eq_mul]
  calc
    _ ≤ A * ENNReal.ofReal ((C/M)*r^s) := mul_le_mul_right (hLimit x r hr) _
    _ = _ := by
      rw [← hMA,← ENNReal.ofReal_mul hM.le]
      congr 1
      field_simp [hM.ne']

/-- The converse requires any positive closed-ball growth constant, as in
the mass distribution principle.

Math Workspace anchor: h-4d74a853257db385
-/
theorem hausdorffMeasure_pos_iff_exists_compact_frostman_measure {d : ℕ} (hd : 0 < d)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) {s : ℝ} (hs : 0 < s) :
    0 < μH[s] E ↔
      ∃ (μ : Measure (EuclideanSpace ℝ (Fin d))) (A : ℝ),
        IsFiniteMeasure μ ∧ μ ≠ 0 ∧ μ Eᶜ = 0 ∧ 0 < A ∧
        ∀ x r, 0 < r → μ (closedBall x r) ≤ ENNReal.ofReal (A*r^s) := by
  constructor
  · intro h
    obtain ⟨μ,hFinite,hNonzero,hSupport,_,hBall⟩ := exists_compact_frostman_measure hd hE hs h
    exact ⟨μ,(5 : ℝ)^d*(2 : ℝ)^s,hFinite,hNonzero,hSupport,by positivity,hBall⟩
  · rintro ⟨μ,A,hFinite,hNonzero,hSupport,hA,hBall⟩
    letI : IsFiniteMeasure μ := hFinite
    exact (ball_mass_distribution_content_measure_and_dim μ hE.measurableSet hSupport hNonzero
      hA hs hBall).2.1

end MathLibrary.GeometricMeasureTheory
