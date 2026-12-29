import MathLibrary.GeometricMeasureTheory.Riesz.RieszEnergy
import MathLibrary.GeometricMeasureTheory.BallMass.BallMassDistribution

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- Finite energy gives a positive-mass Borel sublevel of the actual potential inside the set.

Math Workspace anchor: h-0246f8ade218c7e8
-/
theorem rieszPotential_exists_positive_sublevel {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
    {E : Set X} (hE : MeasurableSet E) (hSupport : μ Eᶜ = 0) (hNonzero : μ ≠ 0) {t : ℝ}
    (hEnergy : rieszEnergy μ t < ∞) :
    ∃ L : ℝ, 0 < L ∧ MeasurableSet (E ∩ {x | rieszPotential μ t x ≤ ENNReal.ofReal L}) ∧
      0 < μ (E ∩ {x | rieszPotential μ t x ≤ ENNReal.ofReal L}) := by
  have hPotential : Measurable (rieszPotential μ t) := measurable_rieszPotential μ t
  have hBorel (L : ℝ) : MeasurableSet (E ∩ {x | rieszPotential μ t x ≤ ENNReal.ofReal L}) :=
    hE.inter (measurableSet_le hPotential measurable_const)
  have hFiniteAe : ∀ᵐ x ∂μ, rieszPotential μ t x < ∞ := ae_lt_top hPotential hEnergy.ne
  have hEAe : ∀ᵐ x ∂μ, x ∈ E := ae_iff.mpr hSupport
  let A (n : ℕ) := E ∩ {x | rieszPotential μ t x ≤ ENNReal.ofReal ((n : ℝ) + 1)}
  have hCoverAe : ∀ᵐ x ∂μ, x ∈ ⋃ n, A n := by
    filter_upwards [hEAe, hFiniteAe] with x hxE hxFinite
    obtain ⟨n, hn⟩ := exists_nat_gt (rieszPotential μ t x).toReal
    refine mem_iUnion.2 ⟨n, hxE, ?_⟩
    change rieszPotential μ t x ≤ ENNReal.ofReal ((n : ℝ) + 1)
    rw [← ENNReal.ofReal_toReal hxFinite.ne]
    exact ENNReal.ofReal_le_ofReal (hn.le.trans (le_add_of_nonneg_right zero_le_one))
  by_contra hExists
  have hAnull (n : ℕ) : μ (A n) = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply le_of_not_gt
    intro hn
    exact hExists ⟨(n : ℝ) + 1, by positivity, hBorel _, hn⟩
  have hUnionNull : μ (⋃ n, A n) = 0 := measure_iUnion_null_iff.mpr hAnull
  have hCompl : μ (⋃ n, A n)ᶜ = 0 := ae_iff.mp hCoverAe
  have hUnion : MeasurableSet (⋃ n, A n) :=
    MeasurableSet.iUnion fun n => hBorel ((n : ℝ) + 1)
  have hZero : μ (univ : Set X) = 0 := by
    rw [← measure_add_measure_compl (μ := μ) hUnion, hUnionNull, hCompl, zero_add]
  exact hNonzero (Measure.measure_univ_eq_zero.mp hZero)

/-- A bound on the actual potential at the center controls the mass of each closed ball there.

Math Workspace anchor: h-0246f8ade218c7e8
-/
theorem rieszPotential_closedBall_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {t L r : ℝ} (ht : 0 < t) (hL : 0 ≤ L) (hr : 0 < r) (x : X)
    (hx : rieszPotential μ t x ≤ ENNReal.ofReal L) :
    μ (closedBall x r) ≤ ENNReal.ofReal (L * r ^ t) := by
  let p := (ENNReal.ofReal r)^t
  have hpZero : p ≠ 0 := (ENNReal.rpow_pos_of_nonneg (ENNReal.ofReal_pos.mpr hr) ht.le).ne'
  have hpTop : p ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ht.le ENNReal.ofReal_ne_top
  have hKernel (y : X) (hy : y ∈ closedBall x r) : p⁻¹ ≤ rieszKernel t x y := by
    change ((ENNReal.ofReal r)^t)⁻¹ ≤ edist x y ^ (-t)
    rw [ENNReal.rpow_neg]
    apply ENNReal.inv_le_inv.mpr
    apply ENNReal.rpow_le_rpow _ ht.le
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (by simpa only [dist_comm] using (show dist y x ≤ r from hy))
  have hLower : p⁻¹ * μ (closedBall x r) ≤ rieszPotential μ t x := by
    calc
      _ = ∫⁻ _ in closedBall x r, p⁻¹ ∂μ := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ y in closedBall x r, rieszKernel t x y ∂μ := setLIntegral_mono' measurableSet_closedBall hKernel
      _ ≤ rieszPotential μ t x := setLIntegral_le_lintegral _ _
  have h := mul_le_mul_of_nonneg_left (hLower.trans hx) (zero_le p)
  rw [ENNReal.mul_inv_cancel_left hpZero hpTop] at h
  simpa only [p, mul_comm, ENNReal.ofReal_mul hL, ENNReal.ofReal_rpow_of_nonneg hr.le ht.le] using h

/-- The measure restricted to a potential sublevel has the stated growth bound
at every center, with the doubling factor arising from the triangle inequality.

Math Workspace anchor: h-0246f8ade218c7e8
-/
theorem rieszPotential_restrict_closedBall_growth {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (E : Set X) {t L r : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (hr : 0 < r) (x : X) :
    (μ.restrict (E ∩ {z | rieszPotential μ t z ≤ ENNReal.ofReal L})) (closedBall x r) ≤
      ENNReal.ofReal ((L * (2 : ℝ)^t) * r^t) := by
  let A := E ∩ {z | rieszPotential μ t z ≤ ENNReal.ofReal L}
  change μ.restrict A (closedBall x r) ≤ _
  by_cases hMeet : (closedBall x r ∩ A).Nonempty
  · obtain ⟨z, hzBall, hzA⟩ := hMeet
    have hSub : closedBall x r ⊆ closedBall z (2*r) := by
      intro y hy
      change dist y z ≤ 2*r
      have hyx : dist y x ≤ r := hy
      have hxz : dist x z ≤ r := by simpa only [dist_comm] using (show dist z x ≤ r from hzBall)
      linarith only [dist_triangle y x z, hyx, hxz]
    calc
      μ.restrict A (closedBall x r) ≤ μ (closedBall z (2*r)) :=
        (Measure.restrict_le_self _).trans (measure_mono hSub)
      _ ≤ ENNReal.ofReal (L * (2*r)^t) := rieszPotential_closedBall_le μ ht hL (by positivity) z hzA.2
      _ = _ := by rw [Real.mul_rpow zero_le_two hr.le, mul_assoc]
  · rw [Measure.restrict_apply measurableSet_closedBall, not_nonempty_iff_eq_empty.mp hMeet, measure_empty]
    exact zero_le _

/-- Finite Riesz energy implies strictly positive Hausdorff measure at that
exponent and the corresponding lower bound on Hausdorff dimension.

Math Workspace anchor: h-0246f8ade218c7e8
-/
theorem hausdorffMeasure_pos_and_le_dimH_of_finite_rieszEnergy {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
    {E : Set X} (hE : MeasurableSet E) (hSupport : μ Eᶜ = 0) (hNonzero : μ ≠ 0) {t : ℝ}
    (ht : 0 < t) (hEnergy : rieszEnergy μ t < ∞) : 0 < μH[t] E ∧ ENNReal.ofReal t ≤ dimH E := by
  obtain ⟨L, hL, hA, hPos⟩ := rieszPotential_exists_positive_sublevel μ hE hSupport hNonzero hEnergy
  let A := E ∩ {z | rieszPotential μ t z ≤ ENNReal.ofReal L}
  let ν := μ.restrict A
  have hνSupport : ν Eᶜ = 0 := by
    change μ.restrict A Eᶜ = 0
    rw [Measure.restrict_apply' hA]
    have hEmpty : Eᶜ ∩ A = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx => hx.1 hx.2.1
    rw [hEmpty, measure_empty]
  have hνNonzero : ν ≠ 0 := by
    apply Measure.measure_univ_ne_zero.mp
    change μ.restrict A univ ≠ 0
    rw [Measure.restrict_apply_univ]
    exact hPos.ne'
  have hGrowth : ∀ (x : X) (r : ℝ), 0 < r →
      ν (closedBall x r) ≤ ENNReal.ofReal ((L * (2 : ℝ)^t) * r^t) :=
    fun x r hr => rieszPotential_restrict_closedBall_growth μ E ht hL.le hr x
  exact (ball_mass_distribution_content_measure_and_dim ν hE hνSupport hνNonzero
    (show 0 < L * (2 : ℝ)^t by positivity) ht hGrowth).2

end MathLibrary.GeometricMeasureTheory
