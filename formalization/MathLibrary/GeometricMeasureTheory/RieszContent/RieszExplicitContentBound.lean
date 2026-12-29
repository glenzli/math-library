import MathLibrary.GeometricMeasureTheory.Riesz.RieszEnergyDimension

open MeasureTheory Metric Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

/-- The real-distance Riesz kernel is strictly positive on every pair, so a measure of
positive total mass has strictly positive energy, including the case of infinite energy.

Math Workspace anchor: h-6b446649b9bad2bd
-/
theorem rieszEnergy_pos_of_univ_pos {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 < t) (hMass : 0 < μ univ) : 0 < rieszEnergy μ t := by
  have hKernel (z : X × X) : 0 < rieszKernel t z.1 z.2 := by
    rw [rieszKernel, ENNReal.rpow_neg]
    exact ENNReal.inv_pos.mpr (ENNReal.rpow_ne_top_of_nonneg ht.le (edist_ne_top _ _))
  have hFull : Function.support (fun z : X × X => rieszKernel t z.1 z.2) = univ :=
    eq_univ_of_forall fun z => (hKernel z).ne'
  rw [rieszEnergy_eq_lintegral_prod, lintegral_pos_iff_support (measurable_rieszKernel t), hFull,
    ← univ_prod_univ, Measure.prod_prod]
  exact ENNReal.mul_pos hMass.ne' hMass.ne'

/-- Markov's inequality at the precise threshold (2I/M) leaves at least half
the total mass in the Borel sublevel inside the set of concentration.

Math Workspace anchor: h-6b446649b9bad2bd
-/
theorem rieszPotential_twiceMean_sublevel {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
    {E : Set X} (hE : MeasurableSet E) (hSupport : μ Eᶜ = 0) {t : ℝ} (ht : 0 < t)
    (hMass : 0 < μ univ) (hEnergy : rieszEnergy μ t < ∞) :
    let M := (μ univ).toReal
    let I := (rieszEnergy μ t).toReal
    let A := E ∩ {x | rieszPotential μ t x ≤ ENNReal.ofReal (2*I/M)}
    MeasurableSet A ∧ ENNReal.ofReal (M/2) ≤ μ A := by
  let M := (μ univ).toReal
  let I := (rieszEnergy μ t).toReal
  let L := 2*I/M
  let A := E ∩ {x | rieszPotential μ t x ≤ ENNReal.ofReal L}
  have hM : 0 < M := ENNReal.toReal_pos hMass.ne' (measure_ne_top μ univ)
  have hI : 0 < I := ENNReal.toReal_pos (rieszEnergy_pos_of_univ_pos μ ht hMass).ne' hEnergy.ne
  have hL : 0 < L := div_pos (mul_pos zero_lt_two hI) hM
  have hPotential := measurable_rieszPotential μ t
  have hA : MeasurableSet A := hE.inter (measurableSet_le hPotential measurable_const)
  let bad := {x | ENNReal.ofReal L < rieszPotential μ t x}
  have hBad : μ bad ≤ ENNReal.ofReal (M/2) := by
    calc
      _ ≤ μ {x | ENNReal.ofReal L ≤ rieszPotential μ t x} := measure_mono (fun x hx =>
        (show ENNReal.ofReal L < rieszPotential μ t x from hx).le)
      _ ≤ rieszEnergy μ t / ENNReal.ofReal L :=
        meas_ge_le_lintegral_div hPotential.aemeasurable (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top
      _ = _ := by
        rw [← ENNReal.ofReal_toReal hEnergy.ne, ← ENNReal.ofReal_div_of_pos hL]
        congr 1
        change I / L = M/2
        dsimp only [L]
        field_simp [hI.ne',hM.ne']
  have hSubset : Aᶜ ⊆ Eᶜ ∪ bad := by
    intro x hx
    by_cases hxE : x ∈ E
    · right
      change ENNReal.ofReal L < rieszPotential μ t x
      exact lt_of_not_ge fun h => hx ⟨hxE,h⟩
    · exact Or.inl hxE
  have hCompl : μ Aᶜ ≤ ENNReal.ofReal (M/2) := by
    calc
      _ ≤ μ (Eᶜ ∪ bad) := measure_mono hSubset
      _ ≤ μ Eᶜ + μ bad := measure_union_le _ _
      _ ≤ _ := by simpa only [hSupport, zero_add] using hBad
  have hHalfNonneg : 0 ≤ M/2 := div_nonneg hM.le zero_le_two
  have hSplit : ENNReal.ofReal (M/2) + ENNReal.ofReal (M/2) = ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_add hHalfNonneg hHalfNonneg, show M/2 + M/2 = M by ring]
  have hAdd : ENNReal.ofReal (M/2) + ENNReal.ofReal (M/2) ≤ μ A + ENNReal.ofReal (M/2) := by
    calc
      _ = ENNReal.ofReal M := hSplit
      _ = μ univ := ENNReal.ofReal_toReal (measure_ne_top μ univ)
      _ = μ A + μ Aᶜ := (measure_add_measure_compl hA).symm
      _ ≤ _ := add_le_add (le_refl (μ A)) hCompl
  exact ⟨hA, (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hAdd⟩

/-- The genuine Hausdorff content without a diameter cutoff is at least
(M^2/(2^{t+2}I)), where (M) is the total mass and (I) the finite Riesz energy.

Math Workspace anchor: h-6b446649b9bad2bd
-/
theorem hausdorffContent_lower_of_rieszEnergy {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (μ : Measure X) [IsFiniteMeasure μ]
    {E : Set X} (hE : MeasurableSet E) (hSupport : μ Eᶜ = 0) {t : ℝ} (ht : 0 < t)
    (hMass : 0 < μ univ) (hEnergy : rieszEnergy μ t < ∞) :
    let M := (μ univ).toReal
    let I := (rieszEnergy μ t).toReal
    0 < ENNReal.ofReal (M^2 / ((2 : ℝ)^(t+2) * I)) ∧
      ENNReal.ofReal (M^2 / ((2 : ℝ)^(t+2) * I)) ≤ hausdorffContent t E := by
  let M := (μ univ).toReal
  let I := (rieszEnergy μ t).toReal
  let L := 2*I/M
  let A := E ∩ {x | rieszPotential μ t x ≤ ENNReal.ofReal L}
  let ν := μ.restrict A
  have hM : 0 < M := ENNReal.toReal_pos hMass.ne' (measure_ne_top μ univ)
  have hI : 0 < I := ENNReal.toReal_pos (rieszEnergy_pos_of_univ_pos μ ht hMass).ne' hEnergy.ne
  have hL : 0 < L := div_pos (mul_pos zero_lt_two hI) hM
  have hGrowth : 0 < L * (2 : ℝ)^t := by positivity
  have hHalf : ENNReal.ofReal (M/2) ≤ μ A :=
    (rieszPotential_twiceMean_sublevel μ hE hSupport ht hMass hEnergy).2
  have hν : ν E = μ A := by
    change μ.restrict A E = μ A
    rw [Measure.restrict_apply hE, inter_eq_right.mpr inter_subset_left]
  have hBall (x : X) (r : ℝ) (hr : 0 < r) :
      ν (closedBall x r) ≤ ENNReal.ofReal (L * (2 : ℝ)^t) * (ENNReal.ofReal r)^t := by
    rw [ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_mul hGrowth.le]
    exact rieszPotential_restrict_closedBall_growth μ E ht hL.le hr x
  have hScale : (M/2) / (L * (2 : ℝ)^t) = M^2 / ((2 : ℝ)^(t+2) * I) := by
    rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ)), Real.rpow_two]
    dsimp only [L]
    have hPower : 0 < (2 : ℝ)^t := by positivity
    field_simp [hI.ne',hM.ne',hPower.ne']
  have hPositive : 0 < ENNReal.ofReal (M^2 / ((2 : ℝ)^(t+2) * I)) := ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨hPositive, ?_⟩
  calc
    ENNReal.ofReal (M^2 / ((2 : ℝ)^(t+2) * I)) =
        ENNReal.ofReal (M/2) / ENNReal.ofReal (L * (2 : ℝ)^t) := by
      rw [← hScale, ENNReal.ofReal_div_of_pos hGrowth]
    _ ≤ ν E / ENNReal.ofReal (L * (2 : ℝ)^t) := by
      rw [hν]
      exact ENNReal.div_le_div_right hHalf _
    _ ≤ hausdorffContent t E := hausdorffContent_lower_of_closedBall_growth ν hGrowth ht hBall E

end MathLibrary.GeometricMeasureTheory
