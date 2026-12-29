import MathLibrary.GeometricMeasureTheory.FractionalPolarVariation.BVSignedTestIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! # Partial Borel couplings between the separated intervals of Exercise 35.2 -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace MathLibrary.GeometricMeasureTheory

/-- Lebesgue measure with density two on the actual closed interval [0,1]. -/
def separatedPositiveMeasure : Measure ℝ := (2 : ℝ≥0) • volume.restrict (Icc 0 1)

/-- Lebesgue measure with density one on the actual closed interval [a,a+1]. -/
def separatedNegativeMeasure (a : ℝ) : Measure ℝ := volume.restrict (Icc a (a + 1))

theorem separated_positive_measure_mass : separatedPositiveMeasure univ = 2 := by
  rw [separatedPositiveMeasure, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num [ENNReal.smul_def, smul_eq_mul]

theorem separated_negative_measure_mass (a : ℝ) : separatedNegativeMeasure a univ = 1 := by
  rw [separatedNegativeMeasure, Measure.restrict_apply_univ, Real.volume_Icc, add_sub_cancel_left,
    ENNReal.ofReal_one]

instance : IsFiniteMeasure separatedPositiveMeasure :=
  ⟨by rw [separated_positive_measure_mass]; norm_num⟩

instance (a : ℝ) : IsFiniteMeasure (separatedNegativeMeasure a) :=
  ⟨by rw [separated_negative_measure_mass]; exact ENNReal.one_lt_top⟩

/-- The signed source measure appearing in the flat norm of the exercise. -/
def separatedIntervalSource (a : ℝ) : SignedMeasure ℝ :=
  separatedPositiveMeasure.toSignedMeasure - (separatedNegativeMeasure a).toSignedMeasure

theorem separated_interval_measures_mutuallySingular {a : ℝ} (ha : 1 < a) :
    separatedPositiveMeasure ⟂ₘ separatedNegativeMeasure a := by
  refine ⟨Icc a (a + 1), measurableSet_Icc, ?_, ?_⟩
  · have hempty : Icc a (a + 1) ∩ Icc (0 : ℝ) 1 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (not_le_of_gt ha) (hx.1.1.trans hx.2.2)
    rw [separatedPositiveMeasure, Measure.smul_apply, Measure.restrict_apply measurableSet_Icc,
      hempty, measure_empty, smul_zero]
  · rw [separatedNegativeMeasure, Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self,
      measure_empty]

theorem separated_interval_source_jordan_parts {a : ℝ} (ha : 1 < a) :
    (separatedIntervalSource a).toJordanDecomposition.posPart = separatedPositiveMeasure ∧
      (separatedIntervalSource a).toJordanDecomposition.negPart = separatedNegativeMeasure a := by
  let j : JordanDecomposition ℝ :=
    ⟨separatedPositiveMeasure, separatedNegativeMeasure a, separated_interval_measures_mutuallySingular ha⟩
  have hj : (separatedIntervalSource a).toJordanDecomposition = j :=
    SignedMeasure.toJordanDecomposition_eq (show separatedIntervalSource a = j.toSignedMeasure from rfl)
  rw [hj]
  exact ⟨rfl, rfl⟩

theorem separated_interval_source_mass {a : ℝ} (ha : 1 < a) :
    (separatedIntervalSource a).totalVariation univ = 3 := by
  obtain ⟨hp, hn⟩ := separated_interval_source_jordan_parts ha
  rw [SignedMeasure.totalVariation, hp, hn, Measure.add_apply, separated_positive_measure_mass,
    separated_negative_measure_mass]
  norm_num

theorem separated_interval_source_compact_carrier {a : ℝ} (ha : 1 < a) :
    IsCompact (Icc (0 : ℝ) 1 ∪ Icc a (a + 1)) ∧
      (separatedIntervalSource a).totalVariation (Icc (0 : ℝ) 1 ∪ Icc a (a + 1))ᶜ = 0 := by
  refine ⟨isCompact_Icc.union isCompact_Icc, ?_⟩
  obtain ⟨hp, hn⟩ := separated_interval_source_jordan_parts ha
  let L := Icc (0 : ℝ) 1
  let R := Icc a (a + 1)
  have hm : MeasurableSet (L ∪ R)ᶜ := (measurableSet_Icc.union measurableSet_Icc).compl
  have hL : (L ∪ R)ᶜ ∩ L = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx => hx.1 (Or.inl hx.2)
  have hR : (L ∪ R)ᶜ ∩ R = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx => hx.1 (Or.inr hx.2)
  rw [SignedMeasure.totalVariation, hp, hn]
  change ((2 : ℝ≥0) • (volume : Measure ℝ).restrict L + volume.restrict R) (L ∪ R)ᶜ = 0
  simp only [Measure.add_apply, Measure.smul_apply, Measure.restrict_apply hm, hL, hR,
    measure_empty, smul_zero, add_zero]

theorem separated_interval_source_test_integral {a : ℝ} (ha : 1 < a) (φ : ℝ → ℝ) :
    bvSignedTestIntegral (separatedIntervalSource a) φ =
      2 * (∫ x in Icc (0 : ℝ) 1, φ x) - ∫ x in Icc a (a + 1), φ x := by
  obtain ⟨hp, hn⟩ := separated_interval_source_jordan_parts ha
  rw [bvSignedTestIntegral, hp, hn, separatedPositiveMeasure, separatedNegativeMeasure]
  norm_num [NNReal.smul_def, smul_eq_mul]

/-- A genuine positive Borel measure on the real product, whose two pushforward
marginals are dominated by the specified measures. -/
def IsSeparatedIntervalPartialCoupling (a : ℝ) (π : Measure (ℝ × ℝ)) : Prop :=
  π.map Prod.fst ≤ separatedPositiveMeasure ∧ π.map Prod.snd ≤ separatedNegativeMeasure a

theorem separated_interval_plan_mass_le_one {a : ℝ} {π : Measure (ℝ × ℝ)}
    (hπ : IsSeparatedIntervalPartialCoupling a π) : π univ ≤ 1 := by
  have h := Measure.le_iff.1 hπ.2 univ MeasurableSet.univ
  rwa [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
    separated_negative_measure_mass] at h

theorem separated_interval_plan_isFinite {a : ℝ} {π : Measure (ℝ × ℝ)}
    (hπ : IsSeparatedIntervalPartialCoupling a π) : IsFiniteMeasure π :=
  ⟨(separated_interval_plan_mass_le_one hπ).trans_lt ENNReal.one_lt_top⟩

theorem separated_interval_plan_ae_mem {a : ℝ} {π : Measure (ℝ × ℝ)}
    (hπ : IsSeparatedIntervalPartialCoupling a π) :
    ∀ᵐ x ∂π, x ∈ Icc (0 : ℝ) 1 ×ˢ Icc a (a + 1) := by
  have hPositive : ∀ᵐ x ∂separatedPositiveMeasure, x ∈ Icc (0 : ℝ) 1 :=
    Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (2 : ℝ≥0)
  have hNegative : ∀ᵐ x ∂separatedNegativeMeasure a, x ∈ Icc a (a + 1) :=
    ae_restrict_mem measurableSet_Icc
  have hLeft := ae_of_ae_map measurable_fst.aemeasurable (ae_mono hπ.1 hPositive)
  have hRight := ae_of_ae_map measurable_snd.aemeasurable (ae_mono hπ.2 hNegative)
  filter_upwards [hLeft, hRight] with x hx hy using ⟨hx, hy⟩

theorem separated_interval_plan_compact_support {a : ℝ} {π : Measure (ℝ × ℝ)}
    (hπ : IsSeparatedIntervalPartialCoupling a π) :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc a (a + 1)) ∧ π (Icc (0 : ℝ) 1 ×ˢ Icc a (a + 1))ᶜ = 0 :=
  ⟨isCompact_Icc.prod isCompact_Icc, mem_ae_iff.1 (separated_interval_plan_ae_mem hπ)⟩

theorem separated_interval_plan_distance_bounds {a : ℝ} {π : Measure (ℝ × ℝ)}
    (ha : 1 < a) (hπ : IsSeparatedIntervalPartialCoupling a π) :
    ∀ᵐ x ∂π, a - 1 ≤ dist x.1 x.2 ∧ dist x.1 x.2 ≤ a + 1 := by
  filter_upwards [separated_interval_plan_ae_mem hπ] with x hx
  rcases hx with ⟨hx, hy⟩
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hx.2, hy.1] : x.1 - x.2 ≤ 0)]
  exact ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩

theorem separated_interval_plan_distance_integrable {a : ℝ} {π : Measure (ℝ × ℝ)}
    (ha : 1 < a) (hπ : IsSeparatedIntervalPartialCoupling a π) :
    Integrable (fun x => dist x.1 x.2) π := by
  letI := separated_interval_plan_isFinite hπ
  refine (integrable_const (a + 1)).mono' (continuous_fst.dist continuous_snd).aestronglyMeasurable ?_
  filter_upwards [separated_interval_plan_distance_bounds ha hπ] with x hx
  simpa only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using hx.2

/-- The actual partial-coupling cost is the two unmatched masses plus the
integral of transport distance against the chosen positive measure. -/
def separatedIntervalCouplingCost (scale a : ℝ) (π : Measure (ℝ × ℝ)) : ℝ :=
  separatedPositiveMeasure.real univ + (separatedNegativeMeasure a).real univ -
    2 * π.real univ + scale * ∫ x, dist x.1 x.2 ∂π

theorem separated_interval_cost_lower {scale a : ℝ} {π : Measure (ℝ × ℝ)}
    (hscale : 0 ≤ scale) (ha : 1 < a) (hπ : IsSeparatedIntervalPartialCoupling a π) :
    3 + (scale * (a - 1) - 2) * π.real univ ≤ separatedIntervalCouplingCost scale a π := by
  letI := separated_interval_plan_isFinite hπ
  have hI : (a - 1) * π.real univ ≤ ∫ x, dist x.1 x.2 ∂π := by
    have hh := integral_mono_ae (integrable_const (a - 1))
      (separated_interval_plan_distance_integrable ha hπ)
      ((separated_interval_plan_distance_bounds ha hπ).mono fun _ h => h.1)
    simpa only [integral_const, smul_eq_mul, mul_comm] using hh
  have hScaled := mul_le_mul_of_nonneg_left hI hscale
  simp only [separatedIntervalCouplingCost, Measure.real, separated_positive_measure_mass,
    separated_negative_measure_mass, ENNReal.toReal_ofNat, ENNReal.toReal_one]
  change 3 + (scale * (a - 1) - 2) * π.real univ ≤
    2 + 1 - 2 * π.real univ + scale * ∫ x, dist x.1 x.2 ∂π
  linarith only [hScaled]

theorem separated_interval_zero_plan_feasible (a : ℝ) :
    IsSeparatedIntervalPartialCoupling a 0 := by
  simp only [IsSeparatedIntervalPartialCoupling, Measure.map_zero]
  exact ⟨bot_le, bot_le⟩

theorem separated_interval_zero_plan_cost (scale a : ℝ) :
    separatedIntervalCouplingCost scale a 0 = 3 := by
  norm_num [separatedIntervalCouplingCost, Measure.real, separated_positive_measure_mass,
    separated_negative_measure_mass]

/-- The strict separation makes every positive-mass plan cost more than three. -/
theorem separated_interval_nonzero_plan_cost_gt_three {scale a : ℝ} {π : Measure (ℝ × ℝ)}
    (hscale : 0 < scale) (hgap : 1 + 2 / scale < a)
    (hπ : IsSeparatedIntervalPartialCoupling a π) (hne : π ≠ 0) :
    3 < separatedIntervalCouplingCost scale a π := by
  have ha : 1 < a := by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hscale]
  have hCoeff : 0 < scale * (a - 1) - 2 := by
    apply sub_pos.mpr
    simpa only [mul_comm] using (div_lt_iff₀ hscale).mp (by linarith : 2 / scale < a - 1)
  have hFinite : π univ ≠ ∞ :=
    (lt_of_le_of_lt (separated_interval_plan_mass_le_one hπ) ENNReal.one_lt_top).ne
  have hMass : 0 < π.real univ :=
    ENNReal.toReal_pos (fun h => hne (Measure.measure_univ_eq_zero.1 h)) hFinite
  have hCost := separated_interval_cost_lower hscale.le ha hπ
  linarith [mul_pos hCoeff hMass]

theorem separated_interval_cost_eq_three_iff {scale a : ℝ} {π : Measure (ℝ × ℝ)}
    (hscale : 0 < scale) (hgap : 1 + 2 / scale < a) (hπ : IsSeparatedIntervalPartialCoupling a π) :
    separatedIntervalCouplingCost scale a π = 3 ↔ π = 0 := by
  constructor
  · intro hcost
    by_contra hne
    exact (separated_interval_nonzero_plan_cost_gt_three hscale hgap hπ hne).ne' hcost
  · rintro rfl
    exact separated_interval_zero_plan_cost scale a

/-- The actual cost image over all positive Borel partial plans has least element three. -/
theorem separated_interval_coupling_minimum {scale a : ℝ}
    (hscale : 0 < scale) (hgap : 1 + 2 / scale < a) :
    IsLeast (separatedIntervalCouplingCost scale a '' {π | IsSeparatedIntervalPartialCoupling a π}) 3 := by
  refine ⟨⟨0, separated_interval_zero_plan_feasible a, separated_interval_zero_plan_cost scale a⟩, ?_⟩
  rintro _ ⟨π, hπ, rfl⟩
  by_cases hzero : π = 0
  · rw [hzero, separated_interval_zero_plan_cost]
  · exact (separated_interval_nonzero_plan_cost_gt_three hscale hgap hπ hzero).le

end MathLibrary.GeometricMeasureTheory
