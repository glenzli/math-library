import MathLibrary.Probability.WeakLaw.ConvergenceModes
import MathLibrary.Probability.ContinuousDistributions.UniformExamples

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace MathLibrary.Probability.WeakLaw

open MathLibrary.Probability.ContinuousDistributions

/-- The normalized uniform law on the unit interval from the density chapter. -/
noncomputable def unitUniformLaw : Measure ℝ := ProbabilityTheory.cond volume (Ioo 0 1)

theorem unitUniformLaw_eq_open_restrict :
    unitUniformLaw = volume.restrict (Ioo 0 1) := by
  simp [unitUniformLaw,ProbabilityTheory.cond,Real.volume_Ioo]

instance unitUniformLaw_isProbabilityMeasure : IsProbabilityMeasure unitUniformLaw := by
  constructor
  rw [unitUniformLaw_eq_open_restrict,Measure.restrict_apply_univ,Real.volume_Ioo]
  norm_num

instance unitUniformLaw_noAtoms : NoAtoms unitUniformLaw := by
  rw [unitUniformLaw, uniformInterval_density (a := 0) (b := 1) (by norm_num)]
  infer_instance

theorem unitUniformLaw_half_open_mass {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitUniformLaw.real (Ico a b) = b - a := by
  rw [measureReal_def,measure_congr Ico_ae_eq_Ioc,← measureReal_def,unitUniformLaw,
    uniformInterval_halfOpen_probability (a := 0) (b := 1) (by norm_num),
    min_eq_left hb,max_eq_left ha,max_eq_right (sub_nonneg.mpr hab)]
  norm_num

theorem unitUniformLaw_cutoff_mass {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    unitUniformLaw.real (Iic t) = t := by
  rw [← cdf_eq_real,unitUniformLaw,uniformInterval_cdf (a := 0) (b := 1) (by norm_num)]
  split_ifs with h0 h1
  · exact (le_antisymm h0 ht0).symm
  · simp
  · exact (le_antisymm ht1 (le_of_not_gt h1)).symm

theorem unitUniformLaw_ae_open : ∀ᵐ u ∂unitUniformLaw, u ∈ Ioo (0:ℝ) 1 := by
  rw [unitUniformLaw_eq_open_restrict]
  exact ae_restrict_mem measurableSet_Ioo

theorem unitUniformLaw_ae_half_open : ∀ᵐ u ∂unitUniformLaw, u ∈ Ico (0:ℝ) 1 :=
  unitUniformLaw_ae_open.mono (fun _ hu ↦ ⟨hu.1.le,hu.2⟩)

/-- For two copies of one continuous reading all singleton products are correct.
A half-interval event still witnesses their dependence. -/
theorem continuous_singletons_do_not_detect_dependence :
    (∀ x y : ℝ, unitUniformLaw.real {u | u = x ∧ u = y} =
      unitUniformLaw.real {x} * unitUniformLaw.real {y}) ∧
    ¬ IndepFun (id : ℝ → ℝ) id unitUniformLaw := by
  have hSingle (x : ℝ) : unitUniformLaw.real {x} = 0 := by
    rw [measureReal_def,measure_singleton,ENNReal.toReal_zero]
  constructor
  · intro x y
    have hLe : unitUniformLaw.real {u | u = x ∧ u = y} ≤ unitUniformLaw.real {x} :=
      measureReal_mono (fun _ h ↦ h.1)
    rw [hSingle,hSingle,zero_mul]
    exact le_antisymm (hLe.trans_eq (hSingle x)) measureReal_nonneg
  · intro h
    have hEvent := h.measure_inter_preimage_eq_mul (Iic (1/2 : ℝ)) (Iic (1/2 : ℝ))
      measurableSet_Iic measurableSet_Iic
    simp only [preimage_id_eq,id_eq,inter_self] at hEvent
    have hp := congrArg ENNReal.toReal hEvent
    rw [ENNReal.toReal_mul,← measureReal_def,
      unitUniformLaw_cutoff_mass (t := 1/2) (by norm_num) (by norm_num)] at hp
    norm_num at hp

/-- A spike at the sample-dependent threshold, with height square root of the sample size. -/
noncomputable def rareUniformSpike (n : ℕ) : ℝ → ℝ :=
  (Iic (1 / (n : ℝ))).indicator (fun _ ↦ Real.sqrt n)

theorem rareUniformSpike_memLp (n : ℕ) : MemLp (rareUniformSpike n) 2 unitUniformLaw :=
  (memLp_const (Real.sqrt (n : ℝ))).indicator measurableSet_Iic

theorem rareUniformSpike_eventually_zero {u : ℝ} (hu : 0 < u) :
    (fun n : ℕ ↦ rareUniformSpike n u) =ᶠ[atTop] (fun _ ↦ 0) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/u)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnR : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hRe : 1/u < (n : ℝ) := hN.trans_le hnR
  have hn0 : 0 < (n : ℝ) := (show 0 < 1/u by positivity).trans hRe
  have hSmall : 1 / (n : ℝ) < u := by
    rw [div_lt_iff₀ hn0]
    have h := (div_lt_iff₀ hu).mp hRe
    linarith
  exact indicator_of_notMem (show u ∉ Iic (1 / (n:ℝ)) from not_le.mpr hSmall)
    (fun _ ↦ Real.sqrt n)

theorem rareUniformSpike_squared_error {n : ℕ} (hn : 0 < n) :
    (∫ u, rareUniformSpike n u ^ 2 ∂unitUniformLaw) = 1 := by
  have hnR : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have ht0 : 0 ≤ 1 / (n:ℝ) := by positivity
  have ht1 : 1 / (n:ℝ) ≤ 1 := div_le_one (by positivity) |>.mpr hnR
  have hSq : (fun u ↦ rareUniformSpike n u ^ 2) =
      (Iic (1 / (n:ℝ))).indicator (fun _ ↦ (n:ℝ)) := by
    funext u
    by_cases h : u ∈ Iic (1 / (n:ℝ))
    · rw [rareUniformSpike,indicator_of_mem h,indicator_of_mem h,Real.sq_sqrt (Nat.cast_nonneg n)]
    · rw [rareUniformSpike,indicator_of_notMem h,indicator_of_notMem h,zero_pow two_ne_zero]
  rw [hSq, integral_indicator_const _ measurableSet_Iic,unitUniformLaw_cutoff_mass ht0 ht1,
    smul_eq_mul]
  field_simp

/-- The spike converges pointwise on a full event and in probability, with unit mean-square error. -/
theorem rareUniformSpike_convergence :
    (∀ᵐ u ∂unitUniformLaw, Tendsto (fun n ↦ rareUniformSpike n u) atTop (𝓝 0)) ∧
    TendstoInMeasure unitUniformLaw rareUniformSpike atTop (fun _ ↦ 0) ∧
    ¬ MeanSquareConverges unitUniformLaw rareUniformSpike (fun _ ↦ 0) := by
  have hAE : ∀ᵐ u ∂unitUniformLaw, Tendsto (fun n ↦ rareUniformSpike n u) atTop (𝓝 0) := by
    filter_upwards [unitUniformLaw_ae_open] with u hu
    exact tendsto_const_nhds.congr' (rareUniformSpike_eventually_zero hu.1).symm
  refine ⟨hAE,tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (rareUniformSpike_memLp n).aestronglyMeasurable) hAE,?_⟩
  intro h
  have hZero := h.2.2
  simp only [sub_zero] at hZero
  have hOne : Tendsto (fun n ↦ ∫ u, rareUniformSpike n u ^ 2 ∂unitUniformLaw) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact (rareUniformSpike_squared_error (by omega)).symm
  exact zero_ne_one (tendsto_nhds_unique hZero hOne)

end MathLibrary.Probability.WeakLaw
