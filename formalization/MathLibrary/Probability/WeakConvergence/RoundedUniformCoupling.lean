import MathLibrary.Probability.WeakConvergence.UniformGridCDF
import MathLibrary.Probability.WeakLaw.SampleMean
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.UnitInterval

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MathLibrary.Probability.WeakConvergence

open MathLibrary.Probability.ContinuousDistributions

noncomputable section

local notation "uniformMeasure" => (unitUniformLaw : Measure ℝ)

local notation "gridSize[" n "]" => ((n : ℝ) + 1)

private theorem gridSize_pos (n : ℕ) : 0 < gridSize[n] := by
  positivity

/-- Round a reading up to the first grid point at or above it. Index zero uses a one-point grid. -/
def roundedUniform (n : ℕ) (u : ℝ) : ℝ := (⌈gridSize[n] * u⌉ : ℝ) / gridSize[n]

/-- Round the reflected reading on the same probability space. -/
def reflectedRoundedUniform (n : ℕ) (u : ℝ) : ℝ := roundedUniform n (1-u)

private theorem unitUniform_restrict : uniformMeasure = (volume : Measure ℝ).restrict (Ioo 0 1) := by
  change ProbabilityTheory.cond (volume : Measure ℝ) (Ioo 0 1) = _
  rw [ProbabilityTheory.cond, Real.volume_Ioo]
  simp

private theorem roundedUniform_measurable (n : ℕ) : Measurable (roundedUniform n) := by
  unfold roundedUniform
  have hCast : Measurable (fun z : ℤ => (z : ℝ)) := Measurable.of_discrete
  exact (hCast.comp (Int.measurable_ceil.comp (measurable_const.mul measurable_id))).div_const _

private theorem reflectedRoundedUniform_measurable (n : ℕ) : Measurable (reflectedRoundedUniform n) :=
  (roundedUniform_measurable n).comp (measurable_const.sub measurable_id)

/-- Reflection preserves the actual unit uniform probability law. -/
theorem unitUniform_reflection : (uniformMeasure).map (fun u : ℝ => 1-u) = uniformMeasure := by
  let f := fun u : ℝ => 1-u
  have hPres : MeasurePreserving f volume volume := (volume : Measure ℝ).measurePreserving_sub_left 1
  have hInterval : f ⁻¹' Ioo 0 1 = Ioo 0 1 := by
    ext x
    simp only [f, mem_preimage, mem_Ioo]
    constructor
    · intro hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · intro hx
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hMap : ((volume : Measure ℝ).map f).restrict (Ioo 0 1) =
      ((volume : Measure ℝ).restrict (Ioo 0 1)).map f := by
    rw [Measure.restrict_map hPres.measurable measurableSet_Ioo, hInterval]
  change (uniformMeasure).map f = uniformMeasure
  rw [unitUniform_restrict, ← hMap, hPres.map_eq]

theorem roundedUniform_same_law (n : ℕ) :
    (uniformMeasure).map (reflectedRoundedUniform n) = (uniformMeasure).map (roundedUniform n) := by
  change (uniformMeasure).map (roundedUniform n ∘ (fun u : ℝ => 1-u)) =
    (uniformMeasure).map (roundedUniform n)
  have hReflect : Measurable (fun u : ℝ => 1-u) := by fun_prop
  rw [← Measure.map_map (roundedUniform_measurable n) hReflect, unitUniform_reflection]

/-- The preimage of a grid point uses the half-open interval from the exercise. -/
theorem roundedUniform_fiber (n : ℕ) (k : ℤ) (u : ℝ) :
    roundedUniform n u = (k : ℝ)/gridSize[n] ↔
      u ∈ Ioc (((k : ℝ)-1)/gridSize[n]) ((k : ℝ)/gridSize[n]) := by
  rw [roundedUniform, div_left_inj' (gridSize_pos n).ne', Int.cast_inj, Int.ceil_eq_iff, mem_Ioc,
    div_lt_iff₀ (gridSize_pos n), le_div_iff₀ (gridSize_pos n), mul_comm u]

/-- Reflection switches which end of the preimage interval is included. -/
theorem reflectedRoundedUniform_fiber (n : ℕ) (k : ℤ) (u : ℝ) :
    reflectedRoundedUniform n u = (k : ℝ)/gridSize[n] ↔
      u ∈ Ico (1-(k : ℝ)/gridSize[n]) (1-((k : ℝ)-1)/gridSize[n]) := by
  rw [reflectedRoundedUniform, roundedUniform_fiber, mem_Ioc, mem_Ico]
  constructor
  · intro hu
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · intro hu
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- Each of the available grid points has mass equal to the mesh length for both readings. -/
theorem roundedUniform_fiber_mass (n : ℕ) (k : ℤ) (hk0 : 1 ≤ k) (hk1 : k ≤ (n : ℤ)+1) :
    (uniformMeasure).real {u | roundedUniform n u = (k : ℝ)/gridSize[n]} = 1/gridSize[n] ∧
    (uniformMeasure).real {u | reflectedRoundedUniform n u = (k : ℝ)/gridSize[n]} = 1/gridSize[n] := by
  have hSet : {u | roundedUniform n u = (k : ℝ)/gridSize[n]} =
      Ioc (((k : ℝ)-1)/gridSize[n]) ((k : ℝ)/gridSize[n]) :=
    Set.ext (roundedUniform_fiber n k)
  have hFirst : (uniformMeasure).real {u | roundedUniform n u = (k : ℝ)/gridSize[n]} = 1/gridSize[n] := by
    rw [hSet]
    change (ProbabilityTheory.cond (volume : Measure ℝ) (Ioo 0 1)).real
      (Ioc (((k : ℝ)-1)/gridSize[n]) ((k : ℝ)/gridSize[n])) = _
    rw [uniformInterval_halfOpen_probability (by norm_num : (0 : ℝ) < 1)]
    have hk0' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have hk1' : (k : ℝ) ≤ gridSize[n] := by
      exact_mod_cast hk1
    have hUpper : (k : ℝ)/gridSize[n] ≤ 1 := (div_le_one (gridSize_pos n)).mpr hk1'
    have hLower : 0 ≤ ((k : ℝ)-1)/gridSize[n] := div_nonneg (sub_nonneg.mpr hk0') (gridSize_pos n).le
    rw [min_eq_left hUpper, max_eq_left hLower, ← sub_div]
    have hLength : (k : ℝ) - ((k : ℝ)-1) = 1 := by ring
    rw [hLength, max_eq_right (div_nonneg zero_le_one (gridSize_pos n).le), sub_zero, div_one]
  refine ⟨hFirst, ?_⟩
  change (uniformMeasure).real ((reflectedRoundedUniform n) ⁻¹' {(k : ℝ)/gridSize[n]}) = _
  rw [← map_measureReal_apply (reflectedRoundedUniform_measurable n) (measurableSet_singleton ((k : ℝ)/gridSize[n])),
    roundedUniform_same_law, map_measureReal_apply (roundedUniform_measurable n) (measurableSet_singleton _)]
  exact hFirst

/-- With probability one each rounded reading takes only the available positive grid values. -/
theorem roundedUniform_grid_support (n : ℕ) :
    ∀ᵐ u ∂uniformMeasure, ∃ k : ℤ, 1 ≤ k ∧ k ≤ (n : ℤ)+1 ∧
      roundedUniform n u = (k : ℝ)/gridSize[n] := by
  rw [unitUniform_restrict]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with u hu
  refine ⟨⌈gridSize[n] * u⌉, ?_, ?_, rfl⟩
  · have hPos : (0 : ℤ) < ⌈gridSize[n] * u⌉ :=
      Int.lt_ceil.mpr (by simpa only [Int.cast_zero] using mul_pos (gridSize_pos n) hu.1)
    omega
  · apply Int.ceil_le.mpr
    have h := mul_le_of_le_one_right (gridSize_pos n).le hu.2.le
    simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using h

theorem reflectedRoundedUniform_grid_support (n : ℕ) :
    ∀ᵐ u ∂uniformMeasure, ∃ k : ℤ, 1 ≤ k ∧ k ≤ (n : ℤ)+1 ∧
      reflectedRoundedUniform n u = (k : ℝ)/gridSize[n] := by
  have hReflect : Measurable (fun u : ℝ => 1-u) := by fun_prop
  have h : ∀ᵐ y ∂(uniformMeasure).map (fun u : ℝ => 1-u), ∃ k : ℤ, 1 ≤ k ∧ k ≤ (n : ℤ)+1 ∧
      roundedUniform n y = (k : ℝ)/gridSize[n] := by
    rw [unitUniform_reflection]
    exact roundedUniform_grid_support n
  exact ae_of_ae_map hReflect.aemeasurable h

/-- For every real input, the roundup error is nonnegative and strictly below one mesh. -/
theorem roundedUniform_error (n : ℕ) (u : ℝ) :
    0 ≤ roundedUniform n u - u ∧ roundedUniform n u - u < 1/gridSize[n] := by
  have hn := gridSize_pos n
  constructor
  · rw [sub_nonneg, roundedUniform, le_div_iff₀ hn, mul_comm u]
    exact Int.le_ceil _
  · have hSum : 1 / gridSize[n] + u = (gridSize[n] * u + 1) / gridSize[n] := by
      field_simp [hn.ne']
      ring
    rw [sub_lt_iff_lt_add, roundedUniform, hSum]
    exact (div_lt_div_iff_of_pos_right hn).mpr (Int.ceil_lt_add_one _)

/-- The upward rounding converges in probability on the original uniform sample space. -/
theorem roundedUniform_tendstoInMeasure : TendstoInMeasure uniformMeasure roundedUniform atTop id := by
  rw [MathLibrary.Probability.WeakLaw.tendstoInMeasure_iff_real_strict_tail uniformMeasure]
  intro ε hε
  have hMesh : Tendsto (fun n : ℕ => 1/gridSize[n]) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
  apply tendsto_const_nhds.congr'
  filter_upwards [hMesh.eventually (Iio_mem_nhds hε)] with n hn
  have he : {u | ε < |roundedUniform n u - id u|} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    change ε < |roundedUniform n u - u| at hu
    rw [abs_of_nonneg (roundedUniform_error n u).1] at hu
    exact (not_lt_of_ge ((roundedUniform_error n u).2.trans (show 1/gridSize[n] < ε from hn)).le) hu
  rw [he, measureReal_empty]

/-- The reflected rounding has the same limiting CDF on the very same sample space. -/
theorem reflectedRoundedUniform_cdfConverges :
    CdfConverges (fun n => ⟨(uniformMeasure).map (reflectedRoundedUniform n),
      Measure.isProbabilityMeasure_map (reflectedRoundedUniform_measurable n).aemeasurable⟩)
      atTop unitUniformLaw := by
  have h := cdfConverges_of_tendstoInMeasure (fun n => (roundedUniform_measurable n).aemeasurable)
    (measurable_id.aemeasurable) roundedUniform_tendstoInMeasure
  intro t ht
  have ht' : ContinuousAt (cdf ((uniformMeasure).map (id : ℝ → ℝ))) t := by
    simpa only [Measure.map_id] using ht
  have hAt := h t ht'
  change Tendsto (fun n => cdf ((uniformMeasure).map (reflectedRoundedUniform n)) t) atTop
    (𝓝 (cdf uniformMeasure t))
  change Tendsto (fun n => cdf ((uniformMeasure).map (roundedUniform n)) t) atTop
    (𝓝 (cdf ((uniformMeasure).map (id : ℝ → ℝ)) t)) at hAt
  simpa only [roundedUniform_same_law, Measure.map_id] using hAt

/-- The event that the reflected reading is more than one half away retains at least a quarter
of the probability for every grid size. -/
theorem reflectedRoundedUniform_tail (n : ℕ) :
    (1/4 : ℝ) ≤ (uniformMeasure).real {u | 1/2 < |reflectedRoundedUniform n u-u|} := by
  have hSet : Iio (1/4 : ℝ) ⊆ {u | 1/2 < |reflectedRoundedUniform n u-u|} := by
    intro u hu
    have hU : u < 1/4 := hu
    have hRound := (roundedUniform_error n (1-u)).1
    change (1/2 : ℝ) < |roundedUniform n (1-u)-u|
    have hPos : 0 ≤ roundedUniform n (1-u)-u := by linarith
    rw [abs_of_nonneg hPos]
    linarith
  have hLength : (uniformMeasure).real (Iio (1/4 : ℝ)) = 1/4 := by
    rw [unitUniform_restrict, measureReal_def, Measure.restrict_apply measurableSet_Iio]
    have he : Iio (1/4 : ℝ) ∩ Ioo 0 1 = Ioo 0 (1/4) := by
      ext u
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      constructor
      · rintro ⟨h, h0, _⟩
        exact ⟨h0,h⟩
      · rintro ⟨h0,h⟩
        exact ⟨h,h0,by linarith⟩
    rw [he, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [← hLength]
  exact measureReal_mono hSet

theorem reflectedRoundedUniform_not_tendstoInMeasure :
    ¬ TendstoInMeasure uniformMeasure reflectedRoundedUniform atTop id := by
  intro h
  have hSmall := (MathLibrary.Probability.WeakLaw.tendstoInMeasure_iff_real_strict_tail uniformMeasure).mp h
    (1/2) (by norm_num)
  obtain ⟨n,hn⟩ := (hSmall.eventually (Iio_mem_nhds (show (0 : ℝ) < 1/4 by norm_num))).exists
  exact (not_lt_of_ge (reflectedRoundedUniform_tail n)) hn

end
end MathLibrary.Probability.WeakConvergence
