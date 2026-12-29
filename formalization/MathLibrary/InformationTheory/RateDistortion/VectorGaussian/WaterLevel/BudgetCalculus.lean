import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.WaterLevel.Allocation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# First and second derivatives of the reverse-water-filling formula
-/

open scoped BigOperators Topology NNReal
open Classical Set Filter

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def waterRateSlope (spectrum : ι → ℝ) (D : ℝ) : ℝ := -1/(2*waterLevel spectrum D)

def activeCount (spectrum : ι → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => t < spectrum i)).card

theorem activeCount_pos (spectrum : ι → ℝ) {t : ℝ} (ht : t < maxVariance spectrum) :
    0 < activeCount spectrum t := by
  obtain ⟨i,hi⟩ := exists_variance_eq_max spectrum
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi ▸ ht⟩⟩

theorem budgetRate_support (spectrum : ι → ℝ) (hSpectrum : ∀ i, 0 ≤ spectrum i) {A B : ℝ}
    (hA : A ∈ Ioo 0 (totalVariance spectrum)) (hB : B ∈ Ioo 0 (totalVariance spectrum)) :
    waterRateSlope spectrum A * (B-A) ≤ budgetRate spectrum B-budgetRate spectrum A := by
  obtain ⟨hθA,hfA⟩ := waterLevel_spec spectrum hSpectrum hA
  obtain ⟨hθB,hfB⟩ := waterLevel_spec spectrum hSpectrum hB
  have h := levelRate_support spectrum hSpectrum hθA hθB
  rw [hfA,hfB] at h
  have he : (B-A)/(2*waterLevel spectrum A) = -(waterRateSlope spectrum A*(B-A)) := by
    unfold waterRateSlope
    ring
  rw [he] at h
  unfold budgetRate
  linarith only [h]

theorem budgetRate_hasDerivAt (spectrum : ι → ℝ) (hSpectrum : ∀ i, 0 ≤ spectrum i) (D : ℝ)
    (hD : D ∈ Ioo 0 (totalVariance spectrum)) :
    HasDerivAt (budgetRate spectrum) (waterRateSlope spectrum D) D := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hI := isOpen_Ioo.mem_nhds hD
  have hc : ContinuousAt (waterLevel spectrum) D :=
    (continuousOn_waterLevel spectrum hSpectrum).continuousAt hI
  have hlevel := (waterLevel_spec spectrum hSpectrum hD).1
  have hSlope : ContinuousAt (waterRateSlope spectrum) D :=
    continuousAt_const.div (hc.const_mul 2) (mul_ne_zero (by norm_num) hlevel.ne')
  have ht : Tendsto (waterRateSlope spectrum) (𝓝[≠] D) (𝓝 (waterRateSlope spectrum D)) :=
    hSlope.tendsto.mono_left nhdsWithin_le_nhds
  have hBI : ∀ᶠ B in 𝓝[≠] D, B ∈ Ioo 0 (totalVariance spectrum) :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hI
  have hb : ∀ᶠ B in 𝓝[≠] D, B ∈ Ioo 0 (totalVariance spectrum) ∧ B ≠ D :=
    hBI.and eventually_mem_nhdsWithin
  have hs : ∀ᶠ B in 𝓝[≠] D,
      min (waterRateSlope spectrum D) (waterRateSlope spectrum B) ≤ slope (budgetRate spectrum) D B ∧
      slope (budgetRate spectrum) D B ≤ max (waterRateSlope spectrum D) (waterRateSlope spectrum B) := by
    filter_upwards [hb] with B hB
    have hf := budgetRate_support spectrum hSpectrum hD hB.1
    have hg := budgetRate_support spectrum hSpectrum hB.1 hD
    have hh : budgetRate spectrum B-budgetRate spectrum D ≤ waterRateSlope spectrum B*(B-D) := by
      linarith only [hg]
    rw [slope_def_field]
    rcases lt_or_gt_of_ne hB.2 with hl | hl
    · have hlow := (le_div_iff_of_neg (sub_neg.mpr hl)).mpr hh
      have hup := (div_le_iff_of_neg (sub_neg.mpr hl)).mpr hf
      exact ⟨(min_le_right _ _).trans hlow, hup.trans (le_max_left _ _)⟩
    · have hlow := (le_div_iff₀ (sub_pos.mpr hl)).mpr hf
      have hup := (div_le_iff₀ (sub_pos.mpr hl)).mpr hh
      exact ⟨(min_le_left _ _).trans hlow, hup.trans (le_max_right _ _)⟩
  have hC : Tendsto (fun _ : ℝ => waterRateSlope spectrum D) (𝓝[≠] D) (𝓝 (waterRateSlope spectrum D)) :=
    tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using hC.min ht)
    (by simpa only [max_self] using hC.max ht)
    (hs.mono fun _ he => he.1) (hs.mono fun _ he => he.2)

theorem budgetRate_deriv_continuousOn (spectrum : ι → ℝ) (hSpectrum : ∀ i, 0 ≤ spectrum i) :
    ContinuousOn (deriv (budgetRate spectrum)) (Ioo 0 (totalVariance spectrum)) := by
  have h : ContinuousOn (waterRateSlope spectrum) (Ioo 0 (totalVariance spectrum)) :=
    continuousOn_const.div ((continuousOn_waterLevel spectrum hSpectrum).const_mul 2)
      (fun D hD => mul_ne_zero (by norm_num) (waterLevel_spec spectrum hSpectrum hD).1.ne')
  exact h.congr fun D hD => (budgetRate_hasDerivAt spectrum hSpectrum D hD).deriv

omit [Nonempty ι] in
theorem waterFill_locally_affine (spectrum : ι → ℝ) (t : ℝ)
    (h : ∀ i, spectrum i ≠ t) :
    ∀ᶠ u in 𝓝 t, waterFill spectrum u-waterFill spectrum t = (activeCount spectrum t:ℝ)*(u-t) := by
  have hper (i : ι) : ∀ᶠ u in 𝓝 t, min (spectrum i) u-min (spectrum i) t =
      if t < spectrum i then u-t else 0 := by
    rcases lt_or_gt_of_ne (h i) with hi|hi
    · filter_upwards [Ioi_mem_nhds hi] with u hu
      rw [min_eq_left hu.le, min_eq_left hi.le, sub_self, if_neg (not_lt_of_ge hi.le)]
    · filter_upwards [Iio_mem_nhds hi] with u hu
      rw [min_eq_right hu.le, min_eq_right hi.le, if_pos hi]
  filter_upwards [eventually_all.mpr hper] with u hu
  rw [waterFill,waterFill, ← Finset.sum_sub_distrib]
  simp_rw [hu]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem waterLevel_hasDerivAt (spectrum : ι → ℝ) (hSpectrum : ∀ i, 0 ≤ spectrum i) (D : ℝ)
    (hD : D ∈ Ioo 0 (totalVariance spectrum)) (ht : ∀ i, spectrum i ≠ waterLevel spectrum D) :
    HasDerivAt (waterLevel spectrum) (1/(activeCount spectrum (waterLevel spectrum D):ℝ)) D := by
  let t := waterLevel spectrum D
  let k : ℝ := activeCount spectrum t
  have hk : 0 < k := Nat.cast_pos.mpr (activeCount_pos spectrum (waterLevel_lt_max spectrum hSpectrum hD))
  have hnb := isOpen_Ioo.mem_nhds hD
  have hc := (continuousOn_waterLevel spectrum hSpectrum).continuousAt hnb
  have heq : ∀ᶠ B in 𝓝 D, waterLevel spectrum B = t+(B-D)/k := by
    filter_upwards [hnb, hc.tendsto.eventually (waterFill_locally_affine spectrum t ht)] with B hB h
    change waterFill spectrum (waterLevel spectrum B)-waterFill spectrum t =
      k*(waterLevel spectrum B-t) at h
    rw [(waterLevel_spec spectrum hSpectrum hB).2, (waterLevel_spec spectrum hSpectrum hD).2] at h
    have he : (B-D)/k = waterLevel spectrum B-t := (div_eq_iff hk.ne').mpr (by linarith only [h, mul_comm k (waterLevel spectrum B-t)])
    linarith only [he]
  have h : HasDerivAt (fun B : ℝ => t+(B-D)/k) (1/k) D := by
    have hh := (((hasDerivAt_id D).sub (hasDerivAt_const D D)).div_const k).const_add t
    simpa only [id_eq, sub_zero] using hh
  exact h.congr_of_eventuallyEq heq

/-- Math Workspace anchor: #h-86a434eb28ce1ae9

The derivative of the explicit reverse-water-filling curve is continuous
through every internal threshold, including repeated eigenvalues. Away
from thresholds, its second derivative uses the active multiplicity. -/
theorem budgetRate_second_derivative (spectrum : ι → ℝ) (hSpectrum : ∀ i, 0 ≤ spectrum i) (D : ℝ)
    (hD : D ∈ Ioo 0 (totalVariance spectrum)) (ht : ∀ i, spectrum i ≠ waterLevel spectrum D) :
    HasDerivAt (deriv (budgetRate spectrum))
      (1/(2*(activeCount spectrum (waterLevel spectrum D):ℝ)*(waterLevel spectrum D)^2)) D ∧
      0 < deriv (deriv (budgetRate spectrum)) D := by
  let t := waterLevel spectrum D
  let k : ℝ := activeCount spectrum t
  have hθ : 0 < t := (waterLevel_spec spectrum hSpectrum hD).1
  have hk : 0 < k := Nat.cast_pos.mpr (activeCount_pos spectrum (waterLevel_lt_max spectrum hSpectrum hD))
  have hden : 2*t ≠ 0 := (mul_pos (by norm_num) hθ).ne'
  have hz := (hasDerivAt_const D (-1:ℝ)).div
    ((waterLevel_hasDerivAt spectrum hSpectrum D hD ht).const_mul 2) hden
  have h : HasDerivAt (waterRateSlope spectrum) (1/(2*k*t^2)) D := by
    convert hz using 1
    change 1/(2*k*t^2) = (0*(2*t)-(-1)*(2*(1/k)))/(2*t)^2
    field_simp
    norm_num
  have hEq : ∀ᶠ B in 𝓝 D, deriv (budgetRate spectrum) B = waterRateSlope spectrum B := by
    filter_upwards [isOpen_Ioo.mem_nhds hD] with B hB
    exact (budgetRate_hasDerivAt spectrum hSpectrum B hB).deriv
  have h' := h.congr_of_eventuallyEq hEq
  refine ⟨h', ?_⟩
  rw [h'.deriv]
  positivity

omit [Nonempty ι] in
theorem budgetRate_high_derivative (spectrum : ι → ℝ) :
    HasDerivWithinAt (fun D => if totalVariance spectrum ≤ D then 0 else budgetRate spectrum D)
      0 (Ici (totalVariance spectrum)) (totalVariance spectrum) := by
  apply (hasDerivWithinAt_const _ _ (0:ℝ)).congr
  · intro x hx
    change totalVariance spectrum ≤ x at hx
    simp only [if_pos hx]
  · simp

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
