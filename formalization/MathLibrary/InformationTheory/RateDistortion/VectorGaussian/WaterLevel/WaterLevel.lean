import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The inverse of the capped variance sum
-/

open scoped BigOperators Topology NNReal
open Classical Set Filter

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

variable {ι : Type*} [Fintype ι]

def totalVariance (spectrum : ι → ℝ) : ℝ := ∑ i, spectrum i

def waterFill (spectrum : ι → ℝ) (t : ℝ) : ℝ := ∑ i, min (spectrum i) t

def levelRate (spectrum : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, max 0 (Real.log (spectrum i / t))/2

theorem continuous_waterFill (spectrum : ι → ℝ) : Continuous (waterFill spectrum) := by
  unfold waterFill
  fun_prop

theorem waterFill_monotone (spectrum : ι → ℝ) : Monotone (waterFill spectrum) := by
  intro s t h
  exact Finset.sum_le_sum fun i _ => min_le_min_left _ h

theorem waterFill_zero (spectrum : ι → ℝ) (hspectrum : ∀ i, 0 ≤ spectrum i) : waterFill spectrum 0 = 0 := by
  simp only [waterFill, fun i => min_eq_right (hspectrum i), Finset.sum_const_zero]

variable [Nonempty ι]

def maxVariance (spectrum : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty spectrum

theorem variance_le_maxVariance (spectrum : ι → ℝ) (i : ι) : spectrum i ≤ maxVariance spectrum :=
  Finset.le_sup' spectrum (Finset.mem_univ i)

theorem exists_variance_eq_max (spectrum : ι → ℝ) : ∃ i, maxVariance spectrum = spectrum i := by
  obtain ⟨i, _,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty spectrum
  exact ⟨i,hi⟩

theorem waterFill_of_max_le (spectrum : ι → ℝ) {t : ℝ} (h : maxVariance spectrum ≤ t) :
    waterFill spectrum t = totalVariance spectrum := by
  simp only [waterFill, totalVariance, fun i => min_eq_left ((variance_le_maxVariance spectrum i).trans h)]

/-- On the water-level range, a maximal coordinate contributes the whole increase. -/
theorem waterFill_increase_ge (spectrum : ι → ℝ) {s t : ℝ} (hst : s ≤ t) (ht : t ≤ maxVariance spectrum) :
    t-s ≤ waterFill spectrum t-waterFill spectrum s := by
  obtain ⟨i,hi⟩ := exists_variance_eq_max spectrum
  have hit : t ≤ spectrum i := hi ▸ ht
  have his := hst.trans hit
  rw [waterFill, waterFill, ← Finset.sum_sub_distrib]
  calc
    _ = min (spectrum i) t-min (spectrum i) s := by rw [min_eq_right hit,min_eq_right his]
    _ ≤ _ := Finset.single_le_sum
      (fun j _ => sub_nonneg.mpr (min_le_min_left (spectrum j) hst)) (Finset.mem_univ i)

theorem waterFill_strict_below_max (spectrum : ι → ℝ) {s t : ℝ} (hst : s < t) (ht : t ≤ maxVariance spectrum) :
    waterFill spectrum s < waterFill spectrum t :=
  sub_pos.mp ((sub_pos.mpr hst).trans_le (waterFill_increase_ge spectrum hst.le ht))

/-- Math Workspace anchor: #h-0688563a3ab17801

The capped sum has a unique positive water level at each interior budget. -/
theorem exists_unique_waterLevel (spectrum : ι → ℝ) (hspectrum : ∀ i, 0 ≤ spectrum i) {D : ℝ}
    (hD : D ∈ Ioo 0 (totalVariance spectrum)) :
    ∃! t, 0 < t ∧ waterFill spectrum t = D := by
  inhabit ι
  have h₀ : 0 ≤ maxVariance spectrum := (hspectrum default).trans (variance_le_maxVariance spectrum default)
  have hmax := waterFill_of_max_le spectrum le_rfl
  have hD' : D ∈ Icc (waterFill spectrum 0) (waterFill spectrum (maxVariance spectrum)) := by
    rw [waterFill_zero spectrum hspectrum, hmax]
    exact ⟨hD.1.le,hD.2.le⟩
  obtain ⟨t,ht,htD⟩ := intermediate_value_Icc h₀ (continuous_waterFill spectrum).continuousOn hD'
  have ht₀ : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro he
    rw [← he, waterFill_zero spectrum hspectrum] at htD
    exact hD.1.ne htD
  refine ⟨t,⟨ht₀,htD⟩,?_⟩
  rintro s ⟨_,hsD⟩
  have hs : s < maxVariance spectrum := by
    by_contra! h
    rw [waterFill_of_max_le spectrum h] at hsD
    exact hD.2.ne hsD.symm
  by_contra! hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := waterFill_strict_below_max spectrum h ht.2
    rw [hsD,htD] at hh
    exact (lt_irrefl _) hh
  · have hh := waterFill_strict_below_max spectrum h hs.le
    rw [hsD,htD] at hh
    exact (lt_irrefl _) hh

def waterLevel (spectrum : ι → ℝ) (D : ℝ) : ℝ :=
  if h : ∃ t, 0 < t ∧ waterFill spectrum t = D then h.choose else 0

def budgetRate (spectrum : ι → ℝ) (D : ℝ) : ℝ :=
  levelRate spectrum (waterLevel spectrum D)

theorem waterLevel_spec (spectrum : ι → ℝ) (hspectrum : ∀ i, 0 ≤ spectrum i) {D : ℝ}
    (hD : D ∈ Ioo 0 (totalVariance spectrum)) :
    0 < waterLevel spectrum D ∧ waterFill spectrum (waterLevel spectrum D) = D := by
  have h := (exists_unique_waterLevel spectrum hspectrum hD).exists
  rw [waterLevel, dif_pos h]
  exact h.choose_spec

theorem waterLevel_eq_of_fill (spectrum : ι → ℝ) (hspectrum : ∀ i, 0 ≤ spectrum i) {D t : ℝ}
    (hD : D ∈ Ioo 0 (totalVariance spectrum)) (ht : 0 < t) (he : waterFill spectrum t = D) :
    waterLevel spectrum D = t := by
  obtain ⟨u,_,hu⟩ := exists_unique_waterLevel spectrum hspectrum hD
  exact (hu _ (waterLevel_spec spectrum hspectrum hD)).trans (hu _ ⟨ht,he⟩).symm

theorem waterLevel_lt_max (spectrum : ι → ℝ) (hspectrum : ∀ i, 0 ≤ spectrum i) {D : ℝ}
    (hD : D ∈ Ioo 0 (totalVariance spectrum)) : waterLevel spectrum D < maxVariance spectrum := by
  by_contra! h
  have hfill := (waterLevel_spec spectrum hspectrum hD).2
  rw [waterFill_of_max_le spectrum h] at hfill
  exact hD.2.ne hfill.symm

theorem waterLevel_mono (spectrum : ι → ℝ) (hspectrum : ∀ i, 0 ≤ spectrum i) :
    MonotoneOn (waterLevel spectrum) (Ioo 0 (totalVariance spectrum)) := by
  intro A hA B hB hAB
  by_contra! h
  have hh := waterFill_strict_below_max spectrum h (waterLevel_lt_max spectrum hspectrum hA).le
  rw [(waterLevel_spec spectrum hspectrum hA).2, (waterLevel_spec spectrum hspectrum hB).2] at hh
  exact (not_lt_of_ge hAB) hh

theorem waterLevel_dist_le (spectrum : ι → ℝ) (hspectrum : ∀ i, 0 ≤ spectrum i) {A B : ℝ}
    (hA : A ∈ Ioo 0 (totalVariance spectrum)) (hB : B ∈ Ioo 0 (totalVariance spectrum)) :
    dist (waterLevel spectrum A) (waterLevel spectrum B) ≤ dist A B := by
  have lower {s t : ℝ} (hs : s ∈ Ioo 0 (totalVariance spectrum)) (ht : t ∈ Ioo 0 (totalVariance spectrum))
      (hst : s ≤ t) : dist (waterLevel spectrum t) (waterLevel spectrum s) ≤ dist t s := by
    have hm := waterLevel_mono spectrum hspectrum hs ht hst
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hst)]
    have h := waterFill_increase_ge spectrum hm (waterLevel_lt_max spectrum hspectrum ht).le
    rw [(waterLevel_spec spectrum hspectrum hs).2, (waterLevel_spec spectrum hspectrum ht).2] at h
    exact h
  rcases le_total A B with h | h
  · simpa only [dist_comm] using lower hA hB h
  · exact lower hB hA h

theorem continuousOn_waterLevel (spectrum : ι → ℝ) (hspectrum : ∀ i, 0 ≤ spectrum i) :
    ContinuousOn (waterLevel spectrum) (Ioo 0 (totalVariance spectrum)) := by
  refine (LipschitzOnWith.of_dist_le_mul ?_ :
    LipschitzOnWith 1 (waterLevel spectrum) (Ioo 0 (totalVariance spectrum))).continuousOn
  intro x hx y hy
  simpa only [NNReal.coe_one, one_mul] using waterLevel_dist_le spectrum hspectrum hx hy

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
