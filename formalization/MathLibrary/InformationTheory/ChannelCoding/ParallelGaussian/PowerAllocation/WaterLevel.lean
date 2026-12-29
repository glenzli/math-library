import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The water level for a finite collection of parallel channels
-/

open scoped BigOperators Topology NNReal
open Classical Set

namespace MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian

noncomputable section

variable {ι : Type*} [Fintype ι]

def powerAbove (noise t : ℝ) : ℝ := max (t-noise) 0

def fillPower (noise : ι → ℝ) (t : ℝ) : ℝ := ∑ i, powerAbove (noise i) t

theorem powerAbove_nonneg (noise t : ℝ) : 0 ≤ powerAbove noise t := le_max_right _ _

theorem powerAbove_le (noise : ℝ) {s t : ℝ} (h : s ≤ t) :
    powerAbove noise s ≤ powerAbove noise t :=
  max_le_max_right _ (sub_le_sub_right h _)

theorem continuous_fillPower (noise : ι → ℝ) : Continuous (fillPower noise) := by
  unfold fillPower powerAbove
  fun_prop

theorem fillPower_monotone (noise : ι → ℝ) : Monotone (fillPower noise) := by
  intro s t h
  exact Finset.sum_le_sum fun i _ => powerAbove_le (noise i) h

variable [Nonempty ι]

def minNoise (noise : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty noise

theorem minNoise_le (noise : ι → ℝ) (i : ι) : minNoise noise ≤ noise i :=
  Finset.inf'_le noise (Finset.mem_univ i)

theorem exists_noise_eq_minNoise (noise : ι → ℝ) : ∃ i, minNoise noise = noise i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty noise
  exact ⟨i,hi⟩

theorem fillPower_at_minNoise (noise : ι → ℝ) :
    fillPower noise (minNoise noise) = 0 := by
  unfold fillPower powerAbove
  exact Finset.sum_eq_zero fun i _ => max_eq_right (sub_nonpos.mpr (minNoise_le noise i))

theorem fillPower_increase_ge (noise : ι → ℝ) {s t : ℝ}
    (hs : minNoise noise ≤ s) (hst : s ≤ t) : t-s ≤ fillPower noise t-fillPower noise s := by
  obtain ⟨i,hi⟩ := exists_noise_eq_minNoise noise
  have hsi : noise i ≤ s := hi ▸ hs
  have hti : noise i ≤ t := hsi.trans hst
  rw [fillPower,fillPower,← Finset.sum_sub_distrib]
  calc
    _ = powerAbove (noise i) t-powerAbove (noise i) s := by
      rw [powerAbove,powerAbove,max_eq_left (sub_nonneg.mpr hti),max_eq_left (sub_nonneg.mpr hsi)]
      ring
    _ ≤ _ := Finset.single_le_sum
      (fun j _ => sub_nonneg.mpr (powerAbove_le (noise j) hst)) (Finset.mem_univ i)

theorem fillPower_strict (noise : ι → ℝ) {s t : ℝ} (hs : minNoise noise ≤ s) (hst : s < t) :
    fillPower noise s < fillPower noise t :=
  sub_pos.mp ((sub_pos.mpr hst).trans_le (fillPower_increase_ge noise hs hst.le))

theorem exists_unique_powerWaterLevel_ge (noise : ι → ℝ) {P : ℝ} (hP : 0 ≤ P) :
    ∃! t, minNoise noise ≤ t ∧ fillPower noise t = P := by
  let l := minNoise noise
  have hle : l ≤ l+P := le_add_of_nonneg_right hP
  have hu := fillPower_increase_ge noise (s := l) (t := l+P) le_rfl hle
  have hl : fillPower noise l = 0 := fillPower_at_minNoise noise
  have hUpper : P ≤ fillPower noise (l+P) := by
    rw [hl,sub_zero,add_sub_cancel_left] at hu
    exact hu
  have hm : P ∈ Icc (fillPower noise l) (fillPower noise (l+P)) := ⟨hl.symm ▸ hP,hUpper⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hle (continuous_fillPower noise).continuousOn hm
  refine ⟨t,⟨ht.1,he⟩,?_⟩
  rintro s ⟨hs,hsP⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have hh := fillPower_strict noise hs h
    rw [hsP,he] at hh
    exact (lt_irrefl _) hh
  · have hh := fillPower_strict noise ht.1 h
    rw [he,hsP] at hh
    exact (lt_irrefl _) hh

def powerWaterLevel (noise : ι → ℝ) (P : ℝ) : ℝ :=
  (exists_unique_powerWaterLevel_ge noise (le_max_right P 0)).exists.choose

theorem powerWaterLevel_spec_clamped (noise : ι → ℝ) (P : ℝ) :
    minNoise noise ≤ powerWaterLevel noise P ∧ fillPower noise (powerWaterLevel noise P) = max P 0 :=
  (exists_unique_powerWaterLevel_ge noise (le_max_right P 0)).exists.choose_spec

theorem powerWaterLevel_spec (noise : ι → ℝ) {P : ℝ} (hP : 0 ≤ P) :
    minNoise noise ≤ powerWaterLevel noise P ∧ fillPower noise (powerWaterLevel noise P) = P := by
  simpa only [max_eq_left hP] using powerWaterLevel_spec_clamped noise P

theorem powerWaterLevel_eq_of_fill (noise : ι → ℝ) {P t : ℝ}
    (hP : 0 ≤ P) (ht : minNoise noise ≤ t) (he : fillPower noise t = P) :
    powerWaterLevel noise P = t := by
  obtain ⟨u,_,hu⟩ := exists_unique_powerWaterLevel_ge noise hP
  exact (hu _ (powerWaterLevel_spec noise hP)).trans (hu t ⟨ht,he⟩).symm

theorem powerWaterLevel_zero (noise : ι → ℝ) : powerWaterLevel noise 0 = minNoise noise :=
  powerWaterLevel_eq_of_fill noise le_rfl le_rfl (fillPower_at_minNoise noise)

theorem minNoise_lt_powerWaterLevel (noise : ι → ℝ) {P : ℝ} (hP : 0 < P) :
    minNoise noise < powerWaterLevel noise P := by
  obtain ⟨h,he⟩ := powerWaterLevel_spec noise hP.le
  refine lt_of_le_of_ne h fun hEq => ?_
  rw [← hEq,fillPower_at_minNoise] at he
  exact hP.ne' he.symm

theorem powerWaterLevel_pos (noise : ι → ℝ) (hNoise : ∀ i, 0 < noise i) (P : ℝ) :
    0 < powerWaterLevel noise P := by
  obtain ⟨i,hi⟩ := exists_noise_eq_minNoise noise
  exact (hi.symm ▸ hNoise i).trans_le (powerWaterLevel_spec_clamped noise P).1

theorem powerWaterLevel_strict (noise : ι → ℝ) {P Q : ℝ} (hP : 0 ≤ P) (hPQ : P < Q) :
    powerWaterLevel noise P < powerWaterLevel noise Q := by
  by_contra! h
  have he := fillPower_monotone noise h
  rw [(powerWaterLevel_spec noise (hP.trans hPQ.le)).2,(powerWaterLevel_spec noise hP).2] at he
  exact hPQ.not_ge he

theorem powerWaterLevel_monotoneOn (noise : ι → ℝ) :
    MonotoneOn (powerWaterLevel noise) (Ici 0) := by
  intro P hP Q _ hPQ
  rcases hPQ.eq_or_lt with h | h
  · rw [h]
  · exact (powerWaterLevel_strict noise hP h).le

theorem powerWaterLevel_dist_le (noise : ι → ℝ) {P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    dist (powerWaterLevel noise P) (powerWaterLevel noise Q) ≤ dist P Q := by
  have h (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s ≤ t) :
      dist (powerWaterLevel noise t) (powerWaterLevel noise s) ≤ dist t s := by
    have hm := powerWaterLevel_monotoneOn noise hs ht hst
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hm),abs_of_nonneg (sub_nonneg.mpr hst)]
    have he := fillPower_increase_ge noise (powerWaterLevel_spec noise hs).1 hm
    rwa [(powerWaterLevel_spec noise hs).2,(powerWaterLevel_spec noise ht).2] at he
  rcases le_total P Q with hPQ|hQP
  · simpa only [dist_comm] using h P Q hP hQ hPQ
  · exact h Q P hQ hP hQP

theorem continuousOn_powerWaterLevel (noise : ι → ℝ) :
    ContinuousOn (powerWaterLevel noise) (Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul ?_ :
    LipschitzOnWith 1 (powerWaterLevel noise) (Ici 0)).continuousOn
  intro P hP Q hQ
  simpa only [NNReal.coe_one,one_mul] using powerWaterLevel_dist_le noise hP hQ

end

end MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian
