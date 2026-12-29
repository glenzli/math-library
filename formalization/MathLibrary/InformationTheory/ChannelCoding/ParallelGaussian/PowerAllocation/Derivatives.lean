import MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian.PowerAllocation.Allocation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Marginal value through changes of the active channel set
-/

open scoped BigOperators Topology
open Classical Set Filter

namespace MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def powerSlope (noise : ι → ℝ) (P : ℝ) : ℝ := 1 / (2 * powerWaterLevel noise P)

omit [Nonempty ι] in
def activeCount (noise : ι → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter (fun i => noise i < t)).card

theorem activeCount_pos (noise : ι → ℝ) {t : ℝ} (ht : minNoise noise < t) :
    0 < activeCount noise t := by
  obtain ⟨i,hi⟩ := exists_noise_eq_minNoise noise
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi ▸ ht⟩⟩

theorem filledRate_support (noise : ι → ℝ) (hN : ∀ i, 0 < noise i) {P Q : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    filledRate noise Q - filledRate noise P ≤ powerSlope noise P * (Q - P) := by
  have h := (optimalPower_gain_le noise hN hP (optimalPower_feasible noise hQ).1).1
  rw [optimalPower_total noise hQ] at h
  calc
    _ ≤ (Q-P) / (2 * powerWaterLevel noise P) := h
    _ = _ := by unfold powerSlope; ring

theorem filledRate_hasDerivAt (noise : ι → ℝ) (hN : ∀ i, 0 < noise i) {P : ℝ}
    (hP : 0 < P) : HasDerivAt (filledRate noise) (powerSlope noise P) P := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hI := Ici_mem_nhds hP
  have hLevel : ContinuousAt (powerWaterLevel noise) P :=
    (continuousOn_powerWaterLevel noise).continuousAt hI
  have hSlope : ContinuousAt (powerSlope noise) P :=
    continuousAt_const.div (hLevel.const_mul 2)
      (mul_ne_zero (by norm_num) (powerWaterLevel_pos noise hN P).ne')
  have ht : Tendsto (powerSlope noise) (𝓝[≠] P) (𝓝 (powerSlope noise P)) :=
    hSlope.tendsto.mono_left nhdsWithin_le_nhds
  have hQ : ∀ᶠ Q in 𝓝[≠] P, Q ∈ Ici (0 : ℝ) :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds hI
  have hQ' : ∀ᶠ Q in 𝓝[≠] P, Q ∈ Ici (0 : ℝ) ∧ Q ≠ P :=
    hQ.and eventually_mem_nhdsWithin
  have hs : ∀ᶠ Q in 𝓝[≠] P,
      min (powerSlope noise P) (powerSlope noise Q) ≤ slope (filledRate noise) P Q ∧
        slope (filledRate noise) P Q ≤ max (powerSlope noise P) (powerSlope noise Q) := by
    filter_upwards [hQ'] with Q h
    have hup := filledRate_support noise hN hP.le h.1
    have hl := filledRate_support noise hN h.1 hP.le
    have hlo : powerSlope noise Q * (Q - P) ≤ filledRate noise Q - filledRate noise P := by
      linarith only [hl]
    rw [slope_def_field]
    rcases lt_or_gt_of_ne h.2 with hl | hr
    · have hlow := (le_div_iff_of_neg (sub_neg.mpr hl)).mpr hup
      have hhigh := (div_le_iff_of_neg (sub_neg.mpr hl)).mpr hlo
      exact ⟨(min_le_left _ _).trans hlow, hhigh.trans (le_max_right _ _)⟩
    · have hlow := (le_div_iff₀ (sub_pos.mpr hr)).mpr hlo
      have hhigh := (div_le_iff₀ (sub_pos.mpr hr)).mpr hup
      exact ⟨(min_le_right _ _).trans hlow, hhigh.trans (le_max_left _ _)⟩
  have hC : Tendsto (fun _ : ℝ => powerSlope noise P) (𝓝[≠] P) (𝓝 (powerSlope noise P)) :=
    tendsto_const_nhds
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using hC.min ht)
    (by simpa only [max_self] using hC.max ht)
    (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)

theorem filledRate_deriv_continuousOn (noise : ι → ℝ) (hN : ∀ i, 0 < noise i) :
    ContinuousOn (deriv (filledRate noise)) (Ioi 0) := by
  have h : ContinuousOn (powerSlope noise) (Ioi 0) := by
    apply continuousOn_const.div
    · exact ((continuousOn_powerWaterLevel noise).mono (fun _ hP => mem_Ici.mpr (mem_Ioi.mp hP).le)).const_mul 2
    · intro P _
      exact mul_ne_zero (by norm_num) (powerWaterLevel_pos noise hN P).ne'
  exact h.congr fun _ hP => (filledRate_hasDerivAt noise hN hP).deriv

omit [Nonempty ι] in
theorem fillPower_locally_affine (noise : ι → ℝ) (t : ℝ) (h : ∀ i, noise i ≠ t) :
    ∀ᶠ u in 𝓝 t, fillPower noise u - fillPower noise t = (activeCount noise t : ℝ) * (u-t) := by
  have hper (i : ι) : ∀ᶠ u in 𝓝 t, powerAbove (noise i) u - powerAbove (noise i) t =
      if noise i < t then u-t else 0 := by
    rcases lt_or_gt_of_ne (h i) with hi | hi
    · filter_upwards [Ioi_mem_nhds hi] with u hu
      rw [powerAbove,powerAbove,max_eq_left (sub_nonneg.mpr hu.le),
        max_eq_left (sub_nonneg.mpr hi.le),if_pos hi]
      ring
    · filter_upwards [Iio_mem_nhds hi] with u hu
      rw [powerAbove,powerAbove,max_eq_right (sub_nonpos.mpr hu.le),
        max_eq_right (sub_nonpos.mpr hi.le),sub_self,if_neg hi.not_gt]
  filter_upwards [eventually_all.mpr hper] with u hu
  rw [fillPower, fillPower, ← Finset.sum_sub_distrib]
  simp_rw [hu]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem powerWaterLevel_hasDerivAt (noise : ι → ℝ) {P : ℝ} (hP : 0 < P)
    (ht : ∀ i, noise i ≠ powerWaterLevel noise P) :
    HasDerivAt (powerWaterLevel noise) (1 / (activeCount noise (powerWaterLevel noise P) : ℝ)) P := by
  let t := powerWaterLevel noise P
  let k : ℝ := activeCount noise t
  have hk : 0 < k := Nat.cast_pos.mpr (activeCount_pos noise (minNoise_lt_powerWaterLevel noise hP))
  have hI := Ici_mem_nhds hP
  have hc := (continuousOn_powerWaterLevel noise).continuousAt hI
  have heq : ∀ᶠ Q in 𝓝 P, powerWaterLevel noise Q = t + (Q-P)/k := by
    filter_upwards [hI, hc.tendsto.eventually (fillPower_locally_affine noise t ht)] with Q hQ h
    change fillPower noise (powerWaterLevel noise Q)-fillPower noise (powerWaterLevel noise P) =
      k*(powerWaterLevel noise Q-t) at h
    rw [(powerWaterLevel_spec noise hQ).2,(powerWaterLevel_spec noise hP.le).2] at h
    have he : (Q-P)/k = powerWaterLevel noise Q-t := (div_eq_iff hk.ne').mpr (by
      linarith only [h,mul_comm k (powerWaterLevel noise Q-t)])
    linarith only [he]
  have h : HasDerivAt (fun Q : ℝ => t + (Q-P)/k) (1/k) P := by
    simpa only [id_eq, sub_zero] using
      (((hasDerivAt_id P).sub (hasDerivAt_const P P)).div_const k).const_add t
  exact h.congr_of_eventuallyEq heq

theorem activeChannel_hasDerivAt (noise : ι → ℝ) (hN : ∀ i, 0 < noise i) {P : ℝ}
    (hP : 0 < P) (ht : ∀ i, noise i ≠ powerWaterLevel noise P) (i : ι)
    (hi : noise i < powerWaterLevel noise P) :
    HasDerivAt (fun Q => channelRate (noise i) (optimalPower noise Q i))
      (1 / (2 * (activeCount noise (powerWaterLevel noise P) : ℝ) * powerWaterLevel noise P)) P := by
  let t := powerWaterLevel noise P
  let k : ℝ := activeCount noise t
  have ht' := powerWaterLevel_pos noise hN P
  have hk : 0 < k := Nat.cast_pos.mpr (activeCount_pos noise (minNoise_lt_powerWaterLevel noise hP))
  have hv := powerWaterLevel_hasDerivAt noise hP ht
  have h := ((hv.div_const (noise i)).log ((div_pos ht' (hN i)).ne')).div_const 2
  have hlog : HasDerivAt (fun Q => Real.log (powerWaterLevel noise Q / noise i) / 2)
      (1 / (2 * k * t)) P := by
    convert h using 1
    change 1 / (2 * k * t) = ((1/k)/(noise i))/(t/(noise i))/2
    field_simp [hk.ne', ht'.ne', (hN i).ne']
  apply hlog.congr_of_eventuallyEq
  filter_upwards [hv.continuousAt.tendsto.eventually (Ioi_mem_nhds hi)] with Q hQ
  rw [channelRate_add_noise _ _ (hN i), optimalPower, powerAbove_add_noise, max_eq_right hQ.le]

/-- Math Workspace anchor: #h-6ef38869d00fb20b

The optimal value has matching marginal gains at every positive budget,
including simultaneous activations, and the level has slope one over the
number of active channels between switches. -/
theorem parallel_power_derivative_exercise_18_5 (noise : ι → ℝ) (hN : ∀ i, 0 < noise i) {P : ℝ}
    (hP : 0 < P) :
    HasDerivWithinAt (filledRate noise) (powerSlope noise P) (Iic P) P ∧
    HasDerivWithinAt (filledRate noise) (powerSlope noise P) (Ici P) P ∧
    ContinuousOn (deriv (filledRate noise)) (Ioi 0) ∧
    ((∀ i, noise i ≠ powerWaterLevel noise P) →
      HasDerivAt (powerWaterLevel noise) (1 / (activeCount noise (powerWaterLevel noise P) : ℝ)) P ∧
      ∀ i, noise i < powerWaterLevel noise P →
        HasDerivAt (fun Q => channelRate (noise i) (optimalPower noise Q i))
          (1 / (2 * (activeCount noise (powerWaterLevel noise P) : ℝ) * powerWaterLevel noise P)) P) :=
  let h := filledRate_hasDerivAt noise hN hP
  ⟨h.hasDerivWithinAt, h.hasDerivWithinAt, filledRate_deriv_continuousOn noise hN,
    fun ht => ⟨powerWaterLevel_hasDerivAt noise hP ht, fun i => activeChannel_hasDerivAt noise hN hP ht i⟩⟩

end

end MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian
