import MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian.PowerAllocation.WaterLevel

/-!
# Strict optimality of the power allocation
-/

open scoped BigOperators
open Classical Finset

namespace MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian

noncomputable section

variable {ι : Type*} [Fintype ι]

def channelRate (noise power : ℝ) : ℝ := Real.log (1 + power/noise)/2

def allocationRate (noise power : ι → ℝ) : ℝ := ∑ i, channelRate (noise i) (power i)

def powerFeasible (P : ℝ) (power : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ power i) ∧ ∑ i, power i ≤ P

theorem channelRate_add_noise (N q : ℝ) (hN : 0 < N) :
    channelRate N q = Real.log ((N+q)/N)/2 := by
  rw [channelRate,add_div,div_self hN.ne']

theorem channelRate_tangent (N a b : ℝ) (hN : 0 < N) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    channelRate N b-channelRate N a ≤ (b-a)/(2*(N+a)) ∧
      (a ≠ b → channelRate N b-channelRate N a < (b-a)/(2*(N+a))) := by
  have hA := add_pos_of_pos_of_nonneg hN ha
  have hB := add_pos_of_pos_of_nonneg hN hb
  have hpos := div_pos hB hA
  have he : channelRate N b-channelRate N a = Real.log ((N+b)/(N+a))/2 := by
    rw [channelRate_add_noise N b hN,channelRate_add_noise N a hN,
      Real.log_div hB.ne' hN.ne',Real.log_div hA.ne' hN.ne',Real.log_div hB.ne' hA.ne']
    ring
  have hr : ((N+b)/(N+a)-1)/2 = (b-a)/(2*(N+a)) := by
    field_simp [hA.ne']
    ring
  constructor
  · rw [he,← hr]
    exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hpos) (by norm_num)
  · intro hab
    have hne : (N+b)/(N+a) ≠ 1 := by
      intro hh
      have ht := (div_eq_iff hA.ne').mp hh
      apply hab
      linarith only [ht]
    rw [he,← hr]
    exact div_lt_div_of_pos_right (Real.log_lt_sub_one_of_pos hpos hne) (by norm_num)

theorem powerAbove_add_noise (N t : ℝ) : N + powerAbove N t = max N t := by
  rcases le_total N t with h|h
  · rw [powerAbove,max_eq_left (sub_nonneg.mpr h),max_eq_right h]
    ring
  · rw [powerAbove,max_eq_right (sub_nonpos.mpr h),max_eq_left h,add_zero]

theorem waterAllocation_tangent (N t q : ℝ) (hN : 0 < N) (ht : 0 < t) (hq : 0 ≤ q) :
    channelRate N q-channelRate N (powerAbove N t) ≤ (q-powerAbove N t)/(2*t) ∧
      (q ≠ powerAbove N t → channelRate N q-channelRate N (powerAbove N t) <
        (q-powerAbove N t)/(2*t)) := by
  obtain ⟨hL,hStrict⟩ := channelRate_tangent N (powerAbove N t) q hN (powerAbove_nonneg _ _) hq
  have hcoef : (q-powerAbove N t)/(2*(N+powerAbove N t)) ≤ (q-powerAbove N t)/(2*t) := by
    rw [powerAbove_add_noise]
    rcases le_total N t with h|h
    · rw [max_eq_right h]
    · rw [powerAbove,max_eq_right (sub_nonpos.mpr h),max_eq_left h,sub_zero]
      exact div_le_div_of_nonneg_left hq (mul_pos (by norm_num) ht)
        (mul_le_mul_of_nonneg_left h (by norm_num))
  exact ⟨hL.trans hcoef,fun hn => (hStrict hn.symm).trans_le hcoef⟩

variable [Nonempty ι]

def optimalPower (noise : ι → ℝ) (P : ℝ) (i : ι) : ℝ :=
  powerAbove (noise i) (powerWaterLevel noise P)

def filledRate (noise : ι → ℝ) (P : ℝ) : ℝ := allocationRate noise (optimalPower noise P)

theorem optimalPower_total (noise : ι → ℝ) {P : ℝ} (hP : 0 ≤ P) :
    ∑ i, optimalPower noise P i = P :=
  (powerWaterLevel_spec noise hP).2

theorem optimalPower_feasible (noise : ι → ℝ) {P : ℝ} (hP : 0 ≤ P) :
    powerFeasible P (optimalPower noise P) :=
  ⟨fun _ => powerAbove_nonneg _ _,(optimalPower_total noise hP).le⟩

theorem optimalPower_gain_le (noise : ι → ℝ) (hN : ∀ i, 0 < noise i) {P : ℝ} (hP : 0 ≤ P)
    {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) :
    allocationRate noise q-filledRate noise P ≤ ((∑ i, q i)-P)/(2*powerWaterLevel noise P) ∧
      (q ≠ optimalPower noise P →
        allocationRate noise q-filledRate noise P < ((∑ i, q i)-P)/(2*powerWaterLevel noise P)) := by
  have ht := powerWaterLevel_pos noise hN P
  have hs (i : ι) := waterAllocation_tangent (noise i) (powerWaterLevel noise P) (q i) (hN i) ht (hq i)
  have hsum :
      (∑ i, (q i - optimalPower noise P i) / (2 * powerWaterLevel noise P)) =
        ((∑ i, q i) - P) / (2 * powerWaterLevel noise P) := by
    simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib, optimalPower_total noise hP]
  unfold filledRate allocationRate
  rw [← sum_sub_distrib, ← hsum]
  constructor
  · exact sum_le_sum (fun i _ => (hs i).1)
  · intro hne
    obtain ⟨i,hi⟩ : ∃ i, q i ≠ optimalPower noise P i := by
      by_contra! hh
      exact hne (funext hh)
    exact sum_lt_sum (fun j _ => (hs j).1) ⟨i,mem_univ i,(hs i).2 hi⟩

theorem optimalPower_optimal (noise : ι → ℝ) (hN : ∀ i, 0 < noise i) {P : ℝ} (hP : 0 ≤ P)
    {q : ι → ℝ} (hq : powerFeasible P q) :
    allocationRate noise q ≤ filledRate noise P ∧
      (allocationRate noise q = filledRate noise P → q = optimalPower noise P) := by
  obtain ⟨h,hStrict⟩ := optimalPower_gain_le noise hN hP hq.1
  have hb : ((∑ i, q i)-P)/(2*powerWaterLevel noise P) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hq.2) (by
      have := powerWaterLevel_pos noise hN P
      positivity)
  refine ⟨sub_nonpos.mp (h.trans hb),?_⟩
  intro he
  by_contra hne
  have hl := (hStrict hne).trans_le hb
  rw [he,sub_self] at hl
  exact (lt_irrefl _) hl

theorem optimalPower_zero (noise : ι → ℝ) :
    optimalPower noise 0 = 0 ∧ filledRate noise 0 = 0 := by
  have he : optimalPower noise 0 = 0 := by
    funext i
    unfold optimalPower powerAbove
    rw [powerWaterLevel_zero,max_eq_right (sub_nonpos.mpr (minNoise_le noise i))]
    rfl
  refine ⟨he,?_⟩
  simp [filledRate,allocationRate,he,channelRate]

theorem filledRate_as_waterLevel (noise : ι → ℝ) (hN : ∀ i, 0 < noise i) (P : ℝ) :
    filledRate noise P = ∑ i, Real.log (max (noise i) (powerWaterLevel noise P)/noise i)/2 := by
  apply sum_congr rfl
  intro i _
  rw [channelRate_add_noise (noise i) _ (hN i),optimalPower,powerAbove_add_noise]

/-- Math Workspace anchor: #h-2d3f127d19569424

For a positive budget the water level above the least noise is unique,
and its capped excess allocation is the unique optimizer. -/
theorem unique_power_water_filling (noise : ι → ℝ) (hN : ∀ i, 0 < noise i) {P : ℝ} (hP : 0 < P) :
    (∃! t, minNoise noise < t ∧ fillPower noise t = P) ∧
    powerFeasible P (optimalPower noise P) ∧
    ∀ q, powerFeasible P q →
      allocationRate noise q ≤ filledRate noise P ∧
      (allocationRate noise q = filledRate noise P → q = optimalPower noise P) := by
  refine ⟨?_,optimalPower_feasible noise hP.le,fun _ => optimalPower_optimal noise hN hP.le⟩
  refine ⟨powerWaterLevel noise P, ⟨minNoise_lt_powerWaterLevel noise hP,
    (powerWaterLevel_spec noise hP.le).2⟩,?_⟩
  rintro t ⟨ht,htP⟩
  exact (powerWaterLevel_eq_of_fill noise hP.le ht.le htP).symm

end

end MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian
