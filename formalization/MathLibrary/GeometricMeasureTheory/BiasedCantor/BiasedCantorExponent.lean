import MathLibrary.GeometricMeasureTheory.BiasedCantor.BiasedCantorProbability
import MathLibrary.GeometricMeasureTheory.CantorIntervalMass.CantorIntervalMass
import MathLibrary.GeometricMeasureTheory.CantorCover.CantorCriticalExponent

namespace MathLibrary.GeometricMeasureTheory

open Filter MeasureTheory Set MathLibrary.Analysis.Whitney
open scoped ENNReal Topology

/-- The largest candidate exponent is determined by the heavier digit.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
noncomputable def cantorBiasedExponent (p : ℝ) : ℝ :=
  -Real.log (cantorMaxWeight p) / Real.log 3

theorem cantorBiasedExponent_eq_log_inverse (p : ℝ) :
    cantorBiasedExponent p = Real.log ((cantorMaxWeight p)⁻¹) / Real.log 3 := by
  rw [cantorBiasedExponent, Real.log_inv]

theorem cantorBiasedExponent_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    0 < cantorBiasedExponent p := by
  have hq := cantorMaxWeight_mem_Ioo hp
  exact div_pos (neg_pos.2 (Real.log_neg hq.1 hq.2)) (Real.log_pos (by norm_num))

private theorem three_rpow_cantorBiasedExponent {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (3 : ℝ) ^ cantorBiasedExponent p = (cantorMaxWeight p)⁻¹ := by
  rw [cantorBiasedExponent_eq_log_inverse]
  exact Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.2 (cantorMaxWeight_mem_Ioo hp).1)

private theorem triadicScale_rpow_biased {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    ((3⁻¹ : ℝ)^n) ^ cantorBiasedExponent p = (cantorMaxWeight p)^n := by
  rw [← Real.rpow_natCast_mul (by positivity), mul_comm (n : ℝ),
    Real.rpow_mul_natCast (by positivity), Real.inv_rpow (by norm_num),
    three_rpow_cantorBiasedExponent hp, inv_inv]

private theorem biasedCantorProbability_Icc_le_level {p a b : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {n : ℕ}
    (hShort : b - a < (3⁻¹ : ℝ)^n) :
    biasedCantorProbability p (Icc a b) ≤ ENNReal.ofReal ((cantorMaxWeight p)^n) := by
  rw [← measure_inter_conull (s := Icc a b) (biasedCantorProbability_cantorSet_compl p)]
  have hWord {x : ℝ} (hx : x ∈ cantorSet) :
      ∃ w : List Bool, w.length = n ∧ x ∈ cantorRetainedInterval w := by
    have h : x ∈ preCantorSet n := mem_iInter.1 hx n
    rwa [preCantorSet_eq_word_intervals] at h
  by_cases hNonempty : (Icc a b ∩ cantorSet).Nonempty
  · obtain ⟨x,hxJ,hxC⟩ := hNonempty
    obtain ⟨w,hw,hxw⟩ := hWord hxC
    have hSub : Icc a b ∩ cantorSet ⊆ cantorRetainedInterval w := by
      intro y hy
      obtain ⟨v,hv,hyv⟩ := hWord hy.2
      have heq := cantor_Icc_retained_word_unique (hw.trans hv.symm)
        (by rwa [hw]) ⟨x,hxJ,hxw⟩ ⟨y,hy.1,hyv⟩
      simpa only [heq] using hyv
    calc
      _ ≤ biasedCantorProbability p (cantorRetainedInterval w) := measure_mono hSub
      _ = _ := biasedCantorProbability_retainedInterval hp w
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by rw [← hw]; exact cantorBiasedWordWeight_le_max_pow hp w)
  · rw [not_nonempty_iff_eq_empty.1 hNonempty, measure_empty]
    exact zero_le _

/-- The exponent of the heavier digit is attained by every short closed interval,
with uniform constant the reciprocal of the larger weight.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem biasedCantorProbability_Icc_le_exponent {p a b : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hab : a ≤ b) (hLength : b - a ≤ 1) :
    biasedCantorProbability p (Icc a b) ≤
      ENNReal.ofReal ((cantorMaxWeight p)⁻¹ * (b - a) ^ cantorBiasedExponent p) := by
  rcases eq_or_lt_of_le hab with rfl | hPos
  · rw [Icc_self, biasedCantorProbability_singleton hp]
    exact zero_le _
  have hq := cantorMaxWeight_mem_Ioo hp
  rcases eq_or_lt_of_le hLength with hOne | hLt
  · rw [hOne, Real.one_rpow, mul_one]
    calc
      _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal (1 : ℝ) := ENNReal.ofReal_one.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ((one_le_inv₀ hq.1).2 hq.2.le)
  obtain ⟨n, ⟨hnlo,hnhi⟩, _⟩ := existsUnique_cantor_triadic_scale (sub_pos.2 hPos) hLt
  have heq : (cantorMaxWeight p)^n =
      (cantorMaxWeight p)⁻¹ * ((3⁻¹ : ℝ)^(n+1)) ^ cantorBiasedExponent p := by
    rw [triadicScale_rpow_biased hp, pow_succ', ← mul_assoc, inv_mul_cancel₀ hq.1.ne', one_mul]
  refine (biasedCantorProbability_Icc_le_level hp hnhi).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hnlo (cantorBiasedExponent_pos hp).le) (inv_nonneg.2 hq.1.le)

/-- The heavier bit is the right bit in the equality case. -/
noncomputable def cantorHeavierBit (p : ℝ) : Bool := decide (p ≤ 1 - p)

private theorem cantorBiasedWeight_heavier (p : ℝ) :
    cantorBiasedWeight p (cantorHeavierBit p) = cantorMaxWeight p := by
  by_cases h : p ≤ 1-p
  · simp [cantorBiasedWeight, cantorHeavierBit, cantorMaxWeight, h]
  · have h' : 1-p ≤ p := le_of_lt (lt_of_not_ge h)
    simp [cantorBiasedWeight, cantorHeavierBit, cantorMaxWeight, h, max_eq_left h']

theorem cantorBiasedWordWeight_replicate_heavier (p : ℝ) (n : ℕ) :
    cantorBiasedWordWeight p (List.replicate n (cantorHeavierBit p)) = (cantorMaxWeight p)^n := by
  induction n with
  | zero => simp [cantorBiasedWordWeight]
  | succ n ih => rw [List.replicate_succ, cantorBiasedWordWeight, cantorBiasedWeight_heavier, ih, pow_succ']

/-- The n-level interval along the heavier branch has mass exactly the n-th
power of the larger weight.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem biasedCantorProbability_repeated_heavier {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    biasedCantorProbability p (cantorRetainedInterval (List.replicate n (cantorHeavierBit p))) =
      ENNReal.ofReal ((cantorMaxWeight p)^n) := by
  rw [biasedCantorProbability_retainedInterval hp, cantorBiasedWordWeight_replicate_heavier]

/-- The mass divided by the t-th power of the length for the repeated heavier branch. -/
noncomputable def cantorHeavierRatio (p t : ℝ) (n : ℕ) : ℝ :=
  (biasedCantorProbability p (cantorRetainedInterval (List.replicate n (cantorHeavierBit p)))).toReal /
    (((3⁻¹ : ℝ)^n)^t)

/-- The actual heavier-word ratio has the stated power-law value.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem cantorHeavierRatio_eq {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (t : ℝ) (n : ℕ) :
    cantorHeavierRatio p t n = (3 : ℝ) ^ ((n : ℝ) * (t - cantorBiasedExponent p)) := by
  rw [cantorHeavierRatio, biasedCantorProbability_repeated_heavier hp,
    ENNReal.toReal_ofReal (pow_nonneg (cantorMaxWeight_mem_Ioo hp).1.le _),
    ← triadicScale_rpow_biased hp n, ← Real.rpow_sub (by positivity),
    ← Real.rpow_natCast_mul (by positivity), Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num)]
  congr 1
  ring

/-- The repeated heavier cylinders exclude every strictly larger exponent by a genuine
unbounded mass-to-length-power ratio.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem tendsto_cantorHeavierRatio_atTop {p t : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (ht : cantorBiasedExponent p < t) : Tendsto (cantorHeavierRatio p t) atTop atTop := by
  have hSeq : cantorHeavierRatio p t = fun n => ((3 : ℝ) ^ (t - cantorBiasedExponent p)) ^ n := by
    funext n
    rw [cantorHeavierRatio_eq hp, mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num)]
  rw [hSeq]
  exact tendsto_pow_atTop_atTop_of_one_lt (Real.one_lt_rpow (by norm_num) (sub_pos.2 ht))

/-- Admissible positive exponents satisfy the uniform interval estimate at some
positive scale with a positive constant.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
def CantorBiasedIntervalExponent (p t : ℝ) : Prop :=
  0 < t ∧ ∃ A > 0, ∃ r₀ > 0, ∀ ⦃a b : ℝ⦄, a ≤ b → b - a ≤ r₀ →
    biasedCantorProbability p (Icc a b) ≤ ENNReal.ofReal (A * (b - a)^t)

/-- The heavier digit gives the largest admissible positive power.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem isGreatest_cantorBiasedIntervalExponent {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    IsGreatest {t : ℝ | CantorBiasedIntervalExponent p t} (cantorBiasedExponent p) := by
  constructor
  · refine ⟨cantorBiasedExponent_pos hp, (cantorMaxWeight p)⁻¹, inv_pos.2 (cantorMaxWeight_mem_Ioo hp).1,
      1 / 2, by norm_num, ?_⟩
    intro a b hab hLength
    exact biasedCantorProbability_Icc_le_exponent hp hab (hLength.trans (by norm_num))
  · intro t ht
    obtain ⟨_, A, hA, r₀, hr₀, hBound⟩ := ht
    apply le_of_not_gt
    intro hTooLarge
    have hRatioLarge : ∀ᶠ n : ℕ in atTop, A < cantorHeavierRatio p t n :=
      (tendsto_cantorHeavierRatio_atTop hp hTooLarge).eventually_gt_atTop A
    have hMesh : Tendsto (fun n : ℕ => (3⁻¹ : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num)
    have hMeshSmall : ∀ᶠ n : ℕ in atTop, (3⁻¹ : ℝ)^n < r₀ := hMesh (Iio_mem_nhds hr₀)
    obtain ⟨n, hnRatio, hnMesh⟩ := (hRatioLarge.and hMeshSmall).exists
    let w := List.replicate n (cantorHeavierBit p)
    let a := ∑ i : Fin w.length, (cond (w.get i) (2 : ℝ) 0) / (3 : ℝ)^(i.val + 1)
    let b := a + (3⁻¹ : ℝ)^w.length
    have hInterval : cantorRetainedInterval w = Icc a b :=
      cantor_retained_interval_eq_Icc_digit_sum w
    have hLength : b - a = (3⁻¹ : ℝ)^n := by
      dsimp only [b, w]
      rw [add_sub_cancel_left, List.length_replicate]
    have hOrder : a ≤ b := sub_nonneg.1 (hLength.symm ▸ (by positivity : 0 ≤ (3⁻¹ : ℝ)^n))
    have hMass := hBound hOrder (hLength.symm ▸ hnMesh.le)
    rw [← hInterval, hLength] at hMass
    have hMassReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
    rw [ENNReal.toReal_ofReal (mul_nonneg hA.le (Real.rpow_nonneg (by positivity) _))] at hMassReal
    have hRatioLe : cantorHeavierRatio p t n ≤ A :=
      (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).2 hMassReal
    exact not_lt_of_ge hRatioLe hnRatio

/-- The biased exponent equals the ordinary Cantor exponent exactly for equal
left and right weights.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem cantorBiasedExponent_eq_critical_iff {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    cantorBiasedExponent p = cantorCriticalExponent ↔ p = 1 / 2 := by
  constructor
  · intro h
    have hLog3 := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne'
    have hProd := congrArg (fun t : ℝ => t * Real.log 3) h
    simp only [cantorBiasedExponent, cantorCriticalExponent, div_mul_cancel₀ _ hLog3] at hProd
    have hLog : Real.log (cantorMaxWeight p) = Real.log (1 / 2 : ℝ) := by
      rw [one_div, Real.log_inv]
      linarith only [hProd]
    have hMax := Real.log_injOn_pos (cantorMaxWeight_mem_Ioo hp).1 (by norm_num) hLog
    have hpLeft : p ≤ cantorMaxWeight p := le_max_left ..
    have hpRight : 1 - p ≤ cantorMaxWeight p := le_max_right ..
    linarith only [hpLeft, hpRight, hMax]
  · intro h
    subst p
    have hMax : cantorMaxWeight (1 / 2 : ℝ) = 1 / 2 := by norm_num [cantorMaxWeight]
    rw [cantorBiasedExponent, cantorCriticalExponent, hMax, one_div, Real.log_inv, neg_neg]

end MathLibrary.GeometricMeasureTheory
