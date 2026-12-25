import MathLibrary.Probability.NormalLimits.StandardizedBinomial
import Mathlib.Analysis.Complex.Trigonometric

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace MathLibrary.Probability.NormalLimits

open MathLibrary.Probability.WeakConvergence
open MathLibrary.Probability.ContinuousDistributions

local notation "normalLaw" =>
  (Subtype.mk (gaussianReal 0 1) (inferInstance : IsProbabilityMeasure (gaussianReal 0 1)) : ProbabilityMeasure ℝ)

private theorem half_le_one : (1/2 : ℝ≥0) ≤ 1 := by norm_num

/-- A finite band of the actual binomial count has the truncated binomial-sum probability. -/
theorem binomial_count_band_mass {p : ℝ≥0} (hp : p ≤ 1) (n lo hi : ℕ) (hHi : hi ≤ n) :
    (PMF.binomial p hp n).toMeasure.real {k : Fin (n+1) | lo ≤ k.val ∧ k.val ≤ hi} =
      ∑ k ∈ Finset.Icc lo hi, (n.choose k : ℝ) * (p : ℝ)^k * (1-(p : ℝ))^(n-k) := by
  classical
  let s : Set (Fin (n+1)) := {k | lo ≤ k.val ∧ k.val ≤ hi}
  let w : ℕ → ℝ := fun k => (n.choose k : ℝ)*(p : ℝ)^k*(1-(p : ℝ))^(n-k)
  have hpE : (p : ℝ≥0∞) ≤ 1 := ENNReal.coe_le_coe.mpr hp
  change (PMF.binomial p hp n).toMeasure.real s = ∑ k ∈ Finset.Icc lo hi, w k
  rw [measureReal_def, PMF.toMeasure_apply_fintype, ENNReal.toReal_sum]
  · calc
      _ = ∑ k : Fin (n+1), if lo ≤ k.val ∧ k.val ≤ hi then w k.val else 0 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : lo ≤ k.val ∧ k.val ≤ hi
        · rw [if_pos hk, Set.indicator_of_mem (show k ∈ s from hk), PMF.binomial_apply]
          simp only [w, Fin.val_last, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
            ENNReal.toReal_sub_of_le hpE ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_natCast]
          ring
        · rw [if_neg hk, Set.indicator_of_notMem (show k ∉ s from hk), ENNReal.toReal_zero]
      _ = ∑ k ∈ Finset.range (n+1), if lo ≤ k ∧ k ≤ hi then w k else 0 :=
        Fin.sum_univ_eq_sum_range (fun k => if lo ≤ k ∧ k ≤ hi then w k else 0) (n+1)
      _ = _ := by
        rw [← Finset.sum_filter]
        congr 1
        ext k
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        omega
  · intro k _
    by_cases hk : k ∈ s
    · rw [Set.indicator_of_mem hk]
      exact (PMF.binomial p hp n).apply_ne_top k
    · rw [Set.indicator_of_notMem hk]
      exact ENNReal.zero_ne_top

private theorem fair_scale (n : ℕ) : Real.sqrt ((n : ℝ)*(1/2)*(1-1/2)) = Real.sqrt (n : ℝ)/2 := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).mpr
  have h := Real.mul_self_sqrt hn
  nlinarith

/-- The characteristic function of the standardized fair count is an actual cosine power. -/
theorem fair_binomial_cosine (n : ℕ) (hn : 0 < n) (t : ℝ) :
    charFun (standardizedBinomial (1/2 : ℝ≥0) half_le_one n : Measure ℝ) t =
      (↑(Real.cos (t/Real.sqrt (n : ℝ))) : ℂ)^n := by
  have hr : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [standardizedBinomial_charFun]
  have hp : ((1/2 : ℝ≥0) : ℝ) = 1/2 := by norm_num
  rw [hp,fair_scale]
  congr 1
  unfold centeredBernoulliPhase
  let v := t/Real.sqrt (n : ℝ)
  have hPlus : (1-(1/2 : ℝ))*(t/(Real.sqrt (n : ℝ)/2)) = v := by
    dsimp [v]
    field_simp [hr.ne']
    ring
  have hMinus : -(1/2 : ℝ)*(t/(Real.sqrt (n : ℝ)/2)) = -v := by
    dsimp [v]
    field_simp [hr.ne']
  rw [hMinus,hPlus]
  change (↑(1-(1/2 : ℝ)) : ℂ) * Complex.exp (↑(-v)*Complex.I) +
    (↑(1/2 : ℝ) : ℂ) * Complex.exp (↑v*Complex.I) = (Real.cos v : ℂ)
  rw [Complex.ofReal_cos]
  have h := Complex.two_cos (v : ℂ)
  push_cast
  linear_combination -(1/2 : ℂ)*h

/-- At a hundred fair tosses, the closed one-standard-deviation event has the exact finite sum. -/
theorem fair_hundred_closed_probability :
    (PMF.binomial (1/2 : ℝ≥0) half_le_one 100).toMeasure.real
      {k : Fin 101 | 45 ≤ k.val ∧ k.val ≤ 55} =
      (1/2 : ℝ)^100 * ∑ k ∈ Finset.Icc 45 55, (Nat.choose 100 k : ℝ) := by
  rw [binomial_count_band_mass half_le_one 100 45 55 (by decide), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ 100 := (Finset.mem_Icc.mp hk).2.trans (by decide)
  have hHalf : ((1/2 : ℝ≥0) : ℝ) = 1/2 := by norm_num
  rw [hHalf, show 1-(1/2 : ℝ)=1/2 by norm_num]
  calc
    _ = (Nat.choose 100 k : ℝ) * ((1/2 : ℝ)^k*(1/2)^(100-k)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hk', mul_comm]

/-- Under the fair parameter the standardized readout is exactly the textbook linear formula. -/
theorem fair_standardized_readout (n : ℕ) (hn : 0 < n) (k : Fin (n+1)) :
    standardizedCount (1/2 : ℝ) n k = (2*(k.val : ℝ)-(n : ℝ))/Real.sqrt (n : ℝ) := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [standardizedCount, fair_scale]
  field_simp [hs.ne']

/-- The fair cosine powers have their Gaussian limit by the phase remainder estimate. -/
theorem fair_cosine_pow_limit (t : ℝ) :
    Tendsto (fun n : ℕ => (↑(Real.cos (t/Real.sqrt (n : ℝ))) : ℂ)^n) atTop
      (𝓝 (Complex.exp (↑(-(t^2/2) : ℝ)))) := by
  have hVar : Tendsto (fun n : ℕ => (n : ℝ)*(1/2)*(1-1/2)) atTop atTop := by
    have h (n : ℕ) : (1/4 : ℝ)*(n : ℝ) = (n : ℝ)*(1/2)*(1-1/2) := by ring
    simpa only [h] using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : 0 < (1/4 : ℝ))
  have h := centeredBernoulliPhase_tendsto_pow
    (p := fun _ => (1/2 : ℝ)) (Eventually.of_forall (fun _ => ⟨by norm_num, by norm_num⟩)) hVar t
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have he := fair_binomial_cosine n hn t
  rw [standardizedBinomial_charFun] at he
  have hHalf : ((1/2 : ℝ≥0) : ℝ) = 1/2 := by norm_num
  rw [hHalf] at he
  exact he

theorem fair_binomial_cdf_via_cosine :
    MathLibrary.Probability.WeakConvergence.CdfConverges
      (fun n => standardizedBinomial (1/2 : ℝ≥0) half_le_one n) atTop normalLaw := by
  apply cdfConverges_of_weak
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  have h := fair_cosine_pow_limit t
  have he : (fun n => charFun (standardizedBinomial (1/2 : ℝ≥0) half_le_one n : Measure ℝ) t) =ᶠ[atTop]
      fun n => (↑(Real.cos (t/Real.sqrt (n : ℝ))) : ℂ)^n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact fair_binomial_cosine n hn t
  have hGauss : charFun (gaussianReal 0 1) t = Complex.exp (↑(-(t^2/2) : ℝ)) := by
    rw [charFun_gaussianReal]
    push_cast
    congr 1
    ring
  change Tendsto (fun n => charFun (standardizedBinomial (1/2 : ℝ≥0) half_le_one n : Measure ℝ) t)
    atTop (𝓝 (charFun (gaussianReal 0 1) t))
  rw [hGauss]
  exact h.congr' he.symm

/-- The normal probability of the standard closed interval is expressed through its CDF. -/
theorem standard_normal_one_sd_probability :
    (gaussianReal 0 1).real (Icc (-1 : ℝ) 1) = 2*cdf (gaussianReal 0 1) 1-1 := by
  let ν := gaussianReal 0 1
  letI : NoAtoms ν := noAtoms_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hFlip : ν.map (fun x : ℝ => -x) = ν := by
    unfold ν
    rw [gaussianReal_map_neg, neg_zero]
  have hSet : (fun x : ℝ => -x) ⁻¹' Iic (-1) = Ici 1 := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_Ici, neg_le_neg_iff]
  have hEndpoint : (Ici (1 : ℝ)) =ᵐ[ν] Ioi 1 := by
    filter_upwards [ν.ae_ne 1] with x hx
    apply propext
    change (1 : ℝ) ≤ x ↔ 1 < x
    exact ⟨fun h => lt_of_le_of_ne h (Ne.symm hx), fun h => h.le⟩
  have hSymm : cdf ν (-1) = 1-cdf ν 1 := by
    calc
      _ = (ν.map (fun x : ℝ => -x)).real (Iic (-1)) := by rw [hFlip, cdf_eq_real]
      _ = ν.real (Ici 1) := by rw [map_measureReal_apply measurable_neg measurableSet_Iic, hSet]
      _ = ν.real (Ioi 1) := measureReal_congr hEndpoint
      _ = _ := by rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, cdf_eq_real]
  have hLeft : Icc (-1 : ℝ) 1 =ᵐ[ν] Ioc (-1) 1 := by
    filter_upwards [ν.ae_ne (-1)] with x hx
    apply propext
    change ((-1 : ℝ) ≤ x ∧ x ≤ 1) ↔ (-1 < x ∧ x ≤ 1)
    exact ⟨fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hx),h.2⟩, fun h => ⟨h.1.le,h.2⟩⟩
  change ν.real (Icc (-1) 1) = 2*cdf ν 1-1
  rw [measureReal_congr hLeft, cdf_real_Ioc _ (by norm_num), hSymm]
  ring

/-- The finite fair-coin probabilities on the closed standardized interval converge to
the normal one-standard-deviation probability. -/
theorem fair_binomial_closed_limit :
    Tendsto (fun n : ℕ => (standardizedBinomial (1/2 : ℝ≥0) half_le_one n : Measure ℝ).real
      (Icc (-1 : ℝ) 1)) atTop (𝓝 (2*cdf (gaussianReal 0 1) 1-1)) := by
  have hWeak := weak_of_cdfConverges fair_binomial_cdf_via_cosine
  letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hFront : (gaussianReal 0 1) (frontier (Icc (-1 : ℝ) 1)) = 0 := by
    rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]
    exact measure_union_null (measure_singleton _) (measure_singleton _)
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hWeak hFront
  have hReal := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Icc (-1) 1))).comp h
  rw [← standard_normal_one_sd_probability]
  exact hReal

/-- The closed standardized interval is the raw binomial event within one standard deviation. -/
theorem fair_one_sd_event (n : ℕ) (hn : 0 < n) :
    (standardizedBinomial (1/2 : ℝ≥0) half_le_one n : Measure ℝ).real (Icc (-1 : ℝ) 1) =
      (PMF.binomial (1/2 : ℝ≥0) half_le_one n).toMeasure.real
        {k : Fin (n+1) | |(k.val : ℝ)-(n : ℝ)/2| ≤ Real.sqrt (n : ℝ)/2} := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hHalf : ((1/2 : ℝ≥0) : ℝ) = 1/2 := by norm_num
  change ((PMF.binomial (1/2 : ℝ≥0) half_le_one n).toMeasure.map
    (standardizedCount ((1/2 : ℝ≥0) : ℝ) n)).real (Icc (-1 : ℝ) 1) = _
  rw [map_measureReal_apply Measurable.of_discrete measurableSet_Icc, hHalf]
  congr 1
  ext k
  change (-1 : ℝ) ≤ standardizedCount (1/2 : ℝ) n k ∧ standardizedCount (1/2 : ℝ) n k ≤ 1 ↔ _
  rw [fair_standardized_readout n hn, le_div_iff₀ hs, div_le_iff₀ hs]
  change (-1 : ℝ)*Real.sqrt (n : ℝ) ≤ 2*(k.val : ℝ)-(n : ℝ) ∧
    2*(k.val : ℝ)-(n : ℝ) ≤ 1*Real.sqrt (n : ℝ) ↔
    |(k.val : ℝ)-(n : ℝ)/2| ≤ Real.sqrt (n : ℝ)/2
  rw [abs_le]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

/-- The one-standard-deviation raw count event converges to the stated Gaussian probability. -/
theorem fair_one_sd_limit :
    Tendsto (fun n : ℕ => (PMF.binomial (1/2 : ℝ≥0) half_le_one n).toMeasure.real
      {k : Fin (n+1) | |(k.val : ℝ)-(n : ℝ)/2| ≤ Real.sqrt (n : ℝ)/2}) atTop
      (𝓝 (2*cdf (gaussianReal 0 1) 1-1)) := by
  refine fair_binomial_closed_limit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact fair_one_sd_event n hn

/-- At sample size one hundred the limiting event reduces to the actual finite band. -/
theorem fair_hundred_one_sd_probability :
    (PMF.binomial (1/2 : ℝ≥0) half_le_one 100).toMeasure.real
      {k : Fin 101 | |(k.val : ℝ)-(100 : ℝ)/2| ≤ Real.sqrt (100 : ℝ)/2} =
      (1/2 : ℝ)^100 * ∑ k ∈ Finset.Icc 45 55, (Nat.choose 100 k : ℝ) := by
  have hSqrt : Real.sqrt (100 : ℝ) = 10 := by
    exact (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [← fair_hundred_closed_probability, hSqrt]
  congr 1
  ext k
  change |(k.val : ℝ)-100/2| ≤ 10/2 ↔ 45 ≤ k.val ∧ k.val ≤ 55
  rw [abs_le]
  constructor
  · rintro ⟨h1,h2⟩
    have hL : (45 : ℝ) ≤ k.val := by linarith
    have hU : (k.val : ℝ) ≤ 55 := by linarith
    exact ⟨by exact_mod_cast hL, by exact_mod_cast hU⟩
  · rintro ⟨h1,h2⟩
    have hL : (45 : ℝ) ≤ k.val := by exact_mod_cast h1
    have hU : (k.val : ℝ) ≤ 55 := by exact_mod_cast h2
    constructor <;> linarith

/-- The finite sample has a positive atom at its center, where the limiting normal has no atom. -/
theorem fair_hundred_center_atom :
    0 < (standardizedBinomial (1/2 : ℝ≥0) half_le_one 100 : Measure ℝ).real ({0} : Set ℝ) ∧
      (gaussianReal 0 1).real ({0} : Set ℝ) = 0 := by
  letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  refine ⟨?_, by simp [measureReal_def]⟩
  have hHalf : ((1/2 : ℝ≥0) : ℝ) = 1/2 := by norm_num
  have hEvent : standardizedCount ((1/2 : ℝ≥0) : ℝ) 100 ⁻¹' ({0} : Set ℝ) =
      {k : Fin 101 | 50 ≤ k.val ∧ k.val ≤ 50} := by
    rw [hHalf]
    ext k
    change standardizedCount (1/2 : ℝ) 100 k = 0 ↔ 50 ≤ k.val ∧ k.val ≤ 50
    rw [fair_standardized_readout 100 (by decide)]
    have hs : Real.sqrt (100 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    constructor
    · intro h
      have hZero := (div_eq_iff hs).mp h
      have hk : (k.val : ℝ) = 50 := by norm_num at hZero; linarith
      have hk' : k.val = 50 := by exact_mod_cast hk
      exact ⟨hk'.ge,hk'.le⟩
    · rintro ⟨hL,hU⟩
      rw [le_antisymm hU hL]
      norm_num
  change 0 < ((PMF.binomial (1/2 : ℝ≥0) half_le_one 100).toMeasure.map
    (standardizedCount ((1/2 : ℝ≥0) : ℝ) 100)).real ({0} : Set ℝ)
  rw [map_measureReal_apply Measurable.of_discrete (measurableSet_singleton 0), hEvent,
    binomial_count_band_mass half_le_one 100 50 50 (by decide), Finset.Icc_self,
    Finset.sum_singleton, hHalf, show 1-(1/2 : ℝ)=1/2 by norm_num]
  have hChoose : 0 < (Nat.choose 100 50 : ℝ) := by exact_mod_cast Nat.choose_pos (by decide : 50 ≤ 100)
  positivity

end MathLibrary.Probability.NormalLimits
