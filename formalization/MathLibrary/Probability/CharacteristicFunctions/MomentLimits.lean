import MathLibrary.Probability.CharacteristicFunctions.CharacteristicLaws
import Mathlib.Probability.CentralLimitTheorem

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex Filter Set Asymptotics
open scoped ENNReal Real Topology ProbabilityTheory

namespace MathLibrary.Probability.CharacteristicFunctions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The second-order expansion for any square-integrable readout on its original probability space. -/
theorem charFun_map_second_order {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (fun t : ℝ ↦ charFun (μ.map X) t -
      (1 + ((∫ w, X w ∂μ) : ℝ) * t * I - ((∫ w, X w ^ 2 ∂μ) : ℝ) * t ^ 2 / 2))
      =o[𝓝 0] fun t : ℝ ↦ t ^ 2 := by
  have hMap : MemLp id 2 (μ.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX
  have hTaylor := taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun hMap)
  simpa only [taylorWithinEval_charFun_two_zero hX.aemeasurable hMap, Pi.pow_apply, sub_zero] using hTaylor

/-- The centered and variance-normalized IID sums converge pointwise in characteristic function. -/
theorem standardized_iid_charFun_limit {X : ℕ → Ω → ℝ}
    (hIndep : iIndepFun X μ) (hIdent : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX : MemLp (X 0) 2 μ) {σ : ℝ} (hσ : 0 < σ) (hv : Var[X 0; μ] = σ ^ 2) (t : ℝ) :
    let m := ∫ w, X 0 w ∂μ
    Tendsto (fun n : ℕ ↦ charFun (μ.map
      (fun w ↦ ((∑ k ∈ Finset.range n, X k w) - (n : ℝ) * m) / (σ * √(n : ℝ)))) t)
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
  let m := ∫ w, X 0 w ∂μ
  let Z (k : ℕ) (w : Ω) := (X k w - m) / σ
  have hTrans : Measurable (fun x : ℝ ↦ (x - m) / σ) := by fun_prop
  have hZIndep : iIndepFun Z μ := hIndep.comp _ (fun _ ↦ hTrans)
  have hZIdent (k : ℕ) : IdentDistrib (Z k) (Z 0) μ μ := (hIdent k).comp hTrans
  have hInt := hX.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hz0 : (∫ w, Z 0 w ∂μ) = 0 := by
    simp only [Z]
    rw [integral_div, integral_sub hInt (integrable_const m),integral_const,probReal_univ,one_smul]
    change (m - m) / σ = 0
    simp
  have hz2 : (∫ w, Z 0 w ^ 2 ∂μ) = 1 := by
    simp only [Z,div_pow]
    rw [integral_div, ← variance_eq_integral hX.aemeasurable,hv, div_self (pow_ne_zero _ hσ.ne')]
  have hAux := tendsto_charFun_inv_sqrt_mul_pow (hZIdent 0).aemeasurable_fst hz0 hz2 t
  have hRead (n : ℕ) :
      (fun w ↦ ((∑ k ∈ Finset.range n, X k w) - (n : ℝ) * m) / (σ * √(n : ℝ))) =
        fun w ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, Z k w := by
    funext w
    have hSum : (∑ k ∈ Finset.range n, Z k w) =
        ((∑ k ∈ Finset.range n, X k w) - (n : ℝ) * m) / σ := by
      simp [Z,← Finset.sum_div,Finset.sum_sub_distrib]
    rw [hSum]
    simp [div_eq_mul_inv,mul_inv_rev,mul_comm,mul_assoc,mul_left_comm]
  change Tendsto (fun n : ℕ ↦ charFun (μ.map
    (fun w ↦ ((∑ k ∈ Finset.range n, X k w) - (n : ℝ) * m) / (σ * √(n : ℝ)))) t) atTop _
  refine hAux.congr' (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [hRead n, charFun_inv_sqrt_mul_sum hZIndep hZIdent]

/-- With zero common variance, every centered prefix sum vanishes on one event of full measure. -/
theorem iid_zero_variance_centered_sum {X : ℕ → Ω → ℝ}
    (hIdent : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hX : MemLp (X 0) 2 μ) (hv : Var[X 0; μ] = 0) :
    ∀ᵐ w ∂μ, ∀ n : ℕ, (∑ k ∈ Finset.range n, (X k w - ∫ v, X 0 v ∂μ)) = 0 := by
  have hc (k : ℕ) : ∀ᵐ w ∂μ, X k w = ∫ v, X 0 v ∂μ := by
    have hLp := (hIdent k).memLp_iff.mpr hX
    have hZero : Var[X k; μ] = 0 := (hIdent k).variance_eq.trans hv
    simpa only [(hIdent k).integral_eq] using ae_eq_integral_of_variance_eq_zero hLp hZero
  filter_upwards [ae_all_iff.mpr hc] with w hw
  intro n
  simp only [hw,sub_self,Finset.sum_const_zero]

/-- Independent copies give the squared modulus characteristic function of their difference. -/
theorem charFun_independent_difference {X Y : Ω → ℝ}
    (hSame : IdentDistrib Y X μ μ) (hIndep : IndepFun X Y μ) (t : ℝ) :
    charFun (μ.map (fun w ↦ X w - Y w)) t = (‖charFun (μ.map X) t‖ ^ 2 : ℝ) := by
  let Z (w : Ω) := -Y w
  have hXZ : IndepFun X Z μ := hIndep.comp measurable_id measurable_neg
  have hProd := congrFun (hXZ.charFun_map_fun_add_eq_mul
    hSame.aemeasurable_snd hSame.aemeasurable_fst.neg) t
  have hZ : charFun (μ.map Z) t = (starRingEnd ℂ) (charFun (μ.map X) t) := by
    have hDef : Z = fun w ↦ (-1) * Y w := by ext w; simp [Z]
    rw [hDef,charFun_map_mul_comp hSame.aemeasurable_fst,neg_one_mul,charFun_neg,hSame.map_eq]
  have hEq : (fun w ↦ X w - Y w) = fun w ↦ X w + Z w := by
    ext w
    exact sub_eq_add_neg _ _
  rw [hEq,hProd,Pi.mul_apply,hZ,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- The squared modulus has quadratic deficit equal to the variance. -/
theorem charFun_squared_norm_variance {X Y : Ω → ℝ} (hX : MemLp X 2 μ)
    (hSame : IdentDistrib Y X μ μ) (hIndep : IndepFun X Y μ) :
    Tendsto (fun t : ℝ ↦ (1 - ‖charFun (μ.map X) t‖ ^ 2) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (Var[X; μ])) := by
  let Z := fun w ↦ X w - Y w
  have hY : MemLp Y 2 μ := hSame.memLp_iff.mpr hX
  have hZ : MemLp Z 2 μ := hX.sub hY
  have hz0 : (∫ w, Z w ∂μ) = 0 := by
    simp only [Z]
    rw [integral_sub (hX.integrable (by norm_num)) (hY.integrable (by norm_num)),
      hSame.integral_eq, sub_self]
  have hzVar : Var[Z; μ] = 2 * Var[X; μ] := by
    change Var[fun w ↦ X w - Y w; μ] = _
    rw [variance_fun_sub hX hY, hIndep.covariance_eq_zero hX hY, hSame.variance_eq]
    ring
  have hz2 : (∫ w, Z w ^ 2 ∂μ) = 2 * Var[X; μ] := by
    rw [variance_eq_integral hZ.aemeasurable,hz0] at hzVar
    simpa only [sub_zero] using hzVar
  let error (t : ℝ) := charFun (μ.map Z) t - (1 + ((∫ w, Z w ∂μ) : ℝ) * t * I -
    ((∫ w, Z w ^ 2 ∂μ) : ℝ) * t ^ 2 / 2)
  have hSmall : error =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) := charFun_map_second_order hZ
  have hReBig : (fun t ↦ (error t).re) =O[𝓝 0] error :=
    isBigO_of_le _ (fun t ↦ Complex.abs_re_le_norm (error t))
  have hReSmall := hReBig.trans_isLittleO hSmall
  have hRate := hReSmall.tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hLimit : Tendsto (fun t : ℝ ↦ Var[X; μ] - (error t).re / t ^ 2) (𝓝[≠] 0) (𝓝 (Var[X; μ])) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := Var[X; μ])).sub hRate
  refine hLimit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have hReal : (error t).re = ‖charFun (μ.map X) t‖ ^ 2 - (1 - Var[X; μ] * t ^ 2) := by
    dsimp only [error]
    rw [show charFun (μ.map Z) t = _ from charFun_independent_difference hSame hIndep t,hz0,hz2]
    have hCoeff : ((↑(2 * Var[X; μ]) : ℂ) * t ^ 2 / 2) =
        ((Var[X; μ] * t ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hCoeff]
    simp only [Complex.ofReal_zero,zero_mul,add_zero,Complex.sub_re,Complex.ofReal_re,Complex.one_re]
  rw [hReal]
  field_simp
  ring

/-- For a square-integrable readout, zero variance is equivalent to a one-point law. -/
theorem variance_eq_zero_iff_map_dirac {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Var[X; μ] = 0 ↔ μ.map X = Measure.dirac (∫ w, X w ∂μ) := by
  let m := ∫ w, X w ∂μ
  constructor
  · intro hv
    exact (Measure.map_congr (ae_eq_integral_of_variance_eq_zero hX hv)).trans (by simp)
  · intro hLaw
    have hMass : μ {w | X w = m} = 1 := by
      rw [show {w | X w = m} = X ⁻¹' {m} by ext w; simp,
        ← Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_singleton m), hLaw]
      simp [m]
    have hAE : ∀ᵐ w ∂μ, X w = m :=
      (mem_ae_iff_prob_eq_one₀ (hX.aemeasurable.nullMeasurable (measurableSet_singleton m))).2 hMass
    rw [variance_eq_integral hX.aemeasurable]
    calc
      (∫ w, (X w - m) ^ 2 ∂μ) = ∫ w, (0 : ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hAE] with w hw
        simp [hw]
      _ = 0 := integral_zero _ _

end MathLibrary.Probability.CharacteristicFunctions
