import MathLibrary.Probability.CharacteristicFunctions.MomentLimits
import MathLibrary.Probability.TailInequalityBoundaries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex Filter Set Asymptotics
open scoped BigOperators ENNReal NNReal Topology

namespace MathLibrary.Probability.CharacteristicFunctions

open MathLibrary.Probability

/-- The unnormalized weights on magnitudes one, two, and so on. -/
noncomputable def cubeTailWeight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)^3

noncomputable def cubeTailNormalizer : ℝ := (∑' n, cubeTailWeight n)⁻¹

private theorem cubeTailWeight_pos (n : ℕ) : 0 < cubeTailWeight n := by
  unfold cubeTailWeight
  positivity

private theorem cubeTailWeight_summable : Summable cubeTailWeight := by
  simpa only [cubeTailWeight,Nat.cast_add,Nat.cast_one] using
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))

theorem cubeTailNormalizer_pos : 0 < cubeTailNormalizer := by
  have h := cubeTailWeight_summable.le_tsum 0 (fun n _ ↦ (cubeTailWeight_pos n).le)
  exact inv_pos.mpr ((cubeTailWeight_pos 0).trans_le h)

private theorem cubeTailWeight_sum :
    (∑' n, ENNReal.ofReal (cubeTailWeight n)) = ENNReal.ofReal (∑' n, cubeTailWeight n) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (cubeTailWeight_pos n).le) cubeTailWeight_summable).symm

/-- The normalized law of the natural index of the magnitude. -/
noncomputable def cubeTailMagnitude : PMF ℕ :=
  PMF.normalize (fun n ↦ ENNReal.ofReal (cubeTailWeight n))
    (by
      rw [cubeTailWeight_sum]
      exact (ENNReal.ofReal_pos.mpr (inv_pos.mp cubeTailNormalizer_pos)).ne')
    (by rw [cubeTailWeight_sum]; exact ENNReal.ofReal_ne_top)

theorem cubeTailMagnitude_mass (n : ℕ) :
    (cubeTailMagnitude n).toReal = cubeTailNormalizer * cubeTailWeight n := by
  rw [cubeTailMagnitude, PMF.normalize_apply, cubeTailWeight_sum, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (cubeTailWeight_pos n).le,
    ENNReal.toReal_ofReal (inv_pos.mp cubeTailNormalizer_pos).le]
  exact mul_comm _ _

local instance signedFairLaw_probabilityForTail : IsProbabilityMeasure signedFairLaw :=
  inferInstanceAs (IsProbabilityMeasure (PMF.bernoulli (1/2) (by norm_num)).toMeasure)

/-- Draw a magnitude and an independent fair sign, then read their product. -/
noncomputable def symmetricCubeLaw : Measure (ℕ × Bool) :=
  cubeTailMagnitude.toMeasure.prod signedFairLaw

instance symmetricCubeLaw_probability : IsProbabilityMeasure symmetricCubeLaw :=
  inferInstanceAs (IsProbabilityMeasure (cubeTailMagnitude.toMeasure.prod signedFairLaw))

def symmetricCubeReadout (w : ℕ × Bool) : ℝ :=
  ((w.1 : ℝ) + 1) * signedFairValue w.2

private theorem abs_symmetricCubeReadout (w : ℕ × Bool) :
    |symmetricCubeReadout w| = (w.1 : ℝ) + 1 := by
  rcases w with ⟨n,b⟩
  have hn : 0 ≤ (n:ℝ)+1 := by positivity
  cases b
  · change |((n:ℝ)+1) * (-1)| = _
    rw [mul_neg,mul_one,abs_neg,abs_of_nonneg hn]
  · change |((n:ℝ)+1) * 1| = _
    rw [mul_one,abs_of_nonneg hn]

theorem symmetricCubeReadout_injective : Function.Injective symmetricCubeReadout := by
  rintro ⟨m,a⟩ ⟨n,b⟩ h
  have hNat : m = n := by
    have ha := congrArg abs h
    rw [abs_symmetricCubeReadout,abs_symmetricCubeReadout,add_left_inj] at ha
    exact_mod_cast ha
  subst n
  cases a <;> cases b <;> simp [symmetricCubeReadout,signedFairValue] at h ⊢ <;>
    linarith [Nat.cast_nonneg (α := ℝ) m]

theorem symmetricCubeReadout_atom (n : ℕ) (b : Bool) :
    symmetricCubeLaw.real {w | symmetricCubeReadout w = symmetricCubeReadout (n,b)} =
      cubeTailNormalizer / (2 * ((n : ℝ)+1)^3) := by
  have he : {w | symmetricCubeReadout w = symmetricCubeReadout (n,b)} = {(n,b)} := by
    ext w
    exact symmetricCubeReadout_injective.eq_iff
  have hb : signedFairLaw.real {b} = 1/2 := by
    rw [signedFairLaw,measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    cases b <;> norm_num [PMF.bernoulli_apply]
  rw [he,← singleton_prod_singleton,symmetricCubeLaw,measureReal_prod_prod,hb,
    measureReal_def,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),cubeTailMagnitude_mass]
  unfold cubeTailWeight
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  field_simp [hn]

private theorem symmetricCubeLaw_map_fst : symmetricCubeLaw.map Prod.fst = cubeTailMagnitude.toMeasure := by
  rw [symmetricCubeLaw, Measure.map_fst_prod, measure_univ, one_smul]

private theorem lintegral_cube_magnitude (f : ℕ → ℝ≥0∞) :
    (∫⁻ n, f n ∂cubeTailMagnitude.toMeasure) =
      ∑' n, f n * ENNReal.ofReal (cubeTailNormalizer * cubeTailWeight n) := by
  rw [lintegral_countable']
  refine tsum_congr (fun n ↦ ?_)
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    ← cubeTailMagnitude_mass, ENNReal.ofReal_toReal (cubeTailMagnitude.apply_ne_top _)]

private theorem first_weight_identity (n : ℕ) :
    ((n : ℝ)+1) * (cubeTailNormalizer * cubeTailWeight n) =
      cubeTailNormalizer * (1/((n : ℝ)+1)^2) := by
  unfold cubeTailWeight
  have h : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp [h]

private theorem second_weight_identity (n : ℕ) :
    ((n : ℝ)+1)^2 * (cubeTailNormalizer * cubeTailWeight n) =
      cubeTailNormalizer * (1/((n : ℝ)+1)) := by
  unfold cubeTailWeight
  have h : (n : ℝ)+1 ≠ 0 := by positivity
  field_simp [h]

/-- First absolute moment and ordinary mean are finite; the second moment is genuinely infinite. -/
theorem symmetricCubeReadout_moments :
    Integrable symmetricCubeReadout symmetricCubeLaw ∧
    (∫ w, |symmetricCubeReadout w| ∂symmetricCubeLaw) =
      cubeTailNormalizer * ∑' n : ℕ, 1 / ((n : ℝ)+1)^2 ∧
    (∫ w, symmetricCubeReadout w ∂symmetricCubeLaw) = 0 ∧
    (∫⁻ w, ENNReal.ofReal (symmetricCubeReadout w ^ 2) ∂symmetricCubeLaw) = ∞ := by
  have hFirst : Summable (fun n : ℕ ↦ 1 / ((n : ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  have hWeighted (n : ℕ) : 0 ≤ cubeTailNormalizer * (1/((n : ℝ)+1)^2) :=
    mul_nonneg cubeTailNormalizer_pos.le (by positivity)
  have hNorm : (∫⁻ w, ENNReal.ofReal |symmetricCubeReadout w| ∂symmetricCubeLaw) =
      ENNReal.ofReal (cubeTailNormalizer * ∑' n : ℕ, 1 / ((n : ℝ)+1)^2) := by
    simp_rw [abs_symmetricCubeReadout]
    have hh : Measurable (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ)+1)) := Measurable.of_discrete
    rw [← lintegral_map hh measurable_fst,symmetricCubeLaw_map_fst,lintegral_cube_magnitude]
    have hTerm (n : ℕ) :
        ENNReal.ofReal ((n : ℝ)+1) * ENNReal.ofReal (cubeTailNormalizer * cubeTailWeight n) =
          ENNReal.ofReal (cubeTailNormalizer * (1/((n : ℝ)+1)^2)) := by
      rw [← ENNReal.ofReal_mul (by positivity),first_weight_identity]
    simp_rw [hTerm]
    rw [← ENNReal.ofReal_tsum_of_nonneg hWeighted (hFirst.mul_left _),tsum_mul_left]
  have hRead : Measurable symmetricCubeReadout := Measurable.of_discrete
  have hAbs : Integrable (fun w ↦ |symmetricCubeReadout w|) symmetricCubeLaw := by
    refine ⟨hRead.abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ ↦ abs_nonneg _))).mpr ?_⟩
    rw [hNorm]
    exact ENNReal.ofReal_lt_top
  have hRaw : Integrable symmetricCubeReadout symmetricCubeLaw :=
    (integrable_norm_iff hRead.aestronglyMeasurable).mp (by simpa [Real.norm_eq_abs] using hAbs)
  refine ⟨hRaw,?_,?_,?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ ↦ abs_nonneg _))
      hAbs.aestronglyMeasurable,hNorm,
      ENNReal.toReal_ofReal (mul_nonneg cubeTailNormalizer_pos.le (tsum_nonneg (fun _ ↦ by positivity)))]
  · change (∫ w, ((w.1:ℝ)+1) * signedFairValue w.2 ∂cubeTailMagnitude.toMeasure.prod signedFairLaw) = _
    calc
      _ = (∫ n : ℕ, (n : ℝ)+1 ∂cubeTailMagnitude.toMeasure) *
          ∫ b, signedFairValue b ∂signedFairLaw := integral_prod_mul (fun n : ℕ ↦ (n:ℝ)+1) signedFairValue
      _ = _ := by rw [signedFairValue_markov_counterexample.1,mul_zero]
  · have hSq (w : ℕ × Bool) : symmetricCubeReadout w ^ 2 = ((w.1:ℝ)+1)^2 := by
      rw [← sq_abs,abs_symmetricCubeReadout]
    simp_rw [hSq]
    have hh : Measurable (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ)+1)^2)) := Measurable.of_discrete
    rw [← lintegral_map hh measurable_fst,symmetricCubeLaw_map_fst,lintegral_cube_magnitude]
    have hTerm (n : ℕ) :
        ENNReal.ofReal (((n : ℝ)+1)^2) * ENNReal.ofReal (cubeTailNormalizer * cubeTailWeight n) =
          ENNReal.ofReal (cubeTailNormalizer * (1/((n : ℝ)+1))) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _),second_weight_identity]
    simp_rw [hTerm]
    let g (n : ℕ) : ℝ≥0 := ⟨cubeTailNormalizer * (1/((n : ℝ)+1)),
      mul_nonneg cubeTailNormalizer_pos.le (by positivity)⟩
    have hEq (n : ℕ) : ENNReal.ofReal (cubeTailNormalizer * (1/((n : ℝ)+1))) = (g n : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      rfl
    simp_rw [hEq]
    by_contra hTop
    have hs := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hTop
    change Summable (fun n : ℕ ↦ cubeTailNormalizer * (1/((n : ℝ)+1))) at hs
    have hDiv : Summable (fun n : ℕ ↦ 1 / ((n : ℝ)+1)) := by
      have h := hs.mul_left cubeTailNormalizer⁻¹
      simpa [← mul_assoc,inv_mul_cancel₀ cubeTailNormalizer_pos.ne'] using h
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by simpa using hDiv))

/-- The cosine coefficient follows by evaluating the actual second-order theorem on a constant. -/
private theorem cosine_deficit_rate (x : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 - Real.cos (t*x)) / t^2) (𝓝[≠] 0) (𝓝 (x^2/2)) := by
  let ν : Measure Unit := Measure.dirac ()
  let remainder (t : ℝ) := Complex.exp ((↑(t*x):ℂ) * I) -
      (1 + (x:ℂ) * t * I - (x:ℂ)^2 * t^2/2)
  have hLp : MemLp (fun _ : Unit ↦ x) 2 ν := memLp_const x
  have hSmall : remainder =o[𝓝 0] (fun t : ℝ ↦ t^2) := by
    have h := charFun_map_second_order hLp
    simpa only [remainder,charFun_map_integral measurable_const.aemeasurable,
      integral_const,probReal_univ,one_smul,Complex.ofReal_pow] using h
  have hBig : (fun t ↦ (remainder t).re) =O[𝓝 0] remainder :=
    isBigO_of_le _ (fun t ↦ Complex.abs_re_le_norm (remainder t))
  have hR := (hBig.trans_isLittleO hSmall).tendsto_div_nhds_zero.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hC : Tendsto (fun t : ℝ ↦ x^2/2 - (remainder t).re / t^2) (𝓝[≠] 0) (𝓝 (x^2/2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := x^2/2)).sub hR
  refine hC.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  have hre : (remainder t).re = Real.cos (t*x) - (1 - (x^2/2)*t^2) := by
    unfold remainder
    have hLinear : (x:ℂ) * t * I = (↑(x*t):ℂ) * I := by push_cast; rfl
    have hQuadratic : (x:ℂ)^2 * (t:ℂ)^2 / 2 = (↑((x^2/2)*t^2 : ℝ):ℂ) := by push_cast; ring
    rw [hLinear,hQuadratic,Complex.sub_re,Complex.exp_ofReal_mul_I_re]
    simp only [Complex.sub_re,Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.mul_I_re,
      Complex.ofReal_im,neg_zero,add_zero]
  rw [hre]
  field_simp
  ring

private theorem cosine_deficit_series (t : ℝ) :
    1 - (charFun (symmetricCubeLaw.map symmetricCubeReadout) t).re =
      ∑' n, (cubeTailNormalizer * cubeTailWeight n) * (1 - Real.cos (t * ((n : ℝ)+1))) := by
  let f (n : ℕ) := 1 - Real.cos (t * ((n : ℝ)+1))
  have hRead : Measurable symmetricCubeReadout := Measurable.of_discrete
  have hCos : Integrable (fun w ↦ Real.cos (t*symmetricCubeReadout w)) symmetricCubeLaw :=
    Integrable.mono' (integrable_const (1:ℝ)) (by fun_prop)
      (ae_of_all _ (fun w ↦ Real.abs_cos_le_one _))
  have hEven (w : ℕ × Bool) : 1 - Real.cos (t*symmetricCubeReadout w) = f w.1 := by
    rcases w with ⟨n,b⟩
    cases b
    · change 1 - Real.cos (t * (((n:ℝ)+1)*(-1))) = f n
      rw [mul_neg,mul_one,mul_neg,Real.cos_neg]
    · change 1 - Real.cos (t * (((n:ℝ)+1)*1)) = f n
      rw [mul_one]
  have hf : Measurable f := Measurable.of_discrete
  have hInt : Integrable f cubeTailMagnitude.toMeasure := by
    refine Integrable.mono' (integrable_const (2:ℝ)) hf.aestronglyMeasurable
      (ae_of_all _ fun n ↦ ?_)
    unfold f
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
    linarith [Real.neg_one_le_cos (t * ((n:ℝ)+1))]
  rw [(charFun_map_components hRead.aemeasurable t).1]
  calc
    _ = ∫ w, 1 - Real.cos (t*symmetricCubeReadout w) ∂symmetricCubeLaw := by
      rw [integral_sub (integrable_const _) hCos,integral_const,probReal_univ,one_smul]
    _ = ∫ n, f n ∂cubeTailMagnitude.toMeasure := by
      simp_rw [hEven]
      rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,symmetricCubeLaw_map_fst]
    _ = _ := by rw [PMF.integral_eq_tsum _ _ hInt]; simp only [cubeTailMagnitude_mass,smul_eq_mul,f]

private theorem cosine_deficit_partial_le (t : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      (cubeTailNormalizer * cubeTailWeight k) * (1 - Real.cos (t * ((k : ℝ)+1)))) ≤
      1 - (charFun (symmetricCubeLaw.map symmetricCubeReadout) t).re := by
  let g (k : ℕ) := (cubeTailNormalizer * cubeTailWeight k) * (1 - Real.cos (t * ((k : ℝ)+1)))
  have hgNonneg (k : ℕ) : 0 ≤ g k :=
    mul_nonneg (mul_nonneg cubeTailNormalizer_pos.le (cubeTailWeight_pos k).le)
      (sub_nonneg.mpr (Real.cos_le_one _))
  have hBound (k : ℕ) : g k ≤ (2 * cubeTailNormalizer) * cubeTailWeight k := by
    have hCos : 1 - Real.cos (t * ((k : ℝ)+1)) ≤ 2 := by linarith [Real.neg_one_le_cos (t*((k:ℝ)+1))]
    have hMul := mul_le_mul_of_nonneg_left hCos
      (mul_nonneg cubeTailNormalizer_pos.le (cubeTailWeight_pos k).le)
    exact hMul.trans_eq (by ring)
  have hgSum : Summable g :=
    Summable.of_nonneg_of_le hgNonneg hBound (cubeTailWeight_summable.mul_left _)
  rw [cosine_deficit_series]
  exact hgSum.sum_le_tsum _ (fun k _ ↦ hgNonneg k)

/-- The real characteristic deficit divided by the squared frequency diverges to infinity.
The proof uses finite nonnegative prefixes before taking the frequency to zero. -/
theorem symmetricCube_charFun_deficit_diverges :
    Tendsto (fun t : ℝ ↦
      (1 - (charFun (symmetricCubeLaw.map symmetricCubeReadout) t).re) / t^2)
      (𝓝[≠] 0) atTop := by
  have hHarm := Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hLarge : Tendsto (fun n : ℕ ↦
      ∑ k ∈ Finset.range n, (cubeTailNormalizer / 2) * (1 / ((k : ℝ)+1))) atTop atTop := by
    simp only [← Finset.mul_sum]
    exact hHarm.const_mul_atTop (div_pos cubeTailNormalizer_pos (by norm_num))
  refine tendsto_atTop.mpr (fun M ↦ ?_)
  obtain ⟨N,hN⟩ := (hLarge.eventually (eventually_gt_atTop M)).exists
  have hTerm (k : ℕ) :
      Tendsto (fun t : ℝ ↦
        (cubeTailNormalizer * cubeTailWeight k) * ((1 - Real.cos (t*((k:ℝ)+1))) / t^2))
          (𝓝[≠] 0) (𝓝 ((cubeTailNormalizer/2) * (1/((k:ℝ)+1)))) := by
    have h := (cosine_deficit_rate ((k:ℝ)+1)).const_mul (cubeTailNormalizer * cubeTailWeight k)
    have he : (cubeTailNormalizer * cubeTailWeight k) * (((k:ℝ)+1)^2/2) =
        (cubeTailNormalizer/2) * (1/((k:ℝ)+1)) := by
      calc
        _ = (((k:ℝ)+1)^2 * (cubeTailNormalizer * cubeTailWeight k))/2 := by ring
        _ = _ := by rw [second_weight_identity]; ring
    rw [he] at h
    exact h
  have hFinite := tendsto_finset_sum (s := Finset.range N) (fun k hk ↦ hTerm k)
  have hEv := hFinite.eventually (Ioi_mem_nhds hN)
  filter_upwards [hEv] with t ht
  have hb := div_le_div_of_nonneg_right (cosine_deficit_partial_le t N) (sq_nonneg t)
  rw [Finset.sum_div] at hb
  simp_rw [mul_div_assoc] at hb
  exact ht.le.trans hb

end MathLibrary.Probability.CharacteristicFunctions
