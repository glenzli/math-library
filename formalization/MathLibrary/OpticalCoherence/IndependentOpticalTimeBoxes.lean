import MathLibrary.OpticalCoherence.GaussianThirdIntensity
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Average the synchronized values from a finite family of exposure boxes. -/
def opticalTimeBoxAverage {n : ℕ} (X : Fin n → Ω → Fin 3 → ℝ) (i : Fin 3) (p : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ q, X q p i

private theorem optical_box_singleton_integral [IsProbabilityMeasure μ]
    {n : ℕ} (X : Fin n → Ω → Fin 3 → ℝ) (hIndep : iIndepFun X μ)
    (hMeas : ∀ q, AEMeasurable (X q) μ) (d : Fin 3 → ℝ)
    (hm : ∀ q i, (∫ p, X q p i - d i ∂μ) = 0)
    (q r s : Fin n) (i j k : Fin 3) (hr : r ≠ q) (hs : s ≠ q) :
    (∫ p, (X r p j - d j) * (X s p k - d k) * (X q p i - d i) ∂μ) = 0 := by
  let g (v : (Fin 3 → ℝ) × (Fin 3 → ℝ)) := (v.1 j - d j) * (v.2 k - d k)
  let f (v : Fin 3 → ℝ) := v i - d i
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hf : Measurable f := by dsimp [f]; fun_prop
  have h := (hIndep.indepFun_prodMk₀ hMeas r s q hr hs).comp hg hf
  calc
    _ = (∫ p, (X r p j - d j) * (X s p k - d k) ∂μ) * (∫ p, X q p i - d i ∂μ) :=
      h.integral_fun_mul_eq_mul_integral
        (hg.comp_aemeasurable ((hMeas r).prodMk (hMeas s))).aestronglyMeasurable
        (hf.comp_aemeasurable (hMeas q)).aestronglyMeasurable
    _ = _ := by rw [hm q i, mul_zero]

/-- Math Workspace anchor: h-3adca4e6b0a965d3.
With independent identically distributed boxes, the mean stays fixed, the
covariance scales by the reciprocal count, and the centered third mixed
moment scales by the reciprocal squared count. -/
theorem independentOpticalTimeBox_average_moments [IsProbabilityMeasure μ]
    {n : ℕ} (q₀ : Fin n) (X : Fin n → Ω → Fin 3 → ℝ) (hIndep : iIndepFun X μ)
    (hLaw : ∀ q, IdentDistrib (X q) (X q₀) μ μ)
    (hFourth : ∀ i, MemLp (fun p => X q₀ p i) 4 μ) :
    let d (i : Fin 3) := ∫ p, X q₀ p i ∂μ
    let I := opticalTimeBoxAverage X
    (∀ i, (∫ p, I i p ∂μ) = d i) ∧
      (∀ i j, cov[I i, I j; μ] = cov[(fun p => X q₀ p i), (fun p => X q₀ p j); μ] / n) ∧
      (∫ p, (I 0 p - d 0) * (I 1 p - d 1) * (I 2 p - d 2) ∂μ) =
        (∫ p, (X q₀ p 0 - d 0) * (X q₀ p 1 - d 1) * (X q₀ p 2 - d 2) ∂μ) / (n : ℝ) ^ 2 := by
  let d (i : Fin 3) := ∫ p, X q₀ p i ∂μ
  let I := opticalTimeBoxAverage X
  let Y (q : Fin n) (i : Fin 3) (p : Ω) := X q p i - d i
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast q₀.pos.ne'
  have hMeas (q : Fin n) : AEMeasurable (X q) μ := (hLaw q).aemeasurable_fst
  have hMarginal (q : Fin n) (i : Fin 3) :
      IdentDistrib (fun p => X q p i) (fun p => X q₀ p i) μ μ :=
    (hLaw q).comp (measurable_pi_apply i)
  have hMean (q : Fin n) (i : Fin 3) : (∫ p, X q p i ∂μ) = d i := (hMarginal q i).integral_eq
  have hLp (q : Fin n) (i : Fin 3) : MemLp (fun p => X q p i) 4 μ :=
    (hMarginal q i).symm.memLp_snd (hFourth i)
  have hLp₂ (q : Fin n) (i : Fin 3) : MemLp (fun p => X q p i) 2 μ :=
    (hLp q i).mono_exponent (by norm_num)
  have hInt (q : Fin n) (i : Fin 3) : Integrable (fun p => X q p i) μ :=
    (hLp q i).integrable (by norm_num)
  have hCenter (q : Fin n) (i : Fin 3) : (∫ p, X q p i - d i ∂μ) = 0 := by
    rw [integral_sub (hInt q i) (integrable_const _), hMean, integral_const]
    simp
  have hY₄ (q : Fin n) (i : Fin 3) : MemLp (Y q i) 4 μ := (hLp q i).sub (memLp_const _)
  have hY₂ (q : Fin n) (i : Fin 3) : MemLp (Y q i) 2 μ := (hY₄ q i).mono_exponent (by norm_num)
  have hAvgMean (i : Fin 3) : (∫ p, I i p ∂μ) = d i := by
    change (∫ p, (n : ℝ)⁻¹ * ∑ q, X q p i ∂μ) = d i
    rw [integral_const_mul, integral_finset_sum _ (fun q _ => hInt q i)]
    simp only [hMean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn]
  have hPair (i j : Fin 3) (q r : Fin n) :
      cov[(fun p => X q p i), (fun p => X r p j); μ] =
        if q = r then cov[(fun p => X q₀ p i), (fun p => X q₀ p j); μ] else 0 := by
    by_cases h : q = r
    · subst r
      rw [if_pos rfl]
      unfold ProbabilityTheory.covariance
      rw [hMean q i, hMean q j]
      exact ((hLaw q).comp (show Measurable (fun x : Fin 3 → ℝ => (x i - d i) * (x j - d j)) from by
        fun_prop)).integral_eq
    · have hp := (hIndep.indepFun h).comp (measurable_pi_apply i) (measurable_pi_apply j)
      exact (hp.covariance_eq_zero (hLp₂ q i) (hLp₂ r j)).trans (if_neg h).symm
  have hAvgPair (i j : Fin 3) :
      cov[I i, I j; μ] = cov[(fun p => X q₀ p i), (fun p => X q₀ p j); μ] / n := by
    change cov[(fun p => (n : ℝ)⁻¹ * ∑ q, X q p i), (fun p => (n : ℝ)⁻¹ * ∑ r, X r p j); μ] = _
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_fun_sum_fun_sum (fun q => hLp₂ q i) (fun r => hLp₂ r j)]
    have hRow (q : Fin n) : ∑ r, cov[(fun p => X q p i), (fun p => X r p j); μ] =
        cov[(fun p => X q₀ p i), (fun p => X q₀ p j); μ] := by
      rw [Finset.sum_eq_single q, hPair i j q q, if_pos rfl]
      · intro r _ hr
        rw [hPair i j q r, if_neg (Ne.symm hr)]
      · simp
    simp only [hRow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn]
  let T := ∫ p, Y q₀ 0 p * Y q₀ 1 p * Y q₀ 2 p ∂μ
  have hIcenter (i : Fin 3) (p : Ω) : I i p - d i = (n : ℝ)⁻¹ * ∑ q, Y q i p := by
    change (n : ℝ)⁻¹ * (∑ q, X q p i) - d i = (n : ℝ)⁻¹ * ∑ q, (X q p i - d i)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn]
  have hTerm (q r s : Fin n) :
      (∫ p, Y q 0 p * Y r 1 p * Y s 2 p ∂μ) = if q = r ∧ q = s then T else 0 := by
    by_cases hqr : q = r
    · subst r
      by_cases hqs : q = s
      · subst s
        rw [if_pos ⟨rfl, rfl⟩]
        exact ((hLaw q).comp (show Measurable (fun x : Fin 3 → ℝ =>
          (x 0 - d 0) * (x 1 - d 1) * (x 2 - d 2)) from by fun_prop)).integral_eq
      · rw [if_neg fun h => hqs h.2]
        exact optical_box_singleton_integral X hIndep hMeas d hCenter s q q 2 0 1 hqs hqs
    · by_cases hqs : q = s
      · subst s
        rw [if_neg fun h => hqr h.1]
        rw [show (fun p => Y q 0 p * Y r 1 p * Y q 2 p) = (fun p => Y q 0 p * Y q 2 p * Y r 1 p) from by
          funext p; ring]
        exact optical_box_singleton_integral X hIndep hMeas d hCenter r q q 1 0 2 hqr hqr
      · rw [if_neg fun h => hqr h.1]
        rw [show (fun p => Y q 0 p * Y r 1 p * Y s 2 p) = (fun p => Y r 1 p * Y s 2 p * Y q 0 p) from by
          funext p; ring]
        exact optical_box_singleton_integral X hIndep hMeas d hCenter q r s 0 1 2 (Ne.symm hqr) (Ne.symm hqs)
  let F (q r s : Fin n) (p : Ω) := Y q 0 p * Y r 1 p * Y s 2 p
  have hF (q r s : Fin n) : Integrable (F q r s) μ := by
    letI : ENNReal.HolderTriple 4 4 2 := by
      constructor
      have h : (4 : ℝ≥0)⁻¹ + 4⁻¹ = 2⁻¹ := by norm_num
      simpa only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0),
        ENNReal.coe_inv_two, ENNReal.coe_ofNat] using congrArg (fun c : ℝ≥0 => (c : ℝ≥0∞)) h
    have h := (hY₄ r 1).mul (hY₄ q 0) (r := 2)
    exact h.integrable_mul (hY₂ s 2)
  have hExpand : (fun p => (I 0 p - d 0) * (I 1 p - d 1) * (I 2 p - d 2)) =
      (fun p => (n : ℝ)⁻¹ ^ 3 * ∑ q, ∑ r, ∑ s, F q r s p) := by
    funext p
    rw [hIcenter, hIcenter, hIcenter]
    calc
      _ = (n : ℝ)⁻¹ ^ 3 * (((∑ q, Y q 0 p) * (∑ r, Y r 1 p)) * (∑ s, Y s 2 p)) := by ring
      _ = _ := by
        congr 1
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.mul_sum]
  have hFubini : (∫ p, ∑ q, ∑ r, ∑ s, F q r s p ∂μ) = ∑ q, ∑ r, ∑ s, ∫ p, F q r s p ∂μ := by
    rw [integral_finset_sum _ (fun q _ => integrable_finset_sum _ (fun r _ => integrable_finset_sum _ (fun s _ => hF q r s)))]
    apply Finset.sum_congr rfl
    intro q _
    rw [integral_finset_sum _ (fun r _ => integrable_finset_sum _ (fun s _ => hF q r s))]
    apply Finset.sum_congr rfl
    intro r _
    exact integral_finset_sum _ (fun s _ => hF q r s)
  refine ⟨hAvgMean, hAvgPair, ?_⟩
  change (∫ p, (I 0 p - d 0) * (I 1 p - d 1) * (I 2 p - d 2) ∂μ) = T / (n : ℝ) ^ 2
  rw [hExpand, integral_const_mul, hFubini]
  have hCollapse : (∑ q, ∑ r, ∑ s, ∫ p, F q r s p ∂μ) = (n : ℝ) * T := by
    simp only [F, hTerm]
    calc
      _ = ∑ _ : Fin n, T := by
        apply Finset.sum_congr rfl
        intro q _
        rw [Finset.sum_eq_single q]
        · simp
        · intro r _ hr
          simp [Ne.symm hr]
        · simp
      _ = _ := by simp [nsmul_eq_mul]
  rw [hCollapse]
  field_simp [hn]

/-- Math Workspace anchor: h-3adca4e6b0a965d3.
Equation 8.4 and its pair counterpart for independent measurements with the
same joint intensity law as a proper Gaussian optical field. -/
theorem gaussianOpticalTimeBox_closure [IsProbabilityMeasure μ]
    {n : ℕ} (q₀ : Fin n) (A : Fin n → Ω → EuclideanSpace ℂ (Fin 3))
    (hIndep : iIndepFun (fun q p => finiteIntensityVector (A q p)) μ)
    (hLaw : ∀ q, IdentDistrib (fun p => finiteIntensityVector (A q p))
      (fun p => finiteIntensityVector (A q₀ p)) μ μ)
    (hG : HasGaussianLaw (A q₀) μ) (hm : ∀ i, (∫ p, (A q₀ p).ofLp i ∂μ) = 0)
    (hp : ∀ i j, (∫ p, (A q₀ p).ofLp i * (A q₀ p).ofLp j ∂μ) = 0)
    (hI : ∀ i, 0 < intensity μ (fun p => (A q₀ p).ofLp i)) :
    let X (q : Fin n) (p : Ω) := finiteIntensityVector (A q p)
    let d (i : Fin 3) := intensity μ (fun p => (A q₀ p).ofLp i)
    let I := opticalTimeBoxAverage X
    let Γ := normalizedOpticalTriangle μ (A q₀)
    (∀ i, (∫ p, I i p ∂μ) = d i) ∧
      (∀ i j, cov[I i, I j; μ] / (d i * d j) = (n : ℝ)⁻¹ * ‖Γ i j‖ ^ 2) ∧
      (∫ p, (I 0 p - d 0) * (I 1 p - d 1) * (I 2 p - d 2) ∂μ) / (d 0 * d 1 * d 2) =
        2 / (n : ℝ) ^ 2 * (triangleLoopProduct Γ).re := by
  let X (q : Fin n) (p : Ω) := finiteIntensityVector (A q p)
  let d (i : Fin 3) := intensity μ (fun p => (A q₀ p).ofLp i)
  let I := opticalTimeBoxAverage X
  let Γ := normalizedOpticalTriangle μ (A q₀)
  have hFourth (i : Fin 3) : MemLp (fun p => X q₀ p i) 4 μ := by
    let L : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℂ := PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℂ) i
    have h8 : MemLp (fun p => (A q₀ p).ofLp i) 8 μ := (hG.map L).memLp (by norm_num)
    have h := h8.norm_rpow_div 2
    have hE : (8 : ℝ≥0∞) / 2 = 4 := by
      calc
        _ = (((8 : ℝ≥0) / 2 : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_div two_ne_zero).symm
        _ = _ := by norm_num
    change MemLp (fun p => ‖(A q₀ p).ofLp i‖ ^ 2) 4 μ
    simpa only [hE, ENNReal.toReal_ofNat, Real.rpow_two] using h
  obtain ⟨hMean, hPair, hThird⟩ := independentOpticalTimeBox_average_moments q₀ X hIndep hLaw hFourth
  refine ⟨hMean, ?_, ?_⟩
  · intro i j
    let C := cross μ (fun p => (A q₀ p).ofLp i) (fun p => (A q₀ p).ofLp j)
    have hSiegert := finiteComplexGaussian_intensity_covariance hG hm i j
    change cov[(fun p => X q₀ p i), (fun p => X q₀ p j); μ] =
      ‖C‖ ^ 2 + ‖(∫ p, (A q₀ p).ofLp i * (A q₀ p).ofLp j ∂μ)‖ ^ 2 at hSiegert
    rw [hp i j, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] at hSiegert
    have hNorm : ‖Γ i j‖ ^ 2 = ‖C‖ ^ 2 / (d i * d j) := by
      change ‖C / (Real.sqrt (d i * d j) : ℂ)‖ ^ 2 = _
      rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_pos (hI i) (hI j)).le]
    change cov[I i, I j; μ] / (d i * d j) = (n : ℝ)⁻¹ * ‖Γ i j‖ ^ 2
    rw [hPair i j, hSiegert, hNorm]
    ring
  · let T := ∫ p, (X q₀ p 0 - d 0) * (X q₀ p 1 - d 1) * (X q₀ p 2 - d 2) ∂μ
    let D := d 0 * d 1 * d 2
    have hsingle : T / D = 2 * (triangleLoopProduct Γ).re :=
      (gaussianTripleIntensity_closure (A q₀) hG hm hp hI).2
    change (∫ p, (I 0 p - d 0) * (I 1 p - d 1) * (I 2 p - d 2) ∂μ) = T / (n : ℝ) ^ 2 at hThird
    change (∫ p, (I 0 p - d 0) * (I 1 p - d 1) * (I 2 p - d 2) ∂μ) / D =
      2 / (n : ℝ) ^ 2 * (triangleLoopProduct Γ).re
    rw [hThird]
    calc
      _ = T / D / (n : ℝ) ^ 2 := by ring
      _ = _ := by rw [hsingle]; ring

end MathLibrary.OpticalCoherence
