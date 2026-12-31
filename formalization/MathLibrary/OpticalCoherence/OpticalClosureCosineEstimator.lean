import MathLibrary.OpticalCoherence.FourOpticalTimeBoxExercise
import Mathlib.MeasureTheory.Integral.MeanInequalities

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory

noncomputable section
namespace MathLibrary.OpticalCoherence

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The product of the three normalized centered readings in one repetition. -/
def opticalClosureSample (d : Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∏ i, (x i / d i - 1)

/-- Estimate the closure cosine by scaling the average centered product. -/
def opticalClosureCosineEstimator {n : ℕ} (B : ℂ) (Y : Fin n → Ω → ℝ) (p : Ω) : ℝ :=
  (2 * ‖B‖ * (n : ℝ))⁻¹ * ∑ q, Y q p

/-- The three-factor Hölder bound for the square of the actual centered
product, with finiteness deduced from the sixth marginal moments. -/
theorem opticalClosureSample_secondMoment (C : Fin 3 → Ω → ℝ)
    (hSix : ∀ i, MemLp (C i) 6 μ) :
    let Y (p : Ω) := ∏ i, C i p
    MemLp Y 2 μ ∧ (∫ p, Y p ^ 2 ∂μ) ≤ ∏ i, (∫ p, |C i p| ^ 6 ∂μ) ^ (1 / 3 : ℝ) := by
  let Y (p : Ω) := ∏ i, C i p
  let F (i : Fin 3) (p : Ω) := ENNReal.ofReal (|C i p| ^ 6)
  have hInt (i : Fin 3) : Integrable (fun p => |C i p| ^ 6) μ := by
    simpa only [Real.norm_eq_abs] using (hSix i).integrable_norm_pow (p := 6) (by decide)
  have hF (i : Fin 3) : AEMeasurable (F i) μ := (hInt i).aemeasurable.ennreal_ofReal
  have hNN (i : Fin 3) : 0 ≤ᵐ[μ] (fun p => |C i p| ^ 6) :=
    Eventually.of_forall fun p => pow_nonneg (abs_nonneg (C i p)) 6
  have hFin (i : Fin 3) : (∫⁻ p, F i p ∂μ) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable (hInt i).aestronglyMeasurable (hNN i)).mpr (hInt i)
  have hPoint (p : Ω) : (∏ i : Fin 3, F i p ^ (1 / 3 : ℝ)) = ENNReal.ofReal (Y p ^ 2) := by
    have hp (i : Fin 3) : F i p ^ (1 / 3 : ℝ) = ENNReal.ofReal (C i p ^ 2) := by
      dsimp only [F]
      calc
        _ = ENNReal.ofReal ((|C i p| ^ 6) ^ (1 / 3 : ℝ)) :=
          ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (abs_nonneg (C i p)) 6)
            (by norm_num : 0 ≤ (1 / 3 : ℝ))
        _ = _ := by
          congr 1
          rw [← Real.rpow_natCast (|C i p|) 6, ← Real.rpow_mul (abs_nonneg (C i p)),
            show ((6 : ℕ) : ℝ) * (1 / 3) = 2 by norm_num, Real.rpow_two, sq_abs]
    simp_rw [hp]
    unfold Y
    rw [← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg (fun i _ => sq_nonneg (C i p))]
  have h := ENNReal.lintegral_prod_norm_pow_le Finset.univ (fun i _ => hF i)
    (p := fun _ => 1 / 3) (by norm_num [Fin.sum_univ_three]) (fun _ _ => by norm_num)
  have hBound : (∫⁻ p, ENNReal.ofReal (Y p ^ 2) ∂μ) ≤ ∏ i, (∫⁻ p, F i p ∂μ) ^ (1 / 3 : ℝ) := by
    simpa only [hPoint] using h
  have hTop : (∏ i, (∫⁻ p, F i p ∂μ) ^ (1 / 3 : ℝ)) ≠ ∞ :=
    ENNReal.prod_ne_top (fun i _ => ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hFin i))
  have hY : AEStronglyMeasurable Y μ :=
    (Finset.univ.aemeasurable_fun_prod (fun i _ => (hSix i).aemeasurable)).aestronglyMeasurable
  have hYSq : AEStronglyMeasurable (fun p => Y p ^ 2) μ := (hY.aemeasurable.pow_const 2).aestronglyMeasurable
  have hYnonneg : 0 ≤ᵐ[μ] (fun p => Y p ^ 2) := Eventually.of_forall fun p => sq_nonneg (Y p)
  have hYint : Integrable (fun p => Y p ^ 2) μ :=
    (lintegral_ofReal_ne_top_iff_integrable hYSq hYnonneg).mp (ne_top_of_le_ne_top hTop hBound)
  refine ⟨(memLp_two_iff_integrable_sq hY).mpr hYint, ?_⟩
  change (∫ p, Y p ^ 2 ∂μ) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae hYnonneg hYSq]
  refine (ENNReal.toReal_mono hTop hBound).trans_eq ?_
  rw [ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← ENNReal.toReal_rpow]
  exact congrArg (fun x : ℝ => x ^ (1 / 3 : ℝ))
    (integral_eq_lintegral_of_nonneg_ae (hNN i) (hInt i).aestronglyMeasurable).symm

/-- Math Workspace anchor: h-764b8db0429c57d8.
Math Workspace anchor: h-9863ec2afbfb6ea8.
The actual repeated-intensity estimator is unbiased, has the paired
solution's finite second moment and variance, and satisfies its Chebyshev bound. -/
theorem opticalClosureCosineEstimator_exercise [IsProbabilityMeasure μ]
    {n : ℕ} (q₀ : Fin n) (A : Fin n → Ω → EuclideanSpace ℂ (Fin 3))
    (hIndep : iIndepFun (fun q p => finiteIntensityVector (A q p)) μ)
    (hLaw : ∀ q, IdentDistrib (fun p => finiteIntensityVector (A q p))
      (fun p => finiteIntensityVector (A q₀ p)) μ μ)
    (hG : HasGaussianLaw (A q₀) μ) (hm : ∀ i, (∫ p, (A q₀ p).ofLp i ∂μ) = 0)
    (hp : ∀ i j, (∫ p, (A q₀ p).ofLp i * (A q₀ p).ofLp j ∂μ) = 0)
    (hI : ∀ i, 0 < intensity μ (fun p => (A q₀ p).ofLp i))
    (hB : 0 < ‖triangleLoopProduct (normalizedOpticalTriangle μ (A q₀))‖) :
    let X (q : Fin n) (p : Ω) := finiteIntensityVector (A q p)
    let d (i : Fin 3) := intensity μ (fun p => (A q₀ p).ofLp i)
    let B := triangleLoopProduct (normalizedOpticalTriangle μ (A q₀))
    let Y (q : Fin n) (p : Ω) := opticalClosureSample d (X q p)
    let c := opticalClosureCosineEstimator B Y
    (∀ q, MemLp (Y q) 2 μ ∧ (∫ p, Y q p ^ 2 ∂μ) ≤
      ∏ i, (∫ p, |X q p i / d i - 1| ^ 6 ∂μ) ^ (1 / 3 : ℝ)) ∧
    (∫ p, c p ∂μ) = Real.cos B.arg ∧
    variance c μ = variance (Y q₀) μ / (4 * ‖B‖ ^ 2 * n) ∧
    ∀ δ : ℝ, 0 < δ → μ {p | δ ≤ |c p - Real.cos B.arg|} ≤
      ENNReal.ofReal (variance (Y q₀) μ / (4 * ‖B‖ ^ 2 * n * δ ^ 2)) := by
  let X (q : Fin n) (p : Ω) := finiteIntensityVector (A q p)
  let d (i : Fin 3) := intensity μ (fun p => (A q₀ p).ofLp i)
  let B := triangleLoopProduct (normalizedOpticalTriangle μ (A q₀))
  let Y (q : Fin n) (p : Ω) := opticalClosureSample d (X q p)
  let c := opticalClosureCosineEstimator B Y
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast q₀.pos.ne'
  have hd (i) : 0 < d i := hI i
  have hBaseLp (i : Fin 3) : MemLp (fun p => X q₀ p i) 6 μ := by
    let L : EuclideanSpace ℂ (Fin 3) →L[ℝ] ℂ := PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 3 => ℂ) i
    exact gaussianOpticalIntensity_memLp (hG.map L) (by norm_num)
  have hLps (q : Fin n) (i : Fin 3) : MemLp (fun p => X q p i / d i - 1) 6 μ := by
    have h := ((hLaw q).comp (measurable_pi_apply i)).symm.memLp_snd (hBaseLp i)
    simp only [div_eq_mul_inv]
    exact (h.mul_const _).sub (memLp_const _)
  have hBound (q : Fin n) : MemLp (Y q) 2 μ ∧ (∫ p, Y q p ^ 2 ∂μ) ≤
      ∏ i, (∫ p, |X q p i / d i - 1| ^ 6 ∂μ) ^ (1 / 3 : ℝ) :=
    opticalClosureSample_secondMoment (fun i p => X q p i / d i - 1) (hLps q)
  have hMeas : Measurable (opticalClosureSample d) := by
    unfold opticalClosureSample
    exact Finset.univ.measurable_fun_prod fun i _ => by fun_prop
  have hLY (q : Fin n) : IdentDistrib (Y q) (Y q₀) μ μ := (hLaw q).comp hMeas
  have hYind : iIndepFun Y μ := hIndep.comp (fun _ => opticalClosureSample d) (fun _ => hMeas)
  let D := d 0 * d 1 * d 2
  have hBase : (∫ p, Y q₀ p ∂μ) = 2 * B.re := by
    have hPoint : Y q₀ = fun p => D⁻¹ * ((X q₀ p 0 - d 0) * (X q₀ p 1 - d 1) * (X q₀ p 2 - d 2)) := by
      funext p
      simp only [Y, opticalClosureSample, Fin.prod_univ_three, D]
      field_simp [(hd 0).ne', (hd 1).ne', (hd 2).ne']
    rw [hPoint, integral_const_mul, mul_comm, ← div_eq_mul_inv]
    exact (gaussianTripleIntensity_closure (A q₀) hG hm hp hI).2
  have hYmean (q : Fin n) : (∫ p, Y q p ∂μ) = 2 * B.re := (hLY q).integral_eq.trans hBase
  have hcLp : MemLp c 2 μ :=
    (memLp_finset_sum Finset.univ (fun q _ => (hBound q).1)).const_mul (2 * ‖B‖ * (n : ℝ))⁻¹
  have hcMean : (∫ p, c p ∂μ) = Real.cos B.arg := by
    change (∫ p, (2 * ‖B‖ * (n : ℝ))⁻¹ * ∑ q, Y q p ∂μ) = _
    rw [integral_const_mul, integral_finset_sum _ (fun q _ => (hBound q).1.integrable (by norm_num))]
    simp only [hYmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← Complex.norm_mul_cos_arg]
    field_simp [hn, (show 0 < ‖B‖ from hB).ne']
  have hSum : variance (fun p => ∑ q, Y q p) μ = (n : ℝ) * variance (Y q₀) μ := by
    have h := IndepFun.variance_sum (s := Finset.univ) (fun q _ => (hBound q).1)
      (fun _ _ _ _ hneq => hYind.indepFun hneq)
    have hSame (q : Fin n) : variance (Y q) μ = variance (Y q₀) μ := (hLY q).variance_eq
    have hFun : (fun p => ∑ q, Y q p) = ∑ q, Y q := by
      funext p
      rw [Finset.sum_apply]
    rw [hFun]
    simpa only [hSame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hcVar : variance c μ = variance (Y q₀) μ / (4 * ‖B‖ ^ 2 * n) := by
    change variance (fun p => (2 * ‖B‖ * (n : ℝ))⁻¹ * ∑ q, Y q p) μ = _
    rw [variance_const_mul, hSum]
    field_simp [hn, (show 0 < ‖B‖ from hB).ne']
    ring
  refine ⟨hBound, hcMean, hcVar, ?_⟩
  intro δ hδ
  have hCheby := meas_ge_le_variance_div_sq hcLp hδ
  rw [hcMean, hcVar, div_div] at hCheby
  exact hCheby

end MathLibrary.OpticalCoherence
