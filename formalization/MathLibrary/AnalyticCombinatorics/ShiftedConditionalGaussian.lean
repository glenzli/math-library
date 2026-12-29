import MathLibrary.AnalyticCombinatorics.ConditionalPoissonFourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Probability.Distributions.Uniform

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Classical Topology Matrix InnerProductSpace ENNReal
noncomputable section

/-- The shift in total occupancy is retained in the phase, not approximated by dropping it. Math Workspace anchor: h-713a1dfbe1bd851f -/
def shiftedScaledFourierIntegrand (J : Finset ℕ) (t : ℕ→ℝ) (n m : ℕ) (y : ℝ) : ℂ :=
  if |y|≤Real.pi*Real.sqrt n then
    Complex.exp ((((n:ℝ)-(m:ℝ))*((Real.sqrt n)⁻¹*y):ℝ)*Complex.I)*
      oneBoxPhi J (fun r=>(Real.sqrt n)⁻¹*t r) ((Real.sqrt n)⁻¹*y)^n
  else 0

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedScaledFourierIntegrand_norm (J : Finset ℕ) (t : ℕ→ℝ) (n m : ℕ) (y : ℝ)
    (hn : 0<n) (k : ℕ) (hk : k∉J) (hk' : k+1∉J) :
    ‖shiftedScaledFourierIntegrand J t n m y‖≤
       Real.exp (-(2*boxPoissonMass k*boxPoissonMass (k+1)/Real.pi^2)*y^2) := by
  have he : ‖shiftedScaledFourierIntegrand J t n m y‖=‖scaledFourierIntegrand J t n y‖ := by
    unfold shiftedScaledFourierIntegrand scaledFourierIntegrand
    split_ifs
    · rw [norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_exp_ofReal_mul_I]
    · rfl
  rw [he]
  exact scaledFourierIntegrand_norm J t n y hn k hk hk'

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedScaledFourierIntegrand_measurable (J : Finset ℕ) (t : ℕ→ℝ) (n m : ℕ) :
    Measurable (shiftedScaledFourierIntegrand J t n m) := by
  have hφ : Continuous (oneBoxPhi J (fun r=>(Real.sqrt n)⁻¹*t r)) := oneBoxPhi_continuous _ _
  unfold shiftedScaledFourierIntegrand
  apply Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop))
  · exact Continuous.measurable (by fun_prop)
  · exact measurable_const

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
def shiftedFourierLimitIntegrand (J : Finset ℕ) (t : ℕ→ℝ) (lam y : ℝ) : ℂ :=
  Complex.exp (-(lam*y:ℝ)*Complex.I)*
    Complex.exp (-(oneBoxMarkQ J t+2*y*oneBoxMarkLinearCov J t+y^2:ℝ)/2)

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedScaledFourierIntegrand_pointwise (J : Finset ℕ) (t : ℕ→ℝ)
    (m : ℕ→ℕ) (lam : ℝ)
    (hm : Tendsto (fun n : ℕ=>((m n:ℝ)-(n:ℝ))/Real.sqrt n) atTop (𝓝 lam)) (y : ℝ) :
    Tendsto (fun n : ℕ=>shiftedScaledFourierIntegrand J t n (m n) y) atTop
      (𝓝 (shiftedFourierLimitIntegrand J t lam y)) := by
  have hlarge : Tendsto (fun n : ℕ=>Real.pi*Real.sqrt n) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop Real.pi_pos
  have hmem : ∀ᶠ n : ℕ in atTop, |y|≤Real.pi*Real.sqrt n := hlarge.eventually_ge_atTop |y|
  have hc : Continuous (fun x : ℝ=>Complex.exp (-(x*y:ℝ)*Complex.I)) := by fun_prop
  have hphase := hc.continuousAt.tendsto.comp hm
  have hphase' : Tendsto (fun n : ℕ=>Complex.exp ((((n:ℝ)-(m n:ℝ))*((Real.sqrt n)⁻¹*y):ℝ)*Complex.I))
      atTop (𝓝 (Complex.exp (-(lam*y:ℝ)*Complex.I))) := by
    apply hphase.congr
    intro n
    dsimp
    congr 1
    push_cast
    ring
  have h := hphase'.mul (oneBoxPhi_scaled_pow_limit J t y)
  apply h.congr'
  filter_upwards [hmem] with n hn
  simp [shiftedScaledFourierIntegrand,hn]

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedScaledFourier_integral_limit (J : Finset ℕ) (t : ℕ→ℝ)
    (m : ℕ→ℕ) (lam : ℝ)
    (hm : Tendsto (fun n : ℕ=>((m n:ℝ)-(n:ℝ))/Real.sqrt n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ=>∫ y, shiftedScaledFourierIntegrand J t n (m n) y) atTop
      (𝓝 (∫ y : ℝ, shiftedFourierLimitIntegrand J t lam y)) := by
  obtain ⟨k,hk⟩ := Finset.exists_nat_subset_range J
  have hk0 : k∉J := fun hx=>Nat.lt_irrefl k (mem_range.mp (hk hx))
  have hk1 : k+1∉J := fun hx=>by have h:=mem_range.mp (hk hx); omega
  let c := 2*boxPoissonMass k*boxPoissonMass (k+1)/Real.pi^2
  have hc : 0<c := div_pos (mul_pos (mul_pos (by norm_num) (boxPoissonMass_pos k))
    (boxPoissonMass_pos (k+1))) (pow_pos Real.pi_pos 2)
  have h : Tendsto (fun n : ℕ=>∫ y, shiftedScaledFourierIntegrand J t (n+1) (m (n+1)) y) atTop
      (𝓝 (∫ y : ℝ, shiftedFourierLimitIntegrand J t lam y)) := by
    apply tendsto_integral_of_dominated_convergence (fun y=>Real.exp (-c*y^2))
    · intro n
      exact (shiftedScaledFourierIntegrand_measurable J t (n+1) (m (n+1))).aestronglyMeasurable
    · exact integrable_exp_neg_mul_sq hc
    · intro n
      exact ae_of_all _ (fun y=>shiftedScaledFourierIntegrand_norm J t (n+1) (m (n+1)) y (by omega) k hk0 hk1)
    · exact ae_of_all _ (fun y=>(shiftedScaledFourierIntegrand_pointwise J t m lam hm y).comp
        (tendsto_add_atTop_nat 1))
  exact (tendsto_add_atTop_iff_nat 1).mp h

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedScaledFourier_eq_unscaled (J : Finset ℕ) (t : ℕ→ℝ) (n m : ℕ) (hn : 0<n) :
    (∫ y,shiftedScaledFourierIntegrand J t n m y)= (Real.sqrt n:ℝ) •
      (∫ θ : ℝ in -Real.pi..Real.pi,
        unscaledConditionalFourier J (fun r=>(Real.sqrt n)⁻¹*t r) n m θ) := by
  let c := Real.sqrt n
  have hc : 0<c := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have he (y : ℝ) : |y|≤Real.pi*c ↔ y∈Set.Icc (-(Real.pi*c)) (Real.pi*c) := abs_le
  let f := unscaledConditionalFourier J (fun r=>c⁻¹*t r) n m
  have hs (y : ℝ) : shiftedScaledFourierIntegrand J t n m y=
      (Set.Icc (-(Real.pi*c)) (Real.pi*c)).indicator (fun y=>f (c⁻¹*y)) y := by
    unfold shiftedScaledFourierIntegrand
    change (if |y|≤Real.pi*c then _ else _)=_
    by_cases h : |y|≤Real.pi*c
    · rw [if_pos h,Set.indicator_of_mem ((he y).mp h)]
      rfl
    · rw [if_neg h,Set.indicator_of_notMem (fun hh=>h ((he y).mpr hh))]
  simp_rw [hs]
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (neg_le_self (mul_nonneg Real.pi_pos.le hc.le))]
  rw [intervalIntegral.integral_comp_mul_left f (inv_ne_zero hc.ne'),inv_inv]
  have hleft : c⁻¹ * -(Real.pi*c) = -Real.pi := by field_simp
  have hright : c⁻¹ * (Real.pi*c) = Real.pi := by field_simp
  rw [hleft,hright]
  rfl

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedConditionalChar_ratio (J : Finset ℕ) (t : ℕ→ℝ) (n m : ℕ) (hn : 0<n) :
    conditionalOccupancyChar J (fun r=>(Real.sqrt n)⁻¹*t r) n m =
      (∫ y,shiftedScaledFourierIntegrand J t n m y)/
      (∫ y,shiftedScaledFourierIntegrand J (fun _=>0) n m y) := by
  rw [conditionalOccupancyChar_ratio J _ n m,shiftedScaledFourier_eq_unscaled J t n m hn,
    shiftedScaledFourier_eq_unscaled J (fun _=>0) n m hn]
  simp only [mul_zero]
  have hc : ((Real.sqrt n:ℝ):ℂ)≠0 := by exact_mod_cast
    (Real.sqrt_pos.mpr (by exact_mod_cast hn : (0:ℝ)<n)).ne'
  change _ = ((Real.sqrt n:ℝ):ℂ)*_ / (((Real.sqrt n:ℝ):ℂ)*_)
  rw [mul_div_mul_left _ _ hc]

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem centeredGaussianFourier_exact (lam : ℝ) :
    (∫ y : ℝ,Complex.exp (-(lam*y:ℝ)*Complex.I)*Complex.exp (-(y^2:ℝ)/2)) =
      (Real.sqrt (2*Real.pi):ℝ)*Complex.exp (-(lam^2:ℝ)/2) := by
  have h := fourierIntegral_gaussian (b:=(1/2:ℂ)) (by norm_num) (-(lam:ℂ))
  have he (y : ℝ) : Complex.exp (-(lam*y:ℝ)*Complex.I)*Complex.exp (-(y^2:ℝ)/2) =
      Complex.exp (Complex.I*(-(lam:ℂ))*(y:ℂ))*Complex.exp (-(1/2:ℂ)*(y:ℂ)^2) := by
    push_cast
    congr 2 <;> ring
  simp_rw [he]
  rw [h]
  have ha : (Real.pi:ℂ)/(1/2:ℂ)=((2*Real.pi:ℝ):ℂ) := by push_cast; ring
  rw [ha,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity : 0≤2*Real.pi)]
  push_cast
  congr 2
  ring

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedGaussian_completion (J : Finset ℕ) (t : ℕ→ℝ) (lam : ℝ) :
    (∫ y,shiftedFourierLimitIntegrand J t lam y)=
      Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2+(lam*oneBoxMarkLinearCov J t:ℝ)*Complex.I)*
        ((Real.sqrt (2*Real.pi):ℝ)*Complex.exp (-(lam^2:ℝ)/2)) := by
  let b := oneBoxMarkLinearCov J t
  let q := oneBoxMarkQ J t
  let C := Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2+(lam*b:ℝ)*Complex.I)
  let G := fun s : ℝ=>Complex.exp (-(lam*s:ℝ)*Complex.I)*Complex.exp (-(s^2:ℝ)/2)
  have he (y : ℝ) : shiftedFourierLimitIntegrand J t lam y=C*G (y+b) := by
    unfold shiftedFourierLimitIntegrand C G
    simp_rw [←Complex.exp_add]
    congr 1
    unfold oneBoxMarkSigma
    dsimp [b,q]
    push_cast
    ring
  change _=C*_
  simp_rw [he]
  erw [integral_const_mul (μ:=volume) C (fun y : ℝ=>G (y+b)),integral_add_right_eq_self G b]
  congr 1
  exact centeredGaussianFourier_exact lam

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedScaledFourier_integral_gaussian (J : Finset ℕ) (t : ℕ→ℝ)
    (m : ℕ→ℕ) (lam : ℝ)
    (hm : Tendsto (fun n : ℕ=>((m n:ℝ)-(n:ℝ))/Real.sqrt n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ=>∫ y,shiftedScaledFourierIntegrand J t n (m n) y) atTop
      (𝓝 (Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2+(lam*oneBoxMarkLinearCov J t:ℝ)*Complex.I)*
        ((Real.sqrt (2*Real.pi):ℝ)*Complex.exp (-(lam^2:ℝ)/2)))) := by
  rw [←shiftedGaussian_completion]
  exact shiftedScaledFourier_integral_limit J t m lam hm

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem oneBoxMarkLinearCov_zero (J : Finset ℕ) :
    oneBoxMarkLinearCov J (fun _=>0)=0 := by simp [oneBoxMarkLinearCov]

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedConditionalChar_limit (J : Finset ℕ) (t : ℕ→ℝ)
    (m : ℕ→ℕ) (lam : ℝ)
    (hm : Tendsto (fun n : ℕ=>((m n:ℝ)-(n:ℝ))/Real.sqrt n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ=>conditionalOccupancyChar J (fun r=>(Real.sqrt n)⁻¹*t r) n (m n)) atTop
      (𝓝 (Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2+(lam*oneBoxMarkLinearCov J t:ℝ)*Complex.I))) := by
  let A : ℂ := (Real.sqrt (2*Real.pi):ℝ)*Complex.exp (-(lam^2:ℝ)/2)
  have hA : A≠0 := mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0<2*Real.pi)).ne')
    (Complex.exp_ne_zero _)
  have h0 := shiftedScaledFourier_integral_gaussian J (fun _=>0) m lam hm
  rw [oneBoxMarkSigma_zero,oneBoxMarkLinearCov_zero] at h0
  simp only [Complex.ofReal_zero,neg_zero,zero_div,mul_zero,zero_mul,add_zero,Complex.exp_zero,one_mul] at h0
  have h := (shiftedScaledFourier_integral_gaussian J t m lam hm).div h0 hA
  have he : Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2+(lam*oneBoxMarkLinearCov J t:ℝ)*Complex.I)*A/A=
      Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2+(lam*oneBoxMarkLinearCov J t:ℝ)*Complex.I) :=
    mul_div_cancel_right₀ _ hA
  change Tendsto (fun n : ℕ=>(∫ y,shiftedScaledFourierIntegrand J t n (m n) y)/
      (∫ y,shiftedScaledFourierIntegrand J (fun _=>0) n (m n) y)) atTop
      (𝓝 (Complex.exp (-(oneBoxMarkSigma J t:ℂ)/2+(lam*oneBoxMarkLinearCov J t:ℝ)*Complex.I)*A/A)) at h
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (shiftedConditionalChar_ratio J t n (m n) hn).symm

/-- A truly uniform word of m independent finite choices of a box. Math Workspace anchor: h-713a1dfbe1bd851f -/
def shiftedUniformWordPMF (n m : ℕ) (hn : 0<n) : PMF (Fin m→Fin n) :=
  letI : Nonempty (Fin m→Fin n) := ⟨fun _=>⟨0,hn⟩⟩
  PMF.uniformOfFintype _

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedUniformWordPMF_real (n m : ℕ) (hn : 0<n) (f : Fin m→Fin n) :
    (shiftedUniformWordPMF n m hn f).toReal=1/(n:ℝ)^m := by
  letI : Nonempty (Fin m→Fin n) := ⟨fun _=>⟨0,hn⟩⟩
  unfold shiftedUniformWordPMF
  rw [PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,one_div]

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
def shiftedWordOccupancyPMF (n m : ℕ) : PMF (Fin n→ℕ) :=
  if hn : 0<n then (shiftedUniformWordPMF n m hn).map (actualWordOccupancy n m) else PMF.pure 0

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedWordOccupancyPMF_eq_mass (n m : ℕ) (hn : 0<n) (a : Fin n→ℕ) :
    (shiftedWordOccupancyPMF n m a).toReal=wordOccupancyMass n m a := by
  rw [shiftedWordOccupancyPMF,dif_pos hn,PMF.map_apply,tsum_fintype]
  let s := univ.filter (fun f : Fin m→Fin n=>a=actualWordOccupancy n m f)
  have hs : s=wordOccupancyFiber n m (Finsupp.equivFunOnFinite.symm a) := by
    ext f
    simp only [s,wordOccupancyFiber,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      ext i
      rw [actualWordExponent_apply,←h]
      rfl
    · intro h
      funext i
      have hh := DFunLike.congr_fun h i
      rw [actualWordExponent_apply] at hh
      exact hh.symm
  have he : (∑ f : Fin m→Fin n, if a=actualWordOccupancy n m f then shiftedUniformWordPMF n m hn f else 0)=
      ∑ f∈s,shiftedUniformWordPMF n m hn f := (sum_filter _ _).symm
  calc
    _ = (∑ f∈s,shiftedUniformWordPMF n m hn f).toReal := by
      congr 1
      rw [←he]
      apply sum_congr rfl
      intro f _
      by_cases hh : a=actualWordOccupancy n m f <;> simp [hh]
    _ = _ := by
      rw [ENNReal.toReal_sum (fun f _=>PMF.apply_ne_top _ _)]
      simp_rw [shiftedUniformWordPMF_real n m hn,sum_const,nsmul_eq_mul]
      rw [hs,wordOccupancyMass]
      ring

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedWordOccupancyPMF_conditioned (n m : ℕ) (hn : 0<n) (a : Fin n→ℕ) :
    (shiftedWordOccupancyPMF n m a).toReal=conditionalPoissonOccupancyMass n m a := by
  rw [shiftedWordOccupancyPMF_eq_mass n m hn,wordOccupancyMass_eq_conditionalPoisson n m hn]

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
def shiftedWordMarkedProbability (J : Finset ℕ) (n m : ℕ) :
    ProbabilityMeasure (EuclideanSpace ℝ (↥J)) :=
  ⟨((shiftedWordOccupancyPMF n m).toMeasure).map (normalizedOccupancyMark J n),
    Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable⟩

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedWordMarkedProbability_actual (J : Finset ℕ) (n m : ℕ) (hn : 0<n) :
    (shiftedWordMarkedProbability J n m : Measure (EuclideanSpace ℝ (↥J))) =
      ((shiftedUniformWordPMF n m hn).toMeasure).map
        (fun f=>normalizedOccupancyMark J n (actualWordOccupancy n m f)) := by
  change ((shiftedWordOccupancyPMF n m).toMeasure).map (normalizedOccupancyMark J n)=_
  rw [shiftedWordOccupancyPMF,dif_pos hn,←PMF.toMeasure_map _ _ (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedWordMarkedProbability_char (J : Finset ℕ) (n m : ℕ) (hn : 0<n)
    (x : EuclideanSpace ℝ (↥J)) :
    charFun (shiftedWordMarkedProbability J n m : Measure _) x =
      conditionalOccupancyChar J (fun r=>(Real.sqrt n)⁻¹*extendMarkVector J x.ofLp r) n m := by
  let P := (shiftedWordOccupancyPMF n m).toMeasure
  have hmeas : Measurable (normalizedOccupancyMark J n) := measurable_of_countable _
  change charFun (P.map (normalizedOccupancyMark J n)) x=_
  rw [charFun_apply,integral_map hmeas.aemeasurable (by fun_prop)]
  have hi : Integrable (fun a=>Complex.exp ((⟪normalizedOccupancyMark J n a,x⟫_ℝ:ℝ)*Complex.I)) P := by
    refine (integrable_const (1:ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable ?_
    exact ae_of_all _ (fun a=>(Complex.norm_exp_ofReal_mul_I _).le)
  change (∫ a,Complex.exp ((⟪normalizedOccupancyMark J n a,x⟫_ℝ:ℝ)*Complex.I) ∂P)=_
  rw [PMF.integral_eq_tsum _ _ hi]
  simp_rw [shiftedWordOccupancyPMF_conditioned n m hn,normalizedOccupancyMark_inner,
    conditionalOccupancyChar]
  rfl

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
def shiftedMarkMeanVector (J : Finset ℕ) (lam : ℝ) : EuclideanSpace ℝ (↥J) :=
  WithLp.toLp 2 (fun r : ↥J=>lam*oneBoxVEntry r)

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
def shiftedMarkGaussian (J : Finset ℕ) (lam : ℝ) : ProbabilityMeasure (EuclideanSpace ℝ (↥J)) :=
  ⟨multivariateGaussian (shiftedMarkMeanVector J lam) (markSigmaMatrix J),by infer_instance⟩

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedMarkMeanVector_inner (J : Finset ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (↥J)) :
    ⟪x,shiftedMarkMeanVector J lam⟫_ℝ=
      lam*oneBoxMarkLinearCov J (extendMarkVector J x.ofLp) := by
  rw [PiLp.inner_apply]
  simp only [shiftedMarkMeanVector,PiLp.toLp_apply]
  unfold oneBoxMarkLinearCov
  rw [mul_sum,←sum_attach J]
  apply sum_congr rfl
  intro r _
  rw [extendMarkVector_apply]
  change lam*oneBoxVEntry r*x.ofLp r = _
  unfold oneBoxVEntry
  ring

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedMarkGaussian_char (J : Finset ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (↥J)) :
    charFun (shiftedMarkGaussian J lam : Measure _) x =
      Complex.exp (-(oneBoxMarkSigma J (extendMarkVector J x.ofLp):ℂ)/2+
        (lam*oneBoxMarkLinearCov J (extendMarkVector J x.ofLp):ℝ)*Complex.I) := by
  change charFun (multivariateGaussian (shiftedMarkMeanVector J lam) (markSigmaMatrix J)) x=_
  rw [charFun_multivariateGaussian (markSigmaMatrix_posDef J).posSemidef,markSigmaMatrix_quadratic,
    shiftedMarkMeanVector_inner]
  congr 1
  ring

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedWordMarked_gaussian_limit (J : Finset ℕ) (m : ℕ→ℕ) (lam : ℝ)
    (hm : Tendsto (fun n : ℕ=>((m n:ℝ)-(n:ℝ))/Real.sqrt n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ=>shiftedWordMarkedProbability J n (m n)) atTop (𝓝 (shiftedMarkGaussian J lam)) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro x
  rw [shiftedMarkGaussian_char]
  apply (shiftedConditionalChar_limit J (extendMarkVector J x.ofLp) m lam hm).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact (shiftedWordMarkedProbability_char J n (m n) hn x).symm

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedMarkGaussian_mean (J : Finset ℕ) (lam : ℝ) :
    (∫ x, x ∂(shiftedMarkGaussian J lam : Measure _))=shiftedMarkMeanVector J lam :=
  integral_id_multivariateGaussian

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedMarkGaussian_covariance (J : Finset ℕ) (lam : ℝ) (r s : ↥J) :
    covariance (fun x : EuclideanSpace ℝ (↥J)=>x r) (fun x=>x s)
      (shiftedMarkGaussian J lam : Measure _)=oneBoxSigmaEntry r s :=
  covariance_eval_multivariateGaussian (markSigmaMatrix_posDef J).posSemidef r s

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedLeaf_mean_direction (lam : ℝ) (hlam : 0<lam)
    (J : Finset ℕ) (h0 : 0∈J) :
    (shiftedMarkMeanVector J lam).ofLp ⟨0,h0⟩<0 := by
  change lam*oneBoxVEntry 0<0
  unfold oneBoxVEntry
  norm_num
  exact mul_pos hlam (boxPoissonMass_pos 0)

/-- Natural-valued actual total n+ell; if the expression is negative at finitely many
small n, truncate there. The scaling hypothesis forces eventual genuine equality. Math Workspace anchor: h-713a1dfbe1bd851f -/
def shiftedPaperTotal (ell : ℕ→ℤ) (n : ℕ) : ℕ :=
  ((n:ℤ)+ell n).toNat

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedPaperTotal_eventual_positive (ell : ℕ→ℤ) (lam : ℝ)
    (hell : Tendsto (fun n : ℕ=>(ell n:ℝ)/Real.sqrt n) atTop (𝓝 lam)) :
    ∀ᶠ n : ℕ in atTop, 0<(n:ℤ)+ell n := by
  have hinv : Tendsto (fun n : ℕ=>(Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h := hell.mul hinv
  simp only [mul_zero] at h
  have hsmall : Tendsto (fun n : ℕ=>(ell n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    apply h.congr
    intro n
    change ((ell n:ℝ)/Real.sqrt n)*(Real.sqrt n)⁻¹=(ell n:ℝ)/(n:ℝ)
    rw [div_eq_mul_inv,mul_assoc,←mul_inv,Real.mul_self_sqrt (by positivity)]
    rfl
  have hlarge : ∀ᶠ n : ℕ in atTop, -1<(ell n:ℝ)/(n:ℝ) :=
    hsmall.eventually (lt_mem_nhds (by norm_num : (-1:ℝ)<0))
  filter_upwards [hlarge,eventually_gt_atTop (0:ℕ)] with n h hn
  have hnn : (0:ℝ)<n := by exact_mod_cast hn
  have hh := (lt_div_iff₀ hnn).mp h
  have hp : 0<(n:ℝ)+(ell n:ℝ) := by linarith
  exact_mod_cast hp

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedPaperTotal_eventual_eq (ell : ℕ→ℤ) (lam : ℝ)
    (hell : Tendsto (fun n : ℕ=>(ell n:ℝ)/Real.sqrt n) atTop (𝓝 lam)) :
    ∀ᶠ n : ℕ in atTop, (shiftedPaperTotal ell n:ℤ)=(n:ℤ)+ell n := by
  filter_upwards [shiftedPaperTotal_eventual_positive ell lam hell] with n hn
  exact Int.toNat_of_nonneg hn.le

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedPaperTotal_scaling (ell : ℕ→ℤ) (lam : ℝ)
    (hell : Tendsto (fun n : ℕ=>(ell n:ℝ)/Real.sqrt n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ=>((shiftedPaperTotal ell n:ℝ)-(n:ℝ))/Real.sqrt n) atTop (𝓝 lam) := by
  apply hell.congr'
  filter_upwards [shiftedPaperTotal_eventual_eq ell lam hell] with n hn
  have he : (shiftedPaperTotal ell n:ℝ)=(n:ℝ)+(ell n:ℝ) := by exact_mod_cast hn
  rw [he,add_sub_cancel_left]

/-- Exercise 13.4: the actual finite labeled allocations, with the integer shift at square-root scale,
have Gaussian limit mean lam*v and unchanged conditional covariance Sigma. Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedPaperTotal_conditional_joint_CLT (J : Finset ℕ) (ell : ℕ→ℤ) (lam : ℝ)
    (hell : Tendsto (fun n : ℕ=>(ell n:ℝ)/Real.sqrt n) atTop (𝓝 lam)) :
    Tendsto (fun n : ℕ=>shiftedWordMarkedProbability J n (shiftedPaperTotal ell n)) atTop
      (𝓝 (shiftedMarkGaussian J lam)) :=
  shiftedWordMarked_gaussian_limit J (shiftedPaperTotal ell) lam (shiftedPaperTotal_scaling ell lam hell)

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedGaussianFourier_positive_denominator (lam : ℝ) :
    let R := Real.sqrt (2*Real.pi)*Real.exp (-lam^2/2)
    0<R ∧
      (∫ y : ℝ,Complex.exp (-(lam*y:ℝ)*Complex.I)*Complex.exp (-(y^2:ℝ)/2))=(R:ℂ) := by
  dsimp
  refine ⟨mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _),?_⟩
  rw [centeredGaussianFourier_exact]
  push_cast
  rfl

/-- Math Workspace anchor: h-713a1dfbe1bd851f -/
theorem shiftedUniformWordPMF_independent_mass (n m : ℕ) (hn : 0<n) (f : Fin m→Fin n) :
    (shiftedUniformWordPMF n m hn f).toReal=∏ _i : Fin m,1/(n:ℝ) := by
  rw [shiftedUniformWordPMF_real n m hn,prod_const,card_univ,Fintype.card_fin,div_pow,one_pow]

end
end MathLibrary.AnalyticCombinatorics
