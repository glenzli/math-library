import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Data.Nat.Choose.Sum

namespace MathLibrary.AnalyticCombinatorics
open MeasureTheory ProbabilityTheory Finset
open scoped Classical ENNReal
noncomputable section

/-- Real binomial probability mass, including the finite support n+1.
Math Workspace anchor: h-b00c9fbde155dc3c -/
def betaBinomialKernel (m k : ℕ) (x : ℝ) : ℝ :=
  (m.choose k : ℝ) * x^k * (1-x)^(m-k)

/-- Conditional mass sums to one by the binomial theorem.
Math Workspace anchor: h-b00c9fbde155dc3c -/
theorem betaBinomialKernel_sum (m : ℕ) (x : ℝ) :
    ∑ k ∈ range (m+1), betaBinomialKernel m k x = 1 := by
  unfold betaBinomialKernel
  calc
    _ = ∑ k ∈ range (m+1), x^k*(1-x)^(m-k)*(m.choose k : ℝ) := by
      apply sum_congr rfl
      intro k _
      ring
    _ = (x+(1-x))^m := (add_pow x (1-x) m).symm
    _ = 1 := by ring_nf

/-- The actual conditional first moment of a binomial mass.
Math Workspace anchor: h-b00c9fbde155dc3c -/
theorem betaBinomialKernel_first (m : ℕ) (x : ℝ) :
    ∑ k ∈ range (m+1), (k : ℝ)*betaBinomialKernel m k x = (m:ℝ)*x := by
  induction m with
  | zero => simp [betaBinomialKernel]
  | succ m ih =>
    have hsplit := Finset.sum_choose_succ_mul (R:=ℝ) (fun i j => (i:ℝ)*x^i*(1-x)^j) m
    have h0 := betaBinomialKernel_sum m x
    have hl :
        (∑ k ∈ range (m+2), (k:ℝ)*betaBinomialKernel (m+1) k x) =
        ∑ k ∈ range (m+2), ((m+1).choose k:ℝ)*((k:ℝ)*x^k*(1-x)^(m+1-k)) := by
      apply sum_congr rfl
      intro k _
      unfold betaBinomialKernel
      ring
    rw [hl,hsplit]
    have hA : (∑ i ∈ range (m+1), (m.choose i:ℝ)*((i:ℝ)*x^i*(1-x)^(m+1-i))) =
        (1-x)*(∑ i ∈ range (m+1), (i:ℝ)*betaBinomialKernel m i x) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [show m+1-i=m-i+1 by have := mem_range.mp hi; omega,pow_succ]
      unfold betaBinomialKernel
      ring
    have hB : (∑ i ∈ range (m+1), (m.choose i:ℝ)*(((i+1:ℕ):ℝ)*x^(i+1)*(1-x)^(m-i))) =
        x*((∑ i ∈ range (m+1), (i:ℝ)*betaBinomialKernel m i x)+1) := by
      calc
        _ = x*((∑ i ∈ range (m+1), (i:ℝ)*betaBinomialKernel m i x)+
          ∑ i ∈ range (m+1), betaBinomialKernel m i x) := by
          rw [←sum_add_distrib,mul_sum]
          apply sum_congr rfl
          intro i _
          push_cast
          rw [pow_succ]
          unfold betaBinomialKernel
          ring
        _ = _ := by rw [h0]
    rw [hA,hB,ih]
    push_cast
    ring

/-- Actual conditional second factorial moment, expressed by the polynomial k(k-1).
Math Workspace anchor: h-b00c9fbde155dc3c -/
theorem betaBinomialKernel_secondFactorial (m : ℕ) (x : ℝ) :
    ∑ k ∈ range (m+1), ((k:ℝ)*((k:ℝ)-1))*betaBinomialKernel m k x =
      (m:ℝ)*((m:ℝ)-1)*x^2 := by
  induction m with
  | zero => simp [betaBinomialKernel]
  | succ m ih =>
    have hsplit := Finset.sum_choose_succ_mul (R:=ℝ)
      (fun i j => ((i:ℝ)*((i:ℝ)-1))*x^i*(1-x)^j) m
    have h1 := betaBinomialKernel_first m x
    have hl :
        (∑ k ∈ range (m+2), ((k:ℝ)*((k:ℝ)-1))*betaBinomialKernel (m+1) k x) =
        ∑ k ∈ range (m+2), ((m+1).choose k:ℝ)*(((k:ℝ)*((k:ℝ)-1))*x^k*(1-x)^(m+1-k)) := by
      apply sum_congr rfl
      intro k _
      unfold betaBinomialKernel
      ring
    rw [hl,hsplit]
    have hA :
        (∑ i ∈ range (m+1), (m.choose i:ℝ)*(((i:ℝ)*((i:ℝ)-1))*x^i*(1-x)^(m+1-i))) =
        (1-x)*(∑ i ∈ range (m+1), ((i:ℝ)*((i:ℝ)-1))*betaBinomialKernel m i x) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [show m+1-i=m-i+1 by have := mem_range.mp hi; omega,pow_succ]
      unfold betaBinomialKernel
      ring
    have hB : (∑ i ∈ range (m+1), (m.choose i:ℝ)*((((i+1:ℕ):ℝ)*(((i+1:ℕ):ℝ)-1))*x^(i+1)*(1-x)^(m-i))) =
        x*((∑ i ∈ range (m+1), ((i:ℝ)*((i:ℝ)-1))*betaBinomialKernel m i x)+
          2*(∑ i ∈ range (m+1), (i:ℝ)*betaBinomialKernel m i x)) := by
      rw [mul_sum,←sum_add_distrib,mul_sum]
      apply sum_congr rfl
      intro i _
      push_cast
      rw [pow_succ]
      unfold betaBinomialKernel
      ring
    rw [hA,hB,ih,h1]
    push_cast
    ring

/-- Mathlib's native Beta measure is supported on the open unit interval.
Math Workspace anchor: h-b00c9fbde155dc3c -/
theorem betaBinomial_support (α θ : ℝ) :
    ∀ᵐ x ∂betaMeasure α θ, 0<x ∧ x<1 := by
  rw [betaMeasure,ae_withDensity_iff (by unfold betaPDF; fun_prop)]
  filter_upwards [] with x hx
  by_contra h
  exact hx (by simp [betaPDF,betaPDFReal,h])

/-- The actual Beta probability measure moment, via the shifted-density ratio.
Math Workspace anchor: h-b00c9fbde155dc3c -/
theorem betaBinomial_betaMoment (α θ : ℝ) (ha : 0<α) (ht : 0<θ) (k : ℕ) :
    (∫ x : ℝ, x^k ∂betaMeasure α θ) = beta (α+k) θ / beta α θ := by
  have hb : 0<beta α θ := beta_pos ha ht
  have hb' : 0<beta (α+k) θ := beta_pos (by positivity) ht
  have hc : ∀ a b x : ℝ, 0<a → 0<b → 0≤betaPDFReal a b x := by
    intro a b x h1 h2
    by_cases h : 0<x ∧ x<1
    · exact (betaPDFReal_pos h.1 h.2 h1 h2).le
    · simp [betaPDFReal,h]
  have shift : ∀ x : ℝ,
      betaPDFReal α θ x * x^k =
      (beta (α+k) θ / beta α θ)*betaPDFReal (α+k) θ x := by
    intro x
    by_cases hx : 0<x ∧ x<1
    · simp only [betaPDFReal,if_pos hx]
      rw [show α+(k:ℝ)-1=(α-1)+(k:ℝ) by ring,Real.rpow_add_natCast hx.1.ne']
      field_simp
    · simp [betaPDFReal,hx]
  unfold betaMeasure
  have hm : Measurable (betaPDF α θ) := by unfold betaPDF; fun_prop
  have hfin : ∀ᵐ x ∂volume, betaPDF α θ x < ∞ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm hfin (fun x : ℝ => x^k)]
  have hfun : (fun x : ℝ => (betaPDF α θ x).toReal • x^k) =
      (fun x : ℝ => (beta (α+k) θ / beta α θ)*betaPDFReal (α+k) θ x) := by
    funext x
    rw [betaPDF,ENNReal.toReal_ofReal (hc α θ x ha ht),smul_eq_mul,shift]
  rw [hfun,integral_const_mul]
  have hnorm : (∫ x : ℝ, betaPDFReal (α+k) θ x) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall
      fun x => hc (α+k) θ x (by positivity) ht) (by fun_prop)]
    change (∫⁻ x, betaPDF (α+k) θ x).toReal = 1
    simp only [lintegral_betaPDF_eq_one (show 0<α+k by positivity) ht,ENNReal.toReal_one]
  rw [hnorm,mul_one]

/-- Explicit first and second moments of the actual native Beta(1,θ) measure.
Math Workspace anchor: h-b00c9fbde155dc3c -/
theorem betaBinomial_betaOneMoments (θ : ℝ) (ht : 0<θ) :
    (∫ x : ℝ, x ∂betaMeasure 1 θ) = 1/(θ+1) ∧
    (∫ x : ℝ, x^2 ∂betaMeasure 1 θ) = 2/((θ+1)*(θ+2)) := by
  have h1 := betaBinomial_betaMoment 1 θ (by norm_num) ht 1
  have h2 := betaBinomial_betaMoment 1 θ (by norm_num) ht 2
  norm_num at h1 h2
  have g1 : Real.Gamma 2 = 1 := by norm_num [show (2:ℝ)=1+1 by norm_num,Real.Gamma_add_one (show (1:ℝ)≠0 by norm_num),Real.Gamma_one]
  have g2 : Real.Gamma 3 = 2 := by rw [show (3:ℝ)=2+1 by norm_num,Real.Gamma_add_one (show (2:ℝ)≠0 by norm_num),g1,mul_one]
  simp only [beta,Real.Gamma_one,g1,g2] at h1 h2
  rw [show 2+θ=(1+θ)+1 by ring,Real.Gamma_add_one (show (1+θ)≠0 by positivity)] at h1
  rw [show 3+θ=(2+θ)+1 by ring,Real.Gamma_add_one (show (2+θ)≠0 by positivity),
    show 2+θ=(1+θ)+1 by ring,Real.Gamma_add_one (show (1+θ)≠0 by positivity)] at h2
  constructor
  · rw [h1]
    field_simp [ne_of_gt (Real.Gamma_pos_of_pos ht),ne_of_gt (Real.Gamma_pos_of_pos (show 0<1+θ by positivity))]
    ring
  · rw [h2]
    field_simp [ne_of_gt (Real.Gamma_pos_of_pos ht),ne_of_gt (Real.Gamma_pos_of_pos (show 0<1+θ by positivity))]
    ring

/-- Genuine finite mass obtained by averaging the conditional binomial kernel over native Beta.
Math Workspace anchor: h-b00c9fbde155dc3c -/
def betaBinomialMass (m k : ℕ) (θ : ℝ) : ℝ :=
  ∫ x : ℝ, betaBinomialKernel m k x ∂betaMeasure 1 θ

/-- Each conditional kernel is bounded on the true Beta support, ensuring integrability.
Math Workspace anchor: h-b00c9fbde155dc3c -/
theorem betaBinomial_kernelIntegrable (m k : ℕ) (θ : ℝ) (ht : 0<θ) :
    Integrable (betaBinomialKernel m k) (betaMeasure 1 θ) := by
  letI : IsProbabilityMeasure (betaMeasure 1 θ) := isProbabilityMeasureBeta (by norm_num) ht
  apply Integrable.of_bound (C := (m.choose k : ℝ)) (by unfold betaBinomialKernel; fun_prop)
  filter_upwards [betaBinomial_support 1 θ] with x hx
  unfold betaBinomialKernel
  have hx0 : 0≤x := hx.1.le
  have hy0 : 0≤1-x := by linarith [hx.2]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx0 _)) (pow_nonneg hy0 _))]
  have hx1 : x^k≤1 := pow_le_one₀ hx0 hx.2.le
  have hy1 : (1-x)^(m-k)≤1 := pow_le_one₀ hy0 (by linarith [hx.1])
  have hcoef : 0≤(m.choose k : ℝ) := by positivity
  calc
    _ ≤ (m.choose k : ℝ)*1*1 := by gcongr
    _ = _ := by ring

/-- True mixed binomial masses are nonnegative and normalize.
Math Workspace anchor: h-b00c9fbde155dc3c -/
theorem betaBinomial_mixedNormalize (m : ℕ) (θ : ℝ) (ht : 0<θ) :
    (∀ k, 0≤betaBinomialMass m k θ) ∧ (∑ k ∈ range (m+1), betaBinomialMass m k θ)=1 := by
  letI : IsProbabilityMeasure (betaMeasure 1 θ) := isProbabilityMeasureBeta (by norm_num) ht
  constructor
  · intro k
    unfold betaBinomialMass
    apply integral_nonneg_of_ae
    filter_upwards [betaBinomial_support 1 θ] with x hx
    unfold betaBinomialKernel
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hx.1.le _)) (pow_nonneg (by linarith [hx.2]) _)
  · unfold betaBinomialMass
    rw [← integral_finset_sum _ (fun k _ => betaBinomial_kernelIntegrable m k θ ht)]
    simp_rw [betaBinomialKernel_sum]
    simp

/-- Actual first and second factorial moments of the mixed mass.
Math Workspace anchor: h-b00c9fbde155dc3c -/
theorem betaBinomial_mixedMoments (m : ℕ) (θ : ℝ) (ht : 0<θ) :
    (∑ k ∈ range (m+1), (k:ℝ)*betaBinomialMass m k θ)=(m:ℝ)/(θ+1) ∧
    (∑ k ∈ range (m+1), ((k:ℝ)*((k:ℝ)-1))*betaBinomialMass m k θ)=
      2*(m:ℝ)*((m:ℝ)-1)/((θ+1)*(θ+2)) := by
  obtain ⟨h1,h2⟩ := betaBinomial_betaOneMoments θ ht
  unfold betaBinomialMass
  constructor
  · simp_rw [←integral_const_mul]
    rw [←integral_finset_sum _ (fun k _ => (betaBinomial_kernelIntegrable m k θ ht).const_mul _)]
    have hfun : (fun x : ℝ => ∑ k ∈ range (m+1), (k:ℝ)*betaBinomialKernel m k x) =
        (fun x : ℝ => (m:ℝ)*x) := funext (betaBinomialKernel_first m)
    rw [hfun,integral_const_mul,h1]
    ring
  · simp_rw [←integral_const_mul]
    rw [←integral_finset_sum _ (fun k _ => (betaBinomial_kernelIntegrable m k θ ht).const_mul _)]
    have hfun : (fun x : ℝ => ∑ k ∈ range (m+1), ((k:ℝ)*((k:ℝ)-1))*betaBinomialKernel m k x) =
        (fun x : ℝ => ((m:ℝ)*((m:ℝ)-1))*x^2) := funext (betaBinomialKernel_secondFactorial m)
    rw [hfun,integral_const_mul,h2]
    ring

/-- The length L=1+K has the given mean and variance, with the second centered moment
written as its exact second moment minus the squared mean for the normalized mass.
Math Workspace anchor: h-b00c9fbde155dc3c -/
theorem betaBinomial_lengthMoments (m : ℕ) (θ : ℝ) (ht : 0<θ) :
    (∑ k ∈ range (m+1), ((k:ℝ)+1)*betaBinomialMass m k θ) = 1+(m:ℝ)/(θ+1) ∧
    (∑ k ∈ range (m+1), ((k:ℝ)+1)^2*betaBinomialMass m k θ)-
      (∑ k ∈ range (m+1), ((k:ℝ)+1)*betaBinomialMass m k θ)^2 =
      (m:ℝ)*θ*((m:ℝ)+1+θ)/((1+θ)^2*(2+θ)) := by
  obtain ⟨_,h0⟩ := betaBinomial_mixedNormalize m θ ht
  obtain ⟨h1,h2⟩ := betaBinomial_mixedMoments m θ ht
  have hmean : (∑ k ∈ range (m+1), ((k:ℝ)+1)*betaBinomialMass m k θ)=1+(m:ℝ)/(θ+1) := by
    simp_rw [add_mul,one_mul]
    rw [sum_add_distrib,h0,h1]
    ring
  refine ⟨hmean,?_⟩
  rw [hmean]
  have hs : (∑ k ∈ range (m+1), ((k:ℝ)+1)^2*betaBinomialMass m k θ)=
      (∑ k ∈ range (m+1), ((k:ℝ)*((k:ℝ)-1))*betaBinomialMass m k θ)+
      3*(∑ k ∈ range (m+1), (k:ℝ)*betaBinomialMass m k θ)+
      ∑ k ∈ range (m+1), betaBinomialMass m k θ := by
    rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [hs,h0,h1,h2]
  field_simp
  ring

end
end MathLibrary.AnalyticCombinatorics
