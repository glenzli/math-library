import MathLibrary.AnalyticCombinatorics.InvolutionParityLocalLimitComparison
import Mathlib.Probability.Distributions.Gaussian.Real

namespace MathLibrary.AnalyticCombinatorics
open Finset Filter ProbabilityTheory
open scoped Classical NNReal ENNReal Topology
noncomputable section

/-- Actual normalized displacement of the fixed count. Math Workspace anchor: h-11d060810dd9b89d -/
def involutionSaddleZ (u : ℝ≥0) (n f : ℕ) : ℝ :=
  ((f:ℝ)-(involutionSaddleAlpha u n:ℝ))/Real.sqrt (involutionSaddleAlpha u n:ℝ)

/-- The exact density in the source is the standard Mathlib Gaussian density. Math Workspace anchor: h-11d060810dd9b89d -/
theorem involutionGaussian_phi (x : ℝ) :
    gaussianPDFReal 0 1 x=Real.exp (-x^2/2)/Real.sqrt (2*Real.pi) := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  ring

/-- Math Workspace anchor: h-11d060810dd9b89d -/
theorem involutionGaussian_phi_bound (x : ℝ) : 0≤ gaussianPDFReal 0 1 x ∧
    gaussianPDFReal 0 1 x≤1 := by
  rw [involutionGaussian_phi]
  have hp : 0 < Real.sqrt (2*Real.pi) := by positivity
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ hp).mpr
  rw [one_mul]
  have he : Real.exp (-x^2/2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  have hpi := Real.pi_gt_three
  have hs : 1≤ Real.sqrt (2*Real.pi) := by
    have h := Real.sq_sqrt (show 0≤2*Real.pi by positivity)
    by_contra! hh
    nlinarith [mul_nonneg hp.le (show 0≤1-Real.sqrt (2*Real.pi) by linarith)]
  exact he.trans hs

/-- The fixed K standard-deviation window is eventually contained in the
separation window whose genuine companion Poisson mass was already verified. Math Workspace anchor: h-11d060810dd9b89d -/
theorem involutionSaddle_centralWindow (u : ℝ≥0) (hu : 0<u) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K*Real.sqrt (involutionSaddleAlpha u n:ℝ)≤ involutionSaddleWindow u n := by
  have h := Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp (involutionSaddleAlpha_atTop u hu))
  filter_upwards [h.eventually (eventually_ge_atTop K)] with n hn
  unfold involutionSaddleWindow
  rw [mul_comm K]
  exact mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)

/-- Exact central A mass formula with the Gaussian density, retaining
the quantitative error of the independently verified Poisson lemma. Math Workspace anchor: h-11d060810dd9b89d -/
theorem involutionSaddle_A_factorization (u : ℝ≥0) (hu : 0<u) (K : ℝ) (hK : 0<K) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ f : ℕ,
      |(f:ℝ)-(involutionSaddleAlpha u n:ℝ)|≤ K*Real.sqrt (involutionSaddleAlpha u n:ℝ) →
      ∃ E : ℝ, Real.sqrt (involutionSaddleAlpha u n:ℝ)*involutionSaddlePoissonA u n f=
        gaussianPDFReal 0 1 (involutionSaddleZ u n f)*(1+E) ∧
        |E|≤ C/Real.sqrt (involutionSaddleAlpha u n:ℝ) := by
  rcases poissonCentral_uniform_factorization K hK with ⟨C,T,hC,hT,hA⟩
  refine ⟨C,hC,?_⟩
  filter_upwards [(involutionSaddleAlpha_atTop u hu).eventually (eventually_ge_atTop T)] with n hn
  have ha : 0<(involutionSaddleAlpha u n:ℝ) := hT.trans_le hn
  intro f hf
  rcases hA (involutionSaddleAlpha u n) hn f hf with ⟨E,hE,hEb⟩
  refine ⟨E,?_,hEb⟩
  let a:ℝ:=involutionSaddleAlpha u n
  let z:ℝ:=(f:ℝ)-a
  let v:=Real.sqrt a
  let c:=Real.sqrt (2*Real.pi)
  have hv : 0<v:=Real.sqrt_pos.2 ha
  have hc : 0<c:=by unfold c; positivity
  have hv2 : v^2=a:=Real.sq_sqrt ha.le
  unfold poissonCentralScaled at hE
  rw [Real.sqrt_mul (by positivity : 0≤2*Real.pi)] at hE
  change c*v*involutionSaddlePoissonA u n f=Real.exp (-z^2/(2*a))*(1+E) at hE
  rw [involutionGaussian_phi]
  change v*involutionSaddlePoissonA u n f=Real.exp (-(z/v)^2/2)/c*(1+E)
  have harg : -(z/v)^2/2= -z^2/(2*a) := by
    rw [div_pow,hv2]
    ring
  rw [harg]
  -- Cancel the positive Gaussian normalizer using the actual identity.
  apply (mul_right_cancel₀ hc.ne')
  calc
    v*involutionSaddlePoissonA u n f*c = c*v*involutionSaddlePoissonA u n f := by ring
    _ = Real.exp (-z^2/(2*a))*(1+E) := hE
    _ = Real.exp (-z^2/(2*a))/c*(1+E)*c := by field_simp [hc.ne']

/-- A single uniform bound for the true local error, independent of the
integer count on every fixed K-window of the correct parity. Math Workspace anchor: h-11d060810dd9b89d -/
theorem involutionSaddle_localUniform (u : ℝ≥0) (hu : 0<u) (K ε : ℝ) (hK : 0<K) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ f : ℕ, f%2=n%2 →
      |(f:ℝ)-(involutionSaddleAlpha u n:ℝ)|≤ K*Real.sqrt (involutionSaddleAlpha u n:ℝ) →
      |Real.sqrt (involutionSaddleAlpha u n:ℝ)*involutionFixedCountMass n f u-
        2*gaussianPDFReal 0 1 (involutionSaddleZ u n f)| < ε := by
  rcases involutionSaddle_A_factorization u hu K hK with ⟨C,hC,hA⟩
  rcases involutionSaddleCompanion_window u hu with ⟨D,hD,hB⟩
  rcases involutionSaddleCompanion_eventually_bound u with ⟨M,hM,hG⟩
  let e:=involutionSaddleCompanionError D u
  let s:=involutionSaddleScaledTotal u
  have hs:=involutionSaddleScaledTotal_limit u hu
  have hi:=tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (involutionSaddleAlpha_atTop u hu))
  have h1 := hi.const_mul (M*C)
  have h2 := involutionSaddleCompanionError_limit D u hu
  have h3 : Tendsto (fun n : ℕ=>|s n-1/2|) atTop (𝓝 0) := by
    have ht := hs.sub (tendsto_const_nhds (x:=(1/2:ℝ)) : Tendsto (fun _ : ℕ=>(1/2:ℝ)) atTop (𝓝 (1/2:ℝ)))
    rw [sub_self] at ht
    simpa only [abs_zero] using continuous_abs.continuousAt.tendsto.comp ht
  have h4 : Tendsto (fun n : ℕ=>4*(M*C/Real.sqrt (involutionSaddleAlpha u n:ℝ)+e n+2*|s n-1/2|)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using
      ((h1.add h2).add (h3.const_mul (2:ℝ))).const_mul (4:ℝ)
  filter_upwards [hA,hB,hG,involutionSaddle_centralWindow u hu K,
    hs.eventually (eventually_gt_nhds (show (1/4:ℝ)<1/2 by norm_num)),
    h4.eventually (eventually_lt_nhds hε),eventually_ge_atTop (1:ℕ)] with n ha hb hg hw hs1 he hn
  intro f hp hf
  rcases ha f hf with ⟨E,hE,hEb⟩
  have hcomp := (hb f hp (hf.trans hw)).2
  let b:=involutionSaddleCompanionScaled u n f
  let p:=gaussianPDFReal 0 1 (involutionSaddleZ u n f)
  have hsn : 0<s n:=by change 1/4<s n at hs1; linarith
  have hs4 : 1≤4*s n:=by linarith
  have hpb := involutionGaussian_phi_bound (involutionSaddleZ u n f)
  have hb0 := (involutionSaddleCompanion_bounds u n f).1
  have hgb : b≤M := hg f
  have hsum : |(1+E)*b-2*s n|≤M*C/Real.sqrt (involutionSaddleAlpha u n:ℝ)+e n+2*|s n-1/2| := by
    have hh : (1+E)*b-2*s n = b*E+(b-1)-2*(s n-1/2):=by ring
    rw [hh]
    calc
      _ ≤ |b*E+(b-1)|+|2*(s n-1/2)| := poisson_abs_sub_triangle _ _
      _ ≤ |b*E|+|b-1|+|2*(s n-1/2)| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := by
        rw [abs_mul,abs_of_nonneg hb0,abs_mul,abs_of_nonneg (show 0≤(2:ℝ) by norm_num)]
        have hBE : b*|E|≤M*(C/Real.sqrt (involutionSaddleAlpha u n:ℝ)) :=
          (mul_le_mul_of_nonneg_right hgb (abs_nonneg E)).trans
            (mul_le_mul_of_nonneg_left hEb hM.le)
        change |b-1|≤e n at hcomp
        rw [←mul_div_assoc] at hBE
        linarith
  rw [involutionSaddleActual_normalized u hu n (by omega)]
  unfold involutionSaddleRawScaled
  rw [←mul_div_assoc,←mul_assoc,hE]
  change |p*(1+E)*b/s n-2*p|<ε
  have hid : p*(1+E)*b/s n-2*p=p*((1+E)*b-2*s n)/s n := by field_simp [hsn.ne']
  rw [hid,abs_div,abs_of_pos hsn,abs_mul,abs_of_nonneg hpb.1]
  calc
    _ ≤ |(1+E)*b-2*s n|/s n := by
      apply div_le_div_of_nonneg_right _ hsn.le
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpb.2 (abs_nonneg _)
    _ ≤ 4*(M*C/Real.sqrt (involutionSaddleAlpha u n:ℝ)+e n+2*|s n-1/2|) := by
      apply (div_le_iff₀ hsn).mpr
      have hnon := (abs_nonneg _).trans hsum
      nlinarith [mul_nonneg hnon (show 0≤4*s n-1 by linarith)]
    _ < ε := he

/-- All standardized finite-law masses are genuinely nonnegative, with
exact support on the prescribed parity points up to n. Math Workspace anchor: h-11d060810dd9b89d -/
theorem involutionSaddleMass_nonneg (u : ℝ≥0) (hu : 0<u) (n : ℕ) (hn : 0<n) (f : ℕ) :
    0≤ involutionFixedCountMass n f u := by
  rw [involutionSaddleActual_normalized u hu n hn]
  exact div_nonneg (involutionSaddleRaw_bounds u n f).1
    (involutionSaddleNormalizer_pos u hu n hn).1.le

/-- Math Workspace anchor: h-11d060810dd9b89d -/
theorem involutionSaddleMass_outside (u : ℝ≥0) (hu : 0<u) (n : ℕ) (hn : 0<n) (f : ℕ)
    (hf : ¬(f≤n ∧ f%2=n%2)) : involutionFixedCountMass n f u=0 := by
  rw [involutionSaddleActual_normalized u hu n hn]
  unfold involutionSaddleRawScaled involutionSaddleCompanionScaled involutionPoissonCompanionMass
  rw [if_neg hf,mul_zero,mul_zero,zero_div]

/-- The finite sum of actual fixed-count masses, not a separately
defined normalized model, is exactly one. Math Workspace anchor: h-11d060810dd9b89d -/
theorem involutionSaddleMass_sum (u : ℝ≥0) (hu : 0<u) (n : ℕ) (hn : 0<n) :
    (∑ f∈range (n+1),involutionFixedCountMass n f u)=1 := by
  have hp := (involutionSaddleNormalizer_pos u hu n hn).1
  calc
    _ = ∑' f : ℕ,involutionFixedCountMass n f u := by
      symm
      apply tsum_eq_sum
      intro f hf
      apply involutionSaddleMass_outside u hu n hn
      simp only [mem_range,not_lt] at hf
      omega
    _ = (∑' f : ℕ,involutionSaddleRawScaled u n f)/involutionSaddleScaledTotal u n := by
      rw [←tsum_div_const]
      apply tsum_congr
      exact involutionSaddleActual_normalized u hu n hn
    _ = _ := by rw [involutionSaddleRaw_sum,div_self hp.ne']

/-- Finite real centered standardized moments of the true weighted
involution count distribution. Math Workspace anchor: h-11d060810dd9b89d -/
def involutionSaddleStandardMoment (u : ℝ≥0) (n j : ℕ) : ℝ :=
  ∑ f∈range (n+1),involutionFixedCountMass n f u*(involutionSaddleZ u n f)^j

/-- Direct true second and fourth moment bounds sufficient for uniform
integrability; no moment convergence is assumed. Math Workspace anchor: h-11d060810dd9b89d -/
theorem involutionSaddle_momentBounds (u : ℝ≥0) (hu : 0<u) :
    ∃ M : ℝ,0<M ∧ ∀ᶠ n : ℕ in atTop,
      involutionSaddleStandardMoment u n 2≤M ∧ involutionSaddleStandardMoment u n 4≤4*M := by
  rcases involutionSaddleActual_mass_domination u hu with ⟨M,hM,hB⟩
  refine ⟨M,hM,?_⟩
  filter_upwards [hB,(involutionSaddleAlpha_atTop u hu).eventually (eventually_ge_atTop (1:ℝ))] with n hn ha
  let a:ℝ:=involutionSaddleAlpha u n
  let r:=involutionSaddleAlpha u n
  have ha1 : 1≤a:=ha
  have ha0 : 0<a:=by linarith
  have hsq : (Real.sqrt a)^2=a:=Real.sq_sqrt ha0.le
  have h4 : (Real.sqrt a)^4=a^2:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,hsq]
  refine ⟨?_,?_⟩
  · have hP := (poissonCenteredSecond_hasSum r).div_const a
    have hQ := hP.mul_left M
    have hsum : HasSum (fun f : ℕ=>M*involutionSaddlePoissonA u n f*(involutionSaddleZ u n f)^2) M := by
      convert hQ using 1
      · funext f
        unfold involutionSaddleZ involutionSaddlePoissonA
        change M*poissonPMFReal r f*(((f:ℝ)-a)/Real.sqrt a)^2 =
          M*(poissonPMFReal r f*((f:ℝ)-a)^2/a)
        rw [div_pow,hsq]
        ring
      · change M=M*(a/a)
        rw [div_self ha0.ne',mul_one]
    unfold involutionSaddleStandardMoment
    calc
      _ ≤ ∑ f∈range (n+1),M*involutionSaddlePoissonA u n f*(involutionSaddleZ u n f)^2 :=
        sum_le_sum (fun f _=>mul_le_mul_of_nonneg_right (hn f) (sq_nonneg _))
      _ ≤ ∑' f : ℕ,M*involutionSaddlePoissonA u n f*(involutionSaddleZ u n f)^2 :=
        hsum.summable.sum_le_tsum _ (fun f _=>by
          exact mul_nonneg (mul_nonneg hM.le (involutionSaddleA_nonneg u n f)) (sq_nonneg _))
      _ = M := hsum.tsum_eq
  · have hP := (poissonCenteredFourth_hasSum r).div_const (a^2)
    have hQ := hP.mul_left M
    have hsum : HasSum (fun f : ℕ=>M*involutionSaddlePoissonA u n f*(involutionSaddleZ u n f)^4)
        (M*(3+1/a)) := by
      convert hQ using 1
      · funext f
        unfold involutionSaddleZ involutionSaddlePoissonA
        change M*poissonPMFReal r f*(((f:ℝ)-a)/Real.sqrt a)^4 =
          M*(poissonPMFReal r f*((f:ℝ)-a)^4/a^2)
        rw [div_pow,h4]
        ring
      · change M*(3+1/a)=M*((3*a^2+a)/a^2)
        field_simp [ha0.ne']
    unfold involutionSaddleStandardMoment
    calc
      _ ≤ ∑ f∈range (n+1),M*involutionSaddlePoissonA u n f*(involutionSaddleZ u n f)^4 :=
        sum_le_sum (fun f _=>mul_le_mul_of_nonneg_right (hn f) (by positivity))
      _ ≤ M*(3+1/a) := by rw [←hsum.tsum_eq]; exact hsum.summable.sum_le_tsum _ (fun f _=>by
        exact mul_nonneg (mul_nonneg hM.le (involutionSaddleA_nonneg u n f)) (by positivity))
      _ ≤ 4*M := by
        have hle : 1/a≤1:=(div_le_iff₀ ha0).mpr (by linarith)
        nlinarith

end
end MathLibrary.AnalyticCombinatorics
