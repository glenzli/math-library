import MathLibrary.OpticalCoherence.CountableBernoulliBennett
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
def bernoulliCenteredFactor (l u:ℝ) : ℂ :=
  Complex.exp ((-(u*l):ℝ)*Complex.I)*bernoulliCharFactor l u

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
def bernoulliGaussianFactor (l u:ℝ) : ℂ :=
  (Real.exp (-(u^2*l*(1-l))/2):ℂ)

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
def complexTaylorTwo (z:ℂ) : ℂ := 1+z+z^2/2

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem complex_exp_taylor_two_bound (z:ℂ) (hz:‖z‖≤1) :
    ‖Complex.exp z-complexTaylorTwo z‖≤‖z‖^3 := by
  have h:=Complex.exp_bound hz (n:=3) (by decide)
  have he:(∑ m∈Finset.range 3,z^m/(m.factorial:ℂ))=complexTaylorTwo z:=by
    norm_num [Finset.sum_range_succ,complexTaylorTwo]
  rw [he] at h
  norm_num at h
  exact h.trans (by simpa using mul_le_mul_of_nonneg_left (show (2:ℝ)/9≤1 by norm_num) (pow_nonneg (norm_nonneg z) 3))

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_centered_factor_convex (l u:ℝ) :
    bernoulliCenteredFactor l u=
      ((1-l:ℝ):ℂ)*Complex.exp ((-(u*l):ℝ)*Complex.I)+
      (l:ℂ)*Complex.exp ((u*(1-l):ℝ)*Complex.I) := by
  unfold bernoulliCenteredFactor bernoulliCharFactor
  have he:Complex.exp ((u*(1-l):ℝ)*Complex.I)=
      Complex.exp ((-(u*l):ℝ)*Complex.I)*Complex.exp ((u:ℂ)*Complex.I):=by
    rw [←Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  rw [he]
  push_cast
  ring_nf

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_centered_factor_norm_le_one (l u:ℝ) (hl:0≤l) (hu:l≤1) :
    ‖bernoulliCenteredFactor l u‖≤1 := by
  unfold bernoulliCenteredFactor
  rw [norm_mul,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,
    zero_mul,sub_self,Real.exp_zero,one_mul]
  apply (bernoulli_char_factor_bound l u).trans
  have hnon:0≤l*(1-l)*(Real.sin (u/2))^2:=mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hu)) (sq_nonneg _)
  have he:Real.exp (-2*l*(1-l)*(Real.sin (u/2))^2)≤Real.exp 0:=Real.exp_le_exp.mpr (by nlinarith)
  simpa using he

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_gaussian_factor_norm_le_one (l u:ℝ) (hl:0≤l) (hu:l≤1) :
    ‖bernoulliGaussianFactor l u‖≤1 := by
  unfold bernoulliGaussianFactor
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_nonneg _)]
  have he:Real.exp (-(u^2*l*(1-l))/2)≤Real.exp 0:=Real.exp_le_exp.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (mul_nonneg (sq_nonneg u) hl)
      (sub_nonneg.mpr hu))) (by norm_num))
  simpa using he

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_centered_poly_identity (l u:ℝ) :
    ((1-l:ℝ):ℂ)*complexTaylorTwo ((-(u*l):ℝ)*Complex.I)+
      (l:ℂ)*complexTaylorTwo ((u*(1-l):ℝ)*Complex.I)=
        ((1-u^2*l*(1-l)/2:ℝ):ℂ) := by
  apply Complex.ext <;>
    simp [complexTaylorTwo,pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im] <;> ring_nf

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_centered_factor_quadratic_error (l u:ℝ) (hl:0≤l) (hu:l≤1)
    (hb:|u|≤1) :
    ‖bernoulliCenteredFactor l u-((1-u^2*l*(1-l)/2:ℝ):ℂ)‖≤|u|^3*(l*(1-l)) := by
  let A:ℂ:=((-(u*l):ℝ):ℂ)*Complex.I
  let B:ℂ:=((u*(1-l):ℝ):ℂ)*Complex.I
  have hA:‖A‖=|u| *l:=by
    unfold A
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_mul,abs_of_nonneg hl]
  have hB:‖B‖=|u| *(1-l):=by
    unfold B
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
  have ha:‖A‖≤1:=by rw [hA];exact (mul_le_mul_of_nonneg_right hb hl).trans (by linarith)
  have hb':‖B‖≤1:=by rw [hB];exact (mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hu)).trans (by linarith)
  have hpoly:=bernoulli_centered_poly_identity l u
  have hconv:=bernoulli_centered_factor_convex l u
  change ((1-l:ℝ):ℂ)*complexTaylorTwo A+(l:ℂ)*complexTaylorTwo B=_ at hpoly
  change bernoulliCenteredFactor l u=((1-l:ℝ):ℂ)*Complex.exp A+(l:ℂ)*Complex.exp B at hconv
  rw [hconv,←hpoly]
  have he:((1-l:ℝ):ℂ)*Complex.exp A+(l:ℂ)*Complex.exp B-
      (((1-l:ℝ):ℂ)*complexTaylorTwo A+(l:ℂ)*complexTaylorTwo B)=
      ((1-l:ℝ):ℂ)*(Complex.exp A-complexTaylorTwo A)+(l:ℂ)*(Complex.exp B-complexTaylorTwo B):=by ring_nf
  rw [he]
  calc
    _≤‖((1-l:ℝ):ℂ)*(Complex.exp A-complexTaylorTwo A)‖+
        ‖(l:ℂ)*(Complex.exp B-complexTaylorTwo B)‖:=norm_add_le _ _
    _≤(1-l)*‖A‖^3+l*‖B‖^3:=by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hu),Real.norm_of_nonneg hl]
      exact add_le_add (mul_le_mul_of_nonneg_left (complex_exp_taylor_two_bound A ha) (sub_nonneg.mpr hu))
        (mul_le_mul_of_nonneg_left (complex_exp_taylor_two_bound B hb') hl)
    _=|u|^3*(l*(1-l))*(l^2+(1-l)^2):=by rw [hA,hB];ring_nf
    _≤_:=by
      have hc:l^2+(1-l)^2≤1:=by nlinarith [mul_nonneg hl (sub_nonneg.mpr hu)]
      simpa using mul_le_mul_of_nonneg_left hc (mul_nonneg (pow_nonneg (abs_nonneg u) 3) (mul_nonneg hl (sub_nonneg.mpr hu)))

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_gaussian_factor_quadratic_error (l u:ℝ) (hl:0≤l) (hu:l≤1)
    (hb:|u|≤1) :
    ‖bernoulliGaussianFactor l u-((1-u^2*l*(1-l)/2:ℝ):ℂ)‖≤|u|^3*(l*(1-l)) := by
  let v:=l*(1-l)
  have hv:0≤v:=mul_nonneg hl (sub_nonneg.mpr hu)
  have hv1:v≤1:=by dsimp [v];nlinarith [sq_nonneg (l-1/2)]
  have hu2:u^2≤1:=by nlinarith [sq_abs u,pow_le_pow_left₀ (abs_nonneg u) hb 2]
  let a:ℝ:=-(u^2*v)/2
  have ha:‖a‖≤1:=by
    have h1:0≤u^2*v:=mul_nonneg (sq_nonneg _) hv
    have h2:u^2*v≤1:=by exact (mul_le_mul_of_nonneg_right hu2 hv).trans (by simpa using hv1)
    rw [Real.norm_of_nonpos (show a≤0 by dsimp [a];linarith)]
    dsimp [a]
    linarith
  have hc:=Real.norm_exp_sub_one_sub_id_le ha
  have he:‖bernoulliGaussianFactor l u-((1-u^2*l*(1-l)/2:ℝ):ℂ)‖=‖Real.exp a-1-a‖:=by
    unfold bernoulliGaussianFactor
    rw [←Complex.ofReal_sub,Complex.norm_real]
    congr 1
    dsimp [a,v]
    ring_nf
  rw [he]
  apply hc.trans
  rw [Real.norm_of_nonpos (show a≤0 from div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hv)) (by norm_num))]
  have hv2:v^2≤v:=by nlinarith [mul_nonneg hv (sub_nonneg.mpr hv1)]
  have hu4:|u|^4≤|u|^3:=by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_left hb (pow_nonneg (abs_nonneg u) 3)
  have huabs:|u|^4=u^4:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,sq_abs]
  have hx:(-a)^2=|u|^4*v^2/4:=by dsimp [a];rw [huabs];ring_nf
  rw [hx]
  calc
    _≤|u|^4*v^2:=by nlinarith [mul_nonneg (pow_nonneg (abs_nonneg u) 4) (sq_nonneg v)]
    _≤|u|^3*v:=mul_le_mul hu4 hv2 (sq_nonneg _) (pow_nonneg (abs_nonneg u) 3)
    _=_:=rfl

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_centered_factor_gaussian_error (l u:ℝ) (hl:0≤l) (hu:l≤1)
    (hb:|u|≤1) :
    ‖bernoulliCenteredFactor l u-bernoulliGaussianFactor l u‖≤2*|u|^3*(l*(1-l)) := by
  let Q:ℂ:=((1-u^2*l*(1-l)/2:ℝ):ℂ)
  have he:bernoulliCenteredFactor l u-bernoulliGaussianFactor l u=
    (bernoulliCenteredFactor l u-Q)+(Q-bernoulliGaussianFactor l u):=by ring_nf
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_sub_rev Q]
  have ha:=bernoulli_centered_factor_quadratic_error l u hl hu hb
  have hb':=bernoulli_gaussian_factor_quadratic_error l u hl hu hb
  change ‖bernoulliCenteredFactor l u-Q‖≤_ at ha
  change ‖bernoulliGaussianFactor l u-Q‖≤_ at hb'
  linarith

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem complex_product_diff_bound {ι:Type*} (f g:ι→ℂ) (s:Finset ι)
    (hf:∀ i∈s,‖f i‖≤1) (hg:∀ i∈s,‖g i‖≤1) :
    ‖(∏ i∈s,f i)-(∏ i∈s,g i)‖≤∑ i∈s,‖f i-g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s hi ih=>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    have hf':∀ j∈s,‖f j‖≤1:=fun j hj=>hf j (Finset.mem_insert_of_mem hj)
    have hg':∀ j∈s,‖g j‖≤1:=fun j hj=>hg j (Finset.mem_insert_of_mem hj)
    have he:f i*(∏ j∈s,f j)-g i*(∏ j∈s,g j)=
      (f i-g i)*(∏ j∈s,f j)+g i*((∏ j∈s,f j)-(∏ j∈s,g j)):=by ring_nf
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have hp:‖∏ j∈s,f j‖≤1:=by
      rw [Complex.norm_prod]
      exact Finset.prod_le_one (fun _ _=>norm_nonneg _) hf'
    have h1:‖f i-g i‖*‖∏ j∈s,f j‖≤‖f i-g i‖:=by
      simpa using mul_le_mul_of_nonneg_left hp (norm_nonneg (f i-g i))
    have h2:‖g i‖*‖(∏ j∈s,f j)-(∏ j∈s,g j)‖≤∑ j∈s,‖f j-g j‖:=by
      have ha:‖g i‖*‖(∏ j∈s,f j)-(∏ j∈s,g j)‖≤‖(∏ j∈s,f j)-(∏ j∈s,g j)‖:=by
        simpa using mul_le_mul_of_nonneg_right (hg i (Finset.mem_insert_self i s)) (norm_nonneg _)
      exact ha.trans (ih hf' hg')
    exact add_le_add h1 h2

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_centered_partial_product (p:ℕ→ℝ) (J:ℕ) (u:ℝ) :
    (∏ j∈Finset.range J,bernoulliCenteredFactor (p j) u)=
      Complex.exp ((-(u*(∑ j∈Finset.range J,p j)):ℝ)*Complex.I)*
      (∏ j∈Finset.range J,bernoulliCharFactor (p j) u) := by
  unfold bernoulliCenteredFactor
  rw [Finset.prod_mul_distrib,←Complex.exp_sum]
  congr 2
  push_cast
  rw [Finset.mul_sum, ←Finset.sum_neg_distrib, Finset.sum_mul]

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_gaussian_partial_product (p:ℕ→ℝ) (J:ℕ) (u:ℝ) :
    (∏ j∈Finset.range J,bernoulliGaussianFactor (p j) u)=
      (Real.exp (-(u^2*(∑ j∈Finset.range J,bernoulliSpectralVariance p j))/2):ℂ) := by
  unfold bernoulliGaussianFactor
  rw [←Complex.ofReal_prod,←Real.exp_sum]
  congr 2
  rw [Finset.mul_sum, ←Finset.sum_neg_distrib,←Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold bernoulliSpectralVariance
  ring_nf

section Actual
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_centered_factor_product_tendsto (hp:Summable p) (u:ℝ) :
    Tendsto (fun J=>∏ j∈Finset.range J,bernoulliCenteredFactor (p j) u) atTop
      (𝓝 (bernoulliCenteredCharacteristic μ X p u)) := by
  have hc:=bernoulli_partial_pgf_tendsto h hp (Complex.exp ((u:ℂ)*Complex.I))
  simp_rw [bernoulli_partial_pgf h] at hc
  change Tendsto (fun J=>∏ j∈Finset.range J,bernoulliCharFactor (p j) u) atTop _ at hc
  have hcont:Continuous (fun x:ℝ=>Complex.exp ((-(u*x):ℝ)*Complex.I)):=by fun_prop
  have hs:=hcont.continuousAt.tendsto.comp hp.hasSum.tendsto_sum_nat
  have ht:=hs.mul hc
  rw [bernoulli_centered_char_eq_pgf]
  simpa only [Function.comp_def,bernoulli_centered_partial_product] using ht

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_gaussian_factor_product_tendsto (hp:Summable p) (u:ℝ) :
    Tendsto (fun J=>∏ j∈Finset.range J,bernoulliGaussianFactor (p j) u) atTop
      (𝓝 (Real.exp (-(u^2*(∑' j,bernoulliSpectralVariance p j))/2):ℂ)) := by
  have hc:Continuous (fun x:ℝ=>(Real.exp (-(u^2*x)/2):ℂ)):=by fun_prop
  have hs:=hc.continuousAt.tendsto.comp (bernoulli_spectral_variance_summable h hp).hasSum.tendsto_sum_nat
  simpa only [Function.comp_def,bernoulli_gaussian_partial_product] using hs

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_centered_char_gaussian_error (hp:Summable p) (u:ℝ) (hu:|u|≤1) :
    ‖bernoulliCenteredCharacteristic μ X p u-
       (Real.exp (-(u^2*(∑' j,bernoulliSpectralVariance p j))/2):ℂ)‖
      ≤2*|u|^3*(∑' j,bernoulliSpectralVariance p j) := by
  have hc:=bernoulli_centered_factor_product_tendsto h hp u
  have hg:=bernoulli_gaussian_factor_product_tendsto h hp u
  have hs:=((bernoulli_spectral_variance_summable h hp).hasSum.tendsto_sum_nat.const_mul (2*|u|^3))
  apply le_of_tendsto_of_tendsto (hc.sub hg).norm hs
  apply Eventually.of_forall
  intro J
  apply (complex_product_diff_bound (fun j=>bernoulliCenteredFactor (p j) u)
    (fun j=>bernoulliGaussianFactor (p j) u) (Finset.range J)
    (fun j _=>bernoulli_centered_factor_norm_le_one _ _ (h.p_nonneg j) (h.p_le_one j))
    (fun j _=>bernoulli_gaussian_factor_norm_le_one _ _ (h.p_nonneg j) (h.p_le_one j))).trans
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  exact bernoulli_centered_factor_gaussian_error _ _ (h.p_nonneg j) (h.p_le_one j) hu
end Actual

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
def bernoulliNormalizedCount {Ω:Type*} (X:ℕ→Ω→ℝ) (p:ℕ→ℝ) (ω:Ω) : ℝ :=
    bernoulliCenteredCount X p ω / Real.sqrt (∑' j,bernoulliSpectralVariance p j)

section Normalized
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
variable {X:ℕ→Ω→ℝ} {p:ℕ→ℝ} (h:IndependentBernoulliSpectrum μ X p)
include h

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_normalized_count_aemeasurable (hp:Summable p) :
    AEMeasurable (bernoulliNormalizedCount X p) μ := by
  unfold bernoulliNormalizedCount bernoulliCenteredCount
  exact (((measurable_of_countable (fun n:ℕ=>(n:ℝ))).comp_aemeasurable
    (bernoulli_total_nat_aemeasurable h hp)).sub_const _).div_const _

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_normalized_char (hp:Summable p) (t:ℝ) :
    charFun (μ.map (bernoulliNormalizedCount X p)) t=
      bernoulliCenteredCharacteristic μ X p (t/Real.sqrt (∑' j,bernoulliSpectralVariance p j)) := by
  rw [charFun_apply_real,integral_map (bernoulli_normalized_count_aemeasurable h hp) (by fun_prop)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  unfold bernoulliNormalizedCount bernoulliCenteredCount
  push_cast
  ring_nf
end Normalized

section Family
variable {Ω:Type*} [MeasurableSpace Ω] (μ:ℝ→Measure Ω) [∀ c,IsProbabilityMeasure (μ c)]
variable (X:ℝ→ℕ→Ω→ℝ) (p:ℝ→ℕ→ℝ)
variable (h:∀ c,IndependentBernoulliSpectrum (μ c) (X c) (p c)) (hp:∀ c,Summable (p c))
variable (hD:Tendsto (fun c=>∑' j,bernoulliSpectralVariance (p c) j) atTop atTop)

include h hp hD
/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_normalized_char_tendsto (t:ℝ) :
    Tendsto (fun c=>charFun ((μ c).map (bernoulliNormalizedCount (X c) (p c))) t) atTop
      (𝓝 (Real.exp (-(t^2)/2):ℂ)) := by
  let D:ℝ→ℝ:=fun c=>∑' j,bernoulliSpectralVariance (p c) j
  let u:ℝ→ℝ:=fun c=>t/Real.sqrt (D c)
  have hs:Tendsto (fun c=>Real.sqrt (D c)) atTop atTop:=Real.tendsto_sqrt_atTop.comp hD
  have hi:Tendsto (fun c=>(Real.sqrt (D c))⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hs
  have hu:Tendsto u atTop (𝓝 0):=by
    simpa only [u,div_eq_mul_inv,mul_zero] using hi.const_mul t
  have hr:Tendsto (fun c=>2*|t|^3/Real.sqrt (D c)) atTop (𝓝 0):=by
    simpa only [div_eq_mul_inv,mul_zero] using hi.const_mul (2*|t|^3)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ hr
  have hu':Tendsto (fun c=>|u c|) atTop (𝓝 0):=by simpa using hu.abs
  filter_upwards [hu'.eventually_le_const (by norm_num : (0:ℝ)<1),
    hD.eventually_ge_atTop 1] with c huc hc
  change 1≤D c at hc
  have hpos:0<D c:=by linarith
  have hspos:=Real.sqrt_pos.mpr hpos
  have hs2:=Real.sq_sqrt (le_of_lt hpos)
  have hsn:Real.sqrt (D c)≠0:=ne_of_gt hspos
  rw [bernoulli_normalized_char (h c) (hp c)]
  change ‖bernoulliCenteredCharacteristic (μ c) (X c) (p c) (u c)-
    (Real.exp (-(t^2)/2):ℂ)‖≤2*|t|^3/Real.sqrt (D c)
  have he:-(u c)^2*D c/2=-(t^2)/2:=by
    unfold u
    field_simp
    rw [hs2]
  have he':-((u c)^2*(∑' j,bernoulliSpectralVariance (p c) j))/2=-(t^2)/2:=by
    change -((u c)^2*D c)/2=-(t^2)/2
    rw [neg_mul] at he
    exact he
  have hbound:=bernoulli_centered_char_gaussian_error (h c) (hp c) (u c) huc
  rw [he'] at hbound
  apply hbound.trans_eq
  change 2*|u c|^3*D c=2*|t|^3/Real.sqrt (D c)
  unfold u
  rw [abs_div,abs_of_pos hspos]
  field_simp
  linear_combination -|t|^3*hs2

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem bernoulli_spectral_count_clt :
    TendstoInDistribution (fun c=>bernoulliNormalizedCount (X c) (p c)) atTop
       (id:ℝ→ℝ) μ (gaussianReal 0 1) := by
  refine ⟨fun c=>bernoulli_normalized_count_aemeasurable (h c) (hp c), measurable_id.aemeasurable, ?_⟩
  rw [Filter.tendsto_iff_seq_tendsto]
  intro seq hseq
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have ht:= (bernoulli_normalized_char_tendsto μ X p h hp hD t).comp hseq
  have he:charFun (gaussianReal 0 1) t=(Real.exp (-(t^2)/2):ℂ):=by
    rw [charFun_gaussianReal,Complex.ofReal_exp]
    congr 1
    push_cast
    norm_num
    ring_nf
  simpa only [Function.comp_apply, ProbabilityMeasure.coe_mk, Measure.map_id, he] using ht
end Family

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem sinc_variance_asymptotic_consequences (D:ℝ→ℝ) (C:ℝ)
    (hb:∀ᶠ c:ℝ in atTop,|D c-(Real.pi⁻¹)^2*Real.log (2*c)|≤C) :
      Tendsto D atTop atTop ∧
      Tendsto (fun c=>Real.sqrt (D c)/(Real.pi⁻¹*Real.sqrt (Real.log (2*c)))) atTop (𝓝 1) := by
  let g:ℝ→ℝ:=fun c=>(Real.pi⁻¹)^2*Real.log (2*c)
  have hg:Tendsto g atTop atTop:=by
    apply (tendsto_const_mul_atTop_of_pos (show 0<(Real.pi⁻¹)^2 by positivity)).mpr
    exact Real.tendsto_log_atTop.comp ((tendsto_const_mul_atTop_of_pos (show (0:ℝ)<2 by norm_num)).mpr tendsto_id)
  have hD:Tendsto D atTop atTop:=by
    rw [tendsto_atTop]
    intro b
    filter_upwards [hb,hg.eventually_ge_atTop (b+C)] with c hbc hgc
    change |D c-g c|≤C at hbc
    have hbb: -C≤D c-g c:=(abs_le.mp hbc).1
    linarith
  refine ⟨hD,?_⟩
  have hi:Tendsto (fun c=>(g c)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp hg
  have hC:Tendsto (fun c=>C*(g c)⁻¹) atTop (𝓝 0):=by simpa only [mul_zero] using hi.const_mul C
  have hratio:Tendsto (fun c=>D c/g c) atTop (𝓝 1):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ hC
    filter_upwards [hb,hg.eventually_ge_atTop 1] with c hbc hc
    have hgc:0<g c:=by linarith
    rw [Real.norm_eq_abs,show D c/g c-1=(D c-g c)/g c by field_simp]
    rw [abs_div,abs_of_pos hgc,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hbc (inv_nonneg.mpr (le_of_lt hgc))
  have hs:=Real.continuous_sqrt.continuousAt.tendsto.comp hratio
  rw [Real.sqrt_one] at hs
  apply hs.congr'
  filter_upwards [hg.eventually_ge_atTop 1,hD.eventually_ge_atTop 1] with c hgc hdc
  change Real.sqrt (D c/g c)=_
  rw [Real.sqrt_div (show 0≤D c by linarith)]
  unfold g
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (inv_nonneg.mpr Real.pi_pos.le)]

/-- Math Workspace anchor: h-a39bc3efd1577d46。实际可数非同分布 Bernoulli 谱计数 Gaussian 中心极限定理。 -/
theorem sinc_spectral_count_clt_and_scale
    {Ω:Type*} [MeasurableSpace Ω] (μ:ℝ→Measure Ω) [∀ c,IsProbabilityMeasure (μ c)]
    (X:ℝ→ℕ→Ω→ℝ) (p:ℝ→ℕ→ℝ)
    (h:∀ c,IndependentBernoulliSpectrum (μ c) (X c) (p c)) (hp:∀ c,Summable (p c))
    (C:ℝ) (hb:∀ᶠ c:ℝ in atTop,
      |(∑' j,bernoulliSpectralVariance (p c) j)-(Real.pi⁻¹)^2*Real.log (2*c)|≤C) :
    TendstoInDistribution (fun c=>bernoulliNormalizedCount (X c) (p c)) atTop (id:ℝ→ℝ) μ (gaussianReal 0 1) ∧
      Tendsto (fun c=>Real.sqrt (∑' j,bernoulliSpectralVariance (p c) j)/
        (Real.pi⁻¹*Real.sqrt (Real.log (2*c)))) atTop (𝓝 1) := by
  have hs:=sinc_variance_asymptotic_consequences _ C hb
  exact ⟨bernoulli_spectral_count_clt μ X p h hp hs.1,hs.2⟩

end MathLibrary.OpticalCoherence
