import MathLibrary.AnalyticCombinatorics.InvolutionPositiveWeightAsymptotic
import MathLibrary.AnalyticCombinatorics.InvolutionWeightDerivativeExercise
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace MathLibrary.AnalyticCombinatorics
open Finset Set Filter Asymptotics ProbabilityTheory
open scoped Classical NNReal ENNReal Topology
noncomputable section

/-- Math Workspace anchor: h-d3615c05eb9186a2 -/
def involutionTwoWeightRatio (n : ℕ) : ℝ := involutionZreal n 2/involutionZreal n 1

/-- Math Workspace anchor: h-d3615c05eb9186a2 -/
def involutionTwoWeightMain (n : ℕ) : ℝ := Real.exp (Real.sqrt (n:ℝ)-3/4)

/-- Math Workspace anchor: h-d3615c05eb9186a2 -/
theorem involutionZreal_pos (n : ℕ) (u : ℝ) (hu : 0< u) : 0< involutionZreal n u := by
  rw [←involutionWeightSum_fin]
  exact involutionWeightSum_pos _ _ hu

/-- Math Workspace anchor: h-d3615c05eb9186a2 -/
theorem involutionTwoWeightMain_exact (n : ℕ) (hn : 0< n) :
    involutionPositiveSimpleMain 2 n/involutionPositiveSimpleMain 1 n=involutionTwoWeightMain n := by
  let c:ℝ:=(1/Real.sqrt 2)*(n:ℝ)^((n:ℝ)/2)
  have hnR : 0<(n:ℝ):=by exact_mod_cast hn
  have hc : 0< c:=by unfold c; positivity
  unfold involutionPositiveSimpleMain involutionTwoWeightMain
  change c*Real.exp (-(n:ℝ)/2+2*Real.sqrt (n:ℝ)-2^2/4)/
    (c*Real.exp (-(n:ℝ)/2+1*Real.sqrt (n:ℝ)-1^2/4))=_
  rw [mul_div_mul_left _ _ hc.ne',←Real.exp_sub]
  congr 1
  ring

/-- Math Workspace anchor: h-d3615c05eb9186a2 -/
theorem involutionPositiveSimple_ratio_limit (u : ℝ≥0) (hu : 0< u) :
    Tendsto (fun n=>involutionZreal n u/involutionPositiveSimpleMain u n) atTop (𝓝 1) := by
  apply (isEquivalent_iff_tendsto_one _).1 (involutionPositiveWeight_asymptotic u hu)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  exact (involutionPositiveSimpleMain_pos u n (by omega)).ne'

/-- The actual weight ratio has the stated precise exponential
equivalent, preserving the difference -3/4 of constant terms. Math Workspace anchor: h-d3615c05eb9186a2 -/
theorem involutionTwoWeight_ratio_limit :
    Tendsto (fun n=>involutionTwoWeightRatio n/involutionTwoWeightMain n) atTop (𝓝 1) := by
  have h:=(involutionPositiveSimple_ratio_limit 2 (by norm_num)).div
    (involutionPositiveSimple_ratio_limit 1 (by norm_num)) (by norm_num : (1:ℝ)≠0)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have h1 := (involutionPositiveSimpleMain_pos 1 n (by omega)).ne'
  have h2 := (involutionPositiveSimpleMain_pos 2 n (by omega)).ne'
  have hz := (involutionZreal_pos n 1 (by norm_num)).ne'
  change (involutionZreal n 2/involutionPositiveSimpleMain 2 n)/
    (involutionZreal n 1/involutionPositiveSimpleMain 1 n)=involutionTwoWeightRatio n/involutionTwoWeightMain n
  rw [←involutionTwoWeightMain_exact n (by omega),involutionTwoWeightRatio]
  field_simp [h1,h2,hz]

/-- Math Workspace anchor: h-d3615c05eb9186a2 -/
theorem involutionTwoWeight_asymptotic : involutionTwoWeightRatio ~[atTop] involutionTwoWeightMain :=
  isEquivalent_of_tendsto_one involutionTwoWeight_ratio_limit

/-- Summing the exact actual fixed-count law is equivalent to summing
the same function over all individual weighted involution samples. Math Workspace anchor: h-d3615c05eb9186a2 -/
theorem involutionFixedCount_expectation_sum (n : ℕ) (u : ℝ) (g : ℕ→ℝ) :
    involutionExpectation n u (fun σ=>g (cycleProfile σ.val 1))=
      ∑ f∈range (n+1),involutionFixedCountMass n f u*g f := by
  let T:=WeightedInvolution (Fin n)
  let k:=fun σ : T=>cycleProfile σ.val 1
  have hmem (σ : T) : k σ∈range (n+1):=by
    have h:=involution_fixed_pair_balance n σ.val σ.prop
    exact mem_range.mpr (by unfold k; omega)
  unfold involutionExpectation
  change (∑ σ : T,involutionWeight u σ*g (k σ))/involutionWeightSum (Fin n) u=_
  rw [←sum_fiberwise_of_maps_to (g:=k) (s:=(univ : Finset T)) (t:=range (n+1))
    (fun σ _=>hmem σ) (fun σ=>involutionWeight u σ*g (k σ)),sum_div]
  apply sum_congr rfl
  intro f hf
  let S:Finset T:=univ.filter (fun σ=>k σ=f)
  change (∑ σ∈S,involutionWeight u σ*g (k σ))/involutionWeightSum (Fin n) u=_
  have he : (∑ σ∈S,involutionWeight u σ*g (k σ))=(∑ σ∈S,involutionWeight u σ)*g f:=by
    rw [sum_mul]
    apply sum_congr rfl
    intro σ hσ
    rw [(mem_filter.mp hσ).2]
  have hs : (∑ σ∈S,involutionWeight u σ)=
      involutionEventWeight u (fun σ : T=>k σ=f) :=by
    unfold involutionEventWeight
    rw [Finset.sum_subtype (p:=fun σ : T=>k σ=f) (s:=S) (by intro σ; simp [S])]
  rw [he,hs]
  unfold involutionFixedCountMass involutionProbability
  change involutionEventWeight u (fun σ : T=>k σ=f)*g f/involutionWeightSum (Fin n) u=
    involutionEventWeight u (fun σ : T=>k σ=f)/involutionWeightSum (Fin n) u*g f
  ring

/-- Math Workspace anchor: h-d3615c05eb9186a2 -/
theorem involutionSaddleActualMean_eq_expectation (u : ℝ≥0) (n : ℕ) :
    involutionSaddleActualMean u n=involutionFixedMean n u := by
  unfold involutionFixedMean involutionFixedRV involutionSaddleActualMean
  exact (involutionFixedCount_expectation_sum n (u:ℝ) (fun f=>(f:ℝ))).symm

/-- Uniformly selecting an actual involution: its genuine expectation
of 2^F is exactly Z_n(2)/Z_n(1). Math Workspace anchor: h-d3615c05eb9186a2 -/
theorem involutionTwoWeight_expectation (n : ℕ) :
    involutionTwoWeightRatio n=
      involutionExpectation n 1 (fun σ=>(2:ℝ)^(involutionFixedRV n σ)) := by
  unfold involutionTwoWeightRatio involutionExpectation
  rw [←involutionWeightSum_fin n 2,←involutionWeightSum_fin n 1]
  congr 1
  unfold involutionWeightSum
  apply sum_congr rfl
  intro σ hσ
  unfold involutionWeight involutionFixedRV
  change (2:ℝ)^Fintype.card (Function.fixedPoints σ.val)=1^Fintype.card (Function.fixedPoints σ.val)*(2:ℝ)^((cycleProfile σ.val 1:ℕ):ℝ)
  rw [one_pow,one_mul,cycleProfile_fixedPoints,Real.rpow_natCast]

/-- Exact finite uniform weights, normalized by their actual count. Math Workspace anchor: h-d3615c05eb9186a2 -/
theorem involutionUniform_expectation_sum (n : ℕ) (g : WeightedInvolution (Fin n)→ℝ) :
    involutionExpectation n 1 g=
      ∑ σ : WeightedInvolution (Fin n), (1/involutionWeightSum (Fin n) 1)*g σ := by
  unfold involutionExpectation involutionWeight
  simp only [one_pow,one_mul,←mul_sum]
  ring

/-- Strict Jensen for the actual uniform finite weighted involution
space. The identity sample and a one-transposition sample give
strictly distinct fixed counts for every n≥2. Math Workspace anchor: h-d3615c05eb9186a2 -/
theorem involutionTwoWeight_strictJensen (n : ℕ) (hn : 2≤ n) :
    (2:ℝ)^(involutionFixedMean n 1)< involutionTwoWeightRatio n := by
  let T:=WeightedInvolution (Fin n)
  let c:=involutionWeightSum (Fin n) 1
  let w:=fun _ : T=>1/c
  let p:=fun σ : T=>Real.log 2*involutionFixedRV n σ
  have hc : 0< c:=involutionWeightSum_pos _ _ (by norm_num)
  have hW0 (i : T) (hi : i∈(univ : Finset T)) : 0< w i:=by unfold w; positivity
  have hC : (Fintype.card T:ℝ)=c := by unfold c involutionWeightSum involutionWeight; simp [T]
  have hW1 : ∑ i : T,w i=1 :=by
    unfold w
    rw [sum_const,nsmul_eq_mul,card_univ,hC]
    field_simp [hc.ne']
  have hex : ∃ s∈(univ : Finset T),∃ t∈(univ : Finset T),p s≠p t:=by
    rcases involutionFixedRV_distinct_samples n hn with ⟨s,t,hs,ht⟩
    refine ⟨s,mem_univ _,t,mem_univ _,?_⟩
    have hne : involutionFixedRV n s≠involutionFixedRV n t :=by
      rw [hs,ht]
      exact_mod_cast (show n≠n-2 by omega)
    exact fun he=>hne (mul_left_cancel₀ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne' he)
  have hJ:=strictConvexOn_exp.map_sum_lt (w:=w) (p:=p) (t:=(univ : Finset T))
    hW0 hW1 (fun _ _=>mem_univ _) hex
  simp only [smul_eq_mul] at hJ
  have hEq (g : T→ℝ) : ∑ σ : T,w σ*g σ=involutionExpectation n 1 g :=
    (involutionUniform_expectation_sum n g).symm
  rw [hEq,hEq] at hJ
  have hP : involutionExpectation n 1 p=Real.log 2*involutionFixedMean n 1 :=
    involutionExpectation_scale n 1 (Real.log 2) (involutionFixedRV n)
  rw [hP] at hJ
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),involutionTwoWeight_expectation]
  have he : (fun σ : T=>Real.exp (p σ))=(fun σ : T=>(2:ℝ)^(involutionFixedRV n σ)) :=by
    funext σ
    exact (Real.rpow_def_of_pos (by norm_num) _).symm
  simpa only [he] using hJ

/-- The exact actual uniform mean has asymptotic growth sqrt(n),
using the previously independently proved standardized first moment. Math Workspace anchor: h-d3615c05eb9186a2 -/
theorem involutionUniformMean_ratio :
    Tendsto (fun n : ℕ=>involutionFixedMean n 1/Real.sqrt (n:ℝ)) atTop (𝓝 1) := by
  have ha : Tendsto (fun n : ℕ=>(involutionSaddleAlpha 1 n:ℝ)/Real.sqrt (n:ℝ)) atTop (𝓝 1) :=by
    simpa only [involutionSaddleAlpha,NNReal.coe_mul,NNReal.coe_one,one_mul] using involutionSaddleRadius_ratio 1
  have hv := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hi := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hv)
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp ha
  rw [Real.sqrt_one] at hs
  have hscale : Tendsto (fun n : ℕ=>involutionSaddleDeviation 1 n/Real.sqrt (n:ℝ)) atTop (𝓝 0) :=by
    have h:=hs.mul hi
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    let v:=Real.sqrt (n:ℝ)
    have hv : 0< v:=by unfold v; positivity
    have hvs : Real.sqrt v≠0:=by positivity
    change Real.sqrt ((involutionSaddleAlpha 1 n:ℝ)/v)*(Real.sqrt v)⁻¹=
      Real.sqrt (involutionSaddleAlpha 1 n:ℝ)/v
    rw [Real.sqrt_div (by positivity : 0≤(involutionSaddleAlpha 1 n:ℝ))]
    field_simp [hv.ne',hvs]
    rw [Real.sq_sqrt hv.le]
  have hmean:=(involutionSaddle_meanVariance 1 (by norm_num)).1
  have h := (hmean.mul hscale).add ha
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  let a:ℝ:=involutionSaddleAlpha 1 n
  let v:=Real.sqrt (n:ℝ)
  let d:=involutionSaddleDeviation 1 n
  let m:=involutionSaddleActualMean 1 n
  have hv : 0< v:=by unfold v; positivity
  have hd : 0< d:=involutionSaddleDeviation_pos 1 (by norm_num) n (by omega)
  change (m-a)/d*(d/v)+a/v=involutionFixedMean n 1/v
  have hm : m=involutionFixedMean n 1:=involutionSaddleActualMean_eq_expectation 1 n
  rw [←hm]
  field_simp [hv.ne',hd.ne']
  ring

/-- Even the logarithmic first-order growth of the actual expectation
differs from exp(log 2 times its mean). Math Workspace anchor: h-d3615c05eb9186a2 -/
theorem involutionTwoWeight_log_growth :
    Tendsto (fun n : ℕ=>Real.log (involutionTwoWeightRatio n)/Real.sqrt (n:ℝ)) atTop (𝓝 1) := by
  have hv := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hi:=tendsto_inv_atTop_zero.comp hv
  have hl := (Real.continuousAt_log (x:=(1:ℝ)) (by norm_num)).tendsto.comp involutionTwoWeight_ratio_limit
  rw [Real.log_one] at hl
  have h := ((hl.mul hi).sub (hi.const_mul (3/4:ℝ))).const_add 1
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  let v:=Real.sqrt (n:ℝ)
  have hv : 0< v:=by unfold v; positivity
  have hpos : 0< involutionTwoWeightRatio n:=div_pos (involutionZreal_pos n 2 (by norm_num))
    (involutionZreal_pos n 1 (by norm_num))
  change 1+(Real.log (involutionTwoWeightRatio n/involutionTwoWeightMain n)*v⁻¹-(3/4)*v⁻¹)=
    Real.log (involutionTwoWeightRatio n)/v
  rw [involutionTwoWeightMain,Real.log_div hpos.ne' (Real.exp_ne_zero _),Real.log_exp]
  change 1+((Real.log (involutionTwoWeightRatio n)-(v-3/4))*v⁻¹-(3/4)*v⁻¹)=_
  field_simp [hv.ne']
  ring

/-- Math Workspace anchor: h-d3615c05eb9186a2 -/
theorem involutionTwoMean_log_growth :
    Tendsto (fun n : ℕ=>Real.log ((2:ℝ)^(involutionFixedMean n 1))/Real.sqrt (n:ℝ))
      atTop (𝓝 (Real.log 2)) := by
  have h:=involutionUniformMean_ratio.const_mul (Real.log 2)
  rw [mul_one] at h
  apply h.congr'
  exact Eventually.of_forall (fun n=>by
    change Real.log 2*(involutionFixedMean n 1/Real.sqrt (n:ℝ))=Real.log ((2:ℝ)^(involutionFixedMean n 1))/Real.sqrt (n:ℝ)
    rw [Real.log_rpow (by norm_num : (0:ℝ)<2),mul_div_assoc]; ring)

/-- Math Workspace anchor: h-d3615c05eb9186a2 -/
theorem involutionTwo_log_growth_distinct : Real.log 2<1 := by
  have h:=Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)
  linarith

end
end MathLibrary.AnalyticCombinatorics
