import MathLibrary.ApproximationTheory.IndependentNoiseMoments
import MathLibrary.ApproximationTheory.MinimalLayerNoiseConvolution
import MathLibrary.ApproximationTheory.MinimalLayerCoefficientDecay

namespace MathLibrary.ApproximationTheory.IndependentNoiseVarianceConvolution
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SparseMergedNoiseGain
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientDecay
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.MinimalLayerNoiseConvolution
open MathLibrary.ApproximationTheory.IndependentNoiseMoments
open MeasureTheory ProbabilityTheory Set Function
open scoped BigOperators Classical ProbabilityTheory
noncomputable section

theorem x_count_renorm (d q:ℕ):(pCount d q:ℝ)=(2:ℝ)^q*pB d q:=by
  unfold pB
  rw [←mul_assoc,←mul_pow]
  norm_num

theorem x_layer_weight {d q L:ℕ}(hq:q≤L){x:Fin d→ℝ}(hx:x∈pLayerGrid d q):
    bWeight L x=(1/2:ℝ)^q*kCoeff d (L-q):=by
  obtain ⟨j,hj,hxj⟩:=(p_layer_mem x).mp hx
  rw [k_actual_weight hxj (hj.le.trans hq),hj]

theorem x_layer_square {d q L:ℕ}(hq:q≤L){x:Fin d→ℝ}(hx:x∈pLayerGrid d q):
    (bWeight L x)^2=((1/2:ℝ)^q)^2*(kCoeff d (L-q))^2:=by
  rw [x_layer_weight hq hx,mul_pow]

theorem x_layer_square_sum {d q L:ℕ}(hq:q≤L):
    ∑ x∈pLayerGrid d q,(bWeight L x)^2=(1/2:ℝ)^q*pB d q*(kCoeff d (L-q))^2:=by
  calc
    _=∑ _∈pLayerGrid d q,((1/2:ℝ)^q)^2*(kCoeff d (L-q))^2:=
      Finset.sum_congr rfl (fun _ hx=>x_layer_square hq hx)
    _=_:=by
      rw [Finset.sum_const,nsmul_eq_mul,pB,pCount]
      ring

theorem x_S_convolution (d L:ℕ):
    wS d L=∑ q∈Finset.range (L+1),(1/2:ℝ)^q*pB d q*(kCoeff d (L-q))^2:=by
  unfold wS
  rw [s_layer_union,Finset.sum_biUnion (fun _ _ _ _ h=>p_layers_disjoint h)]
  exact Finset.sum_congr rfl (fun q hq=>x_layer_square_sum (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)))

theorem x_S_reverse_unscaled (d L:ℕ):
    wS d L=∑ t∈Finset.range (L+1),(1/2:ℝ)^(L-t)*pB d (L-t)*(kCoeff d t)^2:=by
  rw [x_S_convolution]
  refine Finset.sum_bij' (fun q _=>L-q) (fun t _=>L-t) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_range] at hq ⊢
    change L-q<L+1
    omega
  · intro t ht
    rw [Finset.mem_range] at ht ⊢
    change L-t<L+1
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    change L-(L-q)=q
    omega
  · intro t ht
    rw [Finset.mem_range] at ht
    change L-(L-t)=t
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    rw [show L-(L-q)=q by omega]

theorem x_S_reverse (d L:ℕ):
    wS d L=(1/2:ℝ)^L*∑ t∈Finset.range (L+1),(2:ℝ)^t*pB d (L-t)*(kCoeff d t)^2:=by
  rw [x_S_reverse_unscaled,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [n_half_shift (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
  ring

theorem x_scaled_S (d L:ℕ):
    (2:ℝ)^L*wS d L=∑ t∈Finset.range (L+1),(2:ℝ)^t*pB d (L-t)*(kCoeff d t)^2:=by
  rw [x_S_reverse,←mul_assoc,←mul_pow]
  norm_num

/-- Math Workspace anchor: h-a0a393001f47fefb
真实公共网格合并权重平方和wS_{d,L}，真实总最小层q节点数m=2^q b，逐实际节点平方2^(−2q)c²，分层求和为Σ2^(−q)b_{d,q}c²_{d,L−q}，反向指标双射后准确2^(−L)Σ2^t b_{d,L−t}c²_{d,t}，scaled恒等式。 -/
theorem x_convolution_complete (d L:ℕ):
    wS d L=(∑ x∈rGrid d L,(bWeight L x)^2) ∧
    (∀ q:ℕ,(pCount d q:ℝ)=(2:ℝ)^q*pB d q) ∧
    (∀ q≤L,∀ x∈pLayerGrid d q,bWeight L x=(1/2:ℝ)^q*kCoeff d (L-q)) ∧
    (∀ q≤L,∀ x∈pLayerGrid d q,(bWeight L x)^2=((1/2:ℝ)^q)^2*(kCoeff d (L-q))^2) ∧
    wS d L=(∑ q∈Finset.range (L+1),(1/2:ℝ)^q*pB d q*(kCoeff d (L-q))^2) ∧
    wS d L=((1/2:ℝ)^L*∑ t∈Finset.range (L+1),(2:ℝ)^t*pB d (L-t)*(kCoeff d t)^2):=
  ⟨rfl,x_count_renorm d,fun _ hq _ hx=>x_layer_weight hq hx,fun _ hq _ hx=>x_layer_square hq hx,
    x_S_convolution d L,x_S_reverse d L⟩

/-- Math Workspace anchor: h-051d54c4f546e4bf
完整配答1：真实共同节点一份实中心独立L²噪声、原规则与实际误差恒等式、实际概率均值与方差总和，等方差σ²wS，不等方差上界，依真实分层计数与逐点权重平方推出两个有限平方卷积。 -/
theorem x_ex1 {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {d L:ℕ}(f:(Fin d→ℝ)→ℝ)(ξ:(Fin d→ℝ)→Ω→ℝ)(σ:ℝ)
    (hLp:∀ x∈rGrid d L,MemLp (ξ x) 2 μ)
    (hc:∀ x∈rGrid d L,(∫ ω,ξ x ω ∂μ)=0)
    (hind:∀ x∈rGrid d L,∀ y∈rGrid d L,x≠y→IndepFun (ξ x) (ξ y) μ):
    (∀ ω,wObserved L f ξ ω=wRule L f+wError L ξ ω) ∧
    (wRule L f:ℂ)=oA L (fun x=>(f x:ℂ)) ∧
    (∫ ω,wError L ξ ω ∂μ)=0 ∧
    (∫ ω,wObserved L f ξ ω ∂μ)=wRule L f ∧
    variance (wError L ξ) μ=(∑ x∈rGrid d L,(bWeight L x)^2*variance (ξ x) μ) ∧
    variance (wObserved L f ξ) μ=(∑ x∈rGrid d L,(bWeight L x)^2*variance (ξ x) μ) ∧
    ((∀ x∈rGrid d L,variance (ξ x) μ=σ^2)→ variance (wObserved L f ξ) μ=σ^2*wS d L) ∧
    ((∀ x∈rGrid d L,variance (ξ x) μ≤σ^2)→ variance (wObserved L f ξ) μ≤σ^2*wS d L) ∧
    (∀ q:ℕ,(pCount d q:ℝ)=(2:ℝ)^q*pB d q) ∧
    (∀ q≤L,∀ x∈pLayerGrid d q,(bWeight L x)^2=((1/2:ℝ)^q)^2*(kCoeff d (L-q))^2) ∧
    wS d L=(∑ q∈Finset.range (L+1),(1/2:ℝ)^q*pB d q*(kCoeff d (L-q))^2) ∧
    wS d L=((1/2:ℝ)^L*∑ t∈Finset.range (L+1),(2:ℝ)^t*pB d (L-t)*(kCoeff d t)^2):=by
  have hcov:=w_cov_of_indep hLp hind
  exact ⟨w_observation_identity L f ξ,w_rule_actual L f,w_error_mean hLp hc,w_observed_mean f hLp hc,
    w_error_variance hLp hcov,w_observed_variance f hLp hcov,w_variance_equal f σ hLp hcov,
    w_variance_bound f σ hLp hcov,x_count_renorm d,fun _ hq _ hx=>x_layer_square hq hx,
    x_S_convolution d L,x_S_reverse d L⟩

end
end MathLibrary.ApproximationTheory.IndependentNoiseVarianceConvolution
