import MathLibrary.ApproximationTheory.MinimalLayerNoiseLimit
import Mathlib.Analysis.SpecificLimits.Normed

namespace MathLibrary.ApproximationTheory.MinimalLayerTwoDimensionalNoise
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SparseMergedNoiseGain
open MathLibrary.ApproximationTheory.MinimalLayerWeights
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientDecay
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.MinimalLayerPositiveCoordinates
open MathLibrary.ApproximationTheory.MinimalLayerCountAsymptotic
open MathLibrary.ApproximationTheory.MinimalLayerNoiseConvolution
open MathLibrary.ApproximationTheory.MinimalLayerNoiseBounds
open MathLibrary.ApproximationTheory.MinimalLayerNoiseLimit
open Set Function Filter Asymptotics
open scoped BigOperators Classical Topology
noncomputable section

theorem v_c_series:mCSeries 2=(1-PowerSeries.X)*(gDen⁻¹)^2:=by
  simpa using (m_cseries_rational (d:=2) (by decide))

theorem v_coeff (t:ℕ):kCoeff 2 t=(1-(t:ℝ))*(1/2:ℝ)^t:=by
  cases t with
  | zero=>simp [m_coeff_zero (d:=2) (by decide)]
  | succ n=>
    rw [m_finite_formula (d:=2) (by decide),show min (n+1) (2-1)+1=2 by omega]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,mTerm]
    have h0:n+1-0+2-1=n+2:=by omega
    have h1:n+1-1+2-1=n+1:=by omega
    have h2:n+1-1=n:=by omega
    rw [h0,h1,h2]
    norm_num [Nat.choose_one_right,Nat.cast_add,pow_succ]
    ring

theorem v_coeff_values:kCoeff 2 0=1 ∧ kCoeff 2 1=0 ∧ kCoeff 2 2=-(1/4:ℝ):=by
  norm_num [v_coeff]

theorem v_tail_hasSum:HasSum (fun n:ℕ=>|kCoeff 2 (n+2)|) (1:ℝ):=by
  have hw:HasSum (fun n:ℕ=>(n:ℝ)*(1/2:ℝ)^n) 2:=by
    convert (hasSum_coe_mul_geometric_of_norm_lt_one (r:=(1/2:ℝ)) (by norm_num [Real.norm_eq_abs])) using 1
    norm_num
  have hg:HasSum (fun n:ℕ=>(1/2:ℝ)^n) 2:=by
    convert (hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)) using 1
    norm_num
  have H:= (hw.add hg).mul_left (1/4:ℝ)
  have he:(fun n:ℕ=>(1/4:ℝ)*((n:ℝ)*(1/2:ℝ)^n+(1/2:ℝ)^n))=
      (fun n:ℕ=>|kCoeff 2 (n+2)|):=by
    funext n
    rw [v_coeff,Nat.cast_add,Nat.cast_ofNat,abs_mul,abs_of_nonneg (by positivity:0≤(1/2:ℝ)^(n+2))]
    have h:1-((n:ℝ)+2)≤0:=by linarith [show 0≤(n:ℝ) by positivity]
    rw [abs_of_nonpos h,pow_add]
    norm_num
    ring
  change HasSum (fun n:ℕ=>(1/4:ℝ)*((n:ℝ)*(1/2:ℝ)^n+(1/2:ℝ)^n)) ((1/4:ℝ)*(2+2)) at H
  rw [he] at H
  norm_num at H
  exact H

theorem v_abs_sum:tS 2=2:=by
  unfold tS
  rw [←(n_coeff_abs_summable (d:=2) (by decide)).sum_add_tsum_nat_add 2,
    v_tail_hasSum.tsum_eq]
  norm_num [Finset.sum_range_succ,v_coeff]

theorem v_K_two:rK 2=1/4:=by norm_num [rK]

theorem v_uLimit_two:uLimit 2=1/2:=by norm_num [uLimit,v_K_two,v_abs_sum]

theorem v_T_limit:Tendsto (fun L:ℕ=>sT 2 L/(L:ℝ)) atTop (𝓝 (1/2:ℝ)):=by
  have H:=u_T_limit (d:=2) (by decide)
  rw [v_uLimit_two] at H
  simpa using H

theorem v_T_equiv:(fun L:ℕ=>sT 2 L) ~[atTop] (fun L:ℕ=>(L:ℝ)/2):=by
  have h:=u_T_equiv (d:=2) (by decide)
  rw [show (fun L:ℕ=>uLimit 2*(L:ℝ)^(2-1))=(fun L:ℕ=>(L:ℝ)/2) by
    funext L
    rw [v_uLimit_two,show 2-1=1 by decide,pow_one]
    ring] at h
  exact h

theorem v_B_zero:pB 2 0=1:=q_B_zero 2

theorem v_B_one:pB 2 1=1:=by
  rw [q_B_positive (d:=2) (q:=1) (by decide)]
  norm_num

theorem v_B_two:pB 2 2=5/4:=by
  rw [q_B_positive (d:=2) (q:=2) (by decide)]
  rw [show Finset.Icc 1 (min 2 2)=({1,2}:Finset ℕ) by decide]
  norm_num [Finset.sum_insert]

theorem v_count_zero:pCount 2 0=1:=by
  have h:=v_B_zero
  norm_num [pB] at h
  exact_mod_cast h

theorem v_count_one:pCount 2 1=2:=by
  have h:=v_B_one
  norm_num [pB] at h
  have H:(pCount 2 1:ℝ)=2:=by linarith
  exact_mod_cast H

theorem v_count_two:pCount 2 2=5:=by
  have h:=v_B_two
  norm_num [pB] at h
  have H:(pCount 2 2:ℝ)=5:=by linarith
  exact_mod_cast H

theorem v_signed_layer {q:ℕ}(hq:q≤2){x:Fin 2→ℝ}(hx:x∈pLayerGrid 2 q):
    bWeight 2 x=(1/2:ℝ)^q*kCoeff 2 (2-q):=by
  obtain ⟨j,hj,hxj⟩:=(p_layer_mem x).mp hx
  rw [k_actual_weight hxj (hj.le.trans hq),hj]

theorem v_weight_zero {x:Fin 2→ℝ}(hx:x∈pLayerGrid 2 0):bWeight 2 x=-(1/4:ℝ):=by
  rw [v_signed_layer (by decide:0≤2) hx]
  norm_num [v_coeff]

theorem v_weight_one {x:Fin 2→ℝ}(hx:x∈pLayerGrid 2 1):bWeight 2 x=0:=by
  rw [v_signed_layer (by decide:1≤2) hx]
  norm_num [v_coeff]

theorem v_weight_two {x:Fin 2→ℝ}(hx:x∈pLayerGrid 2 2):bWeight 2 x=1/4:=by
  rw [v_signed_layer (by decide:2≤2) hx]
  norm_num [v_coeff]

theorem v_layer_sum_zero:∑ x∈pLayerGrid 2 0,bWeight 2 x=-(1/4:ℝ):=by
  calc
    _=∑ _∈pLayerGrid 2 0,-(1/4:ℝ):=Finset.sum_congr rfl (fun _ h=>v_weight_zero h)
    _=_:=by rw [Finset.sum_const,nsmul_eq_mul,←pCount,v_count_zero];norm_num

theorem v_layer_sum_one:∑ x∈pLayerGrid 2 1,bWeight 2 x=0:=by
  calc
    _=∑ _∈pLayerGrid 2 1,(0:ℝ):=Finset.sum_congr rfl (fun _ h=>v_weight_one h)
    _=_:=by simp

theorem v_layer_sum_two:∑ x∈pLayerGrid 2 2,bWeight 2 x=5/4:=by
  calc
    _=∑ _∈pLayerGrid 2 2,(1/4:ℝ):=Finset.sum_congr rfl (fun _ h=>v_weight_two h)
    _=_:=by rw [Finset.sum_const,nsmul_eq_mul,←pCount,v_count_two];norm_num

theorem v_T_two:sT 2 2=3/2:=by
  rw [s_T_convolution]
  norm_num [Finset.sum_range_succ,v_B_zero,v_B_one,v_B_two,v_coeff]

theorem v_total_two:∑ x∈rGrid 2 2,bWeight 2 x=1:=by
  rw [s_layer_union,Finset.sum_biUnion (fun _ _ _ _ h=>p_layers_disjoint h)]
  norm_num [Finset.sum_range_succ,v_layer_sum_zero,v_layer_sum_one,v_layer_sum_two]

/-- Math Workspace anchor: h-bbacb62244adeded
真实二维累积系数形式CSeries及任意t c_{2,t}=(1−t)2^(−t)，正层尾绝对和1、总绝对和2、K2=1/4、真实T/L→1/2及渐近等价；L=2真实最小层0/1/2点数1/2/5、逐点真实合并权重−1/4、0、1/4，总变差3/2。 -/
theorem v_two_dimensional_complete:
    (∀ t:ℕ,kCoeff 2 t=(1-(t:ℝ))*(1/2:ℝ)^t) ∧
    tS 2=2 ∧ rK 2=1/4 ∧
    Tendsto (fun L:ℕ=>sT 2 L/(L:ℝ)) atTop (𝓝 (1/2:ℝ)) ∧
    ((fun L:ℕ=>sT 2 L) ~[atTop] (fun L:ℕ=>(L:ℝ)/2)) ∧
    pCount 2 0=1 ∧ pCount 2 1=2 ∧ pCount 2 2=5 ∧
    (∀ x∈pLayerGrid 2 0,bWeight 2 x=-(1/4:ℝ)) ∧
    (∀ x∈pLayerGrid 2 1,bWeight 2 x=0) ∧
    (∀ x∈pLayerGrid 2 2,bWeight 2 x=1/4) ∧
    sT 2 2=3/2:=
  ⟨v_coeff,v_abs_sum,v_K_two,v_T_limit,v_T_equiv,v_count_zero,v_count_one,v_count_two,
    fun _ h=>v_weight_zero h,fun _ h=>v_weight_one h,fun _ h=>v_weight_two h,v_T_two⟩

/-- Math Workspace anchor: h-ad2e6a6fac9729b9
完整配答5：二维真实形式系数、绝对级数和2、真实正渐近常数1/2；真实L2三层确切1/2/5点、逐点权重−1/4、0、1/4；带符号各层和−1/4、0、5/4及真实整体权重总和1、绝对和3/2。 -/
theorem v_ex5:
    mCSeries 2=(1-PowerSeries.X)*(gDen⁻¹)^2 ∧
    (∀ t:ℕ,kCoeff 2 t=(1-(t:ℝ))*(1/2:ℝ)^t) ∧
    tS 2=2 ∧ rK 2=1/4 ∧
    Tendsto (fun L:ℕ=>sT 2 L/(L:ℝ)) atTop (𝓝 (1/2:ℝ)) ∧
    pCount 2 0=1 ∧ pCount 2 1=2 ∧ pCount 2 2=5 ∧
    (∀ x∈pLayerGrid 2 0,bWeight 2 x=-(1/4:ℝ)) ∧
    (∀ x∈pLayerGrid 2 1,bWeight 2 x=0) ∧
    (∀ x∈pLayerGrid 2 2,bWeight 2 x=1/4) ∧
    (∑ x∈pLayerGrid 2 0,bWeight 2 x)=-(1/4:ℝ) ∧
    (∑ x∈pLayerGrid 2 1,bWeight 2 x)=0 ∧
    (∑ x∈pLayerGrid 2 2,bWeight 2 x)=5/4 ∧
    (∑ x∈rGrid 2 2,bWeight 2 x)=1 ∧ sT 2 2=3/2:=
  ⟨v_c_series,v_coeff,v_abs_sum,v_K_two,v_T_limit,v_count_zero,v_count_one,v_count_two,
    fun _ h=>v_weight_zero h,fun _ h=>v_weight_one h,fun _ h=>v_weight_two h,
    v_layer_sum_zero,v_layer_sum_one,v_layer_sum_two,v_total_two,v_T_two⟩

end
end MathLibrary.ApproximationTheory.MinimalLayerTwoDimensionalNoise
