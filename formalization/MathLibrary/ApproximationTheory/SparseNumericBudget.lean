import MathLibrary.ApproximationTheory.SparseBudgetCertificate

namespace MathLibrary.ApproximationTheory.SparseNumericBudget
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRate
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.SparseBudgetCertificate
open Set Function Filter
open scoped BigOperators Classical Topology
noncomputable section

def fDelta:ℝ:=1/65536

theorem f_delta_pos :0<fDelta:=by norm_num [fDelta]

theorem f_delta_exact:fDelta=(2:ℝ)^(-16:ℤ):=by norm_num [fDelta]

theorem f_level_eight:eChoice 2 1 fDelta=8:=by
  unfold eChoice
  rw [show (1:ℝ)/fDelta=(2:ℝ)^16 by norm_num [fDelta],Real.log_pow]
  have hLog:Real.log 2≠0:=(Real.log_pos (by norm_num)).ne'
  have H:((16:ℕ):ℝ)*Real.log 2/(2*Real.log 2)=((8:ℕ):ℝ):=by
    field_simp [hLog]
    norm_num
  rw [H,Nat.ceil_natCast]

theorem f_layer_interior (k:ℕ):
    (∑ a∈Finset.range k,rHn (a+1)*rHn (k+1-(a+1)))=k*2^(k-1):=by
  calc
    _=∑ _∈Finset.range k,(2:ℕ)^(k-1):=by
      apply Finset.sum_congr rfl
      intro a ha
      have h:=Finset.mem_range.mp ha
      rw [s_Hn_positive (by omega : 0<a+1),s_Hn_positive (by omega :0<k+1-(a+1)),←pow_add]
      congr 1
      omega
    _=_:=by simp

theorem f_layer_succ (k:ℕ):sTwoLevel (k+1)=2^(k+1)+k*2^(k-1):=by
  unfold sTwoLevel
  rw [Finset.sum_range_succ,Finset.sum_range_succ',f_layer_interior]
  have ha:k+1-0=k+1:=Nat.sub_zero _
  have hb:k+1-(k+1)=0:=Nat.sub_self _
  rw [ha,hb]
  simp [rHn,pow_succ]
  ring

theorem f_layer_count {n:ℕ}(hn:0<n):sTwoLevel n=2^n+(n-1)*2^(n-2):=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [Nat.succ_eq_add_one,Nat.add_sub_cancel,show k+1-2=k-1 by omega] using f_layer_succ k

theorem f_count_step (L:ℕ):rN 2 (L+1)=rN 2 L+sTwoLevel (L+1):=by
  simp only [s_two_count,Finset.sum_range_succ]

theorem f_count_double (L:ℕ):2*rN 2 L=(L+2)*2^L:=by
  induction L with
  | zero=>norm_num [e_grid_zero]
  | succ L ih=>
    rw [f_count_step,f_layer_succ,Nat.mul_add,ih]
    cases L with
    | zero=>norm_num
    | succ k=>
      simp only [Nat.add_sub_cancel,pow_succ]
      ring

theorem f_count_closed (L:ℕ):
    (rN 2 L:ℝ)=((L:ℝ)+2)*(2:ℝ)^((L:ℝ)-1):=by
  have H:(2:ℝ)*(rN 2 L:ℝ)=((L:ℝ)+2)*(2:ℝ)^L:=by exact_mod_cast f_count_double L
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_natCast,Real.rpow_one]
  linarith

theorem f_count_positive {L:ℕ}(hL:0<L):rN 2 L=(L+2)*2^(L-1):=by
  have H':2*rN 2 L=(L+2)*2^L:=f_count_double L
  have heq:2^L=2^(L-1)*2:=by rw [←pow_succ,Nat.sub_add_cancel hL]
  rw [heq] at H'
  have h:(L+2)*(2^(L-1)*2)=2*((L+2)*2^(L-1)):=by ring
  rw [h] at H'
  omega

theorem f_count_eight:rN 2 (eChoice 2 1 fDelta)=1280:=by
  rw [f_level_eight]
  have H:=f_count_double 8
  norm_num at H
  omega

def fNoise (L:ℕ):ℝ:=fDelta*2^(2-1)*((L+2-1).choose (2-1):ℝ)

def fBias (L:ℕ):ℝ:=pK 2 2*((L+2:ℕ):ℝ)*mDecay 2 L

theorem f_noise_linear (L:ℕ):fNoise L=2*fDelta*((L:ℝ)+1):=by
  unfold fNoise
  rw [show L+2-1=L+1 by omega,show 2-1=1 by decide,Nat.choose_one_right]
  push_cast
  ring

theorem f_noise_eight:fNoise (eChoice 2 1 fDelta)=9/32768:=by
  rw [f_level_eight,f_noise_linear]
  norm_num [fDelta]

theorem f_noise_step (L:ℕ):fNoise (L+1)=fNoise L+2*fDelta:=by
  rw [f_noise_linear,f_noise_linear]
  push_cast
  ring

theorem f_decay_two (L:ℕ):mDecay 2 L=(1/4:ℝ)^L:=by
  rw [mDecay,Real.rpow_mul_natCast (x:=2) (by norm_num) (-2) L]
  have H:(2:ℝ)^(-2:ℝ)=1/4:=by
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    norm_num
  rw [H]

theorem f_bias_nonneg (L:ℕ):0≤fBias L:=by
  unfold fBias
  rw [f_decay_two]
  exact mul_nonneg (mul_nonneg (p_K_nonneg 2 2) (by positivity)) (by positivity)

theorem f_bias_decrease (L:ℕ):fBias (L+1)≤fBias L:=by
  unfold fBias
  rw [f_decay_two,f_decay_two,pow_succ]
  push_cast
  have H:((L:ℝ)+3)/4≤(L:ℝ)+2:=by linarith [Nat.cast_nonneg (α:=ℝ) L]
  calc
    _=(pK 2 2*(1/4:ℝ)^L)*(((L:ℝ)+3)/4):=by ring
    _≤(pK 2 2*(1/4:ℝ)^L)*((L:ℝ)+2):=
      mul_le_mul_of_nonneg_left H (mul_nonneg (p_K_nonneg 2 2) (by positivity))
    _=_:=by ring

theorem f_poly_le_power (L:ℕ):L+2≤2^(L+1):=by
  induction L with
  | zero=>decide
  | succ L ih=>
    rw [pow_succ]
    have H:(L+1)+2≤2*(L+2):=by omega
    exact H.trans (by omega)

theorem f_bias_geometric (L:ℕ):fBias L≤(2*pK 2 2)*(1/2:ℝ)^L:=by
  have H:((L+2:ℕ):ℝ)≤(2:ℝ)^(L+1):=by exact_mod_cast f_poly_le_power L
  unfold fBias
  rw [f_decay_two]
  calc
    _≤pK 2 2*(2:ℝ)^(L+1)*(1/4:ℝ)^L:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (p_K_nonneg 2 2)) (by positivity)
    _=(2*pK 2 2)*((2:ℝ)^L*(1/4:ℝ)^L):=by rw [pow_succ];ring
    _=_:=by rw [←mul_pow];norm_num

theorem f_bias_tendsto:Tendsto fBias atTop (𝓝 0):=by
  have H:Tendsto (fun L:ℕ=>(2*pK 2 2)*(1/2:ℝ)^L) atTop (𝓝 0):=by
    have T:Tendsto (fun _ :ℕ=>2*pK 2 2) atTop (𝓝 (2*pK 2 2)):=tendsto_const_nhds
    simpa only [mul_zero] using T.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1))
  exact squeeze_zero' (Eventually.of_forall f_bias_nonneg) (Eventually.of_forall f_bias_geometric) H

theorem f_cert_split (L:ℕ):eCert 2 1 2 fDelta L=fBias L+fNoise L:=by
  unfold eCert fBias fNoise
  norm_num

theorem f_cert_eventual_increase:
    ∃ L₀:ℕ,∀ L≥L₀,eCert 2 1 2 fDelta L<eCert 2 1 2 fDelta (L+1):=by
  have H:0<2*fDelta:=mul_pos (by norm_num) f_delta_pos
  obtain ⟨L₀,hL₀⟩:=eventually_atTop.mp ((tendsto_order.mp f_bias_tendsto).2 (2*fDelta) H)
  refine ⟨L₀,fun L hL=>?_⟩
  have ha:=hL₀ L hL
  have hb:=f_bias_nonneg (L+1)
  rw [f_cert_split,f_cert_split,f_noise_step]
  linarith

/-- Math Workspace anchor: h-da8e0db65ea12249
完整配答：真实δ=2⁻¹⁶、s=2,M=1,d=2的ceil层级L=8；实际差层两个轴与内部正分量严格计数、全部真实N_L=(L+2)2^(L−1)（L=0用实幂）、N8=1280；真实组合噪声证书9/32768、线性增长；实际截断项单调下降、趋0，证明联合证书最终随L严格增长。 -/
theorem f_ex5:
    fDelta=(2:ℝ)^(-16:ℤ) ∧ eChoice 2 1 fDelta=8 ∧
    rN 2 0=1 ∧
    (∀ n>0,sTwoLevel n=2^n+(n-1)*2^(n-2)) ∧
    (∀ L,rN 2 (L+1)=rN 2 L+sTwoLevel (L+1)) ∧
    (∀ L,(rN 2 L:ℝ)=((L:ℝ)+2)*(2:ℝ)^((L:ℝ)-1)) ∧
    rN 2 (eChoice 2 1 fDelta)=1280 ∧
    fNoise (eChoice 2 1 fDelta)=9/32768 ∧
    (∀ L,fNoise L=2*fDelta*((L:ℝ)+1) ∧ fNoise (L+1)=fNoise L+2*fDelta) ∧
    (∀ L,fBias (L+1)≤fBias L) ∧
    Tendsto fBias atTop (𝓝 0) ∧
    (∀ L,eCert 2 1 2 fDelta L=fBias L+fNoise L) ∧
    (∃ L₀:ℕ,∀ L≥L₀,eCert 2 1 2 fDelta L<eCert 2 1 2 fDelta (L+1)):=
  ⟨f_delta_exact,f_level_eight,e_grid_zero 2,fun _ hn=>f_layer_count hn,f_count_step,
    f_count_closed,f_count_eight,f_noise_eight,fun L=>⟨f_noise_linear L,f_noise_step L⟩,
    f_bias_decrease,f_bias_tendsto,f_cert_split,f_cert_eventual_increase⟩

end
end MathLibrary.ApproximationTheory.SparseNumericBudget
