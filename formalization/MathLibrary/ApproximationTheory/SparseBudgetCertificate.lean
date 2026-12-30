import MathLibrary.ApproximationTheory.SparseCostRate

namespace MathLibrary.ApproximationTheory.SparseBudgetCertificate
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakRate
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SparseWorstRate
open MathLibrary.ApproximationTheory.SparseCombinationNoise
open MathLibrary.ApproximationTheory.SparseCostRate
open Set Function
open scoped BigOperators Classical
noncomputable section

def eCert (d:ℕ)(M s δ:ℝ)(L:ℕ):ℝ:=
  M*pK d s*((L+d:ℕ):ℝ)^(d-1)*mDecay s L+
    δ*2^(d-1)*((L+d-1).choose (d-1):ℝ)

theorem e_actual_joint {d L:ℕ}{M s δ:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s)(hδ:0≤δ)
    (f η:(Fin d→ℝ)→ℂ)(hf:f∈xFunClass d M s)(hη:∀ x∈rGrid d L,‖η x‖≤δ):
    ‖oA L (fun x=>f x+η x)-zI f‖≤eCert d M s δ L:=by
  have H:=a_noise_bound hd L f η hδ hη
  have J:=H.1.trans H.2
  have h0:=x_pointwise_upper (L:=L) hd hM hs hf
  have he:oA L (fun x=>f x+η x)-zI f=
      (oA L (fun x=>f x+η x)-oA L f)+(oA L f-zI f):=by ring
  rw [he]
  calc
    _≤‖oA L (fun x=>f x+η x)-oA L f‖+‖oA L f-zI f‖:=norm_add_le _ _
    _≤δ*2^(d-1)*((L+d-1).choose (d-1):ℝ)+
      M*pK d s*((L+d:ℕ):ℝ)^(d-1)*mDecay s L:=by
      rw [norm_sub_rev (oA L f) (zI f)]
      exact add_le_add J h0
    _=_:=by unfold eCert;ring

/-- Math Workspace anchor: h-766812b1cfa51c17
实际混合Fourier函数类的稀疏规则，真实同一公共网格有界噪声；联合真实误差 ≤ M K_(d,s)(L+d)^(d−1)2^(−sL)+δ 2^(d−1) binom(L+d−1,d−1)。 -/
theorem e_joint_bound {d L:ℕ}{M s δ:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s)(hδ:0≤δ)
    (f η:(Fin d→ℝ)→ℂ)(hf:f∈xFunClass d M s)(hη:∀ x∈rGrid d L,‖η x‖≤δ):
    ‖oA L (fun x=>f x+η x)-zI f‖≤
      M*pK d s*((L+d:ℕ):ℝ)^(d-1)*(2:ℝ)^(-s*(L:ℝ))+
        δ*2^(d-1)*((L+d-1).choose (d-1):ℝ):=
  e_actual_joint hd hM hs hδ f η hf hη

def eChoice (s M δ:ℝ):ℕ:=⌈Real.log (M/δ)/(s*Real.log 2)⌉₊

def eScale (d:ℕ)(s:ℝ):ℝ:=1+(d:ℝ)+(s*Real.log 2)⁻¹

def eC (d:ℕ)(s:ℝ):ℝ:=
  (pK d s+(2:ℝ)^(d-1))*eScale d s^(d-1)

theorem e_denom_pos {s:ℝ}(hs:1<s):0<s*Real.log 2:=
  mul_pos (by linarith) (Real.log_pos (by norm_num))

theorem e_ratio_gt_one {M δ:ℝ}(hδ:0<δ)(hM:δ<M):1<M/δ:=by
  exact (lt_div_iff₀ hδ).mpr (by simpa only [one_mul] using hM)

theorem e_ratio_log_pos {M δ:ℝ}(hδ:0<δ)(hM:δ<M):0<Real.log (M/δ):=
  Real.log_pos (e_ratio_gt_one hδ hM)

theorem e_choice_decay {s M δ:ℝ}(hs:1<s)(hδ:0<δ)(hM:δ<M):
    M*mDecay s (eChoice s M δ)≤δ:=by
  have hden:=e_denom_pos hs
  have hMp:0<M:=hδ.trans hM
  have hR:0<M/δ:=div_pos hMp hδ
  have hceil:Real.log (M/δ)/(s*Real.log 2)≤(eChoice s M δ:ℝ):=Nat.le_ceil _
  have H:Real.log (M/δ)≤(eChoice s M δ:ℝ)*(s*Real.log 2):=(div_le_iff₀ hden).mp hceil
  have H':Real.log 2*(-s*(eChoice s M δ:ℝ))≤ -Real.log (M/δ):=by
    calc
      _= -((eChoice s M δ:ℝ)*(s*Real.log 2)):=by ring
      _≤_:=neg_le_neg H
  rw [mDecay,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _≤M*Real.exp (-Real.log (M/δ)):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr H') hMp.le
    _=δ:=by rw [Real.exp_neg,Real.exp_log hR,inv_div];field_simp [hMp.ne']

theorem e_scale_pos (d:ℕ){s:ℝ}(hs:1<s):0<eScale d s:=by
  have H:=e_denom_pos hs
  unfold eScale
  positivity

theorem e_constant_pos (d:ℕ){s:ℝ}(hs:1<s):0<eC d s:=by
  unfold eC
  exact mul_pos (add_pos_of_nonneg_of_pos (p_K_nonneg d s) (by positivity))
    (pow_pos (e_scale_pos d hs) _)

theorem e_level_bound (d:ℕ){s M δ:ℝ}(hs:1<s)(hδ:0<δ)(hM:δ<M):
    ((eChoice s M δ+d:ℕ):ℝ)≤eScale d s*(1+Real.log (M/δ)):=by
  have hden:=e_denom_pos hs
  have hlog:=e_ratio_log_pos hδ hM
  have hceil: (eChoice s M δ:ℝ)<Real.log (M/δ)/(s*Real.log 2)+1:=
    Nat.ceil_lt_add_one (div_nonneg hlog.le hden.le)
  have hI:0≤(s*Real.log 2)⁻¹:=inv_nonneg.mpr hden.le
  have hD:0≤(1+(d:ℝ))*Real.log (M/δ):=mul_nonneg (by positivity) hlog.le
  calc
    _=(eChoice s M δ:ℝ)+(d:ℝ):=Nat.cast_add _ _
    _≤Real.log (M/δ)/(s*Real.log 2)+(1+(d:ℝ)):=by linarith
    _≤_:=by unfold eScale;rw [div_eq_mul_inv];nlinarith

theorem e_choose_upper (d L:ℕ):
    ((L+d-1).choose (d-1):ℝ)≤((L+d:ℕ):ℝ)^(d-1):=by
  have H:=Nat.choose_le_pow (L+d-1) (d-1)
  have h:(L+d-1:ℕ)≤L+d:=Nat.sub_le _ _
  have H':(L+d-1).choose (d-1)≤(L+d)^(d-1):=H.trans (Nat.pow_le_pow_left h _)
  exact_mod_cast H'

theorem e_choice_cert {d:ℕ}{M s δ:ℝ}(hs:1<s)(hδ:0<δ)(hM:δ<M):
    eCert d M s δ (eChoice s M δ)≤eC d s*δ*(1+Real.log (M/δ))^(d-1):=by
  let L:=eChoice s M δ
  have hL: M*mDecay s L≤δ:=e_choice_decay hs hδ hM
  have h1:M*pK d s*((L+d:ℕ):ℝ)^(d-1)*mDecay s L≤
      pK d s*((L+d:ℕ):ℝ)^(d-1)*δ:=by
    calc
      _=(pK d s*((L+d:ℕ):ℝ)^(d-1))*(M*mDecay s L):=by ring
      _≤_:=mul_le_mul_of_nonneg_left hL (mul_nonneg (p_K_nonneg d s) (by positivity))
  have h2:δ*(2:ℝ)^(d-1)*((L+d-1).choose (d-1):ℝ)≤
      δ*(2:ℝ)^(d-1)*((L+d:ℕ):ℝ)^(d-1):=
    mul_le_mul_of_nonneg_left (e_choose_upper d L) (by positivity)
  have hS:=e_scale_pos d hs
  have hR:=e_ratio_log_pos hδ hM
  have hlevel:((L+d:ℕ):ℝ)≤eScale d s*(1+Real.log (M/δ)):=e_level_bound d hs hδ hM
  have hpow:=pow_le_pow_left₀ (show 0≤((L+d:ℕ):ℝ) by positivity) hlevel (d-1)
  calc
    _≤pK d s*((L+d:ℕ):ℝ)^(d-1)*δ+δ*(2:ℝ)^(d-1)*((L+d:ℕ):ℝ)^(d-1):=add_le_add h1 h2
    _=(pK d s+(2:ℝ)^(d-1))*δ*((L+d:ℕ):ℝ)^(d-1):=by ring
    _≤(pK d s+(2:ℝ)^(d-1))*δ*(eScale d s*(1+Real.log (M/δ)))^(d-1):=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (add_nonneg (p_K_nonneg d s) (by positivity)) hδ.le)
    _=_:=by rw [mul_pow,eC];ring

theorem e_grid_zero (d:ℕ):rN d 0=1:=by
  have hSparse:oSparse d 0={0}:=by
    ext l
    rw [o_sparse_mem,Finset.mem_singleton]
    constructor
    · intro h
      funext i
      have H:=o_level_coordinate l i
      change l i=0
      omega
    · rintro rfl
      simp [mLevel]
  rw [r_grid_exact_count,hSparse,Finset.sum_singleton]
  simp [rHn]

def eFeasible (d B:ℕ):Finset ℕ:=(Finset.range (B+1)).filter (fun L=>rN d L≤B)

theorem e_feasible_mem {d:ℕ}(hd:0<d)(B L:ℕ):
    L∈eFeasible d B↔rN d L≤B:=by
  simp only [eFeasible,Finset.mem_filter,Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    have H:L<2^L:=Nat.lt_pow_self (by decide)
    exact ⟨by have :=d_count_exponential hd L;omega,h⟩

theorem e_feasible_nonempty {d:ℕ}(hd:0<d){B:ℕ}(hB:0<B):(eFeasible d B).Nonempty:=by
  exact ⟨0,(e_feasible_mem hd B 0).mpr (by rw [e_grid_zero];omega)⟩

theorem e_min_certificate {d B:ℕ}(hd:0<d)(hB:0<B)(M s δ:ℝ):
    ∃ L:ℕ,rN d L≤B ∧ ∀ K:ℕ,rN d K≤B→eCert d M s δ L≤eCert d M s δ K:=by
  obtain ⟨L,hL,hmin⟩:=Finset.exists_min_image (eFeasible d B) (eCert d M s δ) (e_feasible_nonempty hd hB)
  exact ⟨L,(e_feasible_mem hd B L).mp hL,fun K hK=>hmin K ((e_feasible_mem hd B K).mpr hK)⟩

/-- Math Workspace anchor: h-7453b665509960a7
对于0<δ<M,s>1，明确选择 L=ceil(log(M/δ)/(s log2))；严格证明 M2^(−sL)≤δ 和该固定规则真实联合误差证书≤C_(d,s) δ(1+log(M/δ))^(d−1)，显式正 C。真实采样预算 B 的全部可行层级恰有限集，B≥1时存在最小证书层，不声称一般算法最优。 -/
theorem e_stable_choice {d:ℕ}{M s δ:ℝ}(hd:0<d)(hs:1<s)(hδ:0<δ)(hM:δ<M):
    M*(2:ℝ)^(-s*(eChoice s M δ:ℝ))≤δ ∧
    0<eC d s ∧
    eCert d M s δ (eChoice s M δ)≤eC d s*δ*(1+Real.log (M/δ))^(d-1) ∧
    (∀ f η:(Fin d→ℝ)→ℂ,f∈xFunClass d M s→
      (∀ x∈rGrid d (eChoice s M δ),‖η x‖≤δ)→
      ‖oA (eChoice s M δ) (fun x=>f x+η x)-zI f‖≤eC d s*δ*(1+Real.log (M/δ))^(d-1)) ∧
    (∀ B L,L∈eFeasible d B↔rN d L≤B) ∧
    (∀ B>0,∃ L:ℕ,rN d L≤B ∧ ∀ K:ℕ,rN d K≤B→eCert d M s δ L≤eCert d M s δ K):=
  ⟨e_choice_decay hs hδ hM,e_constant_pos d hs,e_choice_cert hs hδ hM,
    fun f η hf hη=>(e_actual_joint hd (hδ.trans hM).le hs hδ.le f η hf hη).trans (e_choice_cert hs hδ hM),
    e_feasible_mem hd,fun _ hB=>e_min_certificate hd hB M s δ⟩

end
end MathLibrary.ApproximationTheory.SparseBudgetCertificate
