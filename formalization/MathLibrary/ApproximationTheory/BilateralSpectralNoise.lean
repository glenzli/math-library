import MathLibrary.ApproximationTheory.BilateralSpectralSampling
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.BilateralSpectralNoise
open Set Filter Metric Complex
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open MathLibrary.ApproximationTheory.BilateralSpectralSampling
open scoped Topology BigOperators
noncomputable section

def sObserve (N:ℕ)(f:ℂ→ℂ)(η:ℕ→ℂ)(j:ℕ):ℂ:=f (qGrid N j:ℂ)+η j
def sDataCoeff (N:ℕ)(k:ℤ)(y:ℕ→ℂ):ℂ:=(N:ℂ)⁻¹*∑ j∈Finset.range N,y j*pExp (-k) (qGrid N j:ℂ)
def sNoisy (N:ℕ)(k:ℤ)(f:ℂ→ℂ)(η:ℕ→ℂ):ℂ:=sDataCoeff N k (sObserve N f η)
def sDataRecover (N K:ℕ)(y:ℕ→ℂ):ℂ→ℂ:=dPoly K (fun k=>sDataCoeff N k y)
def sReconstruct (N K:ℕ)(f:ℂ→ℂ)(η:ℕ→ℂ):ℂ→ℂ:=sDataRecover N K (sObserve N f η)
def sAlias (N K:ℕ)(f:ℂ→ℂ)(z:ℂ):ℂ:=∑ k∈pCut K,(pCoeff f k-dSample N k f)*pExp k z
def sNoise (N K:ℕ)(f:ℂ→ℂ)(η:ℕ→ℂ)(z:ℂ):ℂ:=∑ k∈pCut K,(dSample N k f-sNoisy N k f η)*pExp k z
def sWeight (b:ℝ)(K:ℕ):ℝ:=∑ k∈pCut K,Real.exp (b*k.natAbs)
def sAliasBound (M a b:ℝ)(N K:ℕ):ℝ:=qBound M a N*sWeight (a+b) K
def sNoiseBound (δ b:ℝ)(K:ℕ):ℝ:=δ*sWeight b K
def sSupErr (N K:ℕ)(b:ℝ)(f:ℂ→ℂ)(η:ℕ→ℂ):ℝ:=
  sSup {v:ℝ | ∃ z∈(Icc (0:ℝ) (2*Real.pi) ×ℂ Icc (-b) b),‖f z-sReconstruct N K f η z‖=v}

theorem s_data_coeff_congr (N:ℕ)(k:ℤ)(y y':ℕ→ℂ)(h:∀ j<N,y j=y' j):
    sDataCoeff N k y=sDataCoeff N k y':=by
  unfold sDataCoeff
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

theorem s_recover_congr (N K:ℕ)(y y':ℕ→ℂ)(h:∀ j<N,y j=y' j):
    sDataRecover N K y=sDataRecover N K y':=by
  funext z
  unfold sDataRecover dPoly
  simp_rw [s_data_coeff_congr N _ y y' h]

theorem s_noise_difference (N:ℕ)(k:ℤ)(f:ℂ→ℂ)(η:ℕ→ℂ):
    sNoisy N k f η-dSample N k f=sDataCoeff N k η:=by
  unfold sNoisy sDataCoeff sObserve dSample qQ
  simp only [add_mul,Finset.sum_add_distrib,mul_add]
  ring

theorem s_coeff_noise_bound {N:ℕ}(hN:0<N)(k:ℤ)(f:ℂ→ℂ)(η:ℕ→ℂ)(δ:ℝ)
    (hη:∀ j<N,‖η j‖≤δ):
    ‖sNoisy N k f η-dSample N k f‖≤δ:=by
  have hNr:0<(N:ℝ):=by exact_mod_cast hN
  rw [s_noise_difference,sDataCoeff,norm_mul,norm_inv,Complex.norm_natCast]
  have H:‖∑ j∈Finset.range N,η j*pExp (-k) (qGrid N j:ℂ)‖≤(N:ℝ)*δ:=by
    refine (norm_sum_le _ _).trans ?_
    calc
      _≤∑ j∈Finset.range N,δ:=by
        apply Finset.sum_le_sum
        intro j hj
        rw [norm_mul,p_exp_norm]
        simpa using hη j (Finset.mem_range.mp hj)
      _=_:=by simp [nsmul_eq_mul]
  calc
    _≤(N:ℝ)⁻¹*((N:ℝ)*δ):=mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hNr.le)
    _=_:=by field_simp

theorem s_exp_bound {b:ℝ}(k:ℤ)(z:ℂ)(hz:z∈pClosed b):
    ‖pExp k z‖≤Real.exp (b*k.natAbs):=by
  rw [p_exp_norm]
  apply Real.exp_le_exp.mpr
  have hz':|z.im|≤b:=hz
  calc
    _≤|-(k:ℝ)*z.im|:=le_abs_self _
    _=|(k:ℝ)| * |z.im|:=by rw [abs_mul,abs_neg]
    _≤_:=by rw [p_abs_cast];nlinarith [show 0≤(k.natAbs:ℝ) by positivity]

theorem s_decomposition {M a b:ℝ}(hM:0≤M)(ha:0<a)(hb:0≤b)(hba:b<a)
    (f:ℂ→ℂ)(hf:pClass M a f)(N K:ℕ)(η:ℕ→ℂ)(z:ℂ)(hz:z∈pClosed b):
    f z-sReconstruct N K f η z=
      (∑' k:{k:ℤ // K<k.natAbs},pTerm f k.val z)+sAlias N K f z+sNoise N K f η z:=by
  have hs:=p_series hM ha hb hba f hf z hz
  have hT:=p_sum_cut (fun k=>pTerm f k z) hs.summable K
  rw [hs.tsum_eq] at hT
  have H:(∑' k:{k:ℤ // k∉pCut K},pTerm f k.val z)=
      ∑' k:{k:ℤ // K<k.natAbs},pTerm f k.val z:=by
    let e:{k:ℤ // k∉pCut K}≃{k:ℤ // K<k.natAbs}:=
      Equiv.subtypeEquivRight (fun k=>by rw [p_cut_mem,not_le])
    exact e.tsum_eq (fun k=>pTerm f k.val z)
  rw [H] at hT
  rw [←hT]
  unfold sReconstruct sDataRecover dPoly sAlias sNoise sNoisy pTerm
  simp only [sub_mul,Finset.sum_sub_distrib]
  ring

theorem s_alias_point {M a b:ℝ}(hM:0≤M)(ha:0<a)(_hb:0≤b)
    (f:ℂ→ℂ)(hf:pClass M a f){N K:ℕ}(hKN:2*K<N)(z:ℂ)(hz:z∈pClosed b):
    ‖sAlias N K f z‖≤sAliasBound M a b N K:=by
  have hN:0<N:=by omega
  have hNr:0<(N:ℝ):=by exact_mod_cast hN
  have hD:0<1-Real.exp (-a*N):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  unfold sAlias sAliasBound sWeight
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  have hkN:k.natAbs<N:=by have H:=(p_cut_mem K k).mp hk;omega
  rw [norm_mul,norm_sub_rev]
  refine (mul_le_mul (d_alias_error hM ha f hf hN k hkN) (s_exp_bound k z hz) (norm_nonneg _) (by unfold dErr;positivity)).trans_eq ?_
  unfold dErr qBound
  have hE:Real.exp (-a*((N:ℝ)-k.natAbs))*Real.exp (b*k.natAbs)=
      Real.exp (-a*N)*Real.exp ((a+b)*k.natAbs):=by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1;ring
  calc
    _=2*M*(Real.exp (-a*((N:ℝ)-k.natAbs))*Real.exp (b*k.natAbs))/(1-Real.exp (-a*N)):=by ring
    _=_:=by rw [hE];ring

theorem s_noise_point {N K:ℕ}(hN:0<N){b:ℝ}(f:ℂ→ℂ)(η:ℕ→ℂ)(δ:ℝ)
    (hη:∀ j<N,‖η j‖≤δ)(z:ℂ)(hz:z∈pClosed b):
    ‖sNoise N K f η z‖≤sNoiseBound δ b K:=by
  have hδ:0≤δ:=(norm_nonneg _).trans (hη 0 hN)
  unfold sNoise sNoiseBound sWeight
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  rw [norm_mul,norm_sub_rev]
  exact mul_le_mul (s_coeff_noise_bound hN k f η δ hη) (s_exp_bound k z hz) (norm_nonneg _) hδ

/-- Math Workspace anchor: h-6e509af63176caea
实际带噪系数差、每点噪声绝对值≤δ，真实傅里叶余项、保留频率混叠和噪声有限和三项精确分解；每项分别严格估计并相加得到全文统一误差上界。 -/
theorem s_point_bound {M a b:ℝ}(hM:0≤M)(ha:0<a)(hb:0≤b)(hba:b<a)
    (f:ℂ→ℂ)(hf:pClass M a f){N K:ℕ}(hKN:2*K<N)(η:ℕ→ℂ)(δ:ℝ)(hη:∀ j<N,‖η j‖≤δ)
    (z:ℂ)(hz:z∈pClosed b):
    ‖f z-sReconstruct N K f η z‖≤pRate M a b K+sAliasBound M a b N K+sNoiseBound δ b K:=by
  have hs:=p_series hM ha hb hba f hf z hz
  have hT:=p_sum_cut (fun k=>pTerm f k z) hs.summable K
  rw [hs.tsum_eq] at hT
  have H:(∑' k:{k:ℤ // k∉pCut K},pTerm f k.val z)=
      ∑' k:{k:ℤ // K<k.natAbs},pTerm f k.val z:=by
    let e:{k:ℤ // k∉pCut K}≃{k:ℤ // K<k.natAbs}:=
      Equiv.subtypeEquivRight (fun k=>by rw [p_cut_mem,not_le])
    exact e.tsum_eq (fun k=>pTerm f k.val z)
  rw [H] at hT
  rw [s_decomposition hM ha hb hba f hf N K η z hz,←hT]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (p_trunc_point hM ha hb hba f hf K z hz) (s_alias_point hM ha hb f hf hKN z hz)))
    (s_noise_point (by omega) f η δ hη z hz))

/-- Math Workspace anchor: h-5b1d697398a037d2
真实有限带噪数据 y_j=f(x_j)+η_j，实际双边离散系数及截断重构 P_K，任意允许噪声 2K<N 下的真实闭窄带一致三项误差；噪声实轴确为 (2K+1)δ，上方窄带精确有限几何和，截断上界下降与混叠/噪声界增大。 -/
theorem s_sup_bound {M a b:ℝ}(hM:0≤M)(ha:0<a)(hb:0≤b)(hba:b<a)
    (f:ℂ→ℂ)(hf:pClass M a f){N K:ℕ}(hKN:2*K<N)(η:ℕ→ℂ)(δ:ℝ)(hη:∀ j<N,‖η j‖≤δ):
    sSupErr N K b f η≤pRate M a b K+sAliasBound M a b N K+sNoiseBound δ b K:=by
  unfold sSupErr
  apply csSup_le
  · exact ⟨_,0,by simp [mem_reProdIm,hb,Real.pi_pos.le],rfl⟩
  · rintro v ⟨z,hz,rfl⟩
    exact s_point_bound hM ha hb hba f hf hKN η δ hη z (abs_le.mpr (mem_reProdIm.mp hz).2)

theorem s_cut_succ (K:ℕ):pCut (K+1)=insert (-((K+1:ℕ):ℤ)) (insert ((K+1:ℕ):ℤ) (pCut K)):=by
  ext k
  simp only [pCut,Finset.mem_Icc,Finset.mem_insert]
  omega

theorem s_weight_succ (b:ℝ)(K:ℕ):
    sWeight b (K+1)=sWeight b K+2*Real.exp (b*(K+1:ℕ)):=by
  unfold sWeight
  rw [s_cut_succ,Finset.sum_insert,Finset.sum_insert]
  · simp only [Int.natAbs_neg,Int.natAbs_natCast]
    ring
  · rw [p_cut_mem,Int.natAbs_natCast]
    omega
  · simp only [Finset.mem_insert,p_cut_mem,Int.natAbs_neg,Int.natAbs_natCast]
    omega

theorem s_weight_exact (b:ℝ)(K:ℕ):
    sWeight b K=1+2*(∑ j∈Finset.range K,Real.exp (b*(j+1:ℕ))) :=by
  induction K with
  | zero =>
    have h:pCut 0={0}:=by ext k;simp [pCut]
    simp [sWeight,h]
  | succ K IH =>
    rw [s_weight_succ,IH,Finset.sum_range_succ]
    ring

theorem s_noise_real_axis (δ:ℝ)(K:ℕ):
    sNoiseBound δ 0 K=(2*K+1:ℝ)*δ:=by
  unfold sNoiseBound
  rw [s_weight_exact]
  simp [nsmul_eq_mul]
  ring

theorem s_weight_geometric {b:ℝ}(hb:0<b)(K:ℕ):
    sWeight b K=1+2*Real.exp b*((Real.exp b)^K-1)/(Real.exp b-1):=by
  have he:1<Real.exp b:=Real.one_lt_exp_iff.mpr hb
  rw [s_weight_exact]
  have hE:∀ j:ℕ,Real.exp (b*(j+1:ℕ))=Real.exp b*(Real.exp b)^j:=by
    intro j
    rw [←Real.exp_nat_mul,←Real.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hE,←Finset.mul_sum,geom_sum_eq he.ne']
  ring

theorem s_weight_increases (b:ℝ)(K:ℕ):sWeight b K<sWeight b (K+1):=by
  rw [s_weight_succ]
  linarith [Real.exp_pos (b*(K+1:ℕ))]

theorem s_bound_tradeoff {M a b δ:ℝ}(hM:0<M)(ha:0<a)(_hb:0≤b)(hba:b<a)(hδ:0≤δ)
    {N K:ℕ}(hN:0<N):
    pRate M a b (K+1)<pRate M a b K ∧
      sAliasBound M a b N K<sAliasBound M a b N (K+1) ∧
      sNoiseBound δ b K≤sNoiseBound δ b (K+1):=by
  have hNr:0<(N:ℝ):=by exact_mod_cast hN
  have hD:0<1-Real.exp (-a*N):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hq:0<1-Real.exp (-(a-b)):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  refine ⟨?_,?_,?_⟩
  · unfold pRate
    apply div_lt_div_of_pos_right _ hq
    apply mul_lt_mul_of_pos_left _ (by positivity)
    apply Real.exp_lt_exp.mpr
    push_cast
    nlinarith
  · unfold sAliasBound
    exact mul_lt_mul_of_pos_left (s_weight_increases (a+b) K) (by unfold qBound;positivity)
  · unfold sNoiseBound
    exact mul_le_mul_of_nonneg_left (s_weight_increases b K).le hδ

end
end MathLibrary.ApproximationTheory.BilateralSpectralNoise
