import MathLibrary.ApproximationTheory.DiscreteVallee
import MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.StripFlatPassband
open MathLibrary.ApproximationTheory
open MathLibrary.ApproximationTheory.PeriodicAnalyticStrip
open Set
open scoped BigOperators ZMod
noncomputable section

variable {N:ℕ} [NeZero N]

def lSigma (m:ℕ)(y:ZMod N→ℂ):C(VPCircle,ℂ):=discreteFejer m y
def lFilter (K:ℕ)(y:ZMod N→ℂ):C(VPCircle,ℂ):=discreteVallee K (2*K) y
def lDataMax (y:ZMod N→ℂ):ℝ:=Finset.univ.sup' Finset.univ_nonempty (fun j=>‖y j‖)
def lCoeff (K:ℕ)(y:ZMod N→ℂ)(k:ℤ):ℂ:=
  (valleeWeight K (2*K) k.natAbs:ℂ)*sampleDFT y k
def lPoly (K:ℕ)(c:ℤ→ℂ):C(VPCircle,ℂ):=∑ k∈samplingBand K,c k • fourier k

theorem l_fejer_weight (m k:ℕ)(hm:0<m)(hk:k<m):
    fejerWeight m k=1-(k:ℝ)/m:=by
  unfold fejerWeight
  apply max_eq_right
  apply sub_nonneg.mpr
  exact (div_le_iff₀ (show 0<(m:ℝ) by exact_mod_cast hm)).mpr (by simpa using (show (k:ℝ)≤m by exact_mod_cast hk.le))

theorem l_kernel_formula (m:ℕ)(hm:0<m)(x:ℝ):
    (fejerKernel m x:ℂ)=∑ k∈samplingBand (m-1),(fejerWeight m k.natAbs:ℂ)*pExp k (x:ℂ) ∧
    0≤fejerKernel m x:=by
  refine ⟨?_,fejer_kernel_nonneg _ _⟩
  rw [fejer_kernel_eq m hm,sample_kernel_exponential]
  apply Finset.sum_congr rfl
  intro k _
  rw [vp_circle_mode,pExp]
  congr 2
  push_cast
  ring

theorem l_sigma_formula (m:ℕ)(hm:0<m)(y:ZMod N→ℂ)(x:ℝ):
    lSigma m y (x:VPCircle)=(N:ℂ)⁻¹*∑ j:ZMod N,(fejerKernel m (x-sampleAngle j):ℂ)*y j:=
  discrete_fejer_convolution m hm y x

theorem l_sigma_mass (m:ℕ)(hm:0<m)(hN:m≤N)(x:ℝ):
    (1/(N:ℝ))*∑ j:ZMod N,fejerKernel m (x-sampleAngle j)=1:=
  discrete_fejer_mass m hm hN x

theorem l_data_le (y:ZMod N→ℂ)(j:ZMod N):‖y j‖≤lDataMax y:=Finset.le_sup' (fun k=>‖y k‖) (Finset.mem_univ j)
theorem l_data_nonneg (y:ZMod N→ℂ):0≤lDataMax y:=(norm_nonneg (y 0)).trans (l_data_le y 0)

theorem l_data_bound (y:ZMod N→ℂ)(M:ℝ)(h:∀ j,‖y j‖≤M):lDataMax y≤M:=
  Finset.sup'_le _ _ (fun j _=>h j)

theorem l_sigma_bound (m:ℕ)(hm:0<m)(hN:m≤N)(y:ZMod N→ℂ)(x:ℝ):
    ‖lSigma m y (x:VPCircle)‖≤lDataMax y:=
  discrete_fejer_bound m hm hN y (lDataMax y) (l_data_le y) x

theorem l_filter_formula (K:ℕ)(hK:0<K)(y:ZMod N→ℂ):
    lFilter K y=(2:ℂ) • lSigma (2*K) y-lSigma K y:=by
  unfold lFilter lSigma
  rw [discrete_vallee_combination K (2*K) hK (by omega)]
  ext x
  simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,smul_eq_mul]
  have hKc:(K:ℂ)≠0:=by exact_mod_cast hK.ne'
  push_cast
  field_simp [hKc]
  ring

theorem l_filter_bound (K:ℕ)(hK:0<K)(hN:2*K≤N)(y:ZMod N→ℂ)(x:ℝ):
    ‖lFilter K y (x:VPCircle)‖≤3*lDataMax y:=by
  rw [lFilter]
  refine (discrete_vallee_bound K (2*K) hK (by omega) hN y (lDataMax y) (l_data_nonneg y) (l_data_le y) x).trans_eq ?_
  have hKr:(K:ℝ)≠0:=by exact_mod_cast hK.ne'
  push_cast
  field_simp [hKr]
  ring

/-- Math Workspace anchor: h-fe0cd7ed75d69126
真实离散 Fejér 核与其采样算子；V_K=2σ_{2K}−σ_K，N≥2K 的数据最大模→连续一致模范数≤3；实际频率带至多2K−1，N≥3K 对所有复系数次数≤K 三角多项式精确恢复。 -/
theorem l_filter_sup (K:ℕ)(hK:0<K)(hN:2*K≤N)(y:ZMod N→ℂ):
    ‖lFilter K y‖≤3*lDataMax y:=by
  apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) (l_data_nonneg y))).mpr
  intro z
  obtain ⟨x,rfl⟩:=Quotient.exists_rep z
  exact l_filter_bound K hK hN y x

theorem l_filter_degree (K:ℕ)(y:ZMod N→ℂ):
    lFilter K y=lPoly (2*K-1) (lCoeff K y):=rfl

theorem l_poly_real (K:ℕ)(c:ℤ→ℂ)(x:ℝ):
    lPoly K c (x:VPCircle)=∑ k∈pCut K,c k*pExp k (x:ℂ):=by
  unfold lPoly
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [vp_circle_mode,pExp]
  congr 2
  push_cast
  ring

def lLinear (K:ℕ):(ZMod N→ℂ)→ₗ[ℂ] C(VPCircle,ℂ) where
  toFun:=lFilter K
  map_add':=discrete_filter_add (2*K-1) (valleeWeight K (2*K))
  map_smul':=discrete_filter_smul (2*K-1) (valleeWeight K (2*K))

def lSampleLinear : C(VPCircle,ℂ)→ₗ[ℂ](ZMod N→ℂ) where
  toFun:=sampleComplex
  map_add':=by intro g h;ext j;rfl
  map_smul':=by intro c g;ext j;rfl

omit [NeZero N] in
theorem l_alias_unique (K:ℕ)(hK:0<K)(hN:3*K≤N)(l k:ℤ)(hl:l.natAbs≤K)
    (hk:k∈samplingBand (2*K-1))(hd:(N:ℤ)∣(l-k)):l=k:=
  sample_no_alias (2*K-1) l k (by omega) hk hd

theorem l_weight_flat (K:ℕ)(hK:0<K)(k:ℕ)(hk:k≤K):
    valleeWeight K (2*K) k=1 ∧
    2*fejerWeight (2*K) k-fejerWeight K k=1:=by
  have h:=vallee_weight_formula K (2*K) k hK (by omega)
  rw [if_pos hk] at h
  refine ⟨h,?_⟩
  unfold valleeWeight at h
  have hKr:0<(K:ℝ):=by exact_mod_cast hK
  have hden:((2*K:ℕ):ℝ)-(K:ℝ)≠0:=by push_cast;linarith
  have H:((2*K:ℕ):ℝ)*fejerWeight (2*K) k-(K:ℝ)*fejerWeight K k=((2*K:ℕ):ℝ)-(K:ℝ):=by
    simpa only [one_mul] using (div_eq_iff hden).mp h
  push_cast at H
  apply mul_left_cancel₀ hKr.ne'
  calc
    _=(2*(K:ℝ))*fejerWeight (2*K) k-(K:ℝ)*fejerWeight K k:=by ring
    _=(2*(K:ℝ))-(K:ℝ):=H
    _=_:=by ring

theorem l_reproduce_mode (K:ℕ)(hK:0<K)(hN:3*K≤N)(l:ℤ)(hl:l.natAbs≤K):
    lFilter K (sampleComplex (N:=N) (fourier l))=fourier l:=by
  unfold lFilter discreteVallee
  rw [discrete_filter_mode (2*K-1) (valleeWeight K (2*K)) l (by omega) (by omega),
    (l_weight_flat K hK l.natAbs hl).1,Complex.ofReal_one,one_smul]

/-- Math Workspace anchor: h-6f6a15c8a2bd43fd
有限 Fejér 权重公式、非负归一离散质量、准确离散卷积，范数收缩；真实无混叠充足采样条件与平坦乘子恰为1，通过线性性把纯频率再现推广至任意复系数三角多项式。 -/
theorem l_reproduce_all (K:ℕ)(hK:0<K)(hN:3*K≤N)(c:ℤ→ℂ):
    lFilter K (sampleComplex (N:=N) (lPoly K c))=lPoly K c:=by
  change lLinear K (lSampleLinear (N:=N) (lPoly K c))=lPoly K c
  unfold lPoly
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [map_smul,map_smul]
  change c k • lFilter K (sampleComplex (N:=N) (fourier k))=c k • fourier k
  rw [l_reproduce_mode K hK hN k ((sample_band_mem K k).mp hk)]

end
end MathLibrary.ApproximationTheory.StripFlatPassband
