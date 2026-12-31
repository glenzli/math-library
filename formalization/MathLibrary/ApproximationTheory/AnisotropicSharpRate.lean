-- Static Ch73.4 135–143 and complete paired Exercise4 candidate.
import MathLibrary.ApproximationTheory.AnisotropicCriticalCos
import MathLibrary.ApproximationTheory.SparseCostRate

namespace MathLibrary.ApproximationTheory.AnisotropicSharpRate
open MathLibrary.ApproximationTheory.TensorStripSeries
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakRate
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.SparseHighMode
open MathLibrary.ApproximationTheory.SparseCosLower
open MathLibrary.ApproximationTheory.SparseWorstRate
open MathLibrary.ApproximationTheory.SparseCostRate
open MathLibrary.ApproximationTheory.AnisotropicMixedDifference
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.AnisotropicCriticalGrouping
open MathLibrary.ApproximationTheory.AnisotropicGeometricRate
open MathLibrary.ApproximationTheory.AnisotropicWeightedGrid
open MathLibrary.ApproximationTheory.AnisotropicGridUpper
open MathLibrary.ApproximationTheory.AnisotropicGridLower
open MathLibrary.ApproximationTheory.AnisotropicCriticalMode
open MathLibrary.ApproximationTheory.AnisotropicCriticalCos
open Set Function Filter
open scoped BigOperators Classical Topology
noncomputable section

def hWorst {d:ℕ}(M:ℝ)(s w:Fin d→ℝ)(L:ℕ):ℝ:=sSup (gErrors M s w L)
def hNLo {d:ℕ}(s:Fin d→ℝ)(t:ℝ):ℝ:=sLo (jM s t)
def hNHi {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ):ℝ:=bC d*bGeom s t w
def hLogHi {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ):ℝ:=1+|Real.log (hNHi s t w)|+Real.log 2+(jM s t:ℝ)
def hDecayProxy {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ)(L:ℕ):ℝ:=
  (aN w L:ℝ)^(-t)*((L:ℝ)+1)^(t*((jM s t-1:ℕ):ℝ))
def hProxy {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ)(L:ℕ):ℝ:=
  (aN w L:ℝ)^(-t)*((L:ℝ)+1)^(dExp (jM s t) t)
def hCost {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ)(L:ℕ):ℝ:=
  (aN w L:ℝ)^(-t)*(1+Real.log (aN w L:ℝ))^(dExp (jM s t) t)

theorem h_nlo_pos {d:ℕ}(s:Fin d→ℝ)(t:ℝ):0<hNLo s t:=s_lower_const_pos _
theorem h_nhi_pos {d:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hw:jWeights s t w):0<hNHi s t w:=
  mul_pos (b_C_pos (b_dimension_positive hm).1) (c_cost_geom_pos hw)
theorem h_loghi_pos {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ):0<hLogHi s t w:=by
  have h:=Real.log_pos (show (1:ℝ)<2 by norm_num)
  unfold hLogHi
  positivity

theorem h_count_exponential {d:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hw:jWeights s t w)(L:ℕ):2^L≤aN w L:=by
  obtain ⟨i,hi⟩:=Finset.card_pos.mp (show 0<(jCritical s t).card from hm)
  let l:Fin d→ℕ:=fun j=>if j=i then L else 0
  have hl:mLevel l=L:=by
    unfold mLevel l
    rw [Finset.sum_ite_eq']
    simp
  have hc:jCost w l=(L:ℝ):=by
    unfold jCost
    have he:∀ j:Fin d,w j*(l j:ℝ)=if j=i then (L:ℝ) else 0:=by
      intro j
      by_cases hj:j=i
      · subst j
        simp [l,hw.1 i hi]
      · simp [l,hj]
    simp_rw [he,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have hmem:l∈jIndex w L:=(j_index_mem (j_weight_ge_one hw) L l).mpr hc.le
  have hsub:mGrid l⊆aGrid w L:=by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨l,hmem,hx⟩
  have H:=Finset.card_le_card hsub
  rw [r_tensor_card,hl] at H
  exact H

theorem h_count_pos {d:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hw:jWeights s t w)(L:ℕ):0<(aN w L:ℝ):=by
  exact_mod_cast (lt_of_lt_of_le (show 0<(2:ℕ)^L by positivity) (h_count_exponential hm hw L))

theorem h_count_upper {d L:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hw:jWeights s t w):
    (aN w L:ℝ)≤hNHi s t w*(2:ℝ)^L*((L:ℝ)+1)^(jM s t-1):=
  (b_upper hm hw L).trans_eq (by unfold hNHi;rw [add_comm 1 (L:ℝ)];ring)

theorem h_count_lower {d L:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hL:2*jM s t≤L)(hw:jWeights s t w):
    hNLo s t*(2:ℝ)^L*((L:ℝ)+1)^(jM s t-1)≤(aN w L:ℝ):=c_grid_asymp_lower hm hL hw

theorem h_log_bounds {d L:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hL:2*jM s t≤L)(hw:jWeights s t w):
    dLogLo*((L:ℝ)+1)≤1+Real.log (aN w L:ℝ) ∧
    1+Real.log (aN w L:ℝ)≤hLogHi s t w*((L:ℝ)+1):=by
  have hNp:=h_count_pos hm hw L
  have h2:(0:ℝ)<2:=by norm_num
  have hlog2:=Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hU:0<((L:ℝ)+1):=by positivity
  have hU1:1≤((L:ℝ)+1):=by linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hL1:(1:ℝ)≤L:=by exact_mod_cast (show 1≤L by omega)
  have hNexp:(2:ℝ)^L≤(aN w L:ℝ):=by exact_mod_cast h_count_exponential hm hw L
  have hlogLower:=Real.log_le_log (pow_pos h2 L) hNexp
  rw [Real.log_pow] at hlogLower
  have hLo:dLogLo*((L:ℝ)+1)≤Real.log (aN w L:ℝ):=by
    calc
      _≤dLogLo*(2*(L:ℝ)):=mul_le_mul_of_nonneg_left (by linarith) d_log_lo_pos.le
      _=(L:ℝ)*Real.log 2:=by unfold dLogLo;ring
      _≤_:=hlogLower
  have hHi:=h_nhi_pos hm hw
  have hlogUpper:=Real.log_le_log hNp (h_count_upper (L:=L) hm hw)
  rw [Real.log_mul (mul_ne_zero hHi.ne' (pow_pos h2 L).ne') (pow_pos hU (jM s t-1)).ne',
    Real.log_mul hHi.ne' (pow_pos h2 L).ne',Real.log_pow,Real.log_pow] at hlogUpper
  have hConst:Real.log (hNHi s t w)≤|Real.log (hNHi s t w)| *((L:ℝ)+1):=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hU1)
  have hTerm:(L:ℝ)*Real.log 2≤((L:ℝ)+1)*Real.log 2:=
    mul_le_mul_of_nonneg_right (by linarith) hlog2.le
  have hD:((jM s t-1:ℕ):ℝ)≤(jM s t:ℝ):=by exact_mod_cast Nat.sub_le (jM s t) 1
  have hlogU:Real.log ((L:ℝ)+1)≤((L:ℝ)+1):=(Real.log_le_sub_one_of_pos hU).trans (by linarith)
  have hDim:((jM s t-1:ℕ):ℝ)*Real.log ((L:ℝ)+1)≤(jM s t:ℝ)*((L:ℝ)+1):=
    (mul_le_mul_of_nonneg_left hlogU (by positivity)).trans (mul_le_mul_of_nonneg_right hD hU.le)
  refine ⟨by linarith,?_⟩
  calc
    _≤1+Real.log (hNHi s t w)+(L:ℝ)*Real.log 2+((jM s t-1:ℕ):ℝ)*Real.log ((L:ℝ)+1):=by linarith
    _≤((L:ℝ)+1)+|Real.log (hNHi s t w)| *((L:ℝ)+1)+((L:ℝ)+1)*Real.log 2+(jM s t:ℝ)*((L:ℝ)+1):=by linarith
    _=_:=by unfold hLogHi;ring

theorem h_decay_compare {d L:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hL:2*jM s t≤L)(ht:1<t)(hw:jWeights s t w):
    (hNLo s t)^t*hDecayProxy s t w L≤mDecay t L ∧
    mDecay t L≤(hNHi s t w)^t*hDecayProxy s t w L:=by
  have hU:0<(L:ℝ)+1:=by positivity
  have hLo:=h_nlo_pos s t
  have hHi:=h_nhi_pos hm hw
  have hN:=h_count_pos hm hw L
  have hExp: -t≤0:=by linarith
  have h1:=Real.rpow_le_rpow_of_nonpos
    (show 0<hNLo s t*(2:ℝ)^L*((L:ℝ)+1)^(jM s t-1) by positivity) (h_count_lower hm hL hw) hExp
  have h2:=Real.rpow_le_rpow_of_nonpos hN (h_count_upper (L:=L) hm hw) hExp
  constructor
  · calc
      _≤(hNLo s t)^t*((hNLo s t*(2:ℝ)^L*((L:ℝ)+1)^(jM s t-1))^(-t)*
        ((L:ℝ)+1)^(t*((jM s t-1:ℕ):ℝ))):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      _=_:=d_scaled_decay (hNLo s t) hLo (jM s t) L t
  · calc
      _=(hNHi s t w)^t*((hNHi s t w*(2:ℝ)^L*((L:ℝ)+1)^(jM s t-1))^(-t)*
        ((L:ℝ)+1)^(t*((jM s t-1:ℕ):ℝ))):=(d_scaled_decay (hNHi s t w) hHi (jM s t) L t).symm
      _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)

theorem h_proxy_factor {d:ℕ}(s w:Fin d→ℝ)(t:ℝ)(L:ℕ):
    hProxy s t w L=hDecayProxy s t w L*((L:ℝ)+1)^(jM s t-1):=by
  have hU:0<(L:ℝ)+1:=by positivity
  unfold hProxy hDecayProxy dExp
  rw [←Real.rpow_natCast ((L:ℝ)+1) (jM s t-1),mul_assoc,←Real.rpow_add hU]
  congr 2
  ring

theorem h_proxy_bounds {d L:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hL:2*jM s t≤L)(ht:1<t)(hw:jWeights s t w):
    (hNLo s t)^t*hProxy s t w L≤dBase (jM s t) t L ∧
    dBase (jM s t) t L≤(hNHi s t w)^t*hProxy s t w L:=by
  have H:=h_decay_compare hm hL ht hw
  constructor
  · rw [h_proxy_factor,dBase,←mul_assoc,mul_comm (((L:ℝ)+1)^(jM s t-1)) (mDecay t L)]
    exact mul_le_mul_of_nonneg_right H.1 (by positivity)
  · rw [h_proxy_factor,dBase,←mul_assoc,mul_comm (((L:ℝ)+1)^(jM s t-1)) (mDecay t L)]
    exact mul_le_mul_of_nonneg_right H.2 (by positivity)

theorem h_log_proxy_bounds {d L:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hL:2*jM s t≤L)(ht:1<t)(hw:jWeights s t w):
    dLogLo^(dExp (jM s t) t)*hProxy s t w L≤hCost s t w L ∧
    hCost s t w L≤(hLogHi s t w)^(dExp (jM s t) t)*hProxy s t w L:=by
  have H:=h_log_bounds hm hL hw
  have hU:0<(L:ℝ)+1:=by positivity
  have hT:0≤1+Real.log (aN w L:ℝ):=le_trans (mul_nonneg d_log_lo_pos.le hU.le) H.1
  have hE:=d_exp_nonneg (jM s t) ht
  have h1:=Real.rpow_le_rpow (mul_nonneg d_log_lo_pos.le hU.le) H.1 hE
  have h2:=Real.rpow_le_rpow hT H.2 hE
  rw [Real.mul_rpow d_log_lo_pos.le hU.le] at h1
  rw [Real.mul_rpow (h_loghi_pos s t w).le hU.le] at h2
  unfold hProxy hCost
  constructor
  · calc
      _=(aN w L:ℝ)^(-t)*(dLogLo^(dExp (jM s t) t)*((L:ℝ)+1)^(dExp (jM s t) t)):=by ring
      _≤_:=mul_le_mul_of_nonneg_left h1 (by positivity)
  · calc
      _≤(aN w L:ℝ)^(-t)*((hLogHi s t w)^(dExp (jM s t) t)*((L:ℝ)+1)^(dExp (jM s t) t)):=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _=_:=by ring

def hCostLo {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ):ℝ:=(hNLo s t)^t/(hLogHi s t w)^(dExp (jM s t) t)
def hCostHi {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ):ℝ:=(hNHi s t w)^t/dLogLo^(dExp (jM s t) t)

theorem h_costlo_pos {d:ℕ}(s w:Fin d→ℝ)(t:ℝ):0<hCostLo s t w:=
  div_pos (Real.rpow_pos_of_pos (h_nlo_pos s t) _) (Real.rpow_pos_of_pos (h_loghi_pos s t w) _)

theorem h_costhi_pos {d:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hw:jWeights s t w):0<hCostHi s t w:=
  div_pos (Real.rpow_pos_of_pos (h_nhi_pos hm hw) _) (Real.rpow_pos_of_pos d_log_lo_pos _)

theorem h_cost_base {d L:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hL:2*jM s t≤L)(ht:1<t)(hw:jWeights s t w):
    hCostLo s t w*hCost s t w L≤dBase (jM s t) t L ∧
    dBase (jM s t) t L≤hCostHi s t w*hCost s t w L:=by
  have H:=h_proxy_bounds hm hL ht hw
  have J:=h_log_proxy_bounds hm hL ht hw
  constructor
  · calc
      _≤hCostLo s t w*((hLogHi s t w)^(dExp (jM s t) t)*hProxy s t w L):=
        mul_le_mul_of_nonneg_left J.2 (h_costlo_pos s w t).le
      _=(hNLo s t)^t*hProxy s t w L:=by
        unfold hCostLo
        field_simp [(Real.rpow_pos_of_pos (h_loghi_pos s t w) (dExp (jM s t) t)).ne']
      _≤_:=H.1
  · calc
      _≤(hNHi s t w)^t*hProxy s t w L:=H.2
      _=hCostHi s t w*(dLogLo^(dExp (jM s t) t)*hProxy s t w L):=by
        unfold hCostHi
        field_simp [(Real.rpow_pos_of_pos d_log_lo_pos (dExp (jM s t) t)).ne']
      _≤_:=mul_le_mul_of_nonneg_left J.1 (h_costhi_pos hm hw).le

theorem h_errors_nonempty {d:ℕ}{M:ℝ}(hM:0≤M)(s w:Fin d→ℝ)(L:ℕ):(gErrors M s w L).Nonempty:=
  ⟨_,gCoeff M s 0 L,g_coeff_class hM s 0 L,rfl⟩

theorem h_worst_upper {d L:ℕ}{M:ℝ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hM:0≤M)(ht:1<t)
    (hs:∀ i,1<s i)(hw:jWeights s t w):
    hWorst M s w L≤qConstant s t w*M*dBase (jM s t) t L:=by
  apply csSup_le (h_errors_nonempty hM s w L)
  rintro e ⟨c,hc,rfl⟩
  calc
    _≤M*qConstant s t w*(1+(L:ℝ))^(jM s t-1)*(2:ℝ)^(-t*(L:ℝ)):=q_bound hm ht hM hs hw c hc L
    _=_:=by unfold dBase mDecay;rw [add_comm 1 (L:ℝ)];ring

theorem h_worst_lower {d L:ℕ}{M:ℝ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hL:2*jM s t≤L)(hM:0≤M)
    (ht:1<t)(hs:∀ i,1<s i)(hw:jWeights s t w):
    xLo (jM s t) t*M*dBase (jM s t) t L≤hWorst M s w L:=by
  calc
    _=2*M*((((L:ℝ)+1)/2)^(jM s t-1)/((jM s t-1).factorial:ℝ))*mDecay t (L+1):=by
      unfold xLo dBase
      rw [p_decay_add,div_pow]
      have h₂:(2:ℝ)^(jM s t-1)≠0:=by positivity
      have hf:((jM s t-1).factorial:ℝ)≠0:=by positivity
      field_simp [h₂,hf]
    _≤2*M*(L.choose (jM s t-1):ℝ)*mDecay t (L+1):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (x_choose_lower hm hL) (by positivity)) (m_decay_nonneg t _)
    _≤_:=g_worst_lower hm (by omega) hM ht hs hw

theorem h_cost_worst {d L:ℕ}{M:ℝ}{s w:Fin d→ℝ}{t:ℝ}(hm:0<jM s t)(hL:2*jM s t≤L)(hM:0≤M)
    (ht:1<t)(hs:∀ i,1<s i)(hw:jWeights s t w):
    (xLo (jM s t) t*hCostLo s t w)*M*hCost s t w L≤hWorst M s w L ∧
    hWorst M s w L≤(qConstant s t w*hCostHi s t w)*M*hCost s t w L:=by
  have H:=h_cost_base hm hL ht hw
  have hp:0<qConstant s t w:=q_constant_pos (by linarith) hw
  constructor
  · calc
      _=(xLo (jM s t) t*M)*(hCostLo s t w*hCost s t w L):=by ring
      _≤(xLo (jM s t) t*M)*dBase (jM s t) t L:=mul_le_mul_of_nonneg_left H.1 (mul_nonneg (x_lo_pos _ _).le hM)
      _≤_:=h_worst_lower hm hL hM ht hs hw
  · calc
      _≤(qConstant s t w*M)*dBase (jM s t) t L:=h_worst_upper hm hM ht hs hw
      _≤(qConstant s t w*M)*(hCostHi s t w*hCost s t w L):=mul_le_mul_of_nonneg_left H.2 (mul_nonneg hp.le hM)
      _=_:=by ring

theorem h_one_critical {d:ℕ}{s w:Fin d→ℝ}{t:ℝ}(hm:jM s t=1)(L:ℕ):
    hCost s t w L=(aN w L:ℝ)^(-t):=by
  simp [hCost,dExp,hm]

theorem h_all_equal {d:ℕ}(hd:0<d){s w:Fin d→ℝ}{t:ℝ}(he:∀ i,s i=t)
    (hw:jWeights s (jMinimum hd s) w):
    jMinimum hd s=t ∧ jM s t=d ∧ w=(fun _=>1) ∧
    (∀ L,aN w L=rN d L) ∧
    (∀ L(f:(Fin d→ℝ)→ℂ),jRule w L f=oA L f) ∧
    (∀ M L,hWorst M s w L=xWorst d M t L) ∧
    (∀ L,hCost s t w L=dCostRate d t L):=by
  obtain ⟨i,hi⟩:=j_min_attain hd s
  have hmin:jMinimum hd s=t:=hi.symm.trans (he i)
  rw [hmin] at hw
  have hcrit:jCritical s t=Finset.univ:=by
    ext i
    simp [j_critical_mem,he i]
  have hm:jM s t=d:=by simp [jM,hcrit]
  have hw1:w=(fun _=>1):=by
    funext i
    exact hw.1 i (by rw [hcrit];exact Finset.mem_univ _)
  refine ⟨hmin,hm,hw1,fun L=>by rw [hw1,a_card_ones],fun L f=>by rw [hw1,j_ones_rule],?_,?_⟩
  · intro M L
    have hclass:∀ c:(Fin d→ℤ)→ℂ,hClass M s c↔zClass M t c:=by
      intro c
      have hmaj:∀ k:Fin d→ℤ,hMajor s k=zMajor t k:=by
        intro k
        unfold hMajor zMajor
        exact Finset.prod_congr rfl (fun i _=>by rw [he i])
      simp only [hClass,zClass,hmaj]
    unfold hWorst xWorst
    congr 1
    ext e
    constructor
    · rintro ⟨c,hc,rfl⟩
      exact ⟨zFun c,⟨c,(hclass c).mp hc,rfl⟩,by rw [hw1,j_ones_rule]⟩
    · rintro ⟨f,⟨c,hc,rfl⟩,rfl⟩
      exact ⟨c,(hclass c).mpr hc,by rw [hw1,j_ones_rule]⟩
  · intro L
    simp only [hCost,dCostRate,hm,hw1,a_card_ones]

-- Complete source 135–143 via explicit positive uniform constants at fixed parameters.
/-- Math Workspace anchor: h-1f8a316a9672e6a7
真实计划节点数 N_L=aN w L、真实固定带权规则的最坏误差上确界，在固定参数下对全部 M≥0,L≥2m 存在严格正双边常数，使误差与 M N_L^(−s)(1+log N_L)^((s+1)(m−1)) 同阶；m=1时无对数因子，全部指数相等时真实网格、规则和最坏误差精确退化到第72章。 -/
theorem h_sharp_complete {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hs:∀ i,1<s i)(hw:jWeights s (jMinimum hd s) w):
    let t:=jMinimum hd s
    (∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ L≥2*jM s t,∀ M≥0,
      a*M*((aN w L:ℝ)^(-t)*(1+Real.log (aN w L:ℝ))^((t+1)*((jM s t-1:ℕ):ℝ)))≤hWorst M s w L ∧
      hWorst M s w L≤b*M*((aN w L:ℝ)^(-t)*(1+Real.log (aN w L:ℝ))^((t+1)*((jM s t-1:ℕ):ℝ)))) ∧
    (jM s t=1→∀ L,hCost s t w L=(aN w L:ℝ)^(-t)) ∧
    (∀ u:ℝ,(∀ i,s i=u)→jM s u=d ∧ w=(fun _=>1) ∧
      (∀ L,aN w L=rN d L) ∧ (∀ M L,hWorst M s w L=xWorst d M u L) ∧
      (∀ L,hCost s u w L=dCostRate d u L)):=by
  dsimp only
  have hm:0<jM s (jMinimum hd s):=j_m_pos hd s
  have ht:=j_min_gt_one hd hs
  refine ⟨⟨xLo _ _*hCostLo s _ w,qConstant s _ w*hCostHi s _ w,
    mul_pos (x_lo_pos _ _) (h_costlo_pos s w _),
    mul_pos (q_constant_pos (by linarith) hw) (h_costhi_pos hm hw),
    fun L hL M hM=>h_cost_worst hm hL hM ht hs hw⟩,h_one_critical,?_⟩
  intro u he
  obtain ⟨_,hm',hw',hn,_,herr,hcost⟩:=h_all_equal hd he hw
  exact ⟨hm',hw',hn,herr,hcost⟩

-- Full exercise4: the exact critical support construction from the two closed preceding
-- source objects, L-order, grid order, log and decay conversions, and final N-order.
/-- Math Workspace anchor: h-ec8e3be09223ea2f
完整配答4：实际临界模式/子集非零支持与预算、正负频率互斥和精确计数、实余弦系数及真实积分/同号求积、逐模式幅值及合计锐下界；实际最坏误差L阶、实际节点数双边阶、1+log N与1+L比较、衰减转换和最终按N计量的双边正数量阶。 -/
theorem h_ex4 {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hs:∀ i,1<s i)(hw:jWeights s (jMinimum hd s) w):
    let t:=jMinimum hd s
    (∀ L,∀ u∈tPos (jM s t) L,
      (∀ i:↥(jCritical s t),gFreq s t u i=((2^(u (lCritEquiv s t i)-1):ℕ):ℤ)) ∧
      (∀ i:↥(jSmooth s t),gFreq s t u i=0) ∧
      (∀ S:Finset (Fin (jM s t)),mD (cEmbed s t (tSelect u S)) (vBasis (gFreq s t u))=(-1:ℂ)^S.card) ∧
      (∀ p:Fin d→ℕ,mD p (vBasis (gFreq s t u))≠0→∃ S:Finset (Fin (jM s t)),p=cEmbed s t (tSelect u S)) ∧
      (∀ S:Finset (Fin (jM s t)),cEmbed s t (tSelect u S)∈jIndex w L↔S≠Finset.univ) ∧
      jRule w L (vBasis (gFreq s t u))=(-1:ℂ)^(jM s t+1) ∧
      zI (vBasis (gFreq s t u))=0 ∧
      jRule w L (vBasis (-gFreq s t u))=(-1:ℂ)^(jM s t+1) ∧
      zI (vBasis (-gFreq s t u))=0) ∧
    (∀ L≥jM s t-1,∀ M≥0,
      (tPos (jM s t) L).card=L.choose (jM s t-1) ∧
      (gModes s t L).card=2*L.choose (jM s t-1) ∧
      Set.InjOn (gFreq s t) (↑(tPos (jM s t) L):Set (Fin (jM s t)→ℕ)) ∧
      Disjoint (gPositive s t L) (gNegative s t L) ∧
      (∀ u∈tPos (jM s t) L,mDecay t (L+1)≤zMajor t (tFreq u)) ∧
      hClass M s (gCoeff M s t L) ∧
      (∀ x,zFun (gCoeff M s t L) x=(gCos M s t L x:ℂ)) ∧
      (∀ k,zCoeff (fun x=>(gCos M s t L x:ℂ)) k=if k∈gModes s t L then ((M*hMajor s k:ℝ):ℂ) else 0) ∧
      zI (fun x=>(gCos M s t L x:ℂ))=0 ∧
      jRule w L (fun x=>(gCos M s t L x:ℂ))=((∑ k∈gModes s t L,M*hMajor s k:ℝ):ℂ)*(-1:ℂ)^(jM s t+1) ∧
      2*M*(L.choose (jM s t-1):ℝ)*mDecay t (L+1)≤hWorst M s w L) ∧
    (∃ a b A B c e C D:ℝ,0<a ∧ 0<b ∧ 0<A ∧ 0<B ∧ 0<c ∧ 0<e ∧ 0<C ∧ 0<D ∧
      ∀ L≥2*jM s t,
        A*(2:ℝ)^L*((L:ℝ)+1)^(jM s t-1)≤(aN w L:ℝ) ∧
        (aN w L:ℝ)≤B*(2:ℝ)^L*((L:ℝ)+1)^(jM s t-1) ∧
        c*((L:ℝ)+1)≤1+Real.log (aN w L:ℝ) ∧
        1+Real.log (aN w L:ℝ)≤e*((L:ℝ)+1) ∧
        A^t*((aN w L:ℝ)^(-t)*((L:ℝ)+1)^(t*((jM s t-1:ℕ):ℝ)))≤mDecay t L ∧
        mDecay t L≤B^t*((aN w L:ℝ)^(-t)*((L:ℝ)+1)^(t*((jM s t-1:ℕ):ℝ))) ∧
        (∀ M≥0,
          C*M*((L:ℝ)+1)^(jM s t-1)*mDecay t L≤hWorst M s w L ∧
          hWorst M s w L≤D*M*((L:ℝ)+1)^(jM s t-1)*mDecay t L ∧
          a*M*((aN w L:ℝ)^(-t)*(1+Real.log (aN w L:ℝ))^((t+1)*((jM s t-1:ℕ):ℝ)))≤hWorst M s w L ∧
          hWorst M s w L≤b*M*((aN w L:ℝ)^(-t)*(1+Real.log (aN w L:ℝ))^((t+1)*((jM s t-1:ℕ):ℝ))))) :=by
  dsimp only
  have hm:0<jM s (jMinimum hd s):=j_m_pos hd s
  have ht:=j_min_gt_one hd hs
  refine ⟨?_,?_,?_⟩
  · intro L u hu
    obtain ⟨h1,h2,h3,h0,h4,h5,h6,h7,h8⟩:=f_mode_complete hm hw u hu
    exact ⟨h1,h2,h3,h0,h4,h5,h6,h7,h8⟩
  · intro L hL M hM
    exact ⟨t_pos_card hm hL,g_modes_card hm hL,g_pos_inj s _ L,g_disjoint hm L,
      fun u hu=>w_major_lower ht u hu,g_coeff_class hM s _ L,
      g_cos_real hm M L,g_cos_coeff hm hM hs L,g_cos_integral hm hM hs L,
      g_rule_exact hm hM hs hw L,g_worst_lower hm hL hM ht hs hw⟩
  · let t:=jMinimum hd s
    refine ⟨xLo (jM s t) t*hCostLo s t w,qConstant s t w*hCostHi s t w,hNLo s t,hNHi s t w,
      dLogLo,hLogHi s t w,xLo (jM s t) t,qConstant s t w,
      mul_pos (x_lo_pos _ _) (h_costlo_pos s w t),
      mul_pos (q_constant_pos (by linarith) hw) (h_costhi_pos hm hw),
      h_nlo_pos s t,h_nhi_pos hm hw,d_log_lo_pos,h_loghi_pos s t w,x_lo_pos (jM s t) t,
      q_constant_pos (by linarith) hw,fun L hL=>?_⟩
    obtain ⟨hlog1,hlog2⟩:=h_log_bounds hm hL hw
    obtain ⟨hd1,hd2⟩:=h_decay_compare hm hL ht hw
    refine ⟨h_count_lower hm hL hw,h_count_upper hm hw,hlog1,hlog2,hd1,hd2,fun M hM=>?_⟩
    exact ⟨by simpa only [dBase,mul_assoc] using h_worst_lower hm hL hM ht hs hw,
      by simpa only [dBase,mul_assoc] using h_worst_upper hm hM ht hs hw,
      (h_cost_worst hm hL hM ht hs hw).1,(h_cost_worst hm hL hM ht hs hw).2⟩

end
end MathLibrary.ApproximationTheory.AnisotropicSharpRate
