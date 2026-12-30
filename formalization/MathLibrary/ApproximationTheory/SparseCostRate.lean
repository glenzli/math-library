import MathLibrary.ApproximationTheory.SparseTwoNoiseExample

namespace MathLibrary.ApproximationTheory.SparseCostRate
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.SparseCosLower
open MathLibrary.ApproximationTheory.SparseWorstRate
open MathLibrary.ApproximationTheory.SparseCombinationNoise
open Set Function Filter
open scoped BigOperators Classical Topology
noncomputable section

def dLogLo:ℝ:=Real.log 2/2

def dLogHi (d:ℕ):ℝ:=1+|Real.log (sHi d)|+Real.log 2+(d:ℝ)

def dExp (d:ℕ)(s:ℝ):ℝ:=(s+1)*((d-1:ℕ):ℝ)

def dDecayProxy (d:ℕ)(s:ℝ)(L:ℕ):ℝ:=
  (rN d L:ℝ)^(-s)*((L:ℝ)+1)^(s*((d-1:ℕ):ℝ))

def dBase (d:ℕ)(s:ℝ)(L:ℕ):ℝ:=((L:ℝ)+1)^(d-1)*mDecay s L

def dProxy (d:ℕ)(s:ℝ)(L:ℕ):ℝ:=
  (rN d L:ℝ)^(-s)*((L:ℝ)+1)^(dExp d s)

def dCostRate (d:ℕ)(s:ℝ)(L:ℕ):ℝ:=
  (rN d L:ℝ)^(-s)*(1+Real.log (rN d L:ℝ))^(dExp d s)

theorem d_log_lo_pos:0<dLogLo:=div_pos (Real.log_pos (by norm_num)) (by norm_num)

theorem d_log_hi_pos (d:ℕ):0<dLogHi d:=by
  have h:=Real.log_pos (show (1:ℝ)<2 by norm_num)
  unfold dLogHi
  positivity

theorem d_exp_nonneg (d:ℕ){s:ℝ}(hs:1<s):0≤dExp d s:=by
  unfold dExp
  positivity

theorem d_count_exponential {d:ℕ}(hd:0<d)(L:ℕ):2^L≤rN d L:=by
  let i:Fin d:=⟨0,hd⟩
  let l:Fin d→ℕ:=fun j=>if j=i then L else 0
  have hl:mLevel l=L:=by
    unfold mLevel l
    rw [Finset.sum_ite_eq']
    simp
  have h:=Finset.card_le_card (a_grid_sub (L:=L) l hl.le)
  rw [r_tensor_card,hl] at h
  exact h

theorem d_count_pos {d:ℕ}(hd:0<d)(L:ℕ):0<(rN d L:ℝ):=by
  exact_mod_cast (lt_of_lt_of_le (show 0<(2:ℕ)^L by positivity) (d_count_exponential hd L))

theorem d_log_bounds {d L:ℕ}(hd:0<d)(hL:2*d≤L):
    dLogLo*((L:ℝ)+1)≤Real.log (rN d L:ℝ) ∧
    Real.log (rN d L:ℝ)≤(dLogHi d-1)*((L:ℝ)+1) ∧
    dLogLo*((L:ℝ)+1)≤1+Real.log (rN d L:ℝ) ∧
    1+Real.log (rN d L:ℝ)≤dLogHi d*((L:ℝ)+1):=by
  have hNp:=d_count_pos hd L
  have h2:(0:ℝ)<2:=by norm_num
  have hlog2:=Real.log_pos (show (1:ℝ)<2 by norm_num)
  have hU:0<((L:ℝ)+1):=by positivity
  have hU1:1≤((L:ℝ)+1):=by linarith [Nat.cast_nonneg (α:=ℝ) L]
  have hL1:(1:ℝ)≤L:=by exact_mod_cast (show 1≤L by omega)
  have hNexp:(2:ℝ)^L≤(rN d L:ℝ):=by exact_mod_cast d_count_exponential hd L
  have hlogLower:=Real.log_le_log (pow_pos h2 L) hNexp
  rw [Real.log_pow] at hlogLower
  have hLo:dLogLo*((L:ℝ)+1)≤Real.log (rN d L:ℝ):=by
    calc
      _≤dLogLo*(2*(L:ℝ)):=mul_le_mul_of_nonneg_left (by linarith) d_log_lo_pos.le
      _=(L:ℝ)*Real.log 2:=by unfold dLogLo;ring
      _≤_:=hlogLower
  have hSHi:=s_upper_const_pos hd
  have hlogUpper:=Real.log_le_log hNp (s_grid_asymp_upper (L:=L) hd)
  rw [Real.log_mul (mul_ne_zero hSHi.ne' (pow_pos h2 L).ne') (pow_pos hU (d-1)).ne',
    Real.log_mul hSHi.ne' (pow_pos h2 L).ne',Real.log_pow,Real.log_pow] at hlogUpper
  have hConst:Real.log (sHi d)≤|Real.log (sHi d)| *((L:ℝ)+1):=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hU1)
  have hTerm:(L:ℝ)*Real.log 2≤((L:ℝ)+1)*Real.log 2:=
    mul_le_mul_of_nonneg_right (by linarith) hlog2.le
  have hD:((d-1:ℕ):ℝ)≤(d:ℝ):=by exact_mod_cast Nat.sub_le d 1
  have hlogU:Real.log ((L:ℝ)+1)≤((L:ℝ)+1):=(Real.log_le_sub_one_of_pos hU).trans (by linarith)
  have hDim:((d-1:ℕ):ℝ)*Real.log ((L:ℝ)+1)≤(d:ℝ)*((L:ℝ)+1):=
    (mul_le_mul_of_nonneg_left hlogU (by positivity)).trans (mul_le_mul_of_nonneg_right hD hU.le)
  have hHi:Real.log (rN d L:ℝ)≤(dLogHi d-1)*((L:ℝ)+1):=by
    calc
      _≤Real.log (sHi d)+(L:ℝ)*Real.log 2+((d-1:ℕ):ℝ)*Real.log ((L:ℝ)+1):=hlogUpper
      _≤|Real.log (sHi d)| *((L:ℝ)+1)+((L:ℝ)+1)*Real.log 2+(d:ℝ)*((L:ℝ)+1):=by linarith
      _=_:=by unfold dLogHi;ring
  refine ⟨hLo,hHi,?_,?_⟩
  · linarith
  · calc
      _≤((L:ℝ)+1)+(dLogHi d-1)*((L:ℝ)+1):=by linarith
      _=_:=by ring

theorem d_scaled_decay (c:ℝ)(hc:0<c)(d L:ℕ)(s:ℝ):
    c^s*((c*(2:ℝ)^L*((L:ℝ)+1)^(d-1))^(-s)*
      ((L:ℝ)+1)^(s*((d-1:ℕ):ℝ)))=mDecay s L:=by
  have hU:0<(L:ℝ)+1:=by positivity
  rw [Real.mul_rpow (mul_nonneg hc.le (by positivity)) (by positivity),
    Real.mul_rpow hc.le (by positivity),
    ←Real.rpow_natCast_mul (x:=2) (by norm_num) L (-s),
    ←Real.rpow_natCast_mul (x:=(L:ℝ)+1) hU.le (d-1) (-s)]
  rw [show (L:ℝ)*(-s)= -s*(L:ℝ) by ring,
    show ((d-1:ℕ):ℝ)*(-s)= -(s*((d-1:ℕ):ℝ)) by ring]
  calc
    _=(c^s*c^(-s))*((2:ℝ)^(-s*(L:ℝ)))*
        (((L:ℝ)+1)^(-(s*((d-1:ℕ):ℝ)))*((L:ℝ)+1)^(s*((d-1:ℕ):ℝ))):=by ring
    _=_:=by
      rw [←Real.rpow_add hc,←Real.rpow_add hU,add_neg_cancel,neg_add_cancel,Real.rpow_zero,Real.rpow_zero]
      simp [mDecay]

theorem d_decay_comparison {d L:ℕ}{s:ℝ}(hd:0<d)(hL:2*d≤L)(hs:1<s):
    (sLo d)^s*dDecayProxy d s L≤mDecay s L ∧
    mDecay s L≤(sHi d)^s*dDecayProxy d s L:=by
  have hU:0<(L:ℝ)+1:=by positivity
  have hLo:=s_lower_const_pos d
  have hHi:=s_upper_const_pos hd
  have hN:=d_count_pos hd L
  have hExp: -s≤0:=by linarith
  have h1:=Real.rpow_le_rpow_of_nonpos
    (show 0<sLo d*(2:ℝ)^L*((L:ℝ)+1)^(d-1) by positivity) (s_grid_asymp_lower hd hL) hExp
  have h2:=Real.rpow_le_rpow_of_nonpos hN (s_grid_asymp_upper (L:=L) hd) hExp
  constructor
  · calc
      _≤(sLo d)^s*((sLo d*(2:ℝ)^L*((L:ℝ)+1)^(d-1))^(-s)*
        ((L:ℝ)+1)^(s*((d-1:ℕ):ℝ))):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      _=_:=d_scaled_decay (sLo d) hLo d L s
  · calc
      _=(sHi d)^s*((sHi d*(2:ℝ)^L*((L:ℝ)+1)^(d-1))^(-s)*
        ((L:ℝ)+1)^(s*((d-1:ℕ):ℝ))):=(d_scaled_decay (sHi d) hHi d L s).symm
      _≤_:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)

theorem d_proxy_factor (d L:ℕ)(s:ℝ):
    dProxy d s L=dDecayProxy d s L*((L:ℝ)+1)^(d-1):=by
  have hU:0<(L:ℝ)+1:=by positivity
  unfold dProxy dDecayProxy dExp
  rw [←Real.rpow_natCast ((L:ℝ)+1) (d-1),mul_assoc,←Real.rpow_add hU]
  congr 2
  ring

theorem d_proxy_bounds {d L:ℕ}{s:ℝ}(hd:0<d)(hL:2*d≤L)(hs:1<s):
    (sLo d)^s*dProxy d s L≤dBase d s L ∧
    dBase d s L≤(sHi d)^s*dProxy d s L:=by
  have H:=d_decay_comparison hd hL hs
  constructor
  · rw [d_proxy_factor,dBase,←mul_assoc,mul_comm (((L:ℝ)+1)^(d-1)) (mDecay s L)]
    exact mul_le_mul_of_nonneg_right H.1 (by positivity)
  · rw [d_proxy_factor,dBase,←mul_assoc,mul_comm (((L:ℝ)+1)^(d-1)) (mDecay s L)]
    exact mul_le_mul_of_nonneg_right H.2 (by positivity)

theorem d_log_proxy_bounds {d L:ℕ}{s:ℝ}(hd:0<d)(hL:2*d≤L)(hs:1<s):
    dLogLo^(dExp d s)*dProxy d s L≤dCostRate d s L ∧
    dCostRate d s L≤(dLogHi d)^(dExp d s)*dProxy d s L:=by
  have H:=d_log_bounds hd hL
  have hU:0<(L:ℝ)+1:=by positivity
  have hT:0≤1+Real.log (rN d L:ℝ):=
    le_trans (mul_nonneg d_log_lo_pos.le hU.le) H.2.2.1
  have hE:=d_exp_nonneg d hs
  have h1:=Real.rpow_le_rpow (mul_nonneg d_log_lo_pos.le hU.le) H.2.2.1 hE
  have h2:=Real.rpow_le_rpow hT H.2.2.2 hE
  rw [Real.mul_rpow d_log_lo_pos.le hU.le] at h1
  rw [Real.mul_rpow (d_log_hi_pos d).le hU.le] at h2
  unfold dProxy dCostRate
  constructor
  · calc
      _=(rN d L:ℝ)^(-s)*(dLogLo^(dExp d s)*((L:ℝ)+1)^(dExp d s)):=by ring
      _≤_:=mul_le_mul_of_nonneg_left h1 (by positivity)
  · calc
      _≤(rN d L:ℝ)^(-s)*((dLogHi d)^(dExp d s)*((L:ℝ)+1)^(dExp d s)):=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      _=_:=by ring

def dCostLo (d:ℕ)(s:ℝ):ℝ:=(sLo d)^s/(dLogHi d)^(dExp d s)

def dCostHi (d:ℕ)(s:ℝ):ℝ:=(sHi d)^s/dLogLo^(dExp d s)

theorem d_cost_lo_pos (d:ℕ)(s:ℝ):0<dCostLo d s:=by
  unfold dCostLo
  exact div_pos (Real.rpow_pos_of_pos (s_lower_const_pos d) _) (Real.rpow_pos_of_pos (d_log_hi_pos d) _)

theorem d_cost_hi_pos {d:ℕ}(hd:0<d)(s:ℝ):0<dCostHi d s:=by
  unfold dCostHi
  exact div_pos (Real.rpow_pos_of_pos (s_upper_const_pos hd) _) (Real.rpow_pos_of_pos d_log_lo_pos _)

theorem d_cost_base {d L:ℕ}{s:ℝ}(hd:0<d)(hL:2*d≤L)(hs:1<s):
    dCostLo d s*dCostRate d s L≤dBase d s L ∧
    dBase d s L≤dCostHi d s*dCostRate d s L:=by
  have H:=d_proxy_bounds hd hL hs
  have J:=d_log_proxy_bounds hd hL hs
  constructor
  · calc
      _≤dCostLo d s*((dLogHi d)^(dExp d s)*dProxy d s L):=
        mul_le_mul_of_nonneg_left J.2 (d_cost_lo_pos d s).le
      _=(sLo d)^s*dProxy d s L:=by
        unfold dCostLo
        field_simp [(Real.rpow_pos_of_pos (d_log_hi_pos d) (dExp d s)).ne']
      _≤_:=H.1
  · calc
      _≤(sHi d)^s*dProxy d s L:=H.2
      _=dCostHi d s*(dLogLo^(dExp d s)*dProxy d s L):=by
        unfold dCostHi
        field_simp [(Real.rpow_pos_of_pos d_log_lo_pos (dExp d s)).ne']
      _≤_:=mul_le_mul_of_nonneg_left J.1 (d_cost_hi_pos hd s).le

theorem d_cost_worst {d L:ℕ}{M s:ℝ}(hd:0<d)(hL:2*d≤L)(hM:0≤M)(hs:1<s):
    (xLo d s*dCostLo d s)*M*dCostRate d s L≤xWorst d M s L ∧
    xWorst d M s L≤(xHi d s*dCostHi d s)*M*dCostRate d s L:=by
  have H:=d_cost_base hd hL hs
  constructor
  · calc
      _=(xLo d s*M)*(dCostLo d s*dCostRate d s L):=by ring
      _≤(xLo d s*M)*dBase d s L:=mul_le_mul_of_nonneg_left H.1 (mul_nonneg (x_lo_pos d s).le hM)
      _≤_:=by simpa only [dBase,mul_assoc] using x_worst_lower_order hd hL hM hs
  · calc
      _≤(xHi d s*M)*dBase d s L:=by simpa only [dBase,mul_assoc] using x_worst_upper_order (L:=L) hd hM hs
      _≤(xHi d s*M)*(dCostHi d s*dCostRate d s L):=mul_le_mul_of_nonneg_left H.2 (mul_nonneg (x_hi_pos d s).le hM)
      _=_:=by ring

/-- Math Workspace anchor: h-b6192445b2b1e02d
实际全部稀疏采样节点数 N_L=rN d L 固定d>0,s>1的双边阶，log N_L 与 L+1 双边正比例；实际 xWorst 为真实函数类与固定规则A_L的无噪上确界，对所有 M≥0 和 L≥2d 具有正双边常数乘 M N_L^(−s)(1+log N_L)^((s+1)(d−1))。 -/
theorem d_cost_asymptotic {d:ℕ}{s:ℝ}(hd:0<d)(hs:1<s):
    ∃ a b c e:ℝ,0<a ∧ 0<b ∧ 0<c ∧ 0<e ∧ ∀ L≥2*d,
      (sLo d*(2:ℝ)^L*((L:ℝ)+1)^(d-1)≤(rN d L:ℝ) ∧
        (rN d L:ℝ)≤sHi d*(2:ℝ)^L*((L:ℝ)+1)^(d-1)) ∧
      (c*((L:ℝ)+1)≤Real.log (rN d L:ℝ) ∧ Real.log (rN d L:ℝ)≤e*((L:ℝ)+1)) ∧
      (∀ M≥0,(xErrorSet d M s L).Nonempty ∧ BddAbove (xErrorSet d M s L) ∧
        a*M*((rN d L:ℝ)^(-s)*(1+Real.log (rN d L:ℝ))^((s+1)*((d-1:ℕ):ℝ)))≤xWorst d M s L ∧
        xWorst d M s L≤b*M*((rN d L:ℝ)^(-s)*(1+Real.log (rN d L:ℝ))^((s+1)*((d-1:ℕ):ℝ)))):=by
  refine ⟨xLo d s*dCostLo d s,xHi d s*dCostHi d s,dLogLo,dLogHi d,
    mul_pos (x_lo_pos d s) (d_cost_lo_pos d s),mul_pos (x_hi_pos d s) (d_cost_hi_pos hd s),
    d_log_lo_pos,d_log_hi_pos d,fun L hL=>?_⟩
  refine ⟨⟨s_grid_asymp_lower hd hL,s_grid_asymp_upper hd⟩,
    ⟨(d_log_bounds hd hL).1,?_⟩,
    fun M hM=>⟨x_nonempty hM L,x_bdd hd hM hs,d_cost_worst hd hL hM hs⟩⟩
  exact (d_log_bounds hd hL).2.1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

theorem d_rule_specific {d L:ℕ}{M s:ℝ}(hd:0<d)(hL:2*d≤L)(hM:0<M)(hs:1<s):
    ∃ f∈xFunClass d M s,0<‖zI f-oA L f‖ ∧
      ∃ R:((Fin d→ℝ)→ℂ)→ℂ,R f=zI f ∧
        ∀ g h, (∀ x∈rGrid d L,g x=h x)→R g=R h:=by
  let f:(Fin d→ℝ)→ℂ:=fun x=>(wCos M s L x:ℂ)
  refine ⟨f,x_witness_mem hd hM.le,?_,(fun _=>0),(w_cos_integral hd hM.le hs L).symm,fun _ _ _=>rfl⟩
  have hLd:d-1≤L:=by omega
  have hchoose:0<(L.choose (d-1):ℝ):=by exact_mod_cast Nat.choose_pos hLd
  have hpos:0<2*M*(L.choose (d-1):ℝ)*mDecay s (L+1):=by unfold mDecay;positivity
  exact hpos.trans_le (w_lower hd hLd hM.le hs)

/-- Math Workspace anchor: h-14b9fc25da1dea38
完整配答：真实网格数上下界、1+log N_L 与 L+1、2^(−sL) 与 N_L^(−s)(L+1)^(s(d−1)) 的严格双边比较、真实固定规则最坏误差目标级。实际见证在A_L上误差正，但存在同网格数据规则对此见证精确，揭示该构造自身不证明一般算法下界。 -/
theorem d_ex4 {d:ℕ}{s:ℝ}(hd:0<d)(hs:1<s):
    ∃ a b c e A B:ℝ,0<a ∧ 0<b ∧ 0<c ∧ 0<e ∧ 0<A ∧ 0<B ∧ ∀ L≥2*d,
      A*(2:ℝ)^L*((L:ℝ)+1)^(d-1)≤(rN d L:ℝ) ∧
      (rN d L:ℝ)≤B*(2:ℝ)^L*((L:ℝ)+1)^(d-1) ∧
      c*((L:ℝ)+1)≤1+Real.log (rN d L:ℝ) ∧
      1+Real.log (rN d L:ℝ)≤e*((L:ℝ)+1) ∧
      A^s*((rN d L:ℝ)^(-s)*((L:ℝ)+1)^(s*((d-1:ℕ):ℝ)))≤mDecay s L ∧
      mDecay s L≤B^s*((rN d L:ℝ)^(-s)*((L:ℝ)+1)^(s*((d-1:ℕ):ℝ))) ∧
      (∀ M≥0,a*M*((rN d L:ℝ)^(-s)*(1+Real.log (rN d L:ℝ))^((s+1)*((d-1:ℕ):ℝ)))≤xWorst d M s L ∧
        xWorst d M s L≤b*M*((rN d L:ℝ)^(-s)*(1+Real.log (rN d L:ℝ))^((s+1)*((d-1:ℕ):ℝ)))) ∧
      (∀ M>0,∃ f∈xFunClass d M s,0<‖zI f-oA L f‖ ∧
        ∃ R:((Fin d→ℝ)→ℂ)→ℂ,R f=zI f ∧
          ∀ g h,(∀ x∈rGrid d L,g x=h x)→R g=R h):=by
  refine ⟨xLo d s*dCostLo d s,xHi d s*dCostHi d s,dLogLo,dLogHi d,sLo d,sHi d,
    mul_pos (x_lo_pos d s) (d_cost_lo_pos d s),mul_pos (x_hi_pos d s) (d_cost_hi_pos hd s),
    d_log_lo_pos,d_log_hi_pos d,s_lower_const_pos d,s_upper_const_pos hd,fun L hL=>?_⟩
  exact ⟨s_grid_asymp_lower hd hL,s_grid_asymp_upper hd,(d_log_bounds hd hL).2.2.1,
    (d_log_bounds hd hL).2.2.2,(d_decay_comparison hd hL hs).1,(d_decay_comparison hd hL hs).2,
    fun _ hM=>d_cost_worst hd hL hM hs,fun _ hM=>d_rule_specific hd hL hM hs⟩

end
end MathLibrary.ApproximationTheory.SparseCostRate
