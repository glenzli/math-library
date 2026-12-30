import MathLibrary.ApproximationTheory.SparseCosLower

namespace MathLibrary.ApproximationTheory.SparseWorstRate
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakRate
open MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.SparseCosLower
open Set Function Filter
open scoped BigOperators Classical Topology
noncomputable section

def xFunClass (d:ℕ)(M s:ℝ):Set ((Fin d→ℝ)→ℂ):=
  {f|∃ c:(Fin d→ℤ)→ℂ,zClass M s c ∧ f=zFun c}
def xErrorSet (d:ℕ)(M s:ℝ)(L:ℕ):Set ℝ:=
  {e|∃ f∈xFunClass d M s,e=‖zI f-oA L f‖}
def xWorst (d:ℕ)(M s:ℝ)(L:ℕ):ℝ:=sSup (xErrorSet d M s L)
def xLo (d:ℕ)(s:ℝ):ℝ:=2*mDecay s 1/((2:ℝ)^(d-1)*((d-1).factorial:ℝ))
def xHi (d:ℕ)(s:ℝ):ℝ:=1+pK d s*(d:ℝ)^(d-1)

theorem x_nonempty {d:ℕ}{M s:ℝ}(hM:0≤M)(L:ℕ):(xErrorSet d M s L).Nonempty:=by
  let c:(Fin d→ℤ)→ℂ:=fun _=>0
  have hc:zClass M s c:=by
    intro k
    change ‖(0:ℂ)‖≤M*zMajor s k
    rw [norm_zero]
    exact mul_nonneg hM (w_major_nonneg s k)
  exact ⟨‖zI (zFun c)-oA L (zFun c)‖,zFun c,⟨c,hc,rfl⟩,rfl⟩

theorem x_pointwise_upper {d L:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s)
    {f:(Fin d→ℝ)→ℂ}(hf:f∈xFunClass d M s):
    ‖zI f-oA L f‖≤M*pK d s*((L+d:ℕ):ℝ)^(d-1)*mDecay s L:=by
  obtain ⟨c,hc,rfl⟩:=hf
  exact p_sparse_rate hd hM hs c hc

theorem x_bdd {d L:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s):BddAbove (xErrorSet d M s L):=by
  refine ⟨M*pK d s*((L+d:ℕ):ℝ)^(d-1)*mDecay s L,?_⟩
  intro e he
  obtain ⟨f,hf,rfl⟩:=he
  exact x_pointwise_upper hd hM hs hf

theorem x_worst_upper_raw {d L:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s):
    xWorst d M s L≤M*pK d s*((L+d:ℕ):ℝ)^(d-1)*mDecay s L:=by
  apply csSup_le (x_nonempty hM L)
  intro r hr
  obtain ⟨f,hf,rfl⟩:=hr
  exact x_pointwise_upper hd hM hs hf

theorem x_witness_mem {d L:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M):
    (fun x:Fin d→ℝ=>(wCos M s L x:ℂ))∈xFunClass d M s:=by
  exact ⟨wCoeff M s L,w_coeff_class hM L,funext (fun x=>(w_cos_real hd M s L x).symm)⟩

theorem x_worst_lower_raw {d L:ℕ}{M s:ℝ}(hd:0<d)(hL:d-1≤L)(hM:0≤M)(hs:1<s):
    2*M*(L.choose (d-1):ℝ)*mDecay s (L+1)≤xWorst d M s L:=by
  let f:(Fin d→ℝ)→ℂ:=fun x=>(wCos M s L x:ℂ)
  have hf:f∈xFunClass d M s:=x_witness_mem hd hM
  have he:‖zI f-oA L f‖∈xErrorSet d M s L:=⟨f,hf,rfl⟩
  exact (w_lower (L:=L) hd hL hM hs).trans (le_csSup (x_bdd hd hM hs) he)

theorem x_worst_real_attain_lower {d L:ℕ}{M s:ℝ}(hd:0<d)(hL:d-1≤L)(hM:0≤M)(hs:1<s):
    ∃ g:(Fin d→ℝ)→ℝ,
      (fun x=>(g x:ℂ))∈xFunClass d M s ∧
      2*M*(L.choose (d-1):ℝ)*mDecay s (L+1)≤
        ‖zI (fun x=>(g x:ℂ))-oA L (fun x=>(g x:ℂ))‖:=
  ⟨wCos M s L,x_witness_mem hd hM,w_lower hd hL hM hs⟩

theorem x_lo_pos (d:ℕ)(s:ℝ):0<xLo d s:=by unfold xLo mDecay;positivity

theorem x_hi_pos (d:ℕ)(s:ℝ):0<xHi d s:=by
  unfold xHi
  have h:0≤pK d s*(d:ℝ)^(d-1):=mul_nonneg (p_K_nonneg d s) (by positivity)
  linarith

theorem x_choose_lower {d L:ℕ}(hd:0<d)(hL:2*d≤L):
    (((L:ℝ)+1)/2)^(d-1)/((d-1).factorial:ℝ)≤(L.choose (d-1):ℝ):=by
  have H:=s_lower_choose (L:=L+1) hd (by omega)
  have h:((L:ℝ)+1)/2≤(((L+1:ℕ):ℝ)+1)/2:=by push_cast;linarith
  have hB:=div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h (d-1))
    (show 0≤((d-1).factorial:ℝ) by positivity)
  exact hB.trans (by simpa only [Nat.add_sub_cancel] using H)

theorem x_upper_factor {d L:ℕ}(hd:0<d):
    ((L+d:ℕ):ℝ)^(d-1)≤(d:ℝ)^(d-1)*((L:ℝ)+1)^(d-1):=by
  have h₁:1≤d:=hd
  have h₂:L≤d*L:=by simpa only [one_mul] using Nat.mul_le_mul_right L h₁
  have h₃:L+d≤d*(L+1):=by rw [Nat.mul_add,Nat.mul_one];omega
  have h:((L+d:ℕ):ℝ)≤(d:ℝ)*((L:ℝ)+1):=by exact_mod_cast h₃
  exact (pow_le_pow_left₀ (by positivity) h (d-1)).trans_eq (mul_pow _ _ _)

theorem x_worst_lower_order {d L:ℕ}{M s:ℝ}(hd:0<d)(hL:2*d≤L)(hM:0≤M)(hs:1<s):
    xLo d s*M*((L:ℝ)+1)^(d-1)*mDecay s L≤xWorst d M s L:=by
  calc
    _=2*M*((((L:ℝ)+1)/2)^(d-1)/((d-1).factorial:ℝ))*mDecay s (L+1):=by
      unfold xLo
      rw [p_decay_add,div_pow]
      have h₂:(2:ℝ)^(d-1)≠0:=by positivity
      have hf:((d-1).factorial:ℝ)≠0:=by positivity
      field_simp [h₂,hf]
    _≤2*M*(L.choose (d-1):ℝ)*mDecay s (L+1):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (x_choose_lower hd hL) (by positivity))
        (m_decay_nonneg s _)
    _≤_:=x_worst_lower_raw hd (by omega) hM hs

theorem x_worst_upper_order {d L:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s):
    xWorst d M s L≤xHi d s*M*((L:ℝ)+1)^(d-1)*mDecay s L:=by
  calc
    _≤M*pK d s*((L+d:ℕ):ℝ)^(d-1)*mDecay s L:=x_worst_upper_raw hd hM hs
    _≤M*pK d s*((d:ℝ)^(d-1)*((L:ℝ)+1)^(d-1))*mDecay s L:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (x_upper_factor hd)
        (mul_nonneg hM (p_K_nonneg d s))) (m_decay_nonneg s L)
    _=(pK d s*(d:ℝ)^(d-1))*M*((L:ℝ)+1)^(d-1)*mDecay s L:=by ring
    _≤_:=by
      have h:pK d s*(d:ℝ)^(d-1)≤xHi d s:=by unfold xHi;linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hM)
        (by positivity)) (m_decay_nonneg s L)

/-- Math Workspace anchor: h-4008d99e9c973a83
定义真实函数类为满足原 mixed Fourier 系数界的绝对级数所代表函数，实际积分与实际 A_L 的误差集合非空有上界，其真实上确界 xWorst；固定 d>0,s>1 的显式正双边常数，对全部 M≥0、L≥2d 将该规则最坏误差夹在 a M(L+1)^(d−1)2^(−sL) 与 b M(L+1)^(d−1)2^(−sL)；下界由真实实余弦成员实现，不声称全算法最优。 -/
theorem x_worst_two_sided {d:ℕ}{s:ℝ}(hd:0<d)(hs:1<s):
    ∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ M≥0,∀ L≥2*d,
      (xErrorSet d M s L).Nonempty ∧ BddAbove (xErrorSet d M s L) ∧
      a*M*((L:ℝ)+1)^(d-1)*mDecay s L≤xWorst d M s L ∧
      xWorst d M s L≤b*M*((L:ℝ)+1)^(d-1)*mDecay s L:=
  ⟨xLo d s,xHi d s,x_lo_pos d s,x_hi_pos d s,
    fun M hM L hL=>⟨x_nonempty (M:=M) hM L,x_bdd hd hM hs,
      x_worst_lower_order hd hL hM hs,x_worst_upper_order hd hM hs⟩⟩

end
end MathLibrary.ApproximationTheory.SparseWorstRate
