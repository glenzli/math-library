import MathLibrary.ApproximationTheory.MinimalLayerPositiveCoordinates
import Mathlib.Analysis.SpecialFunctions.Choose

namespace MathLibrary.ApproximationTheory.MinimalLayerCountAsymptotic
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.MinimalLayerWeights
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.MinimalLayerPositiveCoordinates
open Set Function Filter Asymptotics
open scoped BigOperators Classical Topology
noncomputable section

def rK (d:ℕ):ℝ:=(1/2:ℝ)^d/(d-1).factorial
def rU (d:ℕ):ℝ:=1+∑ k∈Finset.Icc 1 d,(d.choose k:ℝ)
def rTerm (d q k:ℕ):ℝ:=(d.choose k:ℝ)*(1/2:ℝ)^k*((q-1).choose (k-1):ℝ)
def rLim (d k:ℕ):ℝ:=if k=d then rK d else 0

theorem r_K_pos (d:ℕ):0<rK d:=by
  unfold rK
  positivity

theorem r_U_one (d:ℕ):1≤rU d:=by
  unfold rU
  have h:0≤∑ k∈Finset.Icc 1 d,(d.choose k:ℝ):=Finset.sum_nonneg (fun _ _=>by positivity)
  linarith

theorem r_B_nonneg (d q:ℕ):0≤pB d q:=by unfold pB;positivity

theorem r_choose_asymptotic {d k:ℕ}(hk:1≤k)(hkd:k≤d):
    Tendsto (fun q:ℕ=>((q-1).choose (k-1):ℝ)/(q:ℝ)^(d-1)) atTop
      (𝓝 (if k=d then 1/((k-1).factorial:ℝ) else 0)):=by
  have he:(fun q:ℕ=>((q-1).choose (k-1):ℝ)/(q:ℝ)^(d-1)) ~[atTop]
      (fun q:ℕ=>(((q-1:ℕ):ℝ)^(k-1)/((k-1).factorial:ℝ))/(q:ℝ)^(d-1)):=
    ((isEquivalent_choose (k-1)).comp_tendsto (tendsto_sub_atTop_nat 1)).div IsEquivalent.refl
  apply he.tendsto_nhds_iff.mpr
  have hi:Tendsto (fun q:ℕ=>(q:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_nhds_zero_nat
  have h1:Tendsto (fun q:ℕ=>1-(q:ℝ)⁻¹) atTop (𝓝 1):=by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hi
  have hL:Tendsto (fun q:ℕ=>(1-(q:ℝ)⁻¹)^(k-1)*((q:ℝ)⁻¹)^(d-k)/((k-1).factorial:ℝ))
      atTop (𝓝 (if k=d then 1/((k-1).factorial:ℝ) else 0)):=by
    have H:=((h1.pow (k-1)).mul (hi.pow (d-k))).div_const ((k-1).factorial:ℝ)
    by_cases h:k=d
    · simpa [h] using H
    · have ht:d-k≠0:=by omega
      simpa [h,zero_pow ht] using H
  apply hL.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with q hq
  have hq0:(q:ℝ)≠0:=ne_of_gt (by exact_mod_cast (show 0<q by omega))
  have hfrac:1-(q:ℝ)⁻¹=((q:ℝ)-1)/(q:ℝ):=by field_simp [hq0]
  rw [hfrac,div_pow,inv_pow,Nat.cast_sub hq,Nat.cast_one,show d-1=(k-1)+(d-k) by omega,pow_add]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem r_term_limit {d k:ℕ}(hk:1≤k)(hkd:k≤d):
    Tendsto (fun q:ℕ=>rTerm d q k/(q:ℝ)^(d-1)) atTop (𝓝 (rLim d k)):=by
  have H:=(r_choose_asymptotic hk hkd).const_mul ((d.choose k:ℝ)*(1/2:ℝ)^k)
  have he:(fun q:ℕ=>((d.choose k:ℝ)*(1/2:ℝ)^k)*(((q-1).choose (k-1):ℝ)/(q:ℝ)^(d-1)))=
      (fun q:ℕ=>rTerm d q k/(q:ℝ)^(d-1)):=by
    funext q
    unfold rTerm
    ring
  rw [he] at H
  by_cases h:k=d
  · subst k
    simpa [rLim,rK,div_eq_mul_inv] using H
  · simpa [rLim,h] using H

theorem r_B_limit {d:ℕ}(hd:0<d):
    Tendsto (fun q:ℕ=>pB d q/(q:ℝ)^(d-1)) atTop (𝓝 (rK d)):=by
  have hl:Tendsto (fun q:ℕ=>∑ k∈Finset.Icc 1 d,rTerm d q k/(q:ℝ)^(d-1))
      atTop (𝓝 (∑ k∈Finset.Icc 1 d,rLim d k)):=
    tendsto_finset_sum _ (fun k hk=>r_term_limit (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
  have hsum:∑ k∈Finset.Icc 1 d,rLim d k=rK d:=by
    rw [Finset.sum_eq_single d]
    · simp [rLim]
    · intro k _ hk
      simp [rLim,hk]
    · intro hn
      exact (hn (Finset.mem_Icc.mpr ⟨hd,le_rfl⟩)).elim
  rw [hsum] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop d] with q hq
  rw [q_B_positive (hd.trans_le hq),min_eq_left hq]
  change (∑ k∈Finset.Icc 1 d,rTerm d q k/(q:ℝ)^(d-1))=
    (∑ k∈Finset.Icc 1 d,rTerm d q k)/(q:ℝ)^(d-1)
  rw [Finset.sum_div]

theorem r_B_equiv {d:ℕ}(hd:0<d):
    (fun q:ℕ=>pB d q) ~[atTop] (fun q:ℕ=>rK d*(q:ℝ)^(d-1)):=by
  have hK:0<rK d:=r_K_pos d
  have hn:∀ᶠ q:ℕ in atTop,rK d*(q:ℝ)^(d-1)≠0:=by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with q hq
    exact (mul_pos hK (pow_pos (by exact_mod_cast (show 0<q by omega)) _)).ne'
  rw [isEquivalent_iff_tendsto_one hn]
  have H:Tendsto (fun q:ℕ=>(pB d q/(q:ℝ)^(d-1))/rK d) atTop (𝓝 1):=by
    simpa [hK.ne'] using (r_B_limit hd).div_const (rK d)
  apply H.congr'
  exact Eventually.of_forall (fun q=>by simp only [Pi.div_apply,div_eq_mul_inv,mul_inv_rev];ring)

theorem r_term_nonneg (d q k:ℕ):0≤rTerm d q k:=by unfold rTerm;positivity

theorem r_term_upper {d q k:ℕ}(hk:1≤k)(hkd:k≤d):
    rTerm d q k≤(d.choose k:ℝ)*((q:ℝ)+1)^(d-1):=by
  have hc:((q-1).choose (k-1):ℝ)≤((q:ℝ)+1)^(d-1):=by
    calc
      _≤((q-1:ℕ):ℝ)^(k-1):=by exact_mod_cast Nat.choose_le_pow (q-1) (k-1)
      _≤((q:ℝ)+1)^(k-1):=pow_le_pow_left₀ (by positivity) (by
        have hh:((q-1:ℕ):ℝ)≤(q:ℝ):=by exact_mod_cast Nat.sub_le q 1
        linarith) _
      _≤_:=pow_le_pow_right₀ (by linarith [show 0≤(q:ℝ) by positivity]) (by omega)
  have hh:(1/2:ℝ)^k≤1:=pow_le_one₀ (by norm_num) (by norm_num)
  unfold rTerm
  calc
    _≤((d.choose k:ℝ)*1)*((q-1).choose (k-1):ℝ):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
    _≤_:=by rw [mul_one];exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem r_B_upper (d q:ℕ):pB d q≤rU d*((q:ℝ)+1)^(d-1):=by
  by_cases hq:q=0
  · subst q
    simpa [q_B_zero] using r_U_one d
  have hq':0<q:=Nat.pos_of_ne_zero hq
  rw [q_B_positive hq']
  change ∑ k∈Finset.Icc 1 (min d q),rTerm d q k≤_
  have hs:Finset.Icc 1 (min d q)⊆Finset.Icc 1 d:=by
    intro k hk
    obtain ⟨h1,h2⟩:=Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨h1,h2.trans (min_le_left _ _)⟩
  calc
    _≤∑ k∈Finset.Icc 1 d,rTerm d q k:=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun k _ _=>r_term_nonneg d q k)
    _≤∑ k∈Finset.Icc 1 d,(d.choose k:ℝ)*((q:ℝ)+1)^(d-1):=
      Finset.sum_le_sum (fun k hk=>r_term_upper (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
    _=(∑ k∈Finset.Icc 1 d,(d.choose k:ℝ))*((q:ℝ)+1)^(d-1):= by rw [Finset.sum_mul]
    _≤_:=mul_le_mul_of_nonneg_right (by unfold rU;linarith) (by positivity)

theorem r_B_dim_one {q:ℕ}(hq:0<q):pB 1 q=1/2:=by
  rw [q_B_positive hq,min_eq_left hq]
  simp

/-- Math Workspace anchor: h-a655255120c198bc
真实最小层归一计数b_{d,q}，正整数分拆纤维计数，d>0时实际Tendsto b_{d,q}/q^(d−1)→K_d=2^(−d)/(d−1)!且真实渐近等价；全q显式C_d(1+q)^(d−1)上界，一维正层恰1/2。 -/
theorem r_asymptotic_complete {d:ℕ}(hd:0<d):
    (∀ q:ℕ,∀ S:Finset (Fin d),0<S.card→S.card≤q→(qFiber q S).card=(q-1).choose (S.card-1)) ∧
    0<rK d ∧
    Tendsto (fun q:ℕ=>pB d q/(q:ℝ)^(d-1)) atTop (𝓝 (rK d)) ∧
    ((fun q:ℕ=>pB d q) ~[atTop] (fun q:ℕ=>((1/2:ℝ)^d/((d-1).factorial:ℝ))*(q:ℝ)^(d-1))) ∧
    (∃ C:ℝ,0<C ∧ ∀ q:ℕ,pB d q≤C*((q:ℝ)+1)^(d-1)) ∧
    (∀ q:ℕ,0<q→pB 1 q=1/2):=
  ⟨fun _ S hs hq=>q_fiber_card S hs hq,r_K_pos d,r_B_limit hd,r_B_equiv hd,⟨rU d,lt_of_lt_of_le zero_lt_one (r_U_one d),r_B_upper d⟩,
    fun _ h=>r_B_dim_one h⟩

/-- Math Workspace anchor: h-85d95bf05b9a3b92
完整配答3：原一维节点数、真实多维张量最小层节点数及归一b、两等价形式生成函数、真实正坐标纤维基数与有限分类式、固定d真实渐近常数、d=1精确等式、全q增长界。 -/
theorem r_ex3 {d:ℕ}(hd:0<d):
    rHn 0=1 ∧ (∀ j:ℕ,0<j→ rHn j=2^(j-1)) ∧
    (∀ q:ℕ,pCount d q=∑ j∈mExact d q,∏ i,rHn (j i)) ∧
    (∀ q:ℕ,pB d q=(1/2:ℝ)^q*(pCount d q:ℝ)) ∧
    pBSeries d=(1+PowerSeries.C (1/2:ℝ)*PowerSeries.X*(1-PowerSeries.X)⁻¹)^d ∧
    pBSeries d=gDen^d*((1-PowerSeries.X)⁻¹)^d ∧ pB d 0=1 ∧
    (∀ q:ℕ,∀ S:Finset (Fin d),0<S.card→S.card≤q→(qFiber q S).card=(q-1).choose (S.card-1)) ∧
    (∀ q:ℕ,0<q→pB d q=∑ k∈Finset.Icc 1 (min d q),(d.choose k:ℝ)*(1/2:ℝ)^k*((q-1).choose (k-1):ℝ)) ∧
    Tendsto (fun q:ℕ=>pB d q/(q:ℝ)^(d-1)) atTop (𝓝 ((1/2:ℝ)^d/((d-1).factorial:ℝ))) ∧
    (∀ q:ℕ,0<q→pB 1 q=1/2) ∧
    (∃ C:ℝ,0<C ∧ ∀ q:ℕ,pB d q≤C*((q:ℝ)+1)^(d-1)):=by
  refine ⟨by simp [rHn],fun _ h=>?_,p_count_sum d,fun _=>rfl,
    p_Bseries_geometric d,p_Bseries_rational d,q_B_zero d,fun _ S hs hq=>q_fiber_card S hs hq,fun _ h=>q_B_positive h,
    r_B_limit hd,fun _ h=>r_B_dim_one h,⟨rU d,lt_of_lt_of_le zero_lt_one (r_U_one d),r_B_upper d⟩⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero h.ne'
  simp [rHn]

end
end MathLibrary.ApproximationTheory.MinimalLayerCountAsymptotic
