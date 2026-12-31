import MathLibrary.ApproximationTheory.AnisotropicWeightedGrid
import MathLibrary.ApproximationTheory.AnisotropicCriticalGrouping
import MathLibrary.ApproximationTheory.AnisotropicGeometricRate
import MathLibrary.ApproximationTheory.SmolyakGridLower
import Mathlib.Data.Finset.Sigma

namespace MathLibrary.ApproximationTheory.AnisotropicGridUpper
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.AnisotropicCriticalGrouping
open MathLibrary.ApproximationTheory.AnisotropicGeometricRate
open MathLibrary.ApproximationTheory.AnisotropicWeightedGrid
open Set Function
open scoped BigOperators Classical
noncomputable section

def bVLevel {d:ℕ}{s:Fin d→ℝ}{t:ℝ}(v:↥(jSmooth s t)→ℕ):ℕ:=
  ∑ i:↥(jSmooth s t),v i

def bVIndex {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ)(L:ℕ):Finset (↥(jSmooth s t)→ℕ):=
  (Fintype.piFinset (fun _:↥(jSmooth s t)=>Finset.range (L+1))).filter
    (fun v=>lA w v≤(L:ℝ))

def bB {d:ℕ}{s:Fin d→ℝ}{t:ℝ}(w:Fin d→ℝ)(L:ℕ)(v:↥(jSmooth s t)→ℕ):ℕ:=
  ⌊(L:ℝ)-lA w v⌋₊

def bInner (m B:ℕ):ℕ:=∑ n∈Finset.range (B+1),2^n*oCount m n

def bPairs {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ)(L:ℕ):
    Finset (Σ _ : (↥(jSmooth s t)→ℕ), (Fin (jM s t)→ℕ)):=
  (bVIndex s t w L).sigma (fun v=>oSparse (jM s t) (bB w L v))

def bSplit {d:ℕ}(s:Fin d→ℝ)(t:ℝ):
    (Fin d→ℕ) ≃ (Σ _ : (↥(jSmooth s t)→ℕ), (Fin (jM s t)→ℕ)):=
  (lSplit s t).symm.trans (Equiv.sigmaEquivProd _ _).symm

theorem b_v_coord_le {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}(hw:∀ i,1≤w i)
    (v:↥(jSmooth s t)→ℕ)(i:↥(jSmooth s t)):(v i:ℝ)≤lA w v:=by
  have hn:∀ j:↥(jSmooth s t),0≤w j*(v j:ℝ):=
    fun j=>mul_nonneg (le_trans (by norm_num) (hw j)) (Nat.cast_nonneg _)
  calc
    _≤w i*(v i:ℝ):=by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hw i) (Nat.cast_nonneg (v i):0≤(v i:ℝ))
    _≤_:=Finset.single_le_sum (fun j _=>hn j) (Finset.mem_univ i)

theorem b_v_mem {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}(hw:∀ i,1≤w i)(L:ℕ)
    (v:↥(jSmooth s t)→ℕ):v∈bVIndex s t w L↔lA w v≤(L:ℝ):=by
  simp only [bVIndex,Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_range,Nat.lt_succ_iff]
  refine ⟨And.right,fun h=>⟨fun i=>?_,h⟩⟩
  exact_mod_cast (b_v_coord_le hw v i).trans h

theorem b_total_level {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(l:Fin d→ℕ):
    mLevel l=bVLevel (lSmooth s t l)+mLevel (lCrit s t l):=by
  have h:=l_sum_split s t (fun i=>(l i:ℝ))
  rw [l_crit_level s t l] at h
  have he:(∑ i:↥(jSmooth s t),(l i:ℝ))=(bVLevel (lSmooth s t l):ℝ):=by
    unfold bVLevel lSmooth
    rw [Nat.cast_sum]
  rw [he,add_comm] at h
  have hh:(mLevel l:ℝ)= (bVLevel (lSmooth s t l):ℝ)+(mLevel (lCrit s t l):ℝ):=by
    rw [show (mLevel l:ℝ)=∑ i,(l i:ℝ) by unfold mLevel;rw [Nat.cast_sum]]
    exact h
  exact_mod_cast hh

theorem b_pair_mem {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}(hw:jWeights s t w)
    (L:ℕ)(l:Fin d→ℕ):l∈jIndex w L↔bSplit s t l∈bPairs s t w L:=by
  rw [j_index_mem (j_weight_ge_one hw),l_cost_split hw]
  change (mLevel (lCrit s t l):ℝ)+lA w (lSmooth s t l)≤(L:ℝ) ↔
    (Sigma.mk (lSmooth s t l) (lCrit s t l)) ∈ bPairs s t w L
  rw [bPairs,Finset.mem_sigma,b_v_mem (j_weight_ge_one hw),o_sparse_mem]
  let a:=lA w (lSmooth s t l)
  change (mLevel (lCrit s t l):ℝ)+a≤(L:ℝ) ↔ a≤(L:ℝ) ∧ mLevel (lCrit s t l)≤⌊(L:ℝ)-a⌋₊
  constructor
  · intro h
    have ha:a≤(L:ℝ):=by linarith [show 0≤(mLevel (lCrit s t l):ℝ) from Nat.cast_nonneg _]
    exact ⟨ha,(Nat.le_floor_iff (sub_nonneg.mpr ha)).mpr (by linarith)⟩
  · rintro ⟨ha,hn⟩
    have h: (mLevel (lCrit s t l):ℝ)≤(L:ℝ)-a:=(Nat.le_floor_iff (sub_nonneg.mpr ha)).mp hn
    linarith

theorem b_grouped_sum {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}(hm:0<jM s t)
    (hw:jWeights s t w)(L:ℕ):
    (∑ l∈jIndex w L,2^(mLevel l))=
      ∑ v∈bVIndex s t w L,2^(bVLevel v)*bInner (jM s t) (bB w L v):=by
  calc
    _=(∑ p∈bPairs s t w L,2^(bVLevel p.1)*2^(mLevel p.2)):=by
      apply Finset.sum_equiv (bSplit s t) (b_pair_mem hw L)
      intro l _
      change 2^(mLevel l)=2^(bVLevel (lSmooth s t l))*2^(mLevel (lCrit s t l))
      rw [b_total_level s t l,pow_add]
    _=(∑ v∈bVIndex s t w L,∑ u∈oSparse (jM s t) (bB w L v),2^(bVLevel v)*2^(mLevel u)):=
      Finset.sum_sigma _ _ _
    _=_:=by
      apply Finset.sum_congr rfl
      intro v _
      rw [←Finset.mul_sum,r_sparse_group hm,bInner]

theorem b_grouped_upper {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}(hm:0<jM s t)
    (hw:jWeights s t w)(L:ℕ):
    aN w L≤∑ v∈bVIndex s t w L,2^(bVLevel v)*bInner (jM s t) (bB w L v):=
  (a_grid_unmerged_upper w L).trans_eq (b_grouped_sum hm hw L)

-- A constant using total dimension only, uniformly covering every 1≤m≤d.
def bC (d:ℕ):ℝ:=2*(d:ℝ)^d

theorem b_C_pos {d:ℕ}(hd:0<d):0<bC d:=by
  unfold bC
  exact mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr hd) _)

theorem b_dimension_positive {d:ℕ}{s:Fin d→ℝ}{t:ℝ}(hm:0<jM s t):
    0<d ∧ jM s t≤d:=by
  have h:(jCritical s t).card≤d:=by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      (Finset.card_le_card (Finset.subset_univ (jCritical s t)))
  exact ⟨hm.trans_le h,h⟩

theorem b_choose_prefactor {m d:ℕ}(hm:0<m)(hmd:m≤d):
    (m:ℝ)^(m-1)/((m-1).factorial:ℝ)≤(d:ℝ)^d:=by
  have hd:0<d:=hm.trans_le hmd
  have hd1:1≤(d:ℝ):=by exact_mod_cast hd
  have hf:1≤((m-1).factorial:ℝ):=by exact_mod_cast Nat.factorial_pos (m-1)
  calc
    _≤(m:ℝ)^(m-1):=div_le_self (by positivity) hf
    _≤(d:ℝ)^(m-1):=pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmd) _
    _≤_:=pow_le_pow_right₀ hd1 (by omega)

theorem b_inner_bound {m d L:ℕ}{a:ℝ}(hm:0<m)(hmd:m≤d)(ha:0≤a)(hLa:a≤(L:ℝ)):
    (bInner m ⌊(L:ℝ)-a⌋₊:ℝ)≤bC d*(1+(L:ℝ))^(m-1)*(2:ℝ)^((L:ℝ)-a):=by
  let B:=⌊(L:ℝ)-a⌋₊
  have hB:(B:ℝ)≤(L:ℝ)-a:=Nat.floor_le (sub_nonneg.mpr hLa)
  have hBL:(B:ℝ)≤(L:ℝ):=by linarith
  have hGeom:(bInner m B:ℝ)≤(2:ℝ)^(B+1)*(oCount m B:ℝ):=by
    unfold bInner
    exact_mod_cast (r_sum_upper_strict (L:=B) hm).le
  have hpol:((B:ℝ)+1)^(m-1)≤(1+(L:ℝ))^(m-1):=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hchoose:(oCount m B:ℝ)≤(d:ℝ)^d*(1+(L:ℝ))^(m-1):=by
    calc
      _≤(m:ℝ)^(m-1)*((B:ℝ)+1)^(m-1)/((m-1).factorial:ℝ):=s_upper_choose hm
      _=((m:ℝ)^(m-1)/((m-1).factorial:ℝ))*((B:ℝ)+1)^(m-1):=by ring
      _≤_:=mul_le_mul (b_choose_prefactor hm hmd) hpol (by positivity) (by positivity)
  have hexp:(2:ℝ)^B≤(2:ℝ)^((L:ℝ)-a):=by
    rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hB
  change (bInner m B:ℝ)≤_
  calc
    _≤(2:ℝ)^(B+1)*(oCount m B:ℝ):=hGeom
    _≤(2:ℝ)^(B+1)*((d:ℝ)^d*(1+(L:ℝ))^(m-1)):=
      mul_le_mul_of_nonneg_left hchoose (by positivity)
    _=bC d*(1+(L:ℝ))^(m-1)*(2:ℝ)^B:=by unfold bC;rw [pow_succ];ring
    _≤_:=mul_le_mul_of_nonneg_left hexp (by unfold bC;positivity)

def bGap {d:ℕ}{s:Fin d→ℝ}{t:ℝ}(w:Fin d→ℝ)(i:↥(jSmooth s t)):ℝ:=w i-1

def bSurplus {d:ℕ}{s:Fin d→ℝ}{t:ℝ}(w:Fin d→ℝ)(v:↥(jSmooth s t)→ℕ):ℝ:=
  (2:ℝ)^(-∑ i:↥(jSmooth s t),bGap w i*(v i:ℝ))

def bGeom {d:ℕ}(s:Fin d→ℝ)(t:ℝ)(w:Fin d→ℝ):ℝ:=
  ∏ i:↥(jSmooth s t),(1-(2:ℝ)^(-bGap w i))⁻¹

theorem b_surplus_sum {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}(hw:jWeights s t w):
    Summable (bSurplus (s:=s) (t:=t) w) ∧
    (∑' v:↥(jSmooth s t)→ℕ,bSurplus w v)=bGeom s t w:=by
  have hp:∀ i:↥(jSmooth s t),0<bGap w i:=fun i=>sub_pos.mpr (hw.2 i i.property).1
  have H:=q_finite_product (fun i:↥(jSmooth s t)=>mDecay (bGap w i))
    (fun i=>(q_positive_geom (hp i)).1) (fun i n=>m_decay_nonneg _ n)
  have he:∀ v:↥(jSmooth s t)→ℕ,(∏ i:↥(jSmooth s t),mDecay (bGap w i) (v i))=bSurplus w v:=by
    intro v
    unfold mDecay bSurplus
    rw [←Real.rpow_sum_of_pos (by norm_num:0<(2:ℝ))]
    congr 1
    simp only [neg_mul,Finset.sum_neg_distrib]
  simp_rw [he] at H
  refine ⟨H.1,?_⟩
  rw [H.2]
  unfold bGeom
  exact Finset.prod_congr rfl (fun i _=>(q_positive_geom (hp i)).2)

theorem b_factor_identity {d:ℕ}{s:Fin d→ℝ}{t:ℝ}(w:Fin d→ℝ)(L:ℕ)(v:↥(jSmooth s t)→ℕ):
    (2:ℝ)^(bVLevel v)*(2:ℝ)^((L:ℝ)-lA w v)=(2:ℝ)^L*bSurplus w v:=by
  have hsum:(∑ i:↥(jSmooth s t),bGap w i*(v i:ℝ))=lA w v-(bVLevel v:ℝ):=by
    unfold lA bGap bVLevel
    simp_rw [sub_mul,one_mul]
    rw [Finset.sum_sub_distrib,Nat.cast_sum]
  unfold bSurplus
  rw [←Real.rpow_natCast (2:ℝ) (bVLevel v),←Real.rpow_natCast (2:ℝ) L,
    ←Real.rpow_add (by norm_num:0<(2:ℝ)),←Real.rpow_add (by norm_num:0<(2:ℝ))]
  congr 1
  rw [hsum]
  ring

theorem b_pointwise_upper {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (hm:0<jM s t)(hw:jWeights s t w)(L:ℕ)(v:↥(jSmooth s t)→ℕ)(hv:v∈bVIndex s t w L):
    (2:ℝ)^(bVLevel v)*(bInner (jM s t) (bB w L v):ℝ)≤
      bC d*(2:ℝ)^L*(1+(L:ℝ))^(jM s t-1)*bSurplus w v:=by
  have h:=b_inner_bound (L:=L) hm (b_dimension_positive hm).2
    (l_a_nonneg hw v) ((b_v_mem (j_weight_ge_one hw) L v).mp hv)
  have hb:=mul_le_mul_of_nonneg_left h (show 0≤(2:ℝ)^(bVLevel v) by positivity)
  change (2:ℝ)^(bVLevel v)*(bInner (jM s t) (bB w L v):ℝ)≤_ 
  apply hb.trans_eq
  calc
    _=(bC d*(1+(L:ℝ))^(jM s t-1))*
      ((2:ℝ)^(bVLevel v)*(2:ℝ)^((L:ℝ)-lA w v)):=by ring
    _=_:=by rw [b_factor_identity];ring

theorem b_upper {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}(hm:0<jM s t)(hw:jWeights s t w)(L:ℕ):
    (aN w L:ℝ)≤bC d*(2:ℝ)^L*(1+(L:ℝ))^(jM s t-1)*bGeom s t w:=by
  have h1:(aN w L:ℝ)≤∑ v∈bVIndex s t w L,(2:ℝ)^(bVLevel v)*(bInner (jM s t) (bB w L v):ℝ):=by
    exact_mod_cast b_grouped_upper hm hw L
  have H:=b_surplus_sum hw
  let P:=bC d*(2:ℝ)^L*(1+(L:ℝ))^(jM s t-1)
  have hp:0≤P:=by unfold P bC;positivity
  calc
    _≤_:=h1
    _≤∑ v∈bVIndex s t w L,P*bSurplus w v:=
      Finset.sum_le_sum (fun v hv=>b_pointwise_upper hm hw L v hv)
    _=P*(∑ v∈bVIndex s t w L,bSurplus w v):=by rw [←Finset.mul_sum]
    _≤P*(∑' v:↥(jSmooth s t)→ℕ,bSurplus w v):=
      mul_le_mul_of_nonneg_left (H.1.sum_le_tsum _ (fun v _=>by unfold bSurplus;positivity)) hp
    _=_:=by rw [H.2]

theorem b_zero_cost_gap_diverges {d:ℕ}{s:Fin d→ℝ}{t:ℝ}{w:Fin d→ℝ}
    (i:↥(jSmooth s t))(hi:w i=1):¬Summable (bSurplus (s:=s) (t:=t) w):=by
  intro H
  let v:ℕ→(↥(jSmooth s t)→ℕ):=fun n j=>if j=i then n else 0
  have hv:Injective v:=by
    intro n m h
    have hh:=congrFun h i
    simpa [v] using hh
  have he:∀ n:ℕ,bSurplus w (v n)=1:=by
    intro n
    unfold bSurplus
    have hsum:(∑ j:↥(jSmooth s t),bGap w j*(v n j:ℝ))=0:=by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj:j=i
      · subst j
        simp [bGap,hi]
      · simp [v,hj]
    rw [hsum,neg_zero,Real.rpow_zero]
  have H1:Summable (fun _ :ℕ=>(1:ℝ)):=(H.comp_injective hv).congr he
  exact (Set.infinite_univ : Set.Infinite (Set.univ:Set ℕ)).not_finite
    (Set.Finite.of_summable_const (by norm_num) H1)

-- Complete independent 93–109, not Ex3 (lower bound and combined rates remain).
/-- Math Workspace anchor: h-ce3fb50a9b0018b1
实际带权网格点数不超过未去重真张量计数；真正有限 smooth 坐标预算 a(v)≤L，临界总层级 floor(L−a(v))，严格双射重排至原二项有限和。真实内层组合及几何和上界，固定总维数常数 C_d=2d^d，逐项拆分实际 w_i−1 余隙并由可和乘积几何级数得 N_L^w≤C_d·2^L(1+L)^(m−1)∏_{i∈S}(1−2^{−(w_i−1)})⁻¹。若某 smooth 权重=1，相关余隙级数非 Summable，而非宣称实际网格点数无限。 -/
theorem b_grid_upper_complete {d:ℕ}(hd:0<d){s w:Fin d→ℝ}(hw:jWeights s (jMinimum hd s) w):
    (∀ L:ℕ,∀ v:↥(jSmooth s (jMinimum hd s))→ℕ,
      v∈bVIndex s (jMinimum hd s) w L↔lA w v≤(L:ℝ)) ∧
    (∀ L:ℕ,aN w L≤∑ v∈bVIndex s (jMinimum hd s) w L,
      2^(bVLevel v)*bInner (jM s (jMinimum hd s)) (bB w L v)) ∧
    0<bC d ∧
    Summable (bSurplus (s:=s) (t:=jMinimum hd s) w) ∧
    (∑' v:↥(jSmooth s (jMinimum hd s))→ℕ,bSurplus w v)=
      ∏ i:↥(jSmooth s (jMinimum hd s)),(1-(2:ℝ)^(-(w i-1)))⁻¹ ∧
    (∀ L:ℕ,(aN w L:ℝ)≤bC d*(2:ℝ)^L*(1+(L:ℝ))^(jM s (jMinimum hd s)-1)*
      bGeom s (jMinimum hd s) w) ∧
    (∀ w':Fin d→ℝ,∀ i:↥(jSmooth s (jMinimum hd s)),w' i=1→
      ¬Summable (bSurplus (s:=s) (t:=jMinimum hd s) w')):=by
  have hm:0<jM s (jMinimum hd s):=j_m_pos hd s
  exact ⟨b_v_mem (j_weight_ge_one hw),b_grouped_upper hm hw,b_C_pos hd,(b_surplus_sum hw).1,
    (b_surplus_sum hw).2,b_upper hm hw,fun _ i hi=>b_zero_cost_gap_diverges i hi⟩

end
end MathLibrary.ApproximationTheory.AnisotropicGridUpper
