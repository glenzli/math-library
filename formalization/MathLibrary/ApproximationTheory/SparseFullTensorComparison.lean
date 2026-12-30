import MathLibrary.ApproximationTheory.SparseNumericBudget
import MathLibrary.ApproximationTheory.TensorStripTrapezoid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace MathLibrary.ApproximationTheory.SparseFullTensorComparison
open MathLibrary.ApproximationTheory.PeriodicTrapezoid
open MathLibrary.ApproximationTheory.TensorStripSeries
open MathLibrary.ApproximationTheory.TensorStripTrapezoid
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakLayerBound
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SparseWorstRate
open MathLibrary.ApproximationTheory.SparseCostRate
open Set Function Filter Asymptotics
open scoped BigOperators Classical Topology
noncomputable section

def gN (d n:ℕ):Fin d→ℕ:=fun _=>n

def gQ {d:ℕ}(n:ℕ)(f:(Fin d→ℝ)→ℂ):ℂ:=
  wMean (gN d n) (fun j=>f (wGrid (gN d n) j))

def gNodes (d n:ℕ):Finset (Fin d→ℝ):=Finset.univ.image (wGrid (gN d n))

theorem g_grid_injective {d n:ℕ}(hn:0<n):
    Function.Injective (wGrid (gN d n)):=by
  intro a b h
  funext i
  apply Fin.ext
  exact x_grid_injective hn (congrFun h i)

theorem g_nodes_card {d n:ℕ}(hn:0<n):(gNodes d n).card=n^d:=by
  rw [gNodes,Finset.card_image_of_injective _ (g_grid_injective hn),Finset.card_univ,w_count_card]
  simp [wCount,gN]

theorem g_orth {d n:ℕ}(hn:0<n)(k:Fin d→ℤ):
    gQ n (vBasis k)=if wDiv (gN d n) k then 1 else 0:=w_orth (fun _=>hn) k

def gAxis {d:ℕ}(i:Fin d)(k:ℤ):Fin d→ℤ:=fun j=>if j=i then k else 0

theorem g_axis_orth {d n:ℕ}(hn:0<n)(i:Fin d)(k:ℤ):
    gQ n (vBasis (gAxis i k))=if (n:ℤ)∣k then 1 else 0:=by
  rw [g_orth hn]
  have H:wDiv (gN d n) (gAxis i k)↔(n:ℤ)∣k:=by
    constructor
    · intro h
      simpa [gN,gAxis] using h i
    · intro h j
      by_cases hj:j=i <;> simp [gN,gAxis,hj,h]
  by_cases h:(n:ℤ)∣k
  · rw [if_pos (H.mpr h),if_pos h]
  · rw [if_neg (fun hh=>h (H.mp hh)),if_neg h]

theorem g_lowest_alias {d n:ℕ}(hn:0<n)(i:Fin d):
    gQ n (vBasis (gAxis i (n:ℤ)))=1 ∧
    ∀ k:ℤ,k≠0→k.natAbs<n→gQ n (vBasis (gAxis i k))=0:=by
  refine ⟨by rw [g_axis_orth hn,if_pos (dvd_refl _)],fun k hk hlt=>?_⟩
  rw [g_axis_orth hn,if_neg]
  intro h
  have H: n∣k.natAbs:=by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Int.natAbs_pos.mpr hk) H)

theorem g_Q_mul {d:ℕ}(n:ℕ)(a:ℂ)(f:(Fin d→ℝ)→ℂ):
    gQ n (fun x=>a*f x)=a*gQ n f:=by
  unfold gQ wMean
  rw [←Finset.mul_sum,mul_left_comm]

theorem g_alias {d n:ℕ}{M s:ℝ}(hn:0<n)(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    gQ n (zFun c)=∑' l:Fin d→ℤ,c (wMultiple (gN d n) l):=by
  let N:=gN d n
  have hN:∀ i,0<N i:=fun _=>hn
  have hsamp:∀ j:WGridIndex N,HasSum (fun k=>zTerm c k (wGrid N j)) (zFun c (wGrid N j)):=
    fun j=>z_series hs c hc (wGrid N j)
  have H:HasSum (fun k=>∑ j:WGridIndex N,zTerm c k (wGrid N j))
      (∑ j:WGridIndex N,zFun c (wGrid N j)):=hasSum_sum (fun j _=>hsamp j)
  have H':=H.mul_left ((wCount N:ℂ)⁻¹)
  have he:∀ k:Fin d→ℤ,(wCount N:ℂ)⁻¹*(∑ j:WGridIndex N,zTerm c k (wGrid N j))=
      if wDiv N k then c k else 0:=by
    intro k
    simp only [zTerm,←Finset.mul_sum]
    rw [mul_left_comm,←wMean,w_orth hN]
    split_ifs <;> simp
  simp_rw [he] at H'
  change HasSum (fun k:Fin d→ℤ=>if wDiv N k then c k else 0) (gQ n (zFun c)) at H'
  rw [←H'.tsum_eq]
  have hsub:(∑' k:{k:Fin d→ℤ // wDiv N k},c k.val)=
      ∑' k:Fin d→ℤ,if wDiv N k then c k else 0:=by
    simpa only [Set.indicator_apply,Set.mem_setOf_eq] using
      tsum_subtype {k:Fin d→ℤ | wDiv N k} c
  rw [←hsub]
  exact ((wMultipleEquiv N hN).tsum_eq (fun k=>c k.val)).symm

def gUniWeight (s:ℝ)(n:ℕ)(j:ℤ):ℝ:=zW s (j*(n:ℤ))

def gUniSum (s:ℝ)(n:ℕ):ℝ:=∑' j:ℤ,gUniWeight s n j

theorem g_uni_summable {s:ℝ}{n:ℕ}(hs:1<s)(hn:0<n):Summable (gUniWeight s n):=
  (z_weight_summable hs).comp_injective (fun _ _ h=>mul_right_cancel₀ (Nat.cast_ne_zero.mpr hn.ne') h)

theorem g_uni_nonneg (s:ℝ)(n:ℕ)(j:ℤ):0≤gUniWeight s n j:=z_weight_nonneg _ _

theorem g_uni_eq {s:ℝ}{n:ℕ}(hs:1<s)(hn:0<n):
    gUniSum s n=1+∑' j:ℤ,yMultiple s n j:=by
  have H:=(g_uni_summable hs hn).tsum_eq_add_tsum_ite 0
  simpa only [gUniSum,gUniWeight,yMultiple,zero_mul,zW,Int.natAbs_zero,Nat.cast_zero,add_zero,Real.one_rpow] using H

theorem g_uni_bound {s:ℝ}{n:ℕ}(hs:1<s)(hn:0<n):
    1≤gUniSum s n ∧ gUniSum s n≤1+2*yZeta s*(n:ℝ)^(-s):=by
  rw [g_uni_eq hs hn]
  have h0:0≤∑' j:ℤ,yMultiple s n j:=tsum_nonneg (fun j=>by unfold yMultiple;split_ifs <;> simp [z_weight_nonneg])
  constructor
  · linarith
  · rw [y_multiple_total hs hn]
    have H:=mul_le_mul_of_nonneg_left (y_pos_tail_bound hs hn) (by norm_num:0≤(2:ℝ))
    linarith

theorem g_decay_le_one {s:ℝ}{n:ℕ}(hs:1<s)(hn:0<n):(n:ℝ)^(-s)≤1:=by
  have H:1≤(n:ℝ):=by exact_mod_cast hn
  simpa only [Real.one_rpow] using
    (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1) H (by linarith : -s≤0))

theorem g_major_reindex {d n:ℕ}(s:ℝ)(l:Fin d→ℤ):
    zMajor s (wMultiple (gN d n) l)=∏ i,gUniWeight s n (l i):=rfl

theorem g_pow_diff (a:ℝ)(ha:1≤a)(d:ℕ):
    a^d-1≤(d:ℝ)*(a-1)*a^(d-1):=by
  rw [←geom_sum_mul a d]
  calc
    _≤(∑ _∈Finset.range d,a^(d-1))*(a-1):=
      mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun i hi=>
        pow_le_pow_right₀ ha (by have :=Finset.mem_range.mp hi;omega))) (sub_nonneg.mpr ha)
    _=_:=by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring

def gUpper (d:ℕ)(s:ℝ):ℝ:=1+(d:ℝ)*(2*yZeta s)*(1+2*yZeta s)^(d-1)

theorem g_upper_pos (d:ℕ)(s:ℝ):0<gUpper d s:=by
  have h:=y_zeta_nonneg s
  unfold gUpper
  positivity

theorem g_poly_error {d n:ℕ}{M s:ℝ}(hn:0<n)(hM:0≤M)(hs:1<s)
    (c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    ‖gQ n (zFun c)-zI (zFun c)‖≤gUpper d s*M*(n:ℝ)^(-s):=by
  let u: (Fin d→ℤ)→ℂ:=fun l=>c (wMultiple (gN d n) l)
  let B: (Fin d→ℤ)→ℝ:=fun l=>M*zMajor s (wMultiple (gN d n) l)
  let T: (Fin d→ℤ)→ℂ:=fun l=>if l=0 then 0 else u l
  let R: (Fin d→ℤ)→ℝ:=fun l=>if l=0 then 0 else B l
  have hBS:Summable (fun l:Fin d→ℤ=>∏ i,gUniWeight s n (l i)):=
    z_product_summable (fun _=>gUniWeight s n) (fun _=>g_uni_summable hs hn) (fun _=>g_uni_nonneg s n)
  have hB:Summable B:=by simpa only [B,g_major_reindex] using hBS.mul_left M
  have hU:Summable (fun l=>‖u l‖):=Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun l=>hc _) hB
  have hT:Summable (fun l=>‖T l‖):=hU.of_norm_bounded (fun l=>by
    dsimp [T];split_ifs <;> simp)
  have hR:Summable R:=hB.norm.of_norm_bounded (fun l=>by
    dsimp [R];split_ifs <;> simp)
  have hTR:∀ l,‖T l‖≤R l:=by
    intro l
    dsimp [T,R]
    split_ifs
    · simp
    · exact hc _
  have h0:u 0=zI (zFun c):=by simp [u,w_zero_multiple,z_integral hs c hc]
  have htail:gQ n (zFun c)-zI (zFun c)=∑' l,T l:=by
    rw [g_alias hn hs c hc]
    change (∑' l,u l)-zI (zFun c)=_
    rw [hU.of_norm.tsum_eq_add_tsum_ite 0,h0,add_sub_cancel_left]
  have hRsum:(∑' l,R l)=M*((gUniSum s n)^d-1):=by
    have H:=hB.tsum_eq_add_tsum_ite (0:Fin d→ℤ)
    change (∑' l,B l)=B 0+∑' l,R l at H
    have hprod:(∑' l,B l)=M*(gUniSum s n)^d:=by
      unfold B
      simp_rw [g_major_reindex,tsum_mul_left]
      rw [z_product_total (fun _=>gUniWeight s n) (fun _=>g_uni_summable hs hn)
        (fun _=>g_uni_nonneg s n),Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rfl
    have hzero:B 0=M:=by simp [B,w_zero_multiple,zMajor,zW]
    rw [hprod,hzero] at H
    linarith
  have hA:=g_uni_bound hs hn
  have hZ:=y_zeta_nonneg s
  have hPow:=g_decay_le_one hs hn
  have hAmax:gUniSum s n≤1+2*yZeta s:=
    hA.2.trans (by linarith [mul_le_mul_of_nonneg_left hPow (show 0≤2*yZeta s by positivity)])
  have hDiff:gUniSum s n-1≤2*yZeta s*(n:ℝ)^(-s):=by linarith [hA.2]
  have hNorm:‖gQ n (zFun c)-zI (zFun c)‖≤M*((gUniSum s n)^d-1):=by
    rw [htail,←hRsum]
    exact (norm_tsum_le_tsum_norm hT).trans (hT.tsum_le_tsum hTR hR)
  have hFac:(gUniSum s n)^(d-1)≤(1+2*yZeta s)^(d-1):=
    pow_le_pow_left₀ (by linarith [hA.1]) hAmax _
  calc
    _≤M*((gUniSum s n)^d-1):=hNorm
    _≤M*((d:ℝ)*(gUniSum s n-1)*(gUniSum s n)^(d-1)):=
      mul_le_mul_of_nonneg_left (g_pow_diff _ hA.1 d) hM
    _≤M*((d:ℝ)*(2*yZeta s*(n:ℝ)^(-s))*(1+2*yZeta s)^(d-1)):=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_left hDiff (by positivity)) hFac
        (pow_nonneg (by linarith [hA.1]) _) (by positivity)) hM
    _=((d:ℝ)*(2*yZeta s)*(1+2*yZeta s)^(d-1))*M*(n:ℝ)^(-s):=by ring
    _≤_:=by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ hM) (by positivity)
      unfold gUpper
      linarith

theorem g_axis_major {d:ℕ}(s:ℝ)(i:Fin d)(k:ℤ):zMajor s (gAxis i k)=zW s k:=by
  have H:(fun j:Fin d=>zW s (gAxis i k j))=fun j=>if j=i then zW s k else 1:=by
    funext j
    by_cases h:j=i <;> simp [gAxis,h,zW]
  unfold zMajor
  rw [H,Finset.prod_ite_eq',if_pos (Finset.mem_univ i)]

def gWitnessCoeff {d:ℕ}(i:Fin d)(n:ℕ)(M s:ℝ)(k:Fin d→ℤ):ℂ:=
  if k=gAxis i (n:ℤ) then (M*(1+(n:ℝ))^(-s):ℝ) else 0

theorem g_witness_class {d:ℕ}(i:Fin d)(n:ℕ){M s:ℝ}(hM:0≤M):zClass M s (gWitnessCoeff i n M s):=by
  intro k
  unfold gWitnessCoeff
  by_cases h:k=gAxis i (n:ℤ)
  · subst k
    rw [if_pos rfl,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),g_axis_major]
    simp [zW]
  · rw [if_neg h,norm_zero]
    exact mul_nonneg hM (Finset.prod_nonneg (fun _ _=>z_weight_nonneg _ _))

theorem g_axis_ne_zero {d n:ℕ}(i:Fin d)(hn:0<n):gAxis i (n:ℤ)≠0:=by
  intro h
  have H:=congrFun h i
  have H':(n:ℤ)=0:=by simpa [gAxis] using H
  exact (Nat.cast_ne_zero.mpr hn.ne') H'

theorem g_witness_fun {d:ℕ}(i:Fin d)(n:ℕ)(M s:ℝ):
    zFun (gWitnessCoeff i n M s)=fun x=>(M*(1+(n:ℝ))^(-s):ℝ)*vBasis (gAxis i (n:ℤ)) x:=by
  funext x
  unfold zFun
  rw [tsum_eq_single (gAxis i (n:ℤ))]
  · simp [zTerm,gWitnessCoeff]
  · intro k hk; simp [zTerm,gWitnessCoeff,hk]

theorem g_witness_error {d n:ℕ}(i:Fin d)(hn:0<n){M s:ℝ}(hM:0≤M)(hs:1<s):
    ‖gQ n (zFun (gWitnessCoeff i n M s))-zI (zFun (gWitnessCoeff i n M s))‖=
      M*(1+(n:ℝ))^(-s):=by
  have hI:zI (zFun (gWitnessCoeff i n M s))=0:=by
    rw [z_integral hs _ (g_witness_class i n hM),gWitnessCoeff,if_neg (Ne.symm (g_axis_ne_zero i hn))]
  rw [hI,sub_zero,g_witness_fun,g_Q_mul,g_axis_orth hn,if_pos (dvd_refl _),mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

def gErrors (d:ℕ)(M s:ℝ)(n:ℕ):Set ℝ:=
  {e|∃ f∈xFunClass d M s,e=‖gQ n f-zI f‖}

def gWorst (d:ℕ)(M s:ℝ)(n:ℕ):ℝ:=sSup (gErrors d M s n)

theorem g_worst_bdd {d n:ℕ}{M s:ℝ}(hn:0<n)(hM:0≤M)(hs:1<s):BddAbove (gErrors d M s n):=by
  refine ⟨gUpper d s*M*(n:ℝ)^(-s),?_⟩
  rintro e ⟨f,⟨c,hc,rfl⟩,rfl⟩
  exact g_poly_error hn hM hs c hc

theorem g_worst_bounds {d n:ℕ}{M s:ℝ}(hd:0<d)(hn:0<n)(hM:0≤M)(hs:1<s):
    (2:ℝ)^(-s)*M*(n:ℝ)^(-s)≤gWorst d M s n ∧
    gWorst d M s n≤gUpper d s*M*(n:ℝ)^(-s):=by
  let i:Fin d:=⟨0,hd⟩
  let f:=zFun (gWitnessCoeff i n M s)
  have hf:f∈xFunClass d M s:=⟨gWitnessCoeff i n M s,g_witness_class i n hM,rfl⟩
  have he:‖gQ n f-zI f‖∈gErrors d M s n:=⟨f,hf,rfl⟩
  have hN:0<(n:ℝ):=Nat.cast_pos.mpr hn
  have hN1:1≤(n:ℝ):=by exact_mod_cast hn
  have hP:(2*(n:ℝ))^(-s)≤(1+(n:ℝ))^(-s):=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num) hN.le] at hP
  constructor
  · calc
      _=M*((2:ℝ)^(-s)*(n:ℝ)^(-s)):=by ring
      _≤M*(1+(n:ℝ))^(-s):=mul_le_mul_of_nonneg_left hP hM
      _=‖gQ n f-zI f‖:=(g_witness_error i hn hM hs).symm
      _≤_:=le_csSup (g_worst_bdd hn hM hs) he
  · apply csSup_le ⟨_,he⟩
    rintro e ⟨f',⟨c,hc,rfl⟩,rfl⟩
    exact g_poly_error hn hM hs c hc

theorem g_cost_scale {d n:ℕ}{s:ℝ}(hd:0<d):
    ((n:ℝ)^d)^(-s/(d:ℝ))=(n:ℝ)^(-s) := by
  rw [←Real.rpow_natCast_mul (x:=(n:ℝ)) (Nat.cast_nonneg n) d (-s/(d:ℝ))]
  congr 1
  field_simp [show (d:ℝ)≠0 by exact_mod_cast hd.ne']

theorem g_rate_ratio {d:ℕ}{s:ℝ}(hd:1<d)(hs:1<s):
    Tendsto (fun B:ℝ=>B^(-s)*(1+Real.log B)^(dExp d s)/B^(-s/(d:ℝ))) atTop (𝓝 0):=by
  let γ:=s-s/(d:ℝ)
  have hdR:1<(d:ℝ):=by exact_mod_cast hd
  have hγ:0<γ:=sub_pos.mpr (div_lt_self (by linarith : 0<s) hdR)
  have hκ:=d_exp_nonneg d hs
  have HB:(fun B:ℝ=>(1+Real.log B)^(dExp d s)) =O[atTop] fun B=>Real.log B^(dExp d s):=by
    apply IsBigO.of_bound ((2:ℝ)^(dExp d s))
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with B hB
    have H:=Real.rpow_le_rpow (show 0≤1+Real.log B by linarith)
      (show 1+Real.log B≤2*Real.log B by linarith) hκ
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by linarith)] at H
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith :0≤1+Real.log B) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith :0≤Real.log B) _)] using H
  have H:=HB.trans_isLittleO (isLittleO_log_rpow_rpow_atTop (dExp d s) hγ)
  refine H.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  calc
    _=(1+Real.log B)^(dExp d s)*B^(-γ):=by rw [div_eq_mul_inv,Real.rpow_neg hB.le]
    _=_:=by rw [show -γ= -s-(-s/(d:ℝ)) by unfold γ;ring,Real.rpow_sub hB];ring

theorem g_grid_count_tendsto {d:ℕ}(hd:0<d):Tendsto (fun L:ℕ=>(rN d L:ℝ)) atTop atTop:=by
  apply tendsto_atTop_mono (f:=fun L:ℕ=>(L:ℝ))
  · intro L
    exact_mod_cast (Nat.lt_pow_self (by decide : 1<(2:ℕ))).le.trans (d_count_exponential hd L)
  · exact tendsto_natCast_atTop_atTop

theorem g_sparse_worst_nonneg {d L:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s):0≤xWorst d M s L:=by
  obtain ⟨e,he⟩:=x_nonempty (d:=d) (s:=s) hM L
  obtain ⟨f,hf,rfl⟩:=he
  exact (norm_nonneg _).trans (le_csSup (x_bdd hd hM hs) ⟨f,hf,rfl⟩)

theorem g_sparse_normalized {d:ℕ}{M s:ℝ}(hd:1<d)(hM:0≤M)(hs:1<s):
    Tendsto (fun L:ℕ=>xWorst d M s L/(rN d L:ℝ)^(-s/(d:ℝ))) atTop (𝓝 0):=by
  have hd0:0<d:=by omega
  have HT: Tendsto (fun L:ℕ=>dCostRate d s L/(rN d L:ℝ)^(-s/(d:ℝ))) atTop (𝓝 0):=
    (g_rate_ratio hd hs).comp (g_grid_count_tendsto hd0)
  have HCT:Tendsto (fun L:ℕ=>(xHi d s*dCostHi d s*M)*(dCostRate d s L/(rN d L:ℝ)^(-s/(d:ℝ))))
      atTop (𝓝 0):=by simpa only [mul_zero] using HT.const_mul (xHi d s*dCostHi d s*M)
  refine squeeze_zero' (Eventually.of_forall fun L=>div_nonneg (g_sparse_worst_nonneg (L:=L) hd0 hM hs) (by positivity)) ?_ HCT
  filter_upwards [eventually_ge_atTop (2*d)] with L hL
  have H: xWorst d M s L≤(xHi d s*dCostHi d s)*M*dCostRate d s L:=(d_cost_worst hd0 hL hM hs).2
  simpa only [mul_div_assoc] using div_le_div_of_nonneg_right H (by positivity :0≤(rN d L:ℝ)^(-s/(d:ℝ)))

theorem g_common_budget {d:ℕ}{M s:ℝ}(hd:1<d)(hM:0<M)(hs:1<s):
    ∃ L₀:ℕ,∀ L≥L₀,∀ n>0,n^d≤rN d L→xWorst d M s L<gWorst d M s n:=by
  have hd0:0<d:=by omega
  have hc:0<(2:ℝ)^(-s)*M:=mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hM
  obtain ⟨L₀,hL₀⟩:=eventually_atTop.mp ((tendsto_order.mp (g_sparse_normalized hd hM.le hs)).2 _ hc)
  refine ⟨L₀,fun L hL n hn hCost=>?_⟩
  have hD:0<(rN d L:ℝ)^(-s/(d:ℝ)):=Real.rpow_pos_of_pos (d_count_pos hd0 L) _
  have hstrict:= (div_lt_iff₀ hD).mp (hL₀ L hL)
  have hBudget:(n:ℝ)^d≤(rN d L:ℝ):=by exact_mod_cast hCost
  have hNeg: -s/(d:ℝ)≤0:=div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have H:=Real.rpow_le_rpow_of_nonpos (pow_pos (Nat.cast_pos.mpr hn) d) hBudget hNeg
  rw [g_cost_scale (s:=s) hd0] at H
  exact hstrict.trans_le ((mul_le_mul_of_nonneg_left H hc.le).trans (g_worst_bounds hd0 hn hM.le hs).1)

/-- Math Workspace anchor: h-c84b745548a28bfc
在同一真实混合代数 Fourier 函数类下，等边 n 点全坐标张量的实际网格含 n^d 个互异点，单方向最低非零混叠频率 n；真实全张量规则最坏误差夹于 2^(−s) M n^(−s) 与显式 C_(d,s) M n^(−s)。对d>1、M>0,s>1，实际稀疏固定规则最坏误差归一到全张量预算速率趋零，充分大L下比所有 n^d≤N_L 的等边全张量规则最坏误差严格小。 -/
theorem g_full_comparison {d:ℕ}{M s:ℝ}(hd:0<d)(hs:1<s)(hM:0<M):
    (∀ n>0,(gNodes d n).card=n^d ∧
      (∀ i:Fin d,gQ n (vBasis (gAxis i (n:ℤ)))=1 ∧
        ∀ k:ℤ,k≠0→k.natAbs<n→gQ n (vBasis (gAxis i k))=0) ∧
      (2:ℝ)^(-s)*M*(n:ℝ)^(-s)≤gWorst d M s n ∧
      gWorst d M s n≤gUpper d s*M*(n:ℝ)^(-s)) ∧
    (1<d→∃ L₀:ℕ,∀ L≥L₀,∀ n>0,n^d≤rN d L→xWorst d M s L<gWorst d M s n):=
  ⟨fun _ hn=>⟨g_nodes_card hn,g_lowest_alias hn,g_worst_bounds hd hn hM.le hs⟩,
    fun h=>g_common_budget h hM hs⟩

end
end MathLibrary.ApproximationTheory.SparseFullTensorComparison
