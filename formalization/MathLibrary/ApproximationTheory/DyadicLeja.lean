import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.BitIndices
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

namespace MathLibrary.ApproximationTheory.DyadicLeja
open Polynomial Set Filter Complex
open scoped BigOperators Topology
noncomputable section

def lDisk:Set ℂ:=Metric.closedBall 0 1
def lPoly (e:ℕ→ℂ)(n:ℕ):ℂ[X]:=∏ j∈Finset.range n,(X-C (e j))
def lVal (e:ℕ→ℂ)(n:ℕ)(z:ℂ):ℂ:=(lPoly e n).eval z
def lMax (e:ℕ→ℂ)(n:ℕ):ℝ:=sSup {r | ∃ z∈lDisk,‖lVal e n z‖=r}
def lStep (e:ℕ→ℂ)(n:ℕ):Prop:=e n∈lDisk ∧ ∀ z∈lDisk,‖lVal e n z‖≤‖lVal e n (e n)‖
def lLeja (e:ℕ→ℂ):Prop:=e 0=1 ∧ Function.Injective e ∧ ∀ n,lStep e n

theorem l_disk_mem (z:ℂ):z∈lDisk↔‖z‖≤1:=by simp [lDisk,Metric.mem_closedBall,dist_zero_right]
theorem l_poly_monic (e:ℕ→ℂ)(n:ℕ):(lPoly e n).Monic:=Polynomial.monic_prod_X_sub_C e _
theorem l_poly_degree (e:ℕ→ℂ)(n:ℕ):(lPoly e n).natDegree=n:=by
  unfold lPoly
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _=>Polynomial.monic_X_sub_C (e j))]
  simp
theorem l_val_prod (e:ℕ→ℂ)(n:ℕ)(z:ℂ):lVal e n z=∏ j∈Finset.range n,(z-e j):=by
  simp [lVal,lPoly,Polynomial.eval_prod]
theorem l_val_zero (e:ℕ→ℂ)(z:ℂ):lVal e 0 z=1:=by simp [l_val_prod]
theorem l_val_root (e:ℕ→ℂ)(n j:ℕ)(hj:j<n):lVal e n (e j)=0:=by
  rw [l_val_prod]
  exact Finset.prod_eq_zero (f:=fun k=>e j-e k) (Finset.mem_range.mpr hj) (sub_self _)
theorem l_val_cont (e:ℕ→ℂ)(n:ℕ):Continuous (lVal e n):=(lPoly e n).continuous

theorem l_open_infinite:Set.Infinite (Metric.ball (0:ℂ) 1):=by
  apply (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).image Complex.ofReal_injective.injOn |>.mono
  rintro z ⟨x,hx,rfl⟩
  simpa [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1] using hx.2

theorem l_general_max (e:ℕ→ℂ)(n:ℕ):
    ∃ z∈lDisk,0<‖lVal e n z‖ ∧ (∀ w∈lDisk,‖lVal e n w‖≤‖lVal e n z‖) :=
  by
  obtain ⟨z,hz,hmax⟩:=(isCompact_closedBall (0:ℂ) 1).exists_isMaxOn
    (⟨0,by simp⟩ : (Metric.closedBall (0:ℂ) 1).Nonempty) (l_val_cont e n).norm.continuousOn
  refine ⟨z,hz,?_,fun w hw=>hmax hw⟩
  by_contra h
  have hz0:‖lVal e n z‖=0:=le_antisymm (le_of_not_gt h) (norm_nonneg _)
  have heq:Set.Infinite {w:ℂ | (lPoly e n).IsRoot w}:=l_open_infinite.mono (by
    intro w hw
    change lVal e n w=0
    exact norm_eq_zero.mp (le_antisymm ((hmax (Metric.ball_subset_closedBall hw)).trans_eq hz0) (norm_nonneg _)))
  exact (l_poly_monic e n).ne_zero (Polynomial.eq_zero_of_infinite_isRoot _ heq)

/-- Math Workspace anchor: h-333d0002a0437dbd
真实闭单位圆盘及首一节点多项式的定义，紧性保证最大模达到且正，非恒定最大点在边界，新点不同于任意旧节点。 -/
theorem l_general_max_eq (e:ℕ→ℂ)(n:ℕ):
    ∃ z∈lDisk,0<lMax e n ∧ ‖lVal e n z‖=lMax e n ∧ ∀ w∈lDisk,‖lVal e n w‖≤lMax e n:=by
  obtain ⟨z,hz,hpos,hm⟩:=l_general_max e n
  have hB:BddAbove {r:ℝ | ∃ z∈lDisk,‖lVal e n z‖=r}:=⟨_,by rintro r ⟨w,hw,rfl⟩;exact hm w hw⟩
  have hS:({r:ℝ | ∃ z∈lDisk,‖lVal e n z‖=r}:Set ℝ).Nonempty:=⟨_,z,hz,rfl⟩
  have hZ:‖lVal e n z‖=lMax e n:=le_antisymm (le_csSup hB ⟨_,hz,rfl⟩)
    (csSup_le hS (by rintro r ⟨w,hw,rfl⟩;exact hm w hw))
  exact ⟨z,hz,hZ ▸ hpos,hZ,fun w hw=>hZ ▸ hm w hw⟩

theorem l_boundary_max (e:ℕ→ℂ)(n:ℕ)(hn:0<n)(z:ℂ)(hz:z∈lDisk)
    (hm:∀ w∈lDisk,‖lVal e n w‖≤‖lVal e n z‖):‖z‖=1:=by
  have hzle:‖z‖≤1:=(l_disk_mem z).mp hz
  by_contra h
  have hzlt:‖z‖<1:=lt_of_le_of_ne hzle h
  have hzb:z∈Metric.ball (0:ℂ) 1:=by simpa [Metric.mem_ball,dist_zero_right] using hzlt
  have hd:DifferentiableOn ℂ (lVal e n) (Metric.ball 0 1):=(lPoly e n).differentiable.differentiableOn
  have hconst:=Complex.eq_const_of_exists_max hd hzb (fun w hw=>hm w (Metric.ball_subset_closedBall hw))
  have heq:Set.Infinite {w:ℂ | (lPoly e n).eval w=(C (lVal e n z)).eval w}:=l_open_infinite.mono (by
    intro w hw
    simpa only [eval_C,Function.const_apply] using hconst hw)
  have hp:=Polynomial.eq_of_infinite_eval_eq _ _ heq
  have hh:=congrArg Polynomial.natDegree hp
  rw [l_poly_degree,natDegree_C] at hh
  omega

theorem l_step_distinct (e:ℕ→ℂ)(n:ℕ)(h:lStep e n):∀ j<n,e j≠e n:=by
  obtain ⟨z,hz,hpos,_⟩:=l_general_max e n
  intro j hj he
  have hh:=h.2 z hz
  rw [←he,l_val_root e n j hj,norm_zero] at hh
  linarith

def lRot (m:ℕ):ℂ:=Complex.exp (((Real.pi/(2^m:ℕ):ℝ):ℂ)*Complex.I)
def lBlock : ℕ→List ℂ
  | 0=>[1]
  | m+1=>lBlock m++(lBlock m).map (fun z=>lRot m*z)
theorem l_rot_norm (m:ℕ):‖lRot m‖=1:=Complex.norm_exp_ofReal_mul_I _
theorem l_rot_ne (m:ℕ):lRot m≠0:=Complex.exp_ne_zero _
theorem l_rot_power (m:ℕ):(lRot m)^(2^m)=-1:=by
  unfold lRot
  rw [←Complex.exp_nat_mul]
  have h:(2^m:ℕ)≠0:=by positivity
  rw [show ((2^m:ℕ):ℂ)*(((Real.pi/(2^m:ℕ):ℝ):ℂ)*Complex.I)=(Real.pi:ℂ)*Complex.I by
    push_cast;field_simp [Nat.cast_ne_zero.mpr h]]
  exact Complex.exp_pi_mul_I
theorem l_block_length (m:ℕ):(lBlock m).length=2^m:=by
  induction m with
  | zero=>simp [lBlock]
  | succ m ih=>simp [lBlock,ih,pow_succ,two_mul,mul_comm]
theorem l_block_prefix {m k:ℕ}(h:m≤k):lBlock m <+: lBlock k:=by
  induction k with
  | zero=>have he:m=0:=by omega
          subst m;exact List.prefix_rfl
  | succ k ih=>
    by_cases he:m=k+1
    · subst m;exact List.prefix_rfl
    · exact (ih (by omega)).trans ⟨_,rfl⟩
theorem l_block_nodup_root (m:ℕ):
    (lBlock m).Nodup ∧ ∀ z∈lBlock m,z^(2^m)=1:=by
  induction m with
  | zero=>simp [lBlock]
  | succ m ih=>
    constructor
    · rw [lBlock,List.nodup_append]
      refine ⟨ih.1,ih.1.map (fun x y he=>mul_left_cancel₀ (l_rot_ne m) he),?_⟩
      intro z hz w hw hzw
      subst w
      obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hw
      have h:=ih.2 _ hz
      rw [mul_pow,l_rot_power,ih.2 v hv,mul_one] at h
      norm_num at h
    · intro z hz
      rw [lBlock,List.mem_append] at hz
      rw [pow_succ,pow_mul]
      rcases hz with h|h
      · rw [ih.2 z h];norm_num
      · obtain ⟨v,hv,rfl⟩:=List.mem_map.mp h
        rw [mul_pow,l_rot_power,ih.2 v hv,mul_one];norm_num

def lListEval (L:List ℂ)(z:ℂ):ℂ:=(L.map (fun e=>z-e)).prod
theorem l_list_rot (L:List ℂ)(σ z:ℂ)(hσ:σ≠0):
    lListEval (L.map (fun e=>σ*e)) z=σ^L.length*lListEval L (z/σ):=by
  induction L with
  | nil=>simp [lListEval]
  | cons a L ih=>
    simp only [lListEval,List.map_cons,List.prod_cons,List.length_cons] at *
    rw [ih,pow_succ,show z-σ*a=σ*(z/σ-a) by field_simp]
    ring
theorem l_complete_list_eval (m:ℕ)(z:ℂ):lListEval (lBlock m) z=z^(2^m)-1:=by
  induction m generalizing z with
  | zero=>simp [lListEval,lBlock]
  | succ m ih=>
    unfold lBlock
    rw [show lListEval (lBlock m++(lBlock m).map (fun q=>lRot m*q)) z=
        lListEval (lBlock m) z*lListEval ((lBlock m).map (fun q=>lRot m*q)) z by simp [lListEval,List.map_append,List.prod_append]]
    rw [l_list_rot _ _ _ (l_rot_ne m),l_block_length,ih,ih,div_pow,l_rot_power,pow_succ,pow_mul]
    norm_num
    ring
theorem l_complete_roots (m:ℕ)(z:ℂ):z∈lBlock m↔z^(2^m)=1:=by
  constructor
  · exact (l_block_nodup_root m).2 z
  · intro hz
    have he:lListEval (lBlock m) z=0:=by rw [l_complete_list_eval,hz,sub_self]
    unfold lListEval at he
    obtain ⟨q,hq,hzero⟩:=List.mem_map.mp (List.prod_eq_zero_iff.mp he)
    have h:z=q:=sub_eq_zero.mp hzero
    rwa [h]

def lSeq (n:ℕ):ℂ:=(lBlock (n+1))[n]'(by rw [l_block_length];exact (Nat.lt_two_pow_self (n:=n)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
theorem l_seq_block {m n:ℕ}(h:n<2^m):lSeq n=(lBlock m)[n]'(by simpa [l_block_length] using h):=by
  unfold lSeq
  by_cases hm:n+1≤m
  · exact (l_block_prefix hm).getElem _
  · exact ((l_block_prefix (by omega:m≤n+1)).getElem (by simpa [l_block_length] using h)).symm
theorem l_seq_zero:lSeq 0=1:=by rw [l_seq_block (m:=0) (by decide)];rfl
theorem l_seq_rotate {m r:ℕ}(hr:r<2^m):lSeq (2^m+r)=lRot m*lSeq r:=by
  have hh:2^m+r<2^(m+1):=by rw [pow_succ];omega
  rw [l_seq_block hh,l_seq_block hr]
  simp only [lBlock]
  rw [List.getElem_append_right (by rw [l_block_length];omega),List.getElem_map]
  congr 1
  simp [l_block_length]
theorem l_seq_root {m n:ℕ}(h:n<2^m):(lSeq n)^(2^m)=1:=by
  rw [l_seq_block h]
  exact (l_block_nodup_root m).2 _ (List.getElem_mem _)
theorem l_seq_norm (n:ℕ):‖lSeq n‖=1:=by
  have hh:n<2^(n+1):=by exact (Nat.lt_two_pow_self (n:=n)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hp:=congrArg norm (l_seq_root hh)
  rw [norm_pow,norm_one] at hp
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (show (2:ℕ)^(n+1)≠0 by positivity)).mp (by simpa using hp)
theorem l_seq_inj:Function.Injective lSeq:=by
  intro i j h
  let m:=max i j+1
  have hi:i<2^m:=(le_max_left i j).trans_lt <| (Nat.lt_two_pow_self (n:=max i j)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have hj:j<2^m:=(le_max_right i j).trans_lt <| (Nat.lt_two_pow_self (n:=max i j)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  rw [l_seq_block hi,l_seq_block hj] at h
  exact (List.Nodup.getElem_inj_iff (l_block_nodup_root m).1).mp h

theorem l_complete_eval (m:ℕ)(z:ℂ):lVal lSeq (2^m) z=z^(2^m)-1:=by
  rw [l_val_prod,←Fin.prod_univ_eq_prod_range]
  have h:(∏ j:Fin (2^m),(z-lSeq j.val))=lListEval (lBlock m) z:=by
    have he:=Fin.prod_univ_fun_getElem (lBlock m) (fun q=>z-q)
    convert he using 1
    apply Fintype.prod_equiv (finCongr (l_block_length m).symm)
    intro j
    exact congrArg (fun q=>z-q) (l_seq_block j.isLt)
  rw [h,l_complete_list_eval]
theorem l_complete_poly (m:ℕ):lPoly lSeq (2^m)=X^(2^m)-1:=by
  apply Polynomial.funext
  intro z
  simpa [lVal] using l_complete_eval m z

theorem l_split_eval {m r:ℕ}(hr:r≤2^m)(z:ℂ):
    lVal lSeq (2^m+r) z=(z^(2^m)-1)*(lRot m)^r*lVal lSeq r (z/lRot m):=by
  rw [l_val_prod,Finset.prod_range_add,←l_val_prod,l_complete_eval]
  have hh:(∏ j∈Finset.range r,(z-lSeq (2^m+j)))=(lRot m)^r*lVal lSeq r (z/lRot m):=by
    rw [l_val_prod]
    calc _=∏ j∈Finset.range r,lRot m*(z/lRot m-lSeq j):=by
           apply Finset.prod_congr rfl
           intro j hj
           rw [l_seq_rotate ((Finset.mem_range.mp hj).trans_le hr)]
           field_simp [l_rot_ne m]
         _=_:=by rw [Finset.prod_mul_distrib];simp
  rw [hh]
  ring

theorem l_split_candidate {m r:ℕ}(hr:r<2^m):
    lVal lSeq (2^m+r) (lSeq (2^m+r))=(-2:ℂ)*(lRot m)^r*lVal lSeq r (lSeq r):=by
  rw [l_split_eval hr.le,l_seq_rotate hr,mul_pow,l_rot_power,l_seq_root hr,mul_one]
  rw [mul_div_cancel_left₀ _ (l_rot_ne m)]
  norm_num

theorem l_leja_prefix (m:ℕ):∀ n<2^m,lStep lSeq n:=by
  induction m with
  | zero=>
    intro n hn
    have he:n=0:=by simp at hn;omega
    subst n
    exact ⟨(l_disk_mem _).mpr (l_seq_norm _).le,fun z hz=>by rw [l_val_zero,l_val_zero]⟩
  | succ m ih=>
    intro n hn
    by_cases hm:n<2^m
    · exact ih n hm
    · let r:=n-2^m
      have hnr:n=2^m+r:=by dsimp [r];omega
      have hr:r<2^m:=by rw [pow_succ] at hn;omega
      rw [hnr]
      refine ⟨(l_disk_mem _).mpr (l_seq_norm _).le,?_⟩
      intro z hz
      have hz0:‖z‖≤1:=(l_disk_mem z).mp hz
      have hz':z/lRot m∈lDisk:=(l_disk_mem _).mpr (by simpa [norm_div,l_rot_norm] using hz0)
      have hfirst:‖z^(2^m)-1‖≤2:=by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_pow,norm_one]
        have hpow:‖z‖^(2^m)≤1:=pow_le_one₀ (norm_nonneg _) hz0
        linarith
      rw [l_split_eval hr.le,l_split_candidate hr,norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,l_rot_norm,one_pow]
      norm_num
      exact mul_le_mul hfirst ((ih r hr).2 _ hz') (norm_nonneg _) (by norm_num)

/-- Math Workspace anchor: h-997b56a6b9d5e951
真实旋转递归列表及实际无限前缀，完整二进块是全部单位根，实际每步满足 Leja 最大模性质。 -/
theorem l_leja:lLeja lSeq:=⟨l_seq_zero,l_seq_inj,fun n=>l_leja_prefix (n+1) n ((Nat.lt_two_pow_self (n:=n)).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))⟩

def lPeak (n:ℕ):ℝ:=‖lVal lSeq n (lSeq n)‖
theorem l_peak_eq_max (n:ℕ):lPeak n=lMax lSeq n:=by
  obtain ⟨hmem,hmax⟩:=l_leja.2.2 n
  unfold lPeak lMax
  have hS:({r | ∃ z∈lDisk,‖lVal lSeq n z‖=r}:Set ℝ).Nonempty:=⟨_,lSeq n,hmem,rfl⟩
  have hB:BddAbove {r:ℝ | ∃ z∈lDisk,‖lVal lSeq n z‖=r}:=⟨_,by rintro r ⟨z,hz,rfl⟩;exact hmax z hz⟩
  exact le_antisymm (le_csSup hB ⟨_,hmem,rfl⟩) (csSup_le hS (by rintro r ⟨z,hz,rfl⟩;exact hmax z hz))
theorem l_peak_split {m r:ℕ}(hr:r<2^m):lPeak (2^m+r)=2*lPeak r:=by
  rw [lPeak,l_split_candidate hr]
  simp [norm_pow,l_rot_norm,lPeak]

-- The exact binary support, using Mathlib's canonical sorted bit indices.
def lBits (n:ℕ):Finset ℕ:=n.bitIndices.toFinset
def lPop (n:ℕ):ℕ:=n.bitIndices.length
theorem l_bits_sum (n:ℕ):∑ k∈lBits n,2^k=n:=by
  rw [lBits,List.sum_toFinset _ Nat.bitIndices_nodup]
  exact Nat.twoPowSum_bitIndices n
theorem l_bits_card (n:ℕ):(lBits n).card=lPop n:=List.toFinset_card_of_nodup Nat.bitIndices_nodup
theorem l_bits_lt {m r k:ℕ}(hr:r<2^m)(hk:k∈lBits r):k<m:=by
  have hh:=Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp hk)
  exact (pow_lt_pow_iff_right₀ (by decide:1<(2:ℕ))).mp (hh.trans_lt hr)
theorem l_bits_append {m r:ℕ}(hr:r<2^m):
    (2^m+r).bitIndices=r.bitIndices++[m]:=by
  have hs:(r.bitIndices++[m]).SortedLT:=by
    rw [List.sortedLT_iff_pairwise,List.pairwise_append]
    refine ⟨Nat.bitIndices_sorted.pairwise,by simp,?_⟩
    intro a ha b hb
    have h:b=m:=by simpa using hb
    subst b
    exact l_bits_lt hr (List.mem_toFinset.mpr ha)
  have h:=Nat.bitIndices_twoPowsum hs
  simpa [List.map_append,List.sum_append,Nat.twoPowSum_bitIndices,add_comm] using h
theorem l_bits_split {m r:ℕ}(hr:r<2^m):lBits (2^m+r)=insert m (lBits r):=by
  ext k
  simp [lBits,l_bits_append hr]
theorem l_pop_split {m r:ℕ}(hr:r<2^m):lPop (2^m+r)=lPop r+1:=by
  simp [lPop,l_bits_append hr]
theorem l_binary_split (n:ℕ)(hn:0<n):∃ m r:ℕ,r<2^m ∧ n=2^m+r:=by
  refine ⟨n.log2,n-2^n.log2,?_,?_⟩
  · have h:=Nat.lt_log2_self (n:=n)
    rw [pow_succ] at h
    omega
  · have h:=Nat.log2_self_le hn.ne'
    omega
theorem l_peak_pop (n:ℕ):lPeak n=2^(lPop n):=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases hn:n=0
    · subst n;simp [lPeak,lPop,l_val_zero]
    · obtain ⟨m,r,hr,rfl⟩:=l_binary_split n (Nat.pos_of_ne_zero hn)
      rw [l_peak_split hr,l_pop_split hr,ih r (Nat.lt_add_of_pos_left (by positivity)),pow_succ,mul_comm]
theorem l_pop_linear (n:ℕ):2^(lPop n)≤n+1:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases hn:n=0
    · subst n;simp [lPop]
    · obtain ⟨m,r,hr,rfl⟩:=l_binary_split n (Nat.pos_of_ne_zero hn)
      rw [l_pop_split hr,pow_succ]
      have h:=ih r (Nat.lt_add_of_pos_left (by positivity))
      omega
/-- Math Workspace anchor: h-d99ec4ca22f48ff9
任意自然数前缀的真实圆盘最大模恰为 2 的二进位一数量次幂；二的幂前缀最大值2，全一位前缀达到 n+1。 -/
theorem l_max_formula (n:ℕ):lMax lSeq n=2^(lPop n):=by rw [←l_peak_eq_max,l_peak_pop]

theorem l_peak_power_two (m:ℕ):lMax lSeq (2^m)=2:=by
  rw [←l_peak_eq_max,l_peak_pop]
  simp [lPop]
theorem l_pop_all_ones (s:ℕ):lPop (2^s-1)=s:=by
  induction s with
  | zero=>simp [lPop]
  | succ s ih=>
    have hp:0<2^s:=by positivity
    have he:2^(s+1)-1=2^s+(2^s-1):=by rw [pow_succ];omega
    rw [he,l_pop_split (by omega),ih]
theorem l_peak_all_ones (s:ℕ):lMax lSeq (2^s-1)=(2^s:ℝ):=by rw [←l_peak_eq_max,l_peak_pop,l_pop_all_ones]
theorem l_max_linear (n:ℕ):lMax lSeq n≤(n:ℝ)+1:=by
  rw [←l_peak_eq_max,l_peak_pop]
  exact_mod_cast l_pop_linear n

-- Every selected binary digit gives an actual unit-modulus polynomial factor.
theorem l_eval_factorization (n:ℕ):
    ∃ η:ℕ→ℂ,(∀ k∈lBits n,‖η k‖=1) ∧
      ∀ z:ℂ,lVal lSeq n z=∏ k∈lBits n,(z^(2^k)-η k):=by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases hn:n=0
    · subst n;exact ⟨fun _=>1,by simp [lBits],by simp [lBits,l_val_zero]⟩
    · obtain ⟨m,r,hr,rfl⟩:=l_binary_split n (Nat.pos_of_ne_zero hn)
      have hm:m∉lBits r:=fun h=>Nat.lt_irrefl _ (l_bits_lt hr h)
      obtain ⟨η,hη,hfac⟩:=ih r (Nat.lt_add_of_pos_left (by positivity))
      let η':ℕ→ℂ:=fun k=>if k=m then 1 else (lRot m)^(2^k)*η k
      refine ⟨η',?_,?_⟩
      · intro k hk
        rw [l_bits_split hr,Finset.mem_insert] at hk
        rcases hk with h|h
        · subst k;simp [η']
        · have hkm:k≠m:=fun he=>hm (he ▸ h)
          simp [η',hkm,norm_pow,l_rot_norm,hη k h]
      · intro z
        rw [l_bits_split hr,Finset.prod_insert hm,l_split_eval hr.le,hfac]
        simp only [η',if_pos rfl]
        have hp:(lRot m)^r=∏ k∈lBits r,(lRot m)^(2^k):=by rw [Finset.prod_pow_eq_pow_sum,l_bits_sum]
        rw [hp,mul_assoc,←Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro k hk
        have hkm:k≠m:=fun he=>hm (he ▸ hk)
        rw [if_neg hkm,div_pow]
        field_simp [pow_ne_zero _ (l_rot_ne m)]

theorem l_poly_factorization (n:ℕ):
    ∃ η:ℕ→ℂ,(∀ k∈lBits n,‖η k‖=1) ∧ lPoly lSeq n=∏ k∈lBits n,(X^(2^k)-C (η k)):=by
  obtain ⟨η,hη,h⟩:=l_eval_factorization n
  refine ⟨η,hη,Polynomial.funext (fun z=>?_ )⟩
  simpa [lVal,Polynomial.eval_prod] using h z

-- The positive infinite product is the actual real tprod and its logarithmic sum.
def lU (R:ℝ)(k:ℕ):ℝ:=R⁻¹^(2^k)
def lC (R:ℝ):ℝ:=∏' k:ℕ,(1-lU R k)
theorem l_two_pow_ge (k:ℕ):k+1≤2^k:=Nat.lt_two_pow_self
theorem l_u_bounds {R:ℝ}(hR:1<R)(k:ℕ):0≤lU R k ∧ lU R k<1:=by
  have h1:0<R⁻¹:=inv_pos.mpr (by linarith)
  have h2:R⁻¹<1:=inv_lt_one_of_one_lt₀ hR
  exact ⟨pow_nonneg h1.le _,pow_lt_one₀ h1.le h2 (by positivity)⟩
theorem l_u_summable {R:ℝ}(hR:1<R):Summable (lU R):=by
  have h1:0≤R⁻¹:=inv_nonneg.mpr (by linarith)
  have h2:R⁻¹<1:=inv_lt_one_of_one_lt₀ hR
  apply ((summable_geometric_of_lt_one h1 h2).mul_left R⁻¹).of_nonneg_of_le (fun k=>(l_u_bounds hR k).1)
  intro k
  unfold lU
  rw [←pow_succ']
  exact pow_le_pow_of_le_one h1 h2.le (l_two_pow_ge k)

theorem l_log_bound {u:ℝ}(hu:0≤u)(hu':u≤1/2):-Real.log (1-u)≤2*u:=by
  have h:0<1-u:=by linarith
  have H:=Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at H
  refine H.trans ?_
  rw [inv_eq_one_div,show 1/(1-u)-1=u/(1-u) by field_simp;ring]
  apply (div_le_iff₀ h).mpr
  nlinarith [mul_le_mul_of_nonneg_right hu' hu]

theorem l_log_summable {R:ℝ}(hR:1<R):
    Summable (fun k=>Real.log (1-lU R k)):=by
  simpa [sub_eq_add_neg] using Real.summable_log_one_add_of_summable ((l_u_summable hR).neg)
theorem l_product_hasProd {R:ℝ}(hR:1<R):HasProd (fun k=>1-lU R k) (lC R):=by
  exact (Real.multipliable_of_summable_log (fun k=>sub_pos.mpr (l_u_bounds hR k).2) (l_log_summable hR)).hasProd
theorem l_C_pos {R:ℝ}(hR:1<R):0<lC R:=by
  rw [lC,←Real.rexp_tsum_eq_tprod (fun k=>sub_pos.mpr (l_u_bounds hR k).2) (l_log_summable hR)]
  exact Real.exp_pos _
theorem l_C_le_finprod {R:ℝ}(hR:1<R)(S:Finset ℕ):lC R≤∏ k∈S,(1-lU R k):=by
  apply le_of_tendsto (l_product_hasProd hR).tendsto_prod_nat
  obtain ⟨m,hm⟩:=Finset.exists_nat_subset_range S
  filter_upwards [eventually_ge_atTop m] with n hn
  exact Finset.prod_le_prod_of_subset_of_le_one (hm.trans (Finset.range_mono hn))
    (fun k _=>sub_nonneg.mpr (l_u_bounds hR k).2.le)
    (fun k _ _=>sub_le_self _ (l_u_bounds hR k).1)

/-- Math Workspace anchor: h-b315f38dd5f37bc8
实际节点多项式按每个二进位分解为单位模常数因子；任意 R>1 外部圆下界 Rⁿ C_R。 -/
theorem l_external {R:ℝ}(hR:1<R)(n:ℕ)(z:ℂ)(hz:‖z‖=R):
    R^n*lC R≤‖lVal lSeq n z‖:=by
  obtain ⟨η,hη,h⟩:=l_eval_factorization n
  have hR0:0<R:=by linarith
  rw [h,norm_prod]
  calc _≤R^n*∏ k∈lBits n,(1-lU R k):=mul_le_mul_of_nonneg_left (l_C_le_finprod hR _) (by positivity)
       _=∏ k∈lBits n,(R^(2^k)-1):=by
         have hp:R^n=∏ k∈lBits n,R^(2^k):=by rw [Finset.prod_pow_eq_pow_sum,l_bits_sum]
         rw [hp,←Finset.prod_mul_distrib]
         apply Finset.prod_congr rfl
         intro k _
         unfold lU
         rw [inv_pow]
         field_simp [pow_ne_zero _ hR0.ne']
       _≤_:=by
         apply Finset.prod_le_prod
         · intro k _
           exact sub_nonneg.mpr (one_le_pow₀ hR.le)
         · intro k hk
           have h1:=norm_sub_norm_le (z^(2^k)) (η k)
           simpa [norm_pow,hz,hη k hk] using h1

theorem l_prod_one_sub (S:Finset ℕ)(u:ℕ→ℝ)(hu:∀ i,0≤u i ∧ u i≤1):
    1-(∑ i∈S,u i)≤∏ i∈S,(1-u i):=by
  induction S using Finset.induction_on with
  | empty=>simp
  | insert i S hi ih=>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have hS:0≤∑ i∈S,u i:=Finset.sum_nonneg (fun j _=>(hu j).1)
    have h:=mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hu i).2)
    nlinarith [mul_nonneg (hu i).1 hS]

theorem l_C_two_sum: (∑' k,lU 2 k)≤7/8:=by
  have hS:=l_u_summable (by norm_num:1<(2:ℝ))
  have htail:Summable (fun k:ℕ=>lU 2 (k+2)):= (summable_nat_add_iff 2).mpr hS
  have hbound:∀ k:ℕ,lU 2 (k+2)≤((1:ℝ)/2)^(k+4):=by
    intro k
    have h: k+4≤2^(k+2):=by
      induction k with
      | zero=>norm_num
      | succ k ih=>rw [show k+1+2=k+2+1 by omega,pow_succ];omega
    unfold lU
    rw [show (2:ℝ)⁻¹=1/2 by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have hG:Summable (fun k:ℕ=>((1:ℝ)/2)^(k+4)):=(summable_nat_add_iff 4).mpr summable_geometric_two
  have hGsum:(∑' k:ℕ,((1:ℝ)/2)^(k+4))=1/8:=by
    simp_rw [pow_add,tsum_mul_right,tsum_geometric_two]
    norm_num
  have H:= htail.tsum_le_tsum hbound hG
  rw [hGsum] at H
  have he:=hS.sum_add_tsum_nat_add 2
  rw [Finset.sum_range_succ,Finset.sum_range_one] at he
  have h0:lU 2 0=1/2:=by norm_num [lU]
  have h1:lU 2 1=1/4:=by norm_num [lU]
  rw [h0,h1] at he
  linarith

/-- Math Workspace anchor: h-c4ec0c6eae615010
真实 C_R 正性及其有限子积下界与外部圆估计；R=2 取得 C₂≥1/8。 -/
theorem l_C_two_lower: (1/8:ℝ)≤lC 2:=by
  have hR:1<(2:ℝ):=by norm_num
  apply ge_of_tendsto' (l_product_hasProd hR).tendsto_prod_nat
  intro n
  have h:=l_prod_one_sub (Finset.range n) (lU 2) (fun i=>⟨(l_u_bounds hR i).1,(l_u_bounds hR i).2.le⟩)
  have hsum:∑ k∈Finset.range n,lU 2 k≤∑' k,lU 2 k:=(l_u_summable hR).sum_le_tsum _ (fun k _=>(l_u_bounds hR k).1)
  linarith [h,l_C_two_sum]

/-- Math Workspace anchor: h-c7433dd0990babeb
真实旋转节点分解式与两个因子最大模同时取得，任意 r<M 成立。 -/
theorem l_split_simultaneous {m r:ℕ}(hr:r<2^m):
    ‖(lSeq (2^m+r))^(2^m)-1‖=2 ∧
    ‖(lRot m)^r*lVal lSeq r (lSeq (2^m+r)/lRot m)‖=lMax lSeq r ∧
    ∀ z∈lDisk,‖z^(2^m)-1‖≤2 ∧
      ‖(lRot m)^r*lVal lSeq r (z/lRot m)‖≤lMax lSeq r:=by
  constructor
  · rw [l_seq_rotate hr,mul_pow,l_rot_power,l_seq_root hr,mul_one]
    norm_num
  constructor
  · rw [l_seq_rotate hr,mul_div_cancel_left₀ _ (l_rot_ne m),norm_mul,norm_pow,l_rot_norm,one_pow,one_mul,←l_peak_eq_max]
    rfl
  intro z hz
  have hz0:‖z‖≤1:=(l_disk_mem z).mp hz
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,norm_one]
    linarith [pow_le_one₀ (norm_nonneg z) hz0 (n:=2^m)]
  · have hw:z/lRot m∈lDisk:=(l_disk_mem _).mpr (by simpa [norm_div,l_rot_norm] using hz0)
    rw [norm_mul,norm_pow,l_rot_norm,one_pow,one_mul,←l_peak_eq_max]
    exact (l_leja.2.2 r).2 (z/lRot m) hw

-- Exact finite worked examples.
theorem l_rot_zero:lRot 0=-1:=by simpa using l_rot_power 0
theorem l_rot_one:lRot 1=Complex.I:=by
  unfold lRot
  simp only [pow_one,Nat.cast_ofNat,Complex.ofReal_div,Complex.ofReal_ofNat]
  exact Complex.exp_pi_div_two_mul_I
/-- Math Workspace anchor: h-5677618fc6fa82df
真实八点递归列表顺序，精确 w₄(z)=z⁴−1 和 w₈(z)=z⁸−1。 -/
theorem l_block_eight:
    lBlock 3=[1,-1,Complex.I,-Complex.I,lRot 2,-lRot 2,Complex.I*lRot 2,-Complex.I*lRot 2]:=by
  simp [lBlock,l_rot_zero,l_rot_one,mul_comm]

theorem l_poly_four_eight:lPoly lSeq 4=X^4-1 ∧ lPoly lSeq 8=X^8-1:=by
  exact ⟨l_complete_poly 2,l_complete_poly 3⟩

/-- Math Workspace anchor: h-5d244f34f2c407c9
实际 n=5,7,8,13 的最大模 4,8,2,8；所有 n 精确线性上界 n+1。 -/
theorem l_small_peaks:lMax lSeq 5=4 ∧ lMax lSeq 7=8 ∧ lMax lSeq 8=2 ∧ lMax lSeq 13=8:=by
  have h5:lPop 5=2:=by decide
  have h7:lPop 7=3:=by decide
  have h8:lPop 8=1:=by decide
  have h13:lPop 13=3:=by decide
  norm_num [←l_peak_eq_max,l_peak_pop,h5,h7,h8,h13]

theorem l_eval_three (z:ℂ):lVal lSeq 3 z=(z^2-1)*(z-Complex.I):=by
  have h:=l_split_eval (m:=1) (r:=1) (by decide) z
  simp only [pow_one,l_rot_one] at h
  have h1 (v:ℂ):lVal lSeq 1 v=v-1:=by simp [l_val_prod,l_seq_zero]
  rw [h1] at h
  rw [h]
  field_simp [Complex.I_ne_zero]

theorem l_eval_five (z:ℂ):lVal lSeq 5 z=(z^4-1)*(z-lRot 2):=by
  have h:=l_split_eval (m:=2) (r:=1) (by decide) z
  norm_num at h
  have h1 (v:ℂ):lVal lSeq 1 v=v-1:=by simp [l_val_prod,l_seq_zero]
  rw [h1] at h
  rw [h]
  field_simp [l_rot_ne 2]

theorem l_poly_three:lPoly lSeq 3=(X^2-1)*(X-C Complex.I):=by
  apply Polynomial.funext;intro z;simpa [lVal] using l_eval_three z
/-- Math Workspace anchor: h-790677d4cc65516f
实际 w₃(z)=(z²−1)(z−i)，w₅(z)=(z⁴−1)(z−exp(iπ/4)) 与单位模常数核对。 -/
theorem l_poly_five:lPoly lSeq 5=(X^4-1)*(X-C (lRot 2)):=by
  apply Polynomial.funext;intro z;simpa [lVal] using l_eval_five z

theorem l_small_factor_norms:‖(1:ℂ)‖=1 ∧ ‖Complex.I‖=1 ∧ ‖lRot 2‖=1:=⟨norm_one,Complex.norm_I,l_rot_norm 2⟩

end
end MathLibrary.ApproximationTheory.DyadicLeja
