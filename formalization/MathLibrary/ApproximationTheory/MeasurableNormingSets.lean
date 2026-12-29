import MathLibrary.ApproximationTheory.BernsteinEllipse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.ApproximationTheory.MeasurableNormingSets
open MeasureTheory Set Metric Filter Polynomial Polynomial.Chebyshev BernsteinEllipse
open scoped Topology BigOperators Polynomial ENNReal
noncomputable section

def mLength (S:Set ℝ):ℝ := volume.real S

def mCum (K:Set ℝ) (t:ℝ):ℝ := mLength (K ∩ Iic t)

theorem m_length_mono {A B:Set ℝ} (h:A⊆B) (hf:volume B≠∞):mLength A≤mLength B :=
  measureReal_mono h hf

theorem m_cum_bounds (K:Set ℝ) (hK:IsCompact K) (u v:ℝ) (huv:u≤v):
    0≤mCum K v-mCum K u ∧ mCum K v-mCum K u≤v-u:=by
  have hs:K∩Iic u⊆K∩Iic v:=by intro x hx;exact ⟨hx.1,hx.2.trans huv⟩
  have hF:volume (K∩Iic v)≠∞:=measure_ne_top_of_subset inter_subset_left hK.measure_ne_top
  have hdiff:(K∩Iic v)\(K∩Iic u)=K∩Ioc u v:=by ext x; simp only [mem_diff,mem_inter_iff,mem_Iic,mem_Ioc]; constructor <;> intro hx <;> grind
  constructor
  · exact sub_nonneg.mpr (m_length_mono hs hF)
  · unfold mCum mLength
    rw [←measureReal_diff hs (hK.isClosed.measurableSet.inter measurableSet_Iic) hF,hdiff]
    exact (measureReal_mono inter_subset_right (by simp)).trans_eq (Real.volume_real_Ioc_of_le huv)

theorem m_cum_monotone (K:Set ℝ) (hK:IsCompact K):Monotone (mCum K):=
  fun _ _ huv=>sub_nonneg.mp (m_cum_bounds K hK _ _ huv).1

theorem m_cum_lipschitz (K:Set ℝ) (hK:IsCompact K):LipschitzWith 1 (mCum K):=by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total u v with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (m_cum_monotone K hK h)),abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [(m_cum_bounds K hK u v h).2]
  · rw [abs_of_nonneg (sub_nonneg.mpr (m_cum_monotone K hK h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact (m_cum_bounds K hK v u h).2

theorem m_cum_min (K:Set ℝ) (hK:IsCompact K) (hN:K.Nonempty):
    mCum K (sInf K)=0:=by
  have he:K∩Iic (sInf K)={sInf K}:=by
    ext x
    change (x∈K ∧ x≤sInf K)↔x=sInf K
    exact ⟨fun hx=>le_antisymm hx.2 (csInf_le hK.bddBelow hx.1),fun h=>by subst x;exact ⟨hK.sInf_mem hN,le_rfl⟩⟩
  simp [mCum,mLength,he,measureReal_def]

theorem m_cum_max (K:Set ℝ) (hK:IsCompact K) (_hN:K.Nonempty):
    mCum K (sSup K)=mLength K:=by
  have h:K∩Iic (sSup K)=K:=inter_eq_left.mpr (fun x hx=>le_csSup hK.bddAbove hx)
  simp [mCum,h]

theorem m_cum_height (K:Set ℝ) (hK:IsCompact K) (hN:K.Nonempty) (b:ℝ)
    (hb:0≤b) (hb':b≤mLength K):
    ∃ x∈K,mCum K x=b:=by
  have hmin:=hK.sInf_mem hN
  have hmax:=hK.sSup_mem hN
  have hle:sInf K≤sSup K:=csInf_le hK.bddBelow hmax
  have hB:b∈Icc (mCum K (sInf K)) (mCum K (sSup K)):=by
    rw [m_cum_min K hK hN,m_cum_max K hK hN];exact ⟨hb,hb'⟩
  obtain ⟨y,hy,he⟩:=intermediate_value_Icc hle ((m_cum_lipschitz K hK).continuous.continuousOn) hB
  let S:=K∩Iic y
  have hS:IsCompact S:=hK.inter_right isClosed_Iic
  have hn:S.Nonempty:=⟨sInf K,hmin,hy.1⟩
  have hx:sSup S∈S:=hS.sSup_mem hn
  refine ⟨sSup S,hx.1,?_⟩
  have hEq:K∩Iic (sSup S)=K∩Iic y:=by
    ext t
    constructor
    · intro ht
      exact ⟨ht.1,(show t≤sSup S from ht.2).trans (show sSup S≤y from hx.2)⟩
    · intro ht
      exact ⟨ht.1,le_csSup hS.bddAbove ht⟩
  unfold mCum at *
  rwa [hEq]

/-- Math Workspace anchor: h-31d30987e509903d
真实 Lebesgue 实数长度，任意紧集 K 的累积长度 F(t)=|K∩Iic t| 连续非减且1-Lipschitz，端点高度0和|K|，任意递增指定累积高度可在实际K选节点，真实坐标距离不小于高度差。一般可测 E 的几乎处处界可移至闭子水平集。 -/
theorem m_nodes (K:Set ℝ) (hK:IsCompact K) (hm:0<mLength K) (n:ℕ)
    (b:ℕ→ℝ) (hb:∀ i≤n,0≤b i ∧ b i≤mLength K)
    (hmono:StrictMonoOn b (Iic n:Set ℕ)):
    ∃ x:ℕ→ℝ,(∀ i≤n,x i∈K ∧ mCum K (x i)=b i) ∧
      StrictMonoOn x (Iic n:Set ℕ) ∧
      ∀ i j:ℕ,i<j→j≤n→b j-b i≤x j-x i:=by
  classical
  have hne:K.Nonempty:=by
    by_contra! hn
    rw [hn] at hm
    simp [mLength] at hm
  have hex (i:ℕ) (hi:i≤n):∃ x∈K,mCum K x=b i:=
    m_cum_height K hK hne _ (hb i hi).1 (hb i hi).2
  let x(i:ℕ):ℝ:=if hi:i≤n then Classical.choose (hex i hi) else 0
  have hX(i:ℕ)(hi:i≤n):x i∈K ∧ mCum K (x i)=b i:=by
    simp only [x,dif_pos hi]
    exact Classical.choose_spec (hex i hi)
  have hxmono:StrictMonoOn x (Iic n:Set ℕ):=by
    intro i hi j hj hij
    by_contra! hh
    have h:=m_cum_monotone K hK hh
    rw [(hX _ hj).2,(hX _ hi).2] at h
    exact (not_le_of_gt (hmono hi hj hij)) h
  refine ⟨x,hX,hxmono,?_⟩
  intro i j hij hj
  have hi:=hij.le.trans hj
  have h:=m_cum_bounds K hK (x i) (x j) (hxmono hi hj hij).le
  rw [(hX _ hj).2,(hX _ hi).2] at h
  exact h.2

def mValue (p:ℂ[X]) (x:ℝ):ℝ:=‖p.eval (x:ℂ)‖

def mGood (a b M:ℝ) (p:ℂ[X]):Set ℝ := Icc a b ∩ {x|mValue p x≤M}

theorem m_value_cont (p:ℂ[X]):Continuous (mValue p) :=
  (p.continuous.comp Complex.continuous_ofReal).norm

theorem m_good_compact (a b M:ℝ) (p:ℂ[X]):IsCompact (mGood a b M p) :=
  isCompact_Icc.inter_right (isClosed_le (m_value_cont p) continuous_const)

theorem m_good_contains_ae (a b M:ℝ) (p:ℂ[X]) (E:Set ℝ) (hE:MeasurableSet E)
    (hsub:E⊆Icc a b) (hbound:∀ᵐ x ∂volume.restrict E,mValue p x≤M):
    volume (E\mGood a b M p)=0 ∧ mLength E≤mLength (mGood a b M p):=by
  have he:∀ᵐ x∂(volume:Measure ℝ),x∈E→x∈mGood a b M p:=
    ((ae_restrict_iff' hE).mp hbound).mono (fun x hx hxE=>⟨hsub hxE,hx hxE⟩)
  have hnull:volume (E\mGood a b M p)=0:=by
    have hz:∀ᵐ x∂(volume:Measure ℝ),x∉E\mGood a b M p:=he.mono (fun x hx hbad=>hbad.2 (hx hbad.1))
    simpa only [ae_iff,not_not,setOf_mem_eq] using hz
  have hvol:volume E≤volume (mGood a b M p):=measure_mono_ae he
  refine ⟨hnull,?_⟩
  exact ENNReal.toReal_mono (m_good_compact a b M p).measure_ne_top hvol

theorem m_ess_sup_bound (a b:ℝ) (p:ℂ[X]) (E:Set ℝ) (hE:MeasurableSet E)
    (hsub:E⊆Icc a b):
    ∀ᵐ x ∂volume.restrict E,mValue p x≤essSup (mValue p) (volume.restrict E):=by
  apply ae_le_essSup
  by_cases he:E.Nonempty
  · obtain ⟨x,_,hx⟩:=isCompact_Icc.exists_isMaxOn (he.mono hsub) (m_value_cont p).continuousOn
    exact ⟨mValue p x,(ae_restrict_iff' hE).mpr (Eventually.of_forall (fun y hy=>hx (hsub hy)))⟩
  · have hz:E=∅:=Set.not_nonempty_iff_eq_empty.mp he
    exact ⟨0,by simp [hz]⟩

-- Actual Lagrange interpolation and leading coefficient estimate.
def mIndex (n:ℕ):Finset ℕ := Finset.range (n+1)

def mDen (n:ℕ) (x:ℕ→ℝ) (j:ℕ):ℝ := ∏ i∈(mIndex n).erase j,|x j-x i|

theorem m_den_pos (n:ℕ) (x:ℕ→ℝ) (hx:Set.InjOn x (Iic n:Set ℕ)) (j:ℕ) (hj:j≤n):
    0<mDen n x j:=by
  apply Finset.prod_pos
  intro i hi
  rw [abs_pos,sub_ne_zero]
  have hi':i≤n:=by simpa [mIndex] using (Finset.mem_of_mem_erase hi)
  exact fun h=> (Finset.mem_erase.mp hi).1 (hx hi' hj h.symm)

theorem m_indices_card (n:ℕ):(mIndex n).card=n+1:=by simp [mIndex]

theorem m_den_card (n j:ℕ) (hj:j≤n):((mIndex n).erase j).card=n:=by
  rw [Finset.card_erase_of_mem (by simpa [mIndex]),m_indices_card];omega

theorem m_lagrange (n:ℕ) (p:ℂ[X]) (hp:p.natDegree≤n) (v:ℕ→ℝ)
    (hv:Set.InjOn v (Iic n:Set ℕ)) (x:ℝ):
    p.eval (x:ℂ)=∑ j∈mIndex n,p.eval (v j:ℂ)*(Lagrange.basis (mIndex n) (fun i=>(v i:ℂ)) j).eval (x:ℂ):=by
  have hI:Set.InjOn (fun i=>(v i:ℂ)) (mIndex n:Set ℕ):=by
    intro i hi j hj heq
    apply hv (by simpa [mIndex] using hi) (by simpa [mIndex] using hj)
    exact Complex.ofReal_injective heq
  have hdeg:p.degree<(mIndex n).card:=by
    rw [m_indices_card]
    exact lt_of_le_of_lt (degree_le_of_natDegree_le hp) (by exact_mod_cast Nat.lt_succ_self n)
  have he:=Lagrange.eq_interpolate hI hdeg
  rw [Lagrange.interpolate_apply] at he
  have hh:=congrArg (fun q:ℂ[X]=>q.eval (x:ℂ)) he
  simpa only [eval_finset_sum,eval_mul,eval_C,mul_comm] using hh

theorem m_lagrange_abs (n:ℕ) (v:ℕ→ℝ) (x:ℝ) (j:ℕ):
    ‖(Lagrange.basis (mIndex n) (fun i=>(v i:ℂ)) j).eval (x:ℂ)‖=
      (∏ i∈(mIndex n).erase j,|x-v i|)/mDen n v j:=by
  unfold Lagrange.basis Lagrange.basisDivisor mDen
  simp only [eval_prod,eval_mul,eval_C,eval_sub,eval_X,norm_prod,norm_mul,norm_inv,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [Finset.prod_mul_distrib,Finset.prod_inv_distrib,div_eq_mul_inv,mul_comm]

theorem m_coeff_norm (n:ℕ) (p:ℂ[X]) (hp:p.natDegree≤n) (v:ℕ→ℝ)
    (hv:Set.InjOn v (Iic n:Set ℕ)) (M:ℝ) (hM:∀ j≤n,mValue p (v j)≤M):
    ‖p.coeff n‖≤M*∑ j∈mIndex n,(mDen n v j)⁻¹:=by
  have hI:Set.InjOn (fun i=>(v i:ℂ)) (mIndex n:Set ℕ):=by
    intro i hi j hj h
    exact hv (by simpa [mIndex] using hi) (by simpa [mIndex] using hj) (Complex.ofReal_injective h)
  have hdeg:p.degree<(mIndex n).card:=by
    rw [m_indices_card]
    exact lt_of_le_of_lt (degree_le_of_natDegree_le hp) (by exact_mod_cast Nat.lt_succ_self n)
  have he:=Lagrange.coeff_eq_sum hI hdeg
  rw [m_indices_card,Nat.add_sub_cancel] at he
  rw [he]
  calc
    _≤∑ j∈mIndex n,‖p.eval (v j:ℂ)/∏ i∈(mIndex n).erase j,((v j:ℂ)-(v i:ℂ))‖:=norm_sum_le _ _
    _≤_:=by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      have hj':j≤n:=by simpa [mIndex] using hj
      rw [norm_div,norm_prod]
      simp only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hM j hj') (inv_nonneg.mpr (m_den_pos n v hv j hj').le)

theorem m_den_separation (n:ℕ) (x b:ℕ→ℝ) (hx:StrictMonoOn x (Iic n:Set ℕ))
    (hb:StrictMonoOn b (Iic n:Set ℕ))
    (h:∀ i j:ℕ,i<j→j≤n→b j-b i≤x j-x i) (j:ℕ) (hj:j≤n):
    mDen n b j≤mDen n x j:=by
  apply Finset.prod_le_prod (fun _ _=>abs_nonneg _)
  intro i hi
  have hi':i≤n:=by simpa [mIndex] using Finset.mem_of_mem_erase hi
  rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with hij|hji
  · rw [abs_of_pos (sub_pos.mpr (hb hi' hj hij)),abs_of_pos (sub_pos.mpr (hx hi' hj hij))]
    exact h i j hij hj
  · rw [abs_sub_comm (b j),abs_sub_comm (x j),abs_of_pos (sub_pos.mpr (hb hj hi' hji)),abs_of_pos (sub_pos.mpr (hx hj hi' hji))]
    exact h j i hji hi'

section Remez
theorem m_nat_dist_prod (n j:ℕ) (hj:j≤n):
    (∏ i∈(mIndex n).erase j,|(j:ℝ)-(i:ℝ)|)=(j.factorial:ℝ)*((n-j).factorial:ℝ):=by
  have he:(mIndex n).erase j=Finset.range j ∪ Finset.Ico (j+1) (n+1):=by
    ext i
    simp only [mIndex,Finset.mem_erase,Finset.mem_range,Finset.mem_union,Finset.mem_Ico]
    omega
  have hdis:Disjoint (Finset.range j) (Finset.Ico (j+1) (n+1)):=by
    rw [Finset.disjoint_left]
    intro i hi hq
    simp only [Finset.mem_range,Finset.mem_Ico] at *
    omega
  rw [he,Finset.prod_union hdis]
  have hl:(∏ i∈Finset.range j,|(j:ℝ)-(i:ℝ)|)=(j.factorial:ℝ):=by
    rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
    push_cast
    rw [←Finset.prod_range_reflect (fun i:ℕ=>(i:ℝ)+1) j]
    apply Finset.prod_congr rfl
    intro i hi
    have hi':i<j:=Finset.mem_range.mp hi
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hi'.le))]
    have hJ:(j-1-i:ℕ)+1=j-i:=by omega
    rw [←Nat.cast_sub hi'.le,←hJ,Nat.cast_add,Nat.cast_one]
  have hr:(∏ i∈Finset.Ico (j+1) (n+1),|(j:ℝ)-(i:ℝ)|)=((n-j).factorial:ℝ):=by
    rw [Finset.prod_Ico_eq_prod_range,show n+1-(j+1)=n-j by omega,
      Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    push_cast
    rw [abs_of_nonpos (by linarith [show 0≤(i:ℝ) by positivity] : (j:ℝ)-((j:ℝ)+1+(i:ℝ))≤0)]
    ring
  rw [hl,hr]

theorem m_equidistant_denom (n j:ℕ) (hj:j≤n) (m:ℝ) (hm:0<m) (hn:0<n)
    (x:ℕ→ℝ) (h:∀ i k:ℕ,i<k→k≤n→((k:ℝ)-(i:ℝ))*(m/n)≤x k-x i):
    (m/n)^n*(j.factorial:ℝ)*((n-j).factorial:ℝ)≤mDen n x j:=by
  have hd:0<m/(n:ℝ):=div_pos hm (by exact_mod_cast hn)
  have he:(m/n)^n*(j.factorial:ℝ)*((n-j).factorial:ℝ)=
      ∏ i∈(mIndex n).erase j,(m/n)*|(j:ℝ)-(i:ℝ)|:=by
    rw [Finset.prod_mul_distrib,Finset.prod_const,m_den_card n j hj,m_nat_dist_prod n j hj]
    ring
  rw [he]
  apply Finset.prod_le_prod (fun _ _=>by positivity)
  intro i hi
  have hi':i≤n:=by simpa [mIndex] using Finset.mem_of_mem_erase hi
  rcases lt_or_gt_of_ne (Finset.mem_erase.mp hi).1 with hij|hji
  · have hh:=h i j hij hj
    have hr:(i:ℝ)<(j:ℝ):=by exact_mod_cast hij
    rw [abs_of_pos (sub_pos.mpr hr),abs_of_nonneg (by nlinarith [mul_pos (sub_pos.mpr hr) hd])]
    simpa only [mul_comm] using hh
  · have hh:=h j i hji hi'
    have hr:(j:ℝ)<(i:ℝ):=by exact_mod_cast hji
    rw [abs_of_neg (sub_neg.mpr hr),abs_of_nonpos (by nlinarith [mul_pos (sub_pos.mpr hr) hd])]
    nlinarith

theorem m_lagrange_term_bound (a b m:ℝ) (hm:0<m) (n:ℕ) (hn:0<n)
    (v:ℕ→ℝ) (hv:∀ j≤n,v j∈Icc a b)
    (hsep:∀ i j:ℕ,i<j→j≤n→((j:ℝ)-(i:ℝ))*(m/n)≤v j-v i)
    (x:ℝ) (hx:x∈Icc a b) (j:ℕ) (hj:j≤n):
    ‖(Lagrange.basis (mIndex n) (fun i=>(v i:ℂ)) j).eval (x:ℂ)‖≤
      (((b-a)*n)/m)^n/((j.factorial:ℝ)*((n-j).factorial:ℝ)):=by
  have hL:0≤b-a:=sub_nonneg.mpr (hx.1.trans hx.2)
  have hnum:(∏ i∈(mIndex n).erase j,|x-v i|)≤(b-a)^n:=by
    conv_rhs => rw [←m_den_card n j hj,←Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _=>abs_nonneg _)
    intro i hi
    have hi':i≤n:=by simpa [mIndex] using Finset.mem_of_mem_erase hi
    have hvi:=hv i hi'
    exact abs_le.mpr ⟨by linarith [hx.1,hvi.2],by linarith [hx.2,hvi.1]⟩
  have hd:=m_equidistant_denom n j hj m hm hn v hsep
  have hp:0<(m/n)^n*(j.factorial:ℝ)*((n-j).factorial:ℝ):=by positivity
  rw [m_lagrange_abs]
  calc
    _≤(b-a)^n/((m/n)^n*(j.factorial:ℝ)*((n-j).factorial:ℝ)):=
      div_le_div_of_nonneg_left (pow_nonneg hL _) hp hd |>.trans' (div_le_div_of_nonneg_right hnum (hp.trans_le hd).le)
    _=_:=by
      rw [mul_div_assoc,div_pow,mul_pow,div_pow]
      field_simp

theorem m_inverse_factorial_sum (n:ℕ):
    ∑ j∈mIndex n,((j.factorial:ℝ)*((n-j).factorial:ℝ))⁻¹ =
      (2:ℝ)^n/(n.factorial:ℝ):=by
  have hsum: (∑ j∈mIndex n,(n.choose j:ℝ))=(2:ℝ)^n:=by
    exact_mod_cast Nat.sum_range_choose n
  rw [←hsum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hj':j≤n:=by simpa [mIndex] using hj
  have hc:((n.choose j:ℝ)*(j.factorial:ℝ))*((n-j).factorial:ℝ)=(n.factorial:ℝ):=by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj'
  field_simp
  nlinarith

theorem m_factorial_bound (n:ℕ) (_hn:0<n):
    ((n:ℝ)/Real.exp 1)^n≤(n.factorial:ℝ):=by
  have hh:=Real.pow_div_factorial_le_exp (n:ℝ) (by positivity) n
  have hE:Real.exp (n:ℝ)=(Real.exp 1)^n:=by simp [←Real.exp_nat_mul]
  rw [hE] at hh
  rw [div_pow]
  exact (div_le_iff₀ (by positivity)).mpr (by simpa [mul_comm] using (div_le_iff₀ (by positivity : 0<(n.factorial:ℝ))).mp hh)

theorem m_remez_compact (a b:ℝ) (K:Set ℝ) (hK:IsCompact K) (hsub:K⊆Icc a b)
    (hm:0<mLength K) (n:ℕ) (hn:0<n) (p:ℂ[X]) (hp:p.natDegree≤n) (M:ℝ)
    (hM:∀ x∈K,mValue p x≤M):
    ∀ x∈Icc a b,mValue p x≤(2*Real.exp 1*(b-a)/mLength K)^n*M:=by
  let m:=mLength K
  have hm0:0<m:=hm
  have hN:0<(n:ℝ):=by exact_mod_cast hn
  let z(i:ℕ):ℝ:=(i:ℝ)*(m/n)
  have hz(i:ℕ)(hi:i≤n):0≤z i ∧ z i≤m:=by
    constructor
    · unfold z;positivity
    · unfold z
      calc
        _≤(n:ℝ)*(m/n):=mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
        _=_:=by field_simp
  have hzmono:StrictMonoOn z (Iic n:Set ℕ):=by
    intro i _ j _ hij
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) (by positivity)
  obtain ⟨v,hv,hvm,hsep⟩:=m_nodes K hK hm n z hz hzmono
  have hsep' (i j:ℕ)(hij:i<j)(hj:j≤n):((j:ℝ)-(i:ℝ))*(m/n)≤v j-v i:=by
    simpa only [z,sub_mul] using hsep i j hij hj
  have hvs(i:ℕ)(hi:i≤n):v i∈Icc a b:=hsub (hv i hi).1
  have hM0:0≤M:=(norm_nonneg _).trans (hM (v 0) (hv 0 (Nat.zero_le _)).1)
  intro x hx
  have hL:0≤b-a:=sub_nonneg.mpr (hx.1.trans hx.2)
  unfold mValue
  rw [m_lagrange n p hp v hvm.injOn x]
  have hsum:‖∑ j∈mIndex n,p.eval (v j:ℂ)*(Lagrange.basis (mIndex n) (fun i=>(v i:ℂ)) j).eval (x:ℂ)‖
      ≤∑ j∈mIndex n,M*((((b-a)*n)/m)^n/((j.factorial:ℝ)*((n-j).factorial:ℝ))):=by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    have hj':j≤n:=by simpa [mIndex] using hj
    rw [norm_mul]
    exact mul_le_mul (hM _ (hv j hj').1) (m_lagrange_term_bound a b m hm0 n hn v hvs hsep' x hx j hj') (norm_nonneg _) hM0
  refine hsum.trans ?_
  let A:=((b-a)*(n:ℝ))/m
  have hA:0≤A:=by unfold A;positivity
  have hS:∑ j∈mIndex n,M*(A^n/((j.factorial:ℝ)*((n-j).factorial:ℝ)))=
      (M*A^n)*((2:ℝ)^n/(n.factorial:ℝ)):=by
    calc
      _=∑ j∈mIndex n,(M*A^n)*((j.factorial:ℝ)*((n-j).factorial:ℝ))⁻¹:=by simp only [div_eq_mul_inv,mul_assoc]
      _=_:=by rw [←Finset.mul_sum,m_inverse_factorial_sum]
  change (∑ j∈mIndex n,M*(A^n/((j.factorial:ℝ)*((n-j).factorial:ℝ))))≤_
  rw [hS]
  have hF:=m_factorial_bound n hn
  have hC:(2:ℝ)^n/(n.factorial:ℝ)≤(2:ℝ)^n/((n:ℝ)/Real.exp 1)^n:=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hF
  calc
    _≤(M*A^n)*((2:ℝ)^n/((n:ℝ)/Real.exp 1)^n):=mul_le_mul_of_nonneg_left hC (by positivity)
    _=M*((A*2)/((n:ℝ)/Real.exp 1))^n:=by rw [div_pow (A*2) ((n:ℝ)/Real.exp 1) n,mul_pow A 2 n];ring
    _=_:=by
      have hQ:(A*2)/((n:ℝ)/Real.exp 1)=2*Real.exp 1*(b-a)/m:=by unfold A;field_simp
      rw [hQ,mul_comm]


/-- Math Workspace anchor: h-40d4a513498f2095
任意可测 E，ae 数据界实际推出闭集 K={x∈[a,b]:|p(x)|≤M} 包含 E 的几乎所有点，真实 Lebesgue 长度≥|E|；使用实际 K 的 Lagrange 节点得到统一实区间界。 -/
theorem m_remez_ae (a b:ℝ) (E:Set ℝ) (hE:MeasurableSet E) (hsub:E⊆Icc a b)
    (hm:0<mLength E) (n:ℕ) (hn:0<n) (p:ℂ[X]) (hp:p.natDegree≤n) (M:ℝ)
    (hM:∀ᵐ x ∂volume.restrict E,mValue p x≤M):
    ∀ x∈Icc a b,mValue p x≤(2*Real.exp 1*(b-a)/mLength E)^n*M:=by
  let K:=mGood a b M p
  have hK:=m_good_compact a b M p
  have hlen: mLength E≤mLength K:=(m_good_contains_ae a b M p E hE hsub hM).2
  have hmK:=hm.trans_le hlen
  have hN:K.Nonempty:=by
    by_contra! h; rw [h] at hmK; simp [mLength] at hmK
  have hM0:0≤M:=by obtain ⟨y,hy⟩:=hN;exact (norm_nonneg _).trans hy.2
  intro x hx
  have hL:0≤b-a:=sub_nonneg.mpr (hx.1.trans hx.2)
  have hh:=m_remez_compact a b K hK inter_subset_left hmK n hn p hp M (fun y hy=>hy.2) x hx
  refine hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) hm hlen) _) hM0)

/-- Math Workspace anchor: h-0b5b5158ce5767bb
对有界实区间 I 长度 L、任意可测 E⊆I 的实际正 Lebesgue 长度 m、任意复系数次数≤n 且n>0多项式，真实一致逐点界为 (2eL/m)^n essSup_E |p|。 -/
theorem m_remez_essSup (a b:ℝ) (E:Set ℝ) (hE:MeasurableSet E) (hsub:E⊆Icc a b)
    (hm:0<mLength E) (n:ℕ) (hn:0<n) (p:ℂ[X]) (hp:p.natDegree≤n):
    ∀ x∈Icc a b,mValue p x≤(2*Real.exp 1*(b-a)/mLength E)^n*
      essSup (mValue p) (volume.restrict E):=
  m_remez_ae a b E hE hsub hm n hn p hp _ (m_ess_sup_bound a b p E hE hsub)
end Remez

section Polya

def mChebNodes (n:ℕ) (m:ℝ) (j:ℕ):ℝ:=m/2*(1-node n j)

theorem m_cheb_node_bounds (n:ℕ) (hn:0<n) (m:ℝ) (hm:0<m):
    mChebNodes n m 0=0 ∧ mChebNodes n m n=m ∧
    (∀ j≤n,0≤mChebNodes n m j ∧ mChebNodes n m j≤m) ∧
    StrictMonoOn (mChebNodes n m) (Iic n:Set ℕ):=by
  refine ⟨by simp [mChebNodes,node_eq_one],?_,?_,?_⟩
  · rw [mChebNodes,node_eq_neg_one hn.ne'];ring
  · intro j _
    have h:=@node_mem_Icc n j
    constructor <;> unfold mChebNodes <;> nlinarith [mul_nonneg hm.le (show 0≤1-node n j by linarith [h.2]),mul_nonneg hm.le (show 0≤1+node n j by linarith [h.1])]
  · intro i _ j hj hij
    have h:=node_lt hj hij
    unfold mChebNodes
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

theorem m_standard_cheb_den_sum (n:ℕ):
    ∑ j∈mIndex n,(mDen n (node n) j)⁻¹=(2:ℝ)^(n-1):=by
  have hI:Set.InjOn (node n) (mIndex n:Set ℕ):=(strictAntiOn_node n).injOn
  have hD:(T ℝ (n:ℤ)).degree<(mIndex n).card:=by rw [degree_T,m_indices_card,Int.natAbs_natCast]; exact_mod_cast Nat.lt_succ_self n
  have he:=Lagrange.coeff_eq_sum hI hD
  rw [m_indices_card,Nat.add_sub_cancel] at he
  have hcoeff:(T ℝ (n:ℤ)).coeff n=(2:ℝ)^(n-1):=by
    calc
      _=(T ℝ (n:ℤ)).coeff (T ℝ (n:ℤ)).natDegree:=by simp
      _=_:=by rw [coeff_natDegree,leadingCoeff_T];simp
  rw [hcoeff] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro j hj
  have hj':j≤n:=by simpa [mIndex] using hj
  let D:=∏ i∈(mIndex n).erase j,(node n j-node n i)
  have hDpos:0<(-1:ℝ)^j*D:=zero_lt_prod_node_sub_node hj'
  have hDne:D≠0:=by intro h;rw [h,mul_zero] at hDpos;linarith
  have hsign:|(-1:ℝ)^j|=1:=by simp [abs_pow]
  have hA:|D|=(-1:ℝ)^j*D:=by
    calc
      _=|(-1:ℝ)^j| * |D|:=by rw [hsign,one_mul]
      _=|(-1:ℝ)^j*D|:=by rw [abs_mul]
      _=_:=abs_of_pos hDpos
  have hd:mDen n (node n) j=|D|:=by unfold mDen D;rw [Finset.abs_prod]
  rw [hd,hA,eval_T_real_node (Finset.mem_Iic.mpr hj')]
  change ((-1:ℝ)^j*D)⁻¹=(-1:ℝ)^j/D
  have hSq:((-1:ℝ)^j)*((-1:ℝ)^j)=1:=by rw [←mul_pow];norm_num
  field_simp
  nlinarith

theorem m_scaled_den (n j:ℕ) (hj:j≤n) (m:ℝ) (hm:0<m):
    mDen n (mChebNodes n m) j=(m/2)^n*mDen n (node n) j:=by
  unfold mDen
  calc
    _=∏ i∈(mIndex n).erase j,(m/2)*|node n j-node n i|:=by
      apply Finset.prod_congr rfl
      intro i _
      unfold mChebNodes
      rw [show m/2*(1-node n j)-m/2*(1-node n i)=-(m/2*(node n j-node n i)) by ring,
        abs_neg,abs_mul,abs_of_pos (by positivity : 0<m/2)]
    _=_:=by rw [Finset.prod_mul_distrib,Finset.prod_const,m_den_card n j hj]

/-- Math Workspace anchor: h-17a23300cc240f89
对 m>0、n>0 的实际 [0,m] 递增 Chebyshev 极值点，分母积绝对值倒数和恰为 2^{2n−1}/m^n。 -/
theorem m_cheb_den_sum (n:ℕ) (hn:0<n) (m:ℝ) (hm:0<m):
    ∑ j∈mIndex n,(mDen n (mChebNodes n m) j)⁻¹=(2:ℝ)^(2*n-1)/m^n:=by
  have he:∑ j∈mIndex n,(mDen n (mChebNodes n m) j)⁻¹=
      ((m/2)^n)⁻¹*∑ j∈mIndex n,(mDen n (node n) j)⁻¹:=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [m_scaled_den n j (by simpa [mIndex] using hj) m hm,mul_inv]
  rw [he,m_standard_cheb_den_sum,div_pow,inv_div]
  calc
    _=(2:ℝ)^n*2^(n-1)/m^n:=by ring
    _=_:=by rw [←pow_add,show n+(n-1)=2*n-1 by omega]

def mSublevel (p:ℂ[X]) (ε:ℝ):Set ℝ := {x|mValue p x≤ε}

theorem m_sublevel_closed (p:ℂ[X]) (ε:ℝ):IsClosed (mSublevel p ε):=
  isClosed_le (m_value_cont p) continuous_const

set_option maxHeartbeats 1500000 in
theorem m_monic_sublevel_compact (p:ℂ[X]) (n:ℕ) (hn:0<n) (hd:p.natDegree=n)
    (hp:p.Monic) (ε:ℝ):IsCompact (mSublevel p ε):=by
  let q:ℝ[X]:=eRealPart n p
  have hpcoeff : p.coeff n=1:=by rw [←hd,coeff_natDegree,hp.leadingCoeff]
  have hc:q.coeff n=1:=by
    unfold q eRealPart
    rw [finset_sum_coeff,Finset.sum_eq_single n]
    · simp [hpcoeff]
    · intro i _ hi; simp [coeff_C_mul,coeff_X_pow,Ne.symm hi]
    · simp
  have hcn:q.coeff n≠0:=by rw [hc];norm_num
  have hq0:q≠0:=fun h=>by rw [h,coeff_zero] at hcn;exact hcn rfl
  have hnd:q.natDegree=n:=natDegree_eq_of_le_of_coeff_ne_zero (e_real_part_degree n p) hcn
  have hdeg:0<q.degree:=by
    rw [degree_eq_natDegree hq0,hnd]
    exact_mod_cast hn
  have htop:=q.abs_tendsto_atTop hdeg
  have hbot:=q.abs_tendsto_atBot hdeg
  obtain ⟨U,hU⟩:=eventually_atTop.mp ((tendsto_atTop.1 htop) (ε+1))
  obtain ⟨L,hL⟩:=eventually_atBot.mp ((tendsto_atTop.1 hbot) (ε+1))
  have hsub:mSublevel p ε⊆Icc L U:=by
    intro x hx
    have hqeval:q.eval x=(p.eval (x:ℂ)).re:=e_real_part_eval n p hd.le x
    have hq:|q.eval x| ≤ ε:=by
      rw [hqeval]
      exact (Complex.abs_re_le_norm _).trans hx
    exact ⟨le_of_not_gt (fun h=>by linarith [hL x h.le]),le_of_not_gt (fun h=>by linarith [hU x h.le])⟩
  exact isCompact_Icc.of_isClosed_subset (m_sublevel_closed p ε) hsub

theorem m_polya_power (p:ℂ[X]) (n:ℕ) (hn:0<n) (hd:p.natDegree=n)
    (hp:p.Monic) (ε:ℝ) (hε:0<ε):
    mLength (mSublevel p ε)^n≤ε*(2:ℝ)^(2*n-1):=by
  let K:=mSublevel p ε
  let m:=mLength K
  have hK:=m_monic_sublevel_compact p n hn hd hp ε
  have hm0:0≤m:=measureReal_nonneg
  by_cases hm:0<m
  · obtain ⟨_,_,hB,hMono⟩:=m_cheb_node_bounds n hn m hm
    obtain ⟨x,hx,hxm,hsep⟩:=m_nodes K hK hm n (mChebNodes n m) hB hMono
    have he:=m_coeff_norm n p hd.le x hxm.injOn ε (fun j hj=>(hx j hj).1)
    have hc:p.coeff n=1:=by rw [←hd,coeff_natDegree,hp.leadingCoeff]
    rw [hc,norm_one] at he
    have hden(j:ℕ)(hj:j≤n):(mDen n x j)⁻¹≤(mDen n (mChebNodes n m) j)⁻¹:=by
      apply inv_anti₀ (m_den_pos n _ hMono.injOn j hj)
      exact m_den_separation n x _ hxm hMono hsep j hj
    have hsum:∑ j∈mIndex n,(mDen n x j)⁻¹≤∑ j∈mIndex n,(mDen n (mChebNodes n m) j)⁻¹:=
      Finset.sum_le_sum (fun j hj=>hden j (by simpa [mIndex] using hj))
    have h:=he.trans (mul_le_mul_of_nonneg_left hsum hε.le)
    rw [m_cheb_den_sum n hn m hm,←mul_div_assoc] at h
    have hh:=(le_div_iff₀ (pow_pos hm n)).mp h
    simpa only [one_mul,m,K] using hh
  · have hz:m=0:=le_antisymm (le_of_not_gt hm) hm0
    change m^n≤_
    rw [hz,zero_pow hn.ne']
    positivity

theorem m_polya_const (n:ℕ) (hn:0<n) (ε:ℝ) (hε:0<ε):
    (ε*(2:ℝ)^(2*n-1))^(1/(n:ℝ))=(2:ℝ)^(2-1/(n:ℝ))*ε^(1/(n:ℝ)):=by
  rw [Real.mul_rpow hε.le (by positivity),←Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ))]
  have h:=show ((2*n-1:ℕ):ℝ)*(1/(n:ℝ))=2-1/(n:ℝ) by
    rw [Nat.cast_sub (by omega : 1≤2*n)]
    push_cast
    field_simp
  rw [h,mul_comm]

/-- Math Workspace anchor: h-bbc6905f3513f05f
任意复系数首一 n>0 次多项式、ε>0，真实实轴闭子水平集紧且其 Lebesgue 长度≤2^{2−1/n} ε^{1/n}，实际平移伸缩首一 Chebyshev 达到等号。 -/
theorem m_polya (p:ℂ[X]) (n:ℕ) (hn:0<n) (hd:p.natDegree=n) (hp:p.Monic)
    (ε:ℝ) (hε:0<ε):
    mLength (mSublevel p ε)≤(2:ℝ)^(2-1/(n:ℝ))*ε^(1/(n:ℝ)):=by
  have h:=Real.rpow_le_rpow (pow_nonneg (measureReal_nonneg (μ:=volume) (s:=mSublevel p ε)) n)
    (m_polya_power p n hn hd hp ε hε) (by positivity : 0≤1/(n:ℝ))
  rw [←Real.rpow_natCast_mul (measureReal_nonneg (μ:=volume) (s:=mSublevel p ε)),
    show (n:ℝ)*(1/(n:ℝ))=1 by field_simp,Real.rpow_one,m_polya_const n hn ε hε] at h
  exact h

end Polya

section Examples

def mTwoIntervals:Set ℝ:=Icc (-1) (-(1/2)) ∪ Icc (1/2) 1

theorem m_two_intervals_length:mLength mTwoIntervals=1:=by
  have hdis:Disjoint (Icc (-1:ℝ) (-(1/2))) (Icc (1/2:ℝ) 1):=by
    rw [Set.disjoint_left]
    intro x hx hy
    linarith [hx.2,hy.1]
  unfold mLength mTwoIntervals
  rw [measureReal_union hdis measurableSet_Icc isCompact_Icc.measure_ne_top isCompact_Icc.measure_ne_top]
  norm_num

/-- Math Workspace anchor: h-20897c8441c077b8
真实并集 [−1,−1/2]∪[1/2,1] 长度1，累积长度在整个中间闭区间恒为1/2；选择实际集合节点−1、−1/2、1，满足相邻及总体距离。 -/
theorem m_two_cumulative :
    mCum mTwoIntervals (-1)=0 ∧ mCum mTwoIntervals 1=1 ∧
    (∀ t∈Icc (-(1/2:ℝ)) (1/2),mCum mTwoIntervals t=1/2) ∧
    ∃ x₀ x₁ x₂:ℝ,x₀∈mTwoIntervals ∧ x₁∈mTwoIntervals ∧ x₂∈mTwoIntervals ∧
      mCum mTwoIntervals x₀=0 ∧ mCum mTwoIntervals x₁=1/2 ∧ mCum mTwoIntervals x₂=1 ∧
      1/2≤x₁-x₀ ∧ 1/2≤x₂-x₁ ∧ 1≤x₂-x₀:=by
  have hK:IsCompact mTwoIntervals:=isCompact_Icc.union isCompact_Icc
  have h0:mCum mTwoIntervals (-1)=0:=by
    have he:mTwoIntervals∩Iic (-1)={(-1:ℝ)}:=by
      ext x
      simp only [mTwoIntervals,Set.mem_inter_iff,Set.mem_Iic,Set.mem_union,Set.mem_Icc,Set.mem_singleton_iff]
      constructor <;> intro hx <;> grind
    simp [mCum,mLength,he,measureReal_def]
  have h1:mCum mTwoIntervals 1=1:=by
    have he:mTwoIntervals∩Iic 1=mTwoIntervals:=by
      apply inter_eq_left.mpr
      intro x hx
      change x≤1
      rcases hx with h|h
      · exact h.2.trans (by norm_num)
      · exact h.2
    rw [mCum,he,m_two_intervals_length]
  have hL:mCum mTwoIntervals (-(1/2))=1/2:=by
    have he:mTwoIntervals∩Iic (-(1/2))=Icc (-1) (-(1/2)):=by
      ext x
      simp only [mTwoIntervals,Set.mem_inter_iff,Set.mem_Iic,Set.mem_union,Set.mem_Icc]
      constructor <;> intro hx <;> grind
    norm_num [mCum,mLength,he]
  have hR:mCum mTwoIntervals (1/2)=1/2:=by
    have he:mTwoIntervals∩Iic (1/2)=Icc (-1) (-(1/2)) ∪ ({1/2}:Set ℝ):=by
      ext x
      simp only [mTwoIntervals,Set.mem_inter_iff,Set.mem_Iic,Set.mem_union,Set.mem_Icc,Set.mem_singleton_iff]
      constructor <;> intro hx <;> grind
    have hd:Disjoint (Icc (-1:ℝ) (-(1/2))) ({1/2}:Set ℝ):=by
      rw [Set.disjoint_left]
      intro x hx hy
      have hh:x=(1/2:ℝ):=hy
      linarith [hx.2]
    rw [mCum,he,mLength,measureReal_union hd (measurableSet_singleton (1/2:ℝ)) isCompact_Icc.measure_ne_top isCompact_singleton.measure_ne_top]
    norm_num [measureReal_def]
  refine ⟨h0,h1,?_,?_⟩
  · intro t ht
    exact le_antisymm (hR ▸ m_cum_monotone mTwoIntervals hK ht.2) (hL ▸ m_cum_monotone mTwoIntervals hK ht.1)
  · refine ⟨-1,-(1/2),1,?_,?_,?_,h0,hL,h1,by norm_num,by norm_num,by norm_num⟩ <;> norm_num [mTwoIntervals,Set.mem_union,Set.mem_Icc]

def mLinear (a b:ℝ):ℂ[X]:=X-C ((a:ℂ)+(b:ℂ)*Complex.I)

theorem m_linear_monic (a b:ℝ):(mLinear a b).Monic ∧ (mLinear a b).natDegree=1:=by
  exact ⟨monic_X_sub_C _,natDegree_X_sub_C _⟩

theorem m_linear_sq (a b x:ℝ):mValue (mLinear a b) x^2=(x-a)^2+b^2:=by
  simp only [mValue,mLinear,eval_sub,eval_X,eval_C,Complex.sq_norm,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
  ring

theorem m_linear_sublevel (a b ε:ℝ):
    (ε < |b|→mSublevel (mLinear a b) ε=∅) ∧
    (|b| ≤ ε→mSublevel (mLinear a b) ε=
      Icc (a-Real.sqrt (ε^2-b^2)) (a+Real.sqrt (ε^2-b^2))) :=by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hX:0≤mValue (mLinear a b) x:=norm_nonneg _
    have hle:mValue (mLinear a b) x≤ε:=hx
    have hsq:=m_linear_sq a b x
    have ha:|b|^2=b^2:=sq_abs b
    nlinarith [sq_nonneg (x-a),abs_nonneg b]
  · intro hb
    have hε:0≤ε:=(abs_nonneg b).trans hb
    have hrad:0≤ε^2-b^2:=by nlinarith [sq_abs b,abs_nonneg b]
    have hs:=Real.sq_sqrt hrad
    have hsq0:=Real.sqrt_nonneg (ε^2-b^2)
    ext x
    change mValue (mLinear a b) x≤ε ↔ _≤x∧x≤_
    have hX:0≤mValue (mLinear a b) x:=norm_nonneg _
    have hsq:=m_linear_sq a b x
    have h1:mValue (mLinear a b) x≤ε ↔ |x-a| ≤ Real.sqrt (ε^2-b^2):=by
      rw [←sq_le_sq₀ hX hε,←sq_le_sq₀ (abs_nonneg _) hsq0,hsq,sq_abs,hs]
      constructor <;> intro h <;> nlinarith
    rw [h1,abs_le]
    constructor <;> intro hh <;> constructor <;> linarith [hh.1,hh.2]

theorem m_linear_length (a b ε:ℝ):
    (ε < |b|→mLength (mSublevel (mLinear a b) ε)=0) ∧
    (|b| ≤ ε→mLength (mSublevel (mLinear a b) ε)=2*Real.sqrt (ε^2-b^2)):=by
  constructor
  · intro h;rw [(m_linear_sublevel a b ε).1 h]; simp [mLength]
  · intro h
    rw [(m_linear_sublevel a b ε).2 h,mLength,Real.volume_real_Icc_of_le (by linarith [Real.sqrt_nonneg (ε^2-b^2)])]
    ring

/-- Math Workspace anchor: h-83044ae21922d949
真实首一一次复系数 p=x−a−ib 的范数平方=(x−a)^2+b²，ε<|b|时实际子水平集空，否则精确为区间中心a、半径√(ε²−b²)，长度精确两倍半径；ε>0时达到首一界2ε当且仅当b=0。 -/
theorem m_linear_equality (a b ε:ℝ) (hε:0<ε):
    mLength (mSublevel (mLinear a b) ε)=2*ε ↔ b=0:=by
  by_cases hb:ε < |b|
  · rw [(m_linear_length a b ε).1 hb]
    have hbn:b≠0:=fun h=>by rw [h,abs_zero] at hb;linarith
    exact ⟨fun h=>by linarith,fun h=>False.elim (hbn h)⟩
  · have hh:|b| ≤ ε:=le_of_not_gt hb
    have hr:0≤ε^2-b^2:=by nlinarith [sq_abs b,abs_nonneg b]
    rw [(m_linear_length a b ε).2 hh]
    constructor
    · intro h
      have hs:Real.sqrt (ε^2-b^2)=ε:=by linarith
      have hsq:=Real.sq_sqrt hr
      rw [hs] at hsq
      nlinarith
    · intro h;rw [h,zero_pow (by decide : (2:ℕ)≠0),sub_zero,Real.sqrt_sq hε.le]

def mChebEps (R:ℝ) (n:ℕ):ℝ:=R^n/(2:ℝ)^(n-1)

def mAffine (a R:ℝ):ℂ[X]:=C ((R:ℂ)⁻¹)*(X-C (a:ℂ))

def mChebMonic (a R:ℝ) (n:ℕ):ℂ[X]:=
  C (mChebEps R n:ℂ)*(T ℂ (n:ℤ)).comp (mAffine a R)

theorem m_cheb_monic (a R:ℝ) (hR:0<R) (n:ℕ):
    (mChebMonic a R n).Monic ∧ (mChebMonic a R n).natDegree=n:=by
  have hr:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
  have he:((mChebEps R n:ℝ):ℂ)≠0:=by exact_mod_cast (show 0<mChebEps R n by unfold mChebEps;positivity).ne'
  have hA:(mAffine a R).natDegree=1:=by simp [mAffine,hr,natDegree_C_mul]
  have hL:(mAffine a R).leadingCoeff=(R:ℂ)⁻¹:=by simp [mAffine,leadingCoeff_mul]
  constructor
  · unfold Polynomial.Monic mChebMonic
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_comp (by rw [hA];norm_num),leadingCoeff_T,natDegree_T,hL]
    simp only [Int.natAbs_natCast,mChebEps,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat]
    have htwo:(2:ℂ)^(n-1)≠0:=pow_ne_zero _ (by norm_num)
    calc
      _= ((R:ℂ)^n*((R:ℂ)⁻¹)^n)*((2:ℂ)^(n-1)*((2:ℂ)^(n-1))⁻¹):=by ring
      _=_:=by rw [←mul_pow,mul_inv_cancel₀ hr,one_pow,mul_inv_cancel₀ htwo,one_mul]
  · unfold mChebMonic
    rw [natDegree_C_mul he,natDegree_comp,hA,natDegree_T,Int.natAbs_natCast,mul_one]

theorem m_cheb_sublevel (a R:ℝ) (hR:0<R) (n:ℕ) (hn:0<n):
    mSublevel (mChebMonic a R n) (mChebEps R n)=Icc (a-R) (a+R):=by
  have he:0<mChebEps R n:=by unfold mChebEps;positivity
  ext x
  change ‖(mChebMonic a R n).eval (x:ℂ)‖≤mChebEps R n ↔ a-R≤x ∧ x≤a+R
  have hA:(mAffine a R).eval (x:ℂ)=(((x-a)/R:ℝ):ℂ):=by
    unfold mAffine
    simp only [eval_mul,eval_C,eval_sub,eval_X,Complex.ofReal_sub,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv,mul_comm]
  rw [mChebMonic,eval_mul,eval_C,eval_comp,hA,e_T_real_value,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos he]
  have hcancel : mChebEps R n * abs ((T ℝ (n:ℤ)).eval ((x-a)/R)) ≤ mChebEps R n ↔
      abs ((T ℝ (n:ℤ)).eval ((x-a)/R)) ≤ 1 := by
    simpa only [mul_one] using (mul_le_mul_iff_right₀ he :
      mChebEps R n * abs ((T ℝ (n:ℤ)).eval ((x-a)/R)) ≤ mChebEps R n * 1 ↔ _)
  rw [hcancel]
  rw [←abs_eval_T_real_le_one_iff (Int.natCast_ne_zero.mpr hn.ne') ((x-a)/R),abs_le]
  constructor
  · intro h
    have h₁:-(1:ℝ)*R≤x-a:=(le_div_iff₀ hR).mp h.1
    have h₂:x-a≤1*R:=(div_le_iff₀ hR).mp h.2
    constructor <;> linarith
  · intro h
    constructor
    · exact (le_div_iff₀ hR).mpr (by linarith [h.1])
    · exact (div_le_iff₀ hR).mpr (by linarith [h.2])

/-- Math Workspace anchor: h-5448ef99449f14e2
任意 n>0、R>0，实际 p(x)=R^n/2^{n−1} T_n((x−a)/R) 为首一 n 次复系数多项式；真实阈值 ε=R^n/2^{n−1} 的全实轴子水平集恰为[a−R,a+R]，实际长度2R并达到 sharp Pólya。 -/
theorem m_polya_sharp (a R:ℝ) (hR:0<R) (n:ℕ) (hn:0<n):
    mLength (mSublevel (mChebMonic a R n) (mChebEps R n))=2*R ∧
    (2:ℝ)^(2-1/(n:ℝ))*(mChebEps R n)^(1/(n:ℝ))=2*R:=by
  have he:0<mChebEps R n:=by unfold mChebEps;positivity
  constructor
  · rw [m_cheb_sublevel a R hR n hn,mLength,Real.volume_real_Icc_of_le (by linarith)];ring
  · rw [←m_polya_const n hn _ he]
    have hh:mChebEps R n*(2:ℝ)^(2*n-1)=(2*R)^n:=by
      rw [mChebEps,mul_pow,show 2*n-1=n-1+n by omega,pow_add]
      field_simp
    rw [hh,←Real.rpow_natCast_mul (by positivity : 0≤2*R),
      show (n:ℝ)*(1/(n:ℝ))=1 by field_simp,Real.rpow_one]

end Examples
end
end MathLibrary.ApproximationTheory.MeasurableNormingSets
