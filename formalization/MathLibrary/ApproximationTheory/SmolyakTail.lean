import MathLibrary.ApproximationTheory.SmolyakRectangle
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Vector

namespace MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakMixedSeries
open MathLibrary.ApproximationTheory.SmolyakLayerBound
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open Set Function Filter
open scoped BigOperators Classical Topology
noncomputable section

abbrev oLayer (d n:ℕ):Type:={l:Fin d→ℕ // mLevel l=n}
def oCount (d n:ℕ):ℕ:=(n+d-1).choose (d-1)
instance oLayerFintype (d n:ℕ):Fintype (oLayer d n):=
  Fintype.ofEquiv (Sym (Fin d) n) (Sym.equivNatSumOfFintype (Fin d) n)
def oSparse (d L:ℕ):Finset (Fin d→ℕ):=(nRect d L).filter (fun l=>mLevel l≤L)
def oRest (d L:ℕ):Set (Fin d→ℕ):={l|l∉oSparse d L}
def oA {d:ℕ}(L:ℕ)(f:(Fin d→ℝ)→ℂ):ℂ:=∑ l∈oSparse d L,mD l f
def oMask {d:ℕ}(L:ℕ)(s:ℝ)(l:Fin d→ℕ):ℝ:=if L<mLevel l then mDecay s (mLevel l) else 0
def oTail (d L:ℕ)(s:ℝ):ℝ:=∑' n:{n:ℕ // L<n},(oCount d n:ℝ)*mDecay s n

theorem o_layer_card {d:ℕ}(hd:0<d)(n:ℕ):Fintype.card (oLayer d n)=oCount d n:=by
  calc
    _=Fintype.card (Sym (Fin d) n):=Fintype.card_congr (show oLayer d n ≃ Sym (Fin d) n from (Sym.equivNatSumOfFintype (Fin d) n).symm)
    _=(d+n-1).choose n:=by rw [Sym.card_sym_eq_choose,Fintype.card_fin]
    _=_:=by
      unfold oCount
      rw [show d+n-1=n+d-1 by omega]
      exact Nat.choose_symm_of_eq_add (show n+d-1=n+(d-1) by omega)

theorem o_level_coordinate {d:ℕ}(l:Fin d→ℕ)(i:Fin d):l i≤mLevel l:=by
  unfold mLevel
  exact Finset.single_le_sum (fun j _=>Nat.zero_le (l j)) (Finset.mem_univ i)

theorem o_sparse_mem {d L:ℕ}(l:Fin d→ℕ):l∈oSparse d L↔mLevel l≤L:=by
  simp only [oSparse,Finset.mem_filter,n_rect_mem]
  exact ⟨And.right,fun h=>⟨fun i=>(o_level_coordinate l i).trans h,h⟩⟩

theorem o_const_layer {d:ℕ}(hd:0<d)(n:ℕ)(a:ℝ):
    (∑' _ : oLayer d n,a)=(oCount d n:ℝ)*a:=by
  rw [tsum_fintype]
  simp only [Finset.sum_const,Finset.card_univ,o_layer_card hd,nsmul_eq_mul]

theorem o_mask_nonneg {d:ℕ}(L:ℕ)(s:ℝ)(l:Fin d→ℕ):0≤oMask L s l:=by
  unfold oMask
  split_ifs
  · exact m_decay_nonneg s _
  · exact le_rfl

theorem o_mask_le {d:ℕ}(L:ℕ)(s:ℝ)(l:Fin d→ℕ):oMask L s l≤mDecay s (mLevel l):=by
  unfold oMask
  split_ifs
  · rfl
  · exact m_decay_nonneg s _

theorem o_mask_summable {d L:ℕ}{s:ℝ}(hs:1<s):Summable (oMask (d:=d) L s):=
  Summable.of_nonneg_of_le (o_mask_nonneg L s) (o_mask_le L s) (m_decay_level_summable hs)

theorem o_mask_fiber {d L:ℕ}{s:ℝ}(hd:0<d)(n:ℕ):
    (∑' l:oLayer d n,oMask L s (l:Fin d→ℕ))=
      if L<n then (oCount d n:ℝ)*mDecay s n else 0:=by
  have he:(fun l:oLayer d n=>oMask L s (l:Fin d→ℕ))=(fun _=>if L<n then mDecay s n else 0):=by
    funext l
    unfold oMask
    rw [l.property]
  rw [he,o_const_layer hd]
  split_ifs <;> ring

theorem o_mask_grouped {d L:ℕ}{s:ℝ}(hd:0<d)(hs:1<s):
    HasSum (fun n:ℕ=>if L<n then (oCount d n:ℝ)*mDecay s n else 0)
      (∑' l:Fin d→ℕ,oMask L s l):=by
  have H:HasSum (fun n:ℕ=>∑' l:oLayer d n,oMask L s (l:Fin d→ℕ))
      (∑' l:Fin d→ℕ,oMask L s l):=
    (o_mask_summable (d:=d) (L:=L) hs).hasSum.tsum_fiberwise (mLevel (d:=d))
  have he:(fun n:ℕ=>∑' l:oLayer d n,oMask L s (l:Fin d→ℕ))=
      (fun n:ℕ=>if L<n then (oCount d n:ℝ)*mDecay s n else 0):=funext (o_mask_fiber (L:=L) hd)
  rw [←he]
  exact H

theorem o_tail_summable {d L:ℕ}{s:ℝ}(hd:0<d)(hs:1<s):
    Summable (fun n:{n:ℕ // L<n}=>(oCount d n:ℝ)*mDecay s n):=by
  have H:Summable (fun n:{n:ℕ // L<n}=>if L<(n:ℕ) then (oCount d n:ℝ)*mDecay s n else 0):=
    (o_mask_grouped (L:=L) hd hs).summable.subtype _
  exact H.congr (fun n=>if_pos n.property)

theorem o_mask_total {d L:ℕ}{s:ℝ}(hd:0<d)(hs:1<s):
    (∑' l:Fin d→ℕ,oMask L s l)=oTail d L s:=by
  have he:(fun n:ℕ=>if L<n then (oCount d n:ℝ)*mDecay s n else 0)=
      ({n:ℕ|L<n}:Set ℕ).indicator (fun n=>(oCount d n:ℝ)*mDecay s n):=by
    funext n
    simp only [Set.indicator_apply,Set.mem_setOf_eq]
  calc
    _=(∑' n:ℕ,if L<n then (oCount d n:ℝ)*mDecay s n else 0):=(o_mask_grouped hd hs).tsum_eq.symm
    _=_:=by rw [he,←tsum_subtype];rfl

theorem o_compl_total {d L:ℕ}{s:ℝ}(hd:0<d)(hs:1<s):
    (∑' l : ↥(oRest d L),mDecay s (mLevel (l:Fin d→ℕ)))=oTail d L s:=by
  rw [tsum_subtype (oRest d L) (fun l:Fin d→ℕ=>mDecay s (mLevel l)),←o_mask_total hd hs]
  apply tsum_congr
  intro l
  have h:l∈oRest d L↔L<mLevel l:=by
    simp only [oRest,Set.mem_setOf_eq,o_sparse_mem,not_le]
  rw [Set.indicator_apply,oMask]
  by_cases hl:L<mLevel l
  · rw [if_pos (h.mpr hl),if_pos hl]
  · rw [if_neg (fun hh=>hl (h.mp hh)),if_neg hl]

theorem o_sparse_diff {d L:ℕ}{M s:ℝ}(hM:0≤M)(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    zI (zFun c)-oA L (zFun c)=
      ∑' l : ↥(oRest d L),mD l (zFun c):=by
  have H:Summable (fun l:Fin d→ℕ=>mD l (zFun c)):=(mD_absolute_summable hM hs c hc).of_norm
  have he:=H.sum_add_tsum_subtype_compl (oSparse d L)
  rw [(nD_integral_sum hM hs c hc).tsum_eq] at he
  unfold oA
  rw [←he,add_sub_cancel_left]
  rfl

theorem o_sparse_error {d L:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    ‖zI (zFun c)-oA L (zFun c)‖≤M*(yC s)^d*oTail d L s:=by
  let S:Set (Fin d→ℕ):=oRest d L
  have hS:Summable (fun l:↥S=>‖mD l (zFun c)‖):=(mD_absolute_summable hM hs c hc).subtype S
  have hD:Summable (fun l:↥S=>mDecay s (mLevel (l:Fin d→ℕ))):=(m_decay_level_summable (d:=d) hs).subtype S
  have hB:Summable (fun l:↥S=>M*(yC s)^d*mDecay s (mLevel (l:Fin d→ℕ))):=hD.mul_left _
  rw [o_sparse_diff hM hs c hc]
  calc
    _≤∑' l:↥S,‖mD l (zFun c)‖:=norm_tsum_le_tsum_norm hS
    _≤∑' l:↥S,M*(yC s)^d*mDecay s (mLevel (l:Fin d→ℕ)):=
      hS.tsum_le_tsum (fun l=>mD_exp_bound hM hs c hc l) hB
    _=_:=by rw [tsum_mul_left];exact congrArg (fun x:ℝ=>M*(yC s)^d*x) (o_compl_total hd hs)

/-- Math Workspace anchor: h-a105ccf935742bac
真实总层级截断 A_L 的有限采样；每层非负整数多指标数量恰为 binom(n+d−1,d−1)，对正维数全部 L 证明原显式二项系数几何尾和误差上界及其可和性。 -/
theorem o_binomial_error {d:ℕ}{M s:ℝ}(hd:0<d)(hM:0≤M)(hs:1<s)(c:(Fin d→ℤ)→ℂ)(hc:zClass M s c):
    (∀ n,Fintype.card (oLayer d n)=(n+d-1).choose (d-1)) ∧
    (∀ (L:ℕ) (l:Fin d→ℕ),l∈oSparse d L↔mLevel l≤L) ∧
    (∀ L,Summable (fun n:{n:ℕ // L<n}=>(((n:ℕ)+d-1).choose (d-1):ℝ)*mDecay s n)) ∧
    (∀ L,‖zI (zFun c)-oA L (zFun c)‖≤
      M*(yC s)^d*(∑' n:{n:ℕ // L<n},(((n:ℕ)+d-1).choose (d-1):ℝ)*mDecay s n)):=
  ⟨o_layer_card hd,fun _ l=>o_sparse_mem l,fun L=>o_tail_summable (L:=L) hd hs,
    fun L=>o_sparse_error (L:=L) hd hM hs c hc⟩

end
end MathLibrary.ApproximationTheory.SmolyakTail
