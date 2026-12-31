import MathLibrary.ApproximationTheory.MinimalLayerCountSeries
import Mathlib.Data.Nat.Choose.Sum

namespace MathLibrary.ApproximationTheory.MinimalLayerPositiveCoordinates
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open Set Function
open scoped BigOperators Classical
noncomputable section

def qSupport {d:ℕ}(j:Fin d→ℕ):Finset (Fin d):=
  Finset.univ.filter fun i=>0<j i
def qFiber {d:ℕ}(q:ℕ)(S:Finset (Fin d)):Finset (Fin d→ℕ):=
  (mExact d q).filter fun j=>qSupport j=S
def qR {d:ℕ}{S:Finset (Fin d)}(e:S≃Fin S.card)(j:Fin d→ℕ):Fin S.card→ℕ:=
  fun i=>j (e.symm i)
def qE {d:ℕ}{S:Finset (Fin d)}(e:S≃Fin S.card)(j:Fin S.card→ℕ):Fin d→ℕ:=
  fun i=>if hi:i∈S then j (e ⟨i,hi⟩) else 0

theorem q_support_mem {d:ℕ}(j:Fin d→ℕ)(i:Fin d):
    i∈qSupport j↔0<j i:=by simp [qSupport]

theorem q_sum_support {d:ℕ}(j:Fin d→ℕ):∑ i∈qSupport j,j i=mLevel j:=by
  unfold mLevel
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hn:¬0<j i:=fun h=>hi ((q_support_mem j i).mpr h)
  omega

theorem q_support_bounds {d q:ℕ}(hq:0<q){j:Fin d→ℕ}(hj:mLevel j=q):
    1≤(qSupport j).card ∧ (qSupport j).card≤q:=by
  constructor
  · by_contra! h
    have he:qSupport j=∅:=Finset.card_eq_zero.mp (by omega)
    have hh:=q_sum_support j
    rw [he,Finset.sum_empty,hj] at hh
    omega
  · calc
      (qSupport j).card=∑ _∈qSupport j,(1:ℕ):=by simp
      _≤∑ i∈qSupport j,j i:=Finset.sum_le_sum (fun i hi=> (q_support_mem j i).mp hi)
      _=q:= (q_sum_support j).trans hj

theorem q_fiber_mem {d q:ℕ}{S:Finset (Fin d)}(j:Fin d→ℕ):
    j∈qFiber q S↔mLevel j=q ∧ qSupport j=S:=by
  simp only [qFiber,Finset.mem_filter,m_exact_mem]

theorem q_restrict_sum {d:ℕ}{S:Finset (Fin d)}(e:S≃Fin S.card)(j:Fin d→ℕ)
    (hj:qSupport j=S):mLevel (qR e j)=mLevel j:=by
  calc
    mLevel (qR e j)=∑ i:S,j i:=e.symm.sum_comp (fun i:S=>j i)
    _=∑ i∈S,j i:=by rw [Finset.sum_coe_sort]
    _=_:=by rw [←hj,q_sum_support]

theorem q_extend_support {d:ℕ}{S:Finset (Fin d)}(e:S≃Fin S.card)
    {j:Fin S.card→ℕ}(hj:∀ i,0<j i):qSupport (qE e j)=S:=by
  ext i
  rw [q_support_mem]
  by_cases hi:i∈S
  · simp only [qE,hi,iff_true]
    exact hj (e ⟨i,hi⟩)
  · simp [qE,hi]

theorem q_restrict_extend {d:ℕ}{S:Finset (Fin d)}(e:S≃Fin S.card)(j:Fin S.card→ℕ):
    qR e (qE e j)=j:=by
  funext i
  simp [qR,qE,(e.symm i).property]

theorem q_extend_restrict {d:ℕ}{S:Finset (Fin d)}(e:S≃Fin S.card)(j:Fin d→ℕ)
    (hj:qSupport j=S):qE e (qR e j)=j:=by
  funext i
  by_cases hi:i∈S
  · simp [qE,qR,hi]
  · have hz:j i=0:=by
      by_contra hn
      exact hi (hj ▸ (q_support_mem j i).mpr (Nat.pos_of_ne_zero hn))
    simp [qE,hi,hz]

theorem q_restrict_mem {d q:ℕ}{S:Finset (Fin d)}(e:S≃Fin S.card)
    {j:Fin d→ℕ}(hj:j∈qFiber q S):qR e j∈sPositive S.card q:=by
  obtain ⟨hj,hs⟩:=(q_fiber_mem j).mp hj
  apply (s_positive_mem _).mpr
  constructor
  · exact (q_restrict_sum e j hs).trans hj
  · intro i
    apply (q_support_mem j (e.symm i)).mp
    rw [hs]
    exact (e.symm i).property

theorem q_extend_mem {d q:ℕ}{S:Finset (Fin d)}(e:S≃Fin S.card)
    {j:Fin S.card→ℕ}(hj:j∈sPositive S.card q):qE e j∈qFiber q S:=by
  obtain ⟨hj,hp⟩:=(s_positive_mem j).mp hj
  have hs:=q_extend_support e hp
  have he:=q_restrict_sum e (qE e j) hs
  rw [q_restrict_extend] at he
  exact (q_fiber_mem _).mpr ⟨he.symm.trans hj,hs⟩

theorem q_fiber_card {d q:ℕ}(S:Finset (Fin d))(hs:0<S.card)(hq:S.card≤q):
    (qFiber q S).card=(q-1).choose (S.card-1):=by
  let e:S≃Fin S.card:=S.equivFinOfCardEq rfl
  calc
    _=(sPositive S.card q).card:=by
      refine Finset.card_bij' (fun j _=>qR e j) (fun j _=>qE e j)
        (fun _ hj=>q_restrict_mem e hj) (fun _ hj=>q_extend_mem e hj) ?_ ?_
      · intro j hj
        exact q_extend_restrict e j ((q_fiber_mem j).mp hj).2
      · intro j _
        exact q_restrict_extend e j
    _=_:=s_positive_card hs hq

theorem q_fiber_empty {d q:ℕ}(hq:0<q)(S:Finset (Fin d))(hs:¬(1≤S.card ∧ S.card≤q)):
    qFiber q S=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hl,hj⟩:=(q_fiber_mem j).mp hj
  exact hs (hj ▸ q_support_bounds hq hl)

theorem q_weight {d:ℕ}(j:Fin d→ℕ):∏ i,pHNorm (j i)=(1/2:ℝ)^(qSupport j).card:=by
  calc
    _=∏ i∈qSupport j,pHNorm (j i):=by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro i _ hi
      have hz:j i=0:=by
        by_contra hn
        exact hi ((q_support_mem j i).mpr (Nat.pos_of_ne_zero hn))
      rw [hz,p_H_zero]
    _=∏ _∈qSupport j,(1/2:ℝ):=Finset.prod_congr rfl (fun i hi=>p_H_pos ((q_support_mem j i).mp hi))
    _=_:=Finset.prod_const _

def qTerm (q k:ℕ):ℝ:=
  if 1≤k ∧ k≤q then (1/2:ℝ)^k*((q-1).choose (k-1):ℝ) else 0

theorem q_fiber_weight {d q:ℕ}(hq:0<q)(S:Finset (Fin d)):
    ∑ j∈qFiber q S,∏ i,pHNorm (j i)=qTerm q S.card:=by
  by_cases hs:1≤S.card ∧ S.card≤q
  · rw [qTerm,if_pos hs]
    calc
      _=∑ _∈qFiber q S,(1/2:ℝ)^S.card:=Finset.sum_congr rfl (fun j hj=>by
        rw [q_weight,((q_fiber_mem j).mp hj).2])
      _=_:=by rw [Finset.sum_const,nsmul_eq_mul,q_fiber_card S (by omega:0<S.card) hs.2,mul_comm]
  · rw [qTerm,if_neg hs,q_fiber_empty hq S hs,Finset.sum_empty]

theorem q_B_zero (d:ℕ):pB d 0=1:=by
  rw [p_B_sum]
  have hs:mExact d 0={fun _=>0}:=by
    ext j
    rw [m_exact_mem,Finset.mem_singleton]
    constructor
    · intro h
      funext i
      have hi:j i≤mLevel j:=Finset.single_le_sum (f:=j) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
      omega
    · rintro rfl
      simp [mLevel]
  rw [hs,Finset.sum_singleton]
  simp [p_H_zero]

theorem q_B_positive {d q:ℕ}(hq:0<q):
    pB d q=∑ k∈Finset.Icc 1 (min d q),(d.choose k:ℝ)*(1/2:ℝ)^k*((q-1).choose (k-1):ℝ):=by
  rw [p_B_sum]
  have hm:∀ j∈mExact d q,qSupport j∈(Finset.univ:Finset (Fin d)).powerset:=
    fun j _=>Finset.mem_powerset.mpr (Finset.subset_univ _)
  calc
    _=∑ S∈(Finset.univ:Finset (Fin d)).powerset,∑ j∈qFiber q S,∏ i,pHNorm (j i):=
      (Finset.sum_fiberwise_of_maps_to hm (fun j=>∏ i,pHNorm (j i))).symm
    _=∑ S∈(Finset.univ:Finset (Fin d)).powerset,qTerm q S.card:=
      Finset.sum_congr rfl (fun S _=>q_fiber_weight hq S)
    _=∑ k∈Finset.range (d+1),(d.choose k:ℝ)*qTerm q k:=by
      rw [Finset.sum_powerset_apply_card]
      simp [nsmul_eq_mul]
    _=_:=by
      have he:Finset.Icc 1 (min d q)=(Finset.range (d+1)).filter (fun k=>1≤k ∧ k≤q):=by
        ext k
        simp only [Finset.mem_Icc,Finset.mem_filter,Finset.mem_range,le_min_iff]
        omega
      rw [he,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk:1≤k ∧ k≤q
      · simp only [qTerm,if_pos hk]
        ring
      · simp [qTerm,hk]

/-- Math Workspace anchor: h-da048f41d0197c7e
真实b_{d,0}=1，正层q>=1按实际最小层正坐标集合S分纤维，限制与零延拓给出双向bijection，每一恰k正坐标纤维的基数为binom(q−1,k−1)，归一乘积为2^(−k)，合并binom(d,k)个S，得b_{d,q}=Σ_{k=1}^{min(d,q)}binom(d,k)2^(−k)binom(q−1,k−1)。 -/
theorem q_positive_coordinates_complete (d:ℕ):
    pB d 0=1 ∧
    (∀ q:ℕ,∀ S:Finset (Fin d),0<S.card→S.card≤q→
      (qFiber q S).card=(q-1).choose (S.card-1)) ∧
    (∀ q:ℕ,0<q→ pB d q=∑ k∈Finset.Icc 1 (min d q),
        (d.choose k:ℝ)*(1/2:ℝ)^k*((q-1).choose (k-1):ℝ)) :=
  ⟨q_B_zero d,fun _ S hs hq=>q_fiber_card S hs hq,fun _ hq=>q_B_positive hq⟩

end
end MathLibrary.ApproximationTheory.MinimalLayerPositiveCoordinates
