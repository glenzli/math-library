import MathLibrary.AnalyticCombinatorics.TreeDistanceRealMoments
import Mathlib.Data.Finset.Powerset

namespace MathLibrary.AnalyticCombinatorics
open Finset SimpleGraph
open scoped Classical
noncomputable section
attribute [local instance] pruferFintype

/-- Math Workspace anchor: h-2a898b36d2733941 -/
def increasingVertexPairs {V : Type} [LinearOrder V] (s : Finset V) : Finset (V×V) :=
  (s ×ˢ s).filter (fun p => p.1<p.2)

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem increasingVertexPairs_mem {V : Type} [LinearOrder V] (s : Finset V) (p : V×V) :
    p∈increasingVertexPairs s ↔ p.1∈s ∧ p.2∈s ∧ p.1<p.2 := by
  simp [increasingVertexPairs,and_assoc]

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem increasingVertexPairs_card {V : Type} [LinearOrder V] (s : Finset V) :
    (increasingVertexPairs s).card=s.card.choose 2 := by
  rw [←card_powersetCard]
  apply card_bij (fun p _ => ({p.1,p.2}:Finset V))
  · intro p hp
    obtain ⟨ha,hb,hab⟩ := (increasingVertexPairs_mem s p).1 hp
    apply mem_powersetCard.2
    constructor
    · intro x hx
      rcases (by simpa using hx : x=p.1 ∨ x=p.2) with h | h
      · exact h ▸ ha
      · exact h ▸ hb
    · simp [hab.ne]
  · intro p hp q hq he
    obtain ⟨ha,hb,hp'⟩ := (increasingVertexPairs_mem s p).1 hp
    obtain ⟨hc,hd,hq'⟩ := (increasingVertexPairs_mem s q).1 hq
    have h1 : p.1=q.1 ∨ p.1=q.2 := by
      have h : p.1∈({q.1,q.2}:Finset V) := by rw [←he]; simp
      simpa using h
    have h2 : p.2=q.1 ∨ p.2=q.2 := by
      have h : p.2∈({q.1,q.2}:Finset V) := by rw [←he]; simp
      simpa using h
    rcases h1 with ha | ha <;> rcases h2 with hb | hb
    · exact False.elim (hp'.ne (ha.trans hb.symm))
    · exact Prod.ext ha hb
    · exact False.elim (lt_asymm hp' (by simpa [←ha,←hb] using hq'))
    · exact False.elim (hp'.ne (ha.trans hb.symm))
  · intro t ht
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp ht
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hcard
    have ha : a∈s := hsub (by simp)
    have hb : b∈s := hsub (by simp)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨(a,b),(increasingVertexPairs_mem s (a,b)).2 ⟨ha,hb,h⟩,rfl⟩
    · exact ⟨(b,a),(increasingVertexPairs_mem s (b,a)).2 ⟨hb,ha,h⟩,by ext x; simp [or_comm]⟩

/-- Math Workspace anchor: h-2a898b36d2733941 -/
def actualTwoStepPath {V : Type} {T : LabelledTree V} {a v b : V}
    (ha : T.val.Adj a v) (hb : T.val.Adj b v) : T.val.Walk a b :=
  Walk.cons ha (Walk.cons hb.symm Walk.nil)

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem actualTwoStepPath_isPath {V : Type} {T : LabelledTree V} {a v b : V}
    (hab : a≠b) (ha : T.val.Adj a v) (hb : T.val.Adj b v) :
    (actualTwoStepPath ha hb).IsPath := by
  rw [Walk.isPath_def]
  simp [actualTwoStepPath,ha.ne,hab,hb.ne.symm]

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem twoStepPath_dist {V : Type} (T : LabelledTree V) {a v b : V} (hab : a≠b)
    (ha : T.val.Adj a v) (hb : T.val.Adj b v) : actualTreeDistance T a b=2 := by
  obtain ⟨q,hpath,hq⟩ := T.property.connected.exists_path_of_dist a b
  have he : q=actualTwoStepPath ha hb := congrArg Subtype.val
    (T.property.isAcyclic.path_unique ⟨q,hpath⟩ ⟨_,actualTwoStepPath_isPath hab ha hb⟩)
  rw [he] at hq
  simpa [actualTreeDistance,actualTwoStepPath] using hq.symm

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem actualTwoStep_midpoint_unique {V : Type} (T : LabelledTree V) {a b v w : V} (hab : a≠b)
    (ha : T.val.Adj a v) (hb : T.val.Adj b v) (ha' : T.val.Adj a w) (hb' : T.val.Adj b w) :
    v=w := by
  have he : actualTwoStepPath ha hb=actualTwoStepPath ha' hb' := congrArg Subtype.val
    (T.property.isAcyclic.path_unique ⟨_,actualTwoStepPath_isPath hab ha hb⟩
      ⟨_,actualTwoStepPath_isPath hab ha' hb'⟩)
  have h := congrArg Walk.support he
  simpa [actualTwoStepPath] using h

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem actualTreeDistance_two_iff_midpoint {V : Type} (T : LabelledTree V) {a b : V} (hab : a≠b) :
    actualTreeDistance T a b=2 ↔ ∃! v, T.val.Adj a v ∧ T.val.Adj b v := by
  constructor
  · intro h
    have he : T.val.edist a b=2 := by
      rw [←(T.property.connected a b).coe_dist_eq_edist]
      exact_mod_cast h
    obtain ⟨v,hv⟩ := (edist_eq_two_iff.mp he).2.2
    have hv' := (T.val.mem_commonNeighbors).mp hv
    exact ⟨v,hv',fun w hw => actualTwoStep_midpoint_unique T hab hw.1 hw.2 hv'.1 hv'.2⟩
  · rintro ⟨v,hv,_⟩
    exact twoStepPath_dist T hab hv.1 hv.2

/-- Math Workspace anchor: h-2a898b36d2733941 -/
def distanceTwoPairFinset (n : ℕ) (T : LabelledTree (Fin n)) : Finset (Fin n×Fin n) :=
  (increasingVertexPairs univ).filter (fun p => actualTreeDistance T p.1 p.2=2)

/-- Math Workspace anchor: h-2a898b36d2733941 -/
def distanceTwoPairCount (n : ℕ) (T : LabelledTree (Fin n)) : ℕ :=
  (distanceTwoPairFinset n T).card

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem distanceTwoPairCount_indicator (n : ℕ) (T : LabelledTree (Fin n)) :
    distanceTwoPairCount n T =
      ∑ p∈increasingVertexPairs (univ : Finset (Fin n)), if actualTreeDistance T p.1 p.2=2 then 1 else 0 := by
  exact card_filter _ _

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem actualTwoStep_midpoint_count (n : ℕ) (T : LabelledTree (Fin n)) (a b : Fin n) (hab : a≠b) :
    (∑ v : Fin n, if T.val.Adj a v ∧ T.val.Adj b v then (1:ℕ) else 0)=
      if actualTreeDistance T a b=2 then 1 else 0 := by
  by_cases h : actualTreeDistance T a b=2
  · obtain ⟨v,hv,hu⟩ := (actualTreeDistance_two_iff_midpoint T hab).1 h
    rw [Finset.sum_eq_single v]
    · simp [hv,h]
    · intro w hw hne
      rw [if_neg (fun hh => hne (hu w hh))]
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro v hv
    exact if_neg (fun h' => h (twoStepPath_dist T hab h'.1 h'.2))

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem distanceTwoPair_center_identity (n : ℕ) (T : LabelledTree (Fin n)) :
    distanceTwoPairCount n T=∑ v : Fin n, (T.val.degree v).choose 2 := by
  rw [distanceTwoPairCount_indicator]
  calc
    _ = ∑ p∈increasingVertexPairs (univ : Finset (Fin n)),
          ∑ v : Fin n, if T.val.Adj p.1 v ∧ T.val.Adj p.2 v then (1:ℕ) else 0 := by
      apply sum_congr rfl
      intro p hp
      exact (actualTwoStep_midpoint_count n T p.1 p.2
        ((increasingVertexPairs_mem univ p).mp hp).2.2.ne).symm
    _ = ∑ v : Fin n, ∑ p∈increasingVertexPairs (univ : Finset (Fin n)),
          if T.val.Adj p.1 v ∧ T.val.Adj p.2 v then (1:ℕ) else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro v hv
      rw [←card_filter,←card_neighborFinset_eq_degree,←increasingVertexPairs_card]
      congr 1
      ext p
      simp only [mem_filter,increasingVertexPairs_mem,mem_univ,true_and,mem_neighborFinset]
      constructor
      · rintro ⟨hp,ha,hb⟩
        exact ⟨ha.symm,hb.symm,hp⟩
      · rintro ⟨ha,hb,hp⟩
        exact ⟨hp,ha.symm,hb.symm⟩

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem distanceTwo_six_pair_probability (a b : Fin 6) (hab : a≠b) :
    uniformTreeProb 6 (fun T => actualTreeDistance T a b=2)=1/3 := by
  rw [distanceProbability_exact 6 2 (by omega) (by omega) (by omega) a b hab]
  norm_num [Finset.prod_range_succ]

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem distanceTwo_six_pair_mean :
    uniformTreeExpect 6 (fun T => (distanceTwoPairCount 6 T:ℚ))=5 := by
  simp_rw [distanceTwoPairCount_indicator,Nat.cast_sum]
  change finiteUniformMean (fun T : LabelledTree (Fin 6) =>
    ∑ p∈increasingVertexPairs (univ : Finset (Fin 6)), ((if actualTreeDistance T p.1 p.2=2 then 1 else 0 : ℕ):ℚ))=5
  rw [finiteUniformMean_sum]
  have he (p : Fin 6×Fin 6) :
      (fun T : LabelledTree (Fin 6) => ((if actualTreeDistance T p.1 p.2=2 then 1 else 0:ℕ):ℚ)) =
      (fun T => if actualTreeDistance T p.1 p.2=2 then 1 else 0) := by
    funext T
    split <;> norm_num
  simp_rw [he]
  have he' (p : Fin 6×Fin 6) (hp : p∈increasingVertexPairs (univ : Finset (Fin 6))) :
      finiteUniformMean (fun T : LabelledTree (Fin 6) => if actualTreeDistance T p.1 p.2=2 then 1 else 0)=1/3 := by
    change uniformTreeExpect 6 _=_
    rw [uniformTreeExpect_indicator,distanceTwo_six_pair_probability p.1 p.2
      ((increasingVertexPairs_mem univ p).mp hp).2.2.ne]
  rw [sum_congr rfl he',sum_const,increasingVertexPairs_card,card_univ,Fintype.card_fin]
  norm_num [Nat.choose]

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem six_degreeMinusOne_expect (f : ℕ→ℚ) (v : Fin 6) :
    uniformTreeExpect 6 (fun T => f (T.val.degree v-1))=
      ∑ k∈range 5, f k*((4:ℕ).choose k:ℚ)*(1/6)^k*(1-1/6)^(4-k) := by
  have he (T : LabelledTree (Fin 6)) : f (T.val.degree v-1)=
      ∑ k∈range 5, f k*(if T.val.degree v-1=k then 1 else 0) := by
    have hdeg := T.val.degree_lt_card_verts v
    rw [Fintype.card_fin] at hdeg
    rw [Finset.sum_eq_single (T.val.degree v-1)]
    · simp
    · intro k hk hne
      simp [hne.symm]
    · intro h
      exact False.elim (h (mem_range.mpr (by omega)))
  simp_rw [he]
  change finiteUniformMean (fun T : LabelledTree (Fin 6) =>
    ∑ k∈range 5, f k*(if T.val.degree v-1=k then 1 else 0))=_
  rw [finiteUniformMean_sum]
  apply sum_congr rfl
  intro k hk
  rw [finiteUniformMean_const_mul]
  change f k*uniformTreeExpect 6 _=_
  rw [uniformTreeExpect_indicator,degreeMinusOne_distribution 6 (by omega)]
  norm_num
  ring

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem six_degreeMinusOne_first_mean (v : Fin 6) :
    uniformTreeExpect 6 (fun T => ((T.val.degree v-1:ℕ):ℚ))=4/6 := by
  rw [six_degreeMinusOne_expect (fun k => (k:ℚ)) v]
  norm_num [sum_range_succ,Nat.choose]

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem six_degreeMinusOne_choose_mean (v : Fin 6) :
    uniformTreeExpect 6 (fun T => ((T.val.degree v-1).choose 2:ℚ))=((4:ℕ).choose 2:ℚ)/36 := by
  rw [six_degreeMinusOne_expect (fun k => (k.choose 2:ℚ)) v]
  norm_num [sum_range_succ,Nat.choose]

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem six_degree_choose_mean (v : Fin 6) :
    uniformTreeExpect 6 (fun T => ((T.val.degree v).choose 2:ℚ))=5/6 := by
  have he (T : LabelledTree (Fin 6)) :
      ((T.val.degree v).choose 2:ℚ)=((T.val.degree v-1:ℕ):ℚ)+((T.val.degree v-1).choose 2:ℚ) := by
    have hpos := prufer_actualDegree_pos 6 (by omega) T v
    let k := T.val.degree v-1
    have h : T.val.degree v=k+1 := by dsimp [k]; omega
    change ((T.val.degree v).choose 2:ℚ)=(k:ℚ)+(k.choose 2:ℚ)
    rw [h,show 2=1+1 by rfl,Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add]
  simp_rw [he]
  change finiteUniformMean (fun T : LabelledTree (Fin 6) =>
    ((T.val.degree v-1:ℕ):ℚ)+((T.val.degree v-1).choose 2:ℚ))=_
  rw [finiteUniformMean_add]
  change uniformTreeExpect 6 _+uniformTreeExpect 6 _=_
  rw [six_degreeMinusOne_first_mean,six_degreeMinusOne_choose_mean]
  norm_num [Nat.choose]

/-- Math Workspace anchor: h-2a898b36d2733941 -/
theorem distanceTwo_six_prufer_mean :
    uniformTreeExpect 6 (fun T => (distanceTwoPairCount 6 T:ℚ))=5 := by
  simp_rw [distanceTwoPair_center_identity,Nat.cast_sum]
  change finiteUniformMean (fun T : LabelledTree (Fin 6) =>
      ∑ v : Fin 6, ((T.val.degree v).choose 2:ℚ))=_
  rw [finiteUniformMean_sum]
  change (∑ v : Fin 6, uniformTreeExpect 6 (fun T => ((T.val.degree v).choose 2:ℚ)))=_
  simp_rw [six_degree_choose_mean]
  norm_num

end
end MathLibrary.AnalyticCombinatorics
