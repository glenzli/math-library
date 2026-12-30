import MathLibrary.ClassicalNumberTheory.FareyGapAverage
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MathLibrary.ClassicalNumberTheory

open Finset Filter
open scoped Topology BigOperators

/-- Exact lower half cutoff: q < N/2 means 2q < N. -/
def fareyHalfCutoff (N : ℕ) : ℕ := (N-1)/2

/-- The two events counted on actual distinct ordered gap denominator pairs. -/
def fareyLeftHalfPairs (N : ℕ) : Finset (ℕ×ℕ) :=
  (fareyDenominatorPairs N).filter (fun p => N≤2*p.1)

def fareyBothHalfPairs (N : ℕ) : Finset (ℕ×ℕ) :=
  (fareyDenominatorPairs N).filter (fun p => N≤2*p.1 ∧ N≤2*p.2)

private theorem row_card {N q : ℕ} (hq : 0<q) (hqN : q≤N) :
    ((fareyDenominatorPairs N).filter (fun p => p.1=q)).card = q.totient := by
  let R := (Ico (N-q+1) (N-q+1+q)).filter (fun s => q.Coprime s)
  have hR : R.card = q.totient := Nat.filter_coprime_Ico_eq_totient q (N-q+1)
  rw [← hR]
  refine card_bij' (fun p _ => p.2) (fun s _ => (q,s)) ?_ ?_ ?_ ?_
  · rintro ⟨a,s⟩ hp
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    change a=q at ha
    subst a
    obtain ⟨_,_,hs,hsN,hsum,hcop⟩ := mem_fareyDenominatorPairs.mp hp
    simp only [R,mem_filter,mem_Ico]
    exact ⟨⟨by omega,by omega⟩,hcop⟩
  · intro s hs
    obtain ⟨hs,hcop⟩ := mem_filter.mp hs
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp hs
    exact mem_filter.mpr ⟨mem_fareyDenominatorPairs.mpr
      ⟨hq,hqN,by omega,by omega,by omega,hcop⟩,rfl⟩
  · rintro ⟨a,s⟩ hp
    have ha : a=q := (mem_filter.mp hp).2
    subst a; rfl
  · intro s hs
    rfl

/-- A complete row has exactly φ(q) entries: q consecutive residues
with coprimality. Therefore the count of all actual ordered denominator pairs
is the totient prefix.
Math Workspace anchor: h-bf6a6c3502fa8d47 -/
theorem farey_half_pair_card {N : ℕ} :
    (fareyDenominatorPairs N).card = totientPrefix N := by
  calc
    _ = ∑ q ∈ Ioc 0 N, ((fareyDenominatorPairs N).filter (fun p => p.1=q)).card := by
      apply card_eq_sum_card_fiberwise
      rintro ⟨q,s⟩ hp
      have h := mem_fareyDenominatorPairs.mp hp
      exact mem_Ioc.mpr ⟨h.1,h.2.1⟩
    _ = _ := by
      unfold totientPrefix
      exact sum_congr rfl (fun q hq => row_card (mem_Ioc.mp hq).1 (mem_Ioc.mp hq).2)

private theorem cutoff_le (N : ℕ) : fareyHalfCutoff N ≤ N := by
  unfold fareyHalfCutoff; omega

private theorem cutoff_lt_iff {N q : ℕ} (hq : 0<q) :
    q≤fareyHalfCutoff N ↔ 2*q<N := by
  unfold fareyHalfCutoff; omega

private theorem low_count {N : ℕ} :
    ((fareyDenominatorPairs N).filter (fun p => 2*p.1<N)).card =
      totientPrefix (fareyHalfCutoff N) := by
  have he : (fareyDenominatorPairs N).filter
      (fun p => p.1 ∈ Ioc 0 (fareyHalfCutoff N)) =
      (fareyDenominatorPairs N).filter (fun p => 2*p.1<N) := by
    ext p
    rcases p with ⟨q,s⟩
    simp only [mem_filter,mem_Ioc]
    constructor
    · rintro ⟨hp,hq,hcut⟩
      exact ⟨hp,(cutoff_lt_iff hq).mp hcut⟩
    · rintro ⟨hp,hcut⟩
      have hq := (mem_fareyDenominatorPairs.mp hp).1
      exact ⟨hp,hq,(cutoff_lt_iff hq).mpr hcut⟩
  rw [←he,←sum_card_fiberwise_eq_card_filter]
  unfold totientPrefix
  refine sum_congr rfl fun q hq => row_card (mem_Ioc.mp hq).1 ?_
  exact (mem_Ioc.mp hq).2.trans (cutoff_le _)

private theorem low_count_right {N : ℕ} :
    ((fareyDenominatorPairs N).filter (fun p => 2*p.2<N)).card =
      totientPrefix (fareyHalfCutoff N) := by
  rw [←low_count (N:=N)]
  apply card_bijective (Equiv.prodComm ℕ ℕ) (Equiv.prodComm ℕ ℕ).bijective
  rintro ⟨q,s⟩
  simp only [mem_filter,Equiv.prodComm_apply,Prod.swap_prod_mk,mem_fareyDenominatorPairs]
  constructor
  · rintro ⟨⟨hq,hqN,hs,hsN,hsum,hcop⟩,h⟩
    exact ⟨⟨hs,hsN,hq,hqN,by omega,hcop.symm⟩,h⟩
  · rintro ⟨⟨hs,hsN,hq,hqN,hsum,hcop⟩,h⟩
    exact ⟨⟨hq,hqN,hs,hsN,by omega,hcop.symm⟩,h⟩

/-- Exact finite counts of the desired events. The two small-denominator
events are disjoint by q+s>N. No independence is assumed.
Math Workspace anchor: h-bf6a6c3502fa8d47 -/
theorem farey_half_counts (N : ℕ) :
    (fareyLeftHalfPairs N).card+totientPrefix (fareyHalfCutoff N)=totientPrefix N ∧
    (fareyBothHalfPairs N).card+2*totientPrefix (fareyHalfCutoff N)=totientPrefix N := by
  let D := fareyDenominatorPairs N
  let L := D.filter (fun p => 2*p.1<N)
  let R := D.filter (fun p => 2*p.2<N)
  have hL : L.card=totientPrefix (fareyHalfCutoff N) := low_count
  have hR : R.card=totientPrefix (fareyHalfCutoff N) := low_count_right
  have hD : D.card=totientPrefix N := farey_half_pair_card
  have hd : Disjoint L R := by
    refine disjoint_left.mpr ?_
    rintro ⟨q,s⟩ hq hs
    have h := (mem_fareyDenominatorPairs.mp (mem_filter.mp hq).1).2.2.2.2.1
    have hq' : 2*q<N := (mem_filter.mp hq).2
    have hs' : 2*s<N := (mem_filter.mp hs).2
    omega
  have hUnion : L ∪ R = D.filter (fun p => ¬(N≤2*p.1 ∧ N≤2*p.2)) := by
    ext p; simp only [L,R,mem_union,mem_filter,not_and_or,not_le]
    tauto
  have hLeftComplement : D.filter (fun p => ¬ N≤2*p.1) = L := by
    ext p; simp [L,not_le]
  have hLeft := card_filter_add_card_filter_not (s:=D) (fun p => N≤2*p.1)
  have hBoth := card_filter_add_card_filter_not (s:=D) (fun p => N≤2*p.1 ∧ N≤2*p.2)
  rw [hLeftComplement,hL,hD] at hLeft
  rw [←hUnion,card_union_of_disjoint hd,hL,hR,hD] at hBoth
  exact ⟨hLeft,by simpa [fareyBothHalfPairs,D,two_mul] using hBoth⟩

private theorem cutoff_tends : Tendsto fareyHalfCutoff atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (2*a+1)] with N hN
  unfold fareyHalfCutoff; omega

private theorem cutoff_ratio : Tendsto (fun N : ℕ => (fareyHalfCutoff N : ℝ)/N) atTop (𝓝 (1/2)) := by
  let e (N : ℕ) := (fareyHalfCutoff N : ℝ)/N - 1/2
  have he : Tendsto e atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_const_nhds.squeeze' (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
    have hN : (0:ℝ)<N := by exact_mod_cast hn
    have hu : 2*fareyHalfCutoff N ≤ N := by unfold fareyHalfCutoff; omega
    have hl : N≤2*fareyHalfCutoff N+2 := by unfold fareyHalfCutoff; omega
    have hu' : 2*(fareyHalfCutoff N : ℝ)≤N := by exact_mod_cast hu
    have hl' : (N:ℝ)≤2*(fareyHalfCutoff N : ℝ)+2 := by exact_mod_cast hl
    apply abs_le.mpr
    constructor
    · dsimp [e]
      have hh : ((N:ℝ)/2-1)/N ≤ (fareyHalfCutoff N : ℝ)/N :=
        div_le_div_of_nonneg_right (by linarith) hN.le
      have he : ((N:ℝ)/2-1)/N = 1/2-1/N := by field_simp
      rw [he] at hh
      linarith
    · dsimp [e]
      have hh : (fareyHalfCutoff N : ℝ)/N ≤ 1/2 := (div_le_iff₀ hN).mpr (by linarith)
      linarith [show (0:ℝ)≤1/N by positivity]
  simpa only [e,sub_add_cancel,zero_add] using he.add_const (1/2:ℝ)

private theorem prefix_limit :
    Tendsto (fun N : ℕ => (totientPrefix N : ℝ)/(N : ℝ)^2) atTop (𝓝 (3/Real.pi^2)) := by
  refine farey_gap_count_limit.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
  have h : fareyGapCount N = totientPrefix N := by unfold fareyGapCount; rw [fareySequence_length (by omega)]; omega
  rw [h]

private theorem low_ratio_limit :
    Tendsto (fun N : ℕ => (totientPrefix (fareyHalfCutoff N) : ℝ)/totientPrefix N) atTop (𝓝 (1/4)) := by
  have hc : (3/Real.pi^2 : ℝ) ≠ 0 := by positivity
  have h := ((prefix_limit.comp cutoff_tends).mul (cutoff_ratio.pow 2)).div prefix_limit hc
  have hlim : ((3/Real.pi^2 : ℝ)*(1/2)^2)/(3/Real.pi^2) = 1/4 := by field_simp; ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (3:ℕ)] with N hN
  have hcut : 0<fareyHalfCutoff N := by unfold fareyHalfCutoff; omega
  have hK : (fareyHalfCutoff N : ℝ) ≠ 0 := by exact_mod_cast hcut.ne'
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N≠0 by omega)
  have hp : (totientPrefix N : ℝ) ≠ 0 := by
    have h : 1 ≤ totientPrefix N := by
      unfold totientPrefix
      simpa using (single_le_sum (f:=Nat.totient) (fun i _ => Nat.zero_le i.totient)
        (show 1∈Ioc 0 N by simp; omega))
    exact_mod_cast (show totientPrefix N≠0 by omega)
  change ((totientPrefix (fareyHalfCutoff N):ℝ)/(fareyHalfCutoff N:ℝ)^2 *
    ((fareyHalfCutoff N:ℝ)/N)^2) / ((totientPrefix N:ℝ)/(N:ℝ)^2) = _
  field_simp

/-- Uniform sampling of actual gaps gives the two exact limits 3/4 and 1/2.
Math Workspace anchor: h-bf6a6c3502fa8d47 -/
theorem farey_half_probabilities :
    Tendsto (fun N : ℕ => ((fareyLeftHalfPairs N).card : ℝ)/(fareyDenominatorPairs N).card)
      atTop (𝓝 (3/4)) ∧
    Tendsto (fun N : ℕ => ((fareyBothHalfPairs N).card : ℝ)/(fareyDenominatorPairs N).card)
      atTop (𝓝 (1/2)) := by
  have hL := tendsto_const_nhds (x := (1:ℝ)) |>.sub low_ratio_limit
  have hB := tendsto_const_nhds (x := (1:ℝ)) |>.sub (low_ratio_limit.const_mul (2:ℝ))
  have hl : (1:ℝ)-1/4=3/4 := by norm_num
  have hb : (1:ℝ)-2*(1/4)=1/2 := by norm_num
  rw [hl] at hL; rw [hb] at hB
  refine ⟨hL.congr' ?_,hB.congr' ?_⟩
  all_goals
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hn
    have hp : 1 ≤ totientPrefix N := by
      unfold totientPrefix
      simpa using (single_le_sum (f:=Nat.totient) (fun i _ => Nat.zero_le i.totient)
        (show 1∈Ioc 0 N by simp; omega))
    have hpn : (totientPrefix N:ℝ) ≠ 0 := by exact_mod_cast (show totientPrefix N≠0 by omega)
    obtain ⟨h₁,h₂⟩ := farey_half_counts N
    have h₁' := congrArg (fun n : ℕ => (n:ℝ)) h₁
    have h₂' := congrArg (fun n : ℕ => (n:ℝ)) h₂
    push_cast at h₁' h₂'
    rw [farey_half_pair_card]
    field_simp
    linarith

/-- The actual triangle region and the right upper square (excluding its
lower left corner), stated as exact geometric subsets.
Math Workspace anchor: h-bf6a6c3502fa8d47 -/
theorem farey_half_regions (x y : ℝ) :
    (0<x ∧ x≤1 ∧ 0<y ∧ y≤1 ∧ 1<x+y ∧ 1/2≤x ↔
      1/2≤x ∧ x≤1 ∧ 1-x<y ∧ y≤1) ∧
    (0<x ∧ x≤1 ∧ 0<y ∧ y≤1 ∧ 1<x+y ∧ 1/2≤x ∧ 1/2≤y ↔
      1/2≤x ∧ x≤1 ∧ 1/2≤y ∧ y≤1 ∧ (x≠1/2 ∨ y≠1/2)) := by
  constructor
  · constructor
    · rintro ⟨hx,hx1,hy,hy1,hxy,hx2⟩
      exact ⟨hx2,hx1,by linarith,hy1⟩
    · rintro ⟨hx,hx1,hy,hy1⟩
      exact ⟨by linarith,hx1,by linarith,hy1,by linarith,hx⟩
  · constructor
    · rintro ⟨hx,hx1,hy,hy1,hxy,hx2,hy2⟩
      refine ⟨hx2,hx1,hy2,hy1,?_⟩
      by_cases he : x=1/2
      · exact Or.inr (by intro hf; linarith)
      · exact Or.inl he
    · rintro ⟨hx,hx1,hy,hy1,hxhy⟩
      refine ⟨by linarith,hx1,by linarith,hy1,?_,hx,hy⟩
      rcases hxhy with he|he <;> (by_contra hh; have := le_of_not_gt hh; apply he; linarith)

/-- Integrating the vertical slice lengths in the solution yields areas
1/2, 3/8 and 1/4 respectively and the two stated ratios.
Math Workspace anchor: h-bf6a6c3502fa8d47 -/
theorem farey_half_slice_areas :
    (∫ x in (0:ℝ)..1, x)=1/2 ∧
    (∫ x in (1/2:ℝ)..1, x)=3/8 ∧
    (∫ _x in (1/2:ℝ)..1, (1/2:ℝ))=1/4 ∧
    (∫ x in (1/2:ℝ)..1, x)/(∫ x in (0:ℝ)..1, x)=3/4 ∧
    (∫ _x in (1/2:ℝ)..1, (1/2:ℝ))/(∫ x in (0:ℝ)..1, x)=1/2 := by
  norm_num [integral_id,intervalIntegral.integral_const,smul_eq_mul]

end MathLibrary.ClassicalNumberTheory
