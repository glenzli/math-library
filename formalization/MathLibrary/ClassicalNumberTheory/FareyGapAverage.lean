import MathLibrary.ClassicalNumberTheory.FareyGapExtremes
import Mathlib.Tactic.LinearCombination

namespace MathLibrary.ClassicalNumberTheory

open Finset Filter
open scoped BigOperators Topology

private theorem fareyValueAt_eq {N i : ℕ} (hi : i < (fareySequence N).length) :
    fareyValueAt N i = (fareySequence N)[i] := by
  simp only [fareyValueAt, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem fareyValueAt_mem {N i : ℕ} (hi : i < (fareySequence N).length) :
    fareyValueAt N i ∈ fareyFractions N := by
  rw [fareyValueAt_eq hi, ← Finset.mem_sort (· ≤ ·)]
  exact List.getElem_mem hi

private theorem fareyValueAt_adjacent {N i : ℕ} (hi : i + 1 < (fareySequence N).length) :
    FareyAdjacent N (fareyValueAt N i) (fareyValueAt N (i + 1)) := by
  have h0 : i < (fareySequence N).length := Nat.lt_of_succ_lt hi
  have hsorted : (fareySequence N).SortedLT := (fareyFractions N).sortedLT_sort
  refine ⟨fareyValueAt_mem h0, fareyValueAt_mem hi, ?_, ?_⟩
  · rw [fareyValueAt_eq h0, fareyValueAt_eq hi, hsorted.getElem_lt_getElem_iff]
    exact Nat.lt_succ_self i
  · intro q hq hbetween
    have hqList : q ∈ fareySequence N := (Finset.mem_sort (· ≤ ·)).mpr hq
    obtain ⟨j, hj, hval⟩ := List.mem_iff_getElem.mp hqList
    rw [fareyValueAt_eq h0, fareyValueAt_eq hi, ← hval, hsorted.getElem_lt_getElem_iff,
      hsorted.getElem_lt_getElem_iff] at hbetween
    omega

private theorem count_div_square_tendsto (F : ℕ → ℕ) (c K : ℝ)
    (hF : ∀ N : ℕ, 0 < N → |(F N : ℝ) - c * (N : ℝ) ^ 2| ≤ K * (N : ℝ) * Real.log (2 * (N : ℝ))) :
    Tendsto (fun N : ℕ => (F N : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 c) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / N) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlog₂ : Tendsto (fun N : ℕ => K * (Real.log (2 * (N : ℝ)) / N)) atTop (𝓝 0) := by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add hlog).const_mul K
    simp only [add_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
    have hN0 : 0 < (N : ℝ) := by exact_mod_cast hn
    rw [Real.log_mul (by norm_num) hN0.ne', add_div]
  let e (N : ℕ) := (F N : ℝ) / (N : ℝ) ^ 2 - c
  have he : Tendsto e atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_const_nhds.squeeze' hlog₂ (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
    have hN0 : 0 < (N : ℝ) := by exact_mod_cast hn
    have hEq : e N = ((F N : ℝ) - c * (N : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
      dsimp only [e]
      rw [sub_div, mul_div_cancel_right₀ _ (by positivity : (N : ℝ) ^ 2 ≠ 0)]
    change |e N| ≤ _
    rw [hEq, abs_div, abs_of_pos (by positivity : 0 < (N : ℝ) ^ 2)]
    exact (div_le_div_of_nonneg_right (hF N hn) (by positivity)).trans_eq (by field_simp)
  simpa only [e, sub_add_cancel, zero_add] using he.add_const c

/-- Number of actual adjacent intervals in the sorted Farey list. -/
def fareyGapCount (N : ℕ) : ℕ := (fareySequence N).length - 1

/-- The scaled gap at a valid consecutive index. -/
def fareyScaledGap (N i : ℕ) : ℚ :=
  (N : ℚ)^2 * (fareyValueAt N (i+1)-fareyValueAt N i)

/-- Uniform finite average over the actual gaps. -/
noncomputable def fareyScaledGapMean (N : ℕ) : ℝ :=
  ((∑ i ∈ range (fareyGapCount N), fareyScaledGap N i : ℚ) : ℝ) / fareyGapCount N

private theorem count_eq_prefix {N : ℕ} (hN : 0 < N) :
    fareyGapCount N = totientPrefix N := by
  unfold fareyGapCount
  rw [fareySequence_length hN]; omega

private theorem count_ge_two {N : ℕ} (hN : 2 ≤ N) : 2 ≤ fareyGapCount N := by
  rw [count_eq_prefix (by omega)]
  have hh : ({1,2} : Finset ℕ) ⊆ Ioc 0 N := by
    intro i hi
    simp only [mem_insert,mem_singleton,mem_Ioc] at hi ⊢
    omega
  have h := sum_le_sum_of_subset_of_nonneg hh (f := Nat.totient) (fun _ _ _ => Nat.zero_le _)
  simpa [totientPrefix,Nat.totient_one,Nat.totient_two] using h

private theorem indexed_adjacent {N i : ℕ} (hi : i < fareyGapCount N) :
    FareyAdjacent N (fareyValueAt N i) (fareyValueAt N (i+1)) := by
  apply fareyValueAt_adjacent
  unfold fareyGapCount at hi; omega

private theorem actual_gap_has_index {N : ℕ} {x y : ℚ} (h : FareyAdjacent N x y) :
    ∃ i < fareyGapCount N, fareyValueAt N i = x ∧ fareyValueAt N (i+1) = y := by
  have hxList : x ∈ fareySequence N := (Finset.mem_sort (· ≤ ·)).mpr h.1
  have hyList : y ∈ fareySequence N := (Finset.mem_sort (· ≤ ·)).mpr h.2.1
  obtain ⟨i,hi,hxi⟩ := List.mem_iff_getElem.mp hxList
  obtain ⟨j,hj,hyj⟩ := List.mem_iff_getElem.mp hyList
  have hs : (fareySequence N).SortedLT := (fareyFractions N).sortedLT_sort
  have hij : i < j := by
    have hxy := h.2.2.1
    rw [←hxi,←hyj,hs.getElem_lt_getElem_iff] at hxy
    exact hxy
  have hnext : j=i+1 := by
    by_contra hne
    have hik : i+1 < j := by omega
    have hk : i+1 < (fareySequence N).length := hik.trans hj
    have hmem := fareyValueAt_mem (N:=N) hk
    have hxk : x < fareyValueAt N (i+1) := by
      rw [←hxi,fareyValueAt_eq hk,hs.getElem_lt_getElem_iff]
      omega
    have hky : fareyValueAt N (i+1) < y := by
      rw [←hyj,fareyValueAt_eq hk,hs.getElem_lt_getElem_iff]
      exact hik
    exact h.2.2.2 _ hmem ⟨hxk,hky⟩
  subst j
  refine ⟨i,by unfold fareyGapCount; omega,?_,?_⟩
  · rw [fareyValueAt_eq hi,hxi]
  · rw [fareyValueAt_eq hj,hyj]

/-- The uniform finite mean is exactly the scaled total length divided by the count.
Math Workspace anchor: h-467aa71fb98c02bd -/
theorem farey_scaled_gap_mean {N : ℕ} (hN : 0 < N) :
    fareyScaledGapMean N = (N : ℝ)^2 / fareyGapCount N := by
  have hg := farey_gap_sum hN
  have hs : ∑ i ∈ range (fareyGapCount N), fareyScaledGap N i = (N : ℚ)^2 := by
    calc
      _ = ∑ i ∈ range (fareyGapCount N), (N : ℚ)^2 *
          (1 / (((fareyValueAt N i).den : ℚ)*(fareyValueAt N (i+1)).den)) := by
        apply sum_congr rfl
        intro i hi
        unfold fareyScaledGap
        rw [fareyAdjacent_gap hN (indexed_adjacent (mem_range.mp hi))]
      _ = _ := by rw [←mul_sum]; unfold fareyGapCount; rw [hg,mul_one]
  rw [fareyScaledGapMean,hs]
  simp only [Rat.cast_pow,Rat.cast_natCast]

/-- All normalized lengths lie between the stated exact extrema, both attained
at actual indices of the list.
Math Workspace anchor: h-467aa71fb98c02bd -/
theorem farey_scaled_gap_extrema {N : ℕ} (hN : 2 ≤ N) :
    (∀ i < fareyGapCount N,
      (N : ℚ)/((N-1 : ℕ) : ℚ) ≤ fareyScaledGap N i ∧
      fareyScaledGap N i ≤ N) ∧
    (∃ i < fareyGapCount N, fareyScaledGap N i = (N : ℚ)/((N-1 : ℕ) : ℚ)) ∧
    (∃ i < fareyGapCount N, fareyScaledGap N i = N) := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hd : ((N-1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show N-1 ≠ 0 by omega)
  have hc : (N : ℚ)^2 * (1/((N : ℚ)*((N-1 : ℕ) : ℚ))) =
      (N : ℚ)/((N-1 : ℕ) : ℚ) := by field_simp
  have hc' : (N : ℚ)^2 * (1/(N : ℚ)) = (N : ℚ) := by field_simp
  refine ⟨fun i hi => ?_,?_,?_⟩
  · obtain ⟨hlo,hup,_,_⟩ := farey_gap_extremal_lengths hN (indexed_adjacent hi)
    unfold fareyScaledGap
    constructor
    · calc
        _ = (N : ℚ)^2 * (1/((N : ℚ)*((N-1 : ℕ) : ℚ))) := hc.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo (sq_nonneg _)
    · calc
        _ ≤ (N : ℚ)^2 * (1/(N : ℚ)) := mul_le_mul_of_nonneg_left hup (sq_nonneg _)
        _ = _ := hc' 
  · obtain ⟨x,y,ha,_,_,he⟩ := (farey_extreme_pairs_attained hN).2 (N-1) N (Or.inl ⟨rfl,rfl⟩)
    obtain ⟨i,hi,hx,hy⟩ := actual_gap_has_index ha
    exact ⟨i,hi,by rw [fareyScaledGap,hx,hy,he,hc]⟩
  · obtain ⟨x,y,ha,_,_,he⟩ := (farey_extreme_pairs_attained hN).1 1 N (Or.inl ⟨rfl,rfl⟩)
    obtain ⟨i,hi,hx,hy⟩ := actual_gap_has_index ha
    exact ⟨i,hi,by rw [fareyScaledGap,hx,hy,he,hc']⟩

private theorem list_endpoints {N : ℕ} (hN : 2 ≤ N) :
    fareyValueAt N 0 = 0 ∧ fareyValueAt N (fareyGapCount N) = 1 := by
  have hp : 0 < (fareySequence N).length := by rw [fareySequence_length (by omega)]; omega
  have hlast : fareyGapCount N < (fareySequence N).length := by unfold fareyGapCount; omega
  constructor
  · refine le_antisymm ?_ (mem_fareyFractions.mp (fareyValueAt_mem hp)).1
    rw [fareyValueAt_eq hp]
    have hh : 0 < (fareyFractions N).sort.length := hp
    have hmin : (fareyFractions N).sort[0]'hh ≤ 0 := by
      rw [sorted_zero_eq_min']
      exact min'_le _ _ (mem_fareyFractions.mpr ⟨le_rfl,zero_le_one,by simpa using (show 1≤N by omega)⟩)
    exact hmin
  · refine le_antisymm (mem_fareyFractions.mp (fareyValueAt_mem hlast)).2.1 ?_
    rw [fareyValueAt_eq hlast]
    have hh : (fareyFractions N).sort.length - 1 < (fareyFractions N).sort.length := hlast
    have hmax : 1 ≤ (fareyFractions N).sort[(fareyFractions N).sort.length - 1]'hh := by
      rw [sorted_last_eq_max']
      exact le_max' _ _ (mem_fareyFractions.mpr ⟨zero_le_one,le_rfl,by simpa using (show 1≤N by omega)⟩)
    exact hmax

/-- The maximum occurs exactly at the first and last actual interval.
Math Workspace anchor: h-467aa71fb98c02bd -/
theorem farey_scaled_gap_max_indices {N i : ℕ} (hN : 2 ≤ N) (hi : i < fareyGapCount N) :
    fareyScaledGap N i = (N : ℚ) ↔ i=0 ∨ i+1=fareyGapCount N := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hc : (N : ℚ)^2 * (1/(N : ℚ)) = (N : ℚ) := by field_simp
  have hh : fareyScaledGap N i = (N : ℚ) ↔
      fareyValueAt N (i+1)-fareyValueAt N i = 1/(N : ℚ) := by
    constructor
    · intro he
      unfold fareyScaledGap at he
      exact mul_left_cancel₀ (pow_ne_zero _ hn) (he.trans hc.symm)
    · intro he
      rw [fareyScaledGap,he,hc]
  rw [hh,farey_maximum_gap_at_ends hN (indexed_adjacent hi)]
  obtain ⟨hzero,hone⟩ := list_endpoints hN
  have hp : 0 < (fareySequence N).length := by unfold fareyGapCount at hi; omega
  have hi' : i < (fareySequence N).length := by unfold fareyGapCount at hi; omega
  have hn' : i+1 < (fareySequence N).length := by unfold fareyGapCount at hi; omega
  have hL : fareyGapCount N < (fareySequence N).length := by unfold fareyGapCount; omega
  have hs : (fareySequence N).SortedLT := (fareyFractions N).sortedLT_sort
  constructor
  · rintro (he|he)
    · left
      by_contra hne
      have ht : fareyValueAt N 0 < fareyValueAt N i := by
        rw [fareyValueAt_eq hp,fareyValueAt_eq hi',hs.getElem_lt_getElem_iff]
        omega
      rw [hzero,he] at ht
      exact (lt_irrefl _) ht
    · right
      by_contra hne
      have ht : fareyValueAt N (i+1) < fareyValueAt N (fareyGapCount N) := by
        rw [fareyValueAt_eq hn',fareyValueAt_eq hL,hs.getElem_lt_getElem_iff]
        omega
      rw [he,hone] at ht
      exact (lt_irrefl _) ht
  · rintro (rfl|he)
    · exact Or.inl hzero
    · exact Or.inr (by rw [he]; exact hone)

/-- There are exactly two maximizing gaps, and their uniform probability
and total contribution to the mean are the stated expressions.
Math Workspace anchor: h-467aa71fb98c02bd -/
theorem farey_scaled_gap_max_count {N : ℕ} (hN : 2 ≤ N) :
    let S := (range (fareyGapCount N)).filter (fun i => fareyScaledGap N i = (N : ℚ))
    S.card=2 ∧ (S.card : ℝ)/fareyGapCount N=2/fareyGapCount N ∧
    ((∑ i ∈ S, fareyScaledGap N i : ℚ) : ℝ)/fareyGapCount N =
      2*(N : ℝ)/fareyGapCount N := by
  dsimp only
  let S := (range (fareyGapCount N)).filter (fun i => fareyScaledGap N i = (N : ℚ))
  have hL : 2 ≤ fareyGapCount N := count_ge_two hN
  have heS : S = {0,fareyGapCount N-1} := by
    ext i
    simp only [S,mem_filter,mem_range,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hi,he⟩
      have h := (farey_scaled_gap_max_indices hN hi).mp he
      omega
    · intro he
      have hi : i < fareyGapCount N := by omega
      exact ⟨hi,(farey_scaled_gap_max_indices hN hi).mpr (by omega)⟩
  have hcard : S.card=2 := by rw [heS,card_insert_of_notMem] <;> simp; omega
  have hsum : (∑ i ∈ S, fareyScaledGap N i) = 2*(N : ℚ) := by
    calc
      _ = ∑ _i ∈ S, (N : ℚ) := sum_congr rfl (fun i hi => (mem_filter.mp hi).2)
      _ = _ := by rw [sum_const,hcard]; norm_num
  refine ⟨hcard,by rw [hcard]; norm_num,?_⟩
  rw [hsum]
  simp only [Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]

/-- Exact quadratic asymptotic of the number of actual gaps.
Math Workspace anchor: h-467aa71fb98c02bd -/
theorem farey_gap_count_limit :
    Tendsto (fun N : ℕ => (fareyGapCount N : ℝ)/(N : ℝ)^2) atTop (𝓝 (3/Real.pi^2)) := by
  have h := count_div_square_tendsto totientPrefix (3/Real.pi^2) 4 (by
    intro N hn
    have hlog := half_le_log_twice hn
    have hH := harmonic_le_two_log_twice hn
    refine (totientPrefix_error hn).trans ?_
    nlinarith [mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
      (show 0 ≤ 4*Real.log (2*(N : ℝ))-((harmonic N : ℝ)+1) by linarith)])
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
  rw [count_eq_prefix (by omega)]

/-- The mean tends to π²/3; the two extreme gaps' probability and their
contribution to the mean tend to zero, despite their linear scaled length.
Math Workspace anchor: h-467aa71fb98c02bd -/
theorem farey_scaled_gap_mean_limits :
    Tendsto fareyScaledGapMean atTop (𝓝 (Real.pi^2/3)) ∧
    Tendsto (fun N : ℕ => (2 : ℝ)/fareyGapCount N) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => 2*(N : ℝ)/fareyGapCount N) atTop (𝓝 0) := by
  have hc : (3/Real.pi^2 : ℝ) ≠ 0 := by positivity
  have h := farey_gap_count_limit
  have ht : Tendsto (fun N : ℕ => (1 : ℝ)/((fareyGapCount N : ℝ)/(N : ℝ)^2)) atTop
      (𝓝 (Real.pi^2/3)) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).div h hc
    change Tendsto (fun N : ℕ => (1 : ℝ) / ((fareyGapCount N : ℝ)/(N : ℝ)^2)) atTop (𝓝 ((1 : ℝ)/(3/Real.pi^2))) at hh
    simpa only [one_div_div] using hh
  have hmean : Tendsto fareyScaledGapMean atTop (𝓝 (Real.pi^2/3)) := by
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
    rw [farey_scaled_gap_mean (by omega),one_div_div]
  have hinv := tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ)
  have h1 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have h2 := hinv.mul h1
  have hp : Tendsto (fun N : ℕ => ((2 : ℝ)/(N : ℝ)^2) /
      ((fareyGapCount N : ℝ)/(N : ℝ)^2)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun N : ℕ => (2 : ℝ)/(N : ℝ)^2) atTop (𝓝 0) := by
      simpa only [zero_mul,div_mul_div_comm,mul_one,pow_two] using h2
    simpa only [zero_div] using hnum.div h hc
  have hcon : Tendsto (fun N : ℕ => ((2 : ℝ)/N) /
      ((fareyGapCount N : ℝ)/(N : ℝ)^2)) atTop (𝓝 0) := by
    simpa only [zero_div] using hinv.div h hc
  refine ⟨hmean,hp.congr' ?_,hcon.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hn
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    exact div_div_div_cancel_right₀ (pow_ne_zero _ hN) _ _
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hn
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hL : (fareyGapCount N : ℝ) ≠ 0 := by exact_mod_cast (show fareyGapCount N ≠ 0 by have := count_ge_two hn; omega)
    field_simp

end MathLibrary.ClassicalNumberTheory
