import MathLibrary.AnalyticCombinatorics.ForestRemainderMoments
import MathLibrary.AnalyticCombinatorics.RootedTreeProbability

namespace MathLibrary.AnalyticCombinatorics

open Finset Filter Asymptotics MeasureTheory
open scoped Topology BigOperators ENNReal NNReal

noncomputable section

/-- The critical limiting forest mass is the actual PMF's real atom. Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimitPMF_asymptotic :
    (fun n => (forestRemainderLimitPMF n).toReal) ~[atTop]
      (fun n : ℕ => (1/Real.sqrt (2*Real.pi))*(n:ℝ)^(-5/2:ℝ)) := by
  have h := (IsEquivalent.refl (u:=fun _ : ℕ => Real.exp (-1/2))).mul forestCriticalMass_asymptotic
  have hc : Real.exp (-1/2)*Real.exp (1/2)=1 := by rw [←Real.exp_add]; norm_num
  have hl : (fun _ : ℕ => Real.exp (-1/2))*forestCriticalMass =ᶠ[atTop]
      (fun n => (forestRemainderLimitPMF n).toReal) := by
    filter_upwards with n
    rw [forestRemainderLimitPMF_real,forestRemainderLimitMass]
    rfl
  apply (h.congr_left hl).congr_right
  filter_upwards with n
  change Real.exp (-1/2)*(Real.exp (1/2)*(1/Real.sqrt (2*Real.pi))*(n:ℝ)^(-5/2:ℝ))=_
  rw [←mul_assoc,←mul_assoc,hc,one_mul]

/-- Actual real tail, indexed at the lower included integer. Math Workspace anchor: h-3348088d79d51ed9 -/
def forestRemainderLimitTail (m : ℕ) : ℝ :=
  ∑' j : ℕ,(forestRemainderLimitPMF (m+j)).toReal

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimitTail_nonneg (m : ℕ) : 0≤forestRemainderLimitTail m :=
  tsum_nonneg (fun _ => ENNReal.toReal_nonneg)

/-- Tail of the genuine limiting PMF in extended nonnegative reals. Math Workspace anchor: h-3348088d79d51ed9 -/
def forestRemainderLimitTailENNReal (m : ℕ) : ENNReal :=
  ∑' k : ℕ,if m≤k then forestRemainderLimitPMF k else 0

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimitTailENNReal_actual (m : ℕ) :
    forestRemainderLimitTailENNReal m=forestRemainderLimitPMF.toMeasure {k : ℕ | m≤k} := by
  rw [PMF.toMeasure_apply_eq_tsum]
  unfold forestRemainderLimitTailENNReal
  apply tsum_congr
  intro k
  by_cases h : m≤k <;> simp [h]

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimitTailENNReal_ofReal (m : ℕ) :
    forestRemainderLimitTailENNReal m=ENNReal.ofReal (forestRemainderLimitTail m) := by
  have hsup : Function.support (fun k : ℕ => if m≤k then forestRemainderLimitPMF k else 0) ⊆
      {k | m≤k} := by
    intro k hk
    by_contra hn
    apply hk
    simp [show ¬m≤k from hn]
  have ht : forestRemainderLimitTailENNReal m=∑' k : {k : ℕ // m≤k},forestRemainderLimitPMF k.val := by
    unfold forestRemainderLimitTailENNReal
    rw [←tsum_subtype_eq_of_support_subset hsup]
    apply tsum_congr
    intro k
    change (if m≤k.val then forestRemainderLimitPMF k.val else 0)=_
    exact if_pos k.property
  rw [ht,←(treeTailIndexEquiv m).tsum_eq (fun k => forestRemainderLimitPMF k.val)]
  change (∑' j : ℕ,forestRemainderLimitPMF (m+j)) = _
  have hs := (summable_nat_add_iff m).2 (forestPMF_real_hasSum forestRemainderLimitPMF).summable
  have hsm : Summable (fun j : ℕ => (forestRemainderLimitPMF (m+j)).toReal) := by
    simpa only [Nat.add_comm m] using hs
  rw [forestRemainderLimitTail,ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsm]
  apply tsum_congr
  intro j
  rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimitTailENNReal_toReal (m : ℕ) :
    (forestRemainderLimitTailENNReal m).toReal=forestRemainderLimitTail m := by
  rw [forestRemainderLimitTailENNReal_ofReal,ENNReal.toReal_ofReal (forestRemainderLimitTail_nonneg m)]

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimitTail_actual (m : ℕ) :
    forestRemainderLimitTail m=(forestRemainderLimitPMF.toMeasure {k : ℕ | m≤k}).toReal := by
  rw [←forestRemainderLimitTailENNReal_actual,forestRemainderLimitTailENNReal_toReal]

/-- Asymptotic equivalence of the actual forest tail and the comparison power tail.
This uses an arbitrary epsilon bound on the actual atom errors, not an unjustified summation of o terms. Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimitTail_equiv_power :
    forestRemainderLimitTail ~[atTop] (fun m => treeLeading*treePowerTail (-5/2) m) := by
  let e : ℕ → ℝ := fun n => (forestRemainderLimitPMF n).toReal-treeLeading*(n:ℝ)^(-5/2:ℝ)
  have he : Summable e := (forestPMF_real_hasSum forestRemainderLimitPMF).summable.sub
    ((Real.summable_nat_rpow.mpr (by norm_num : (-5/2:ℝ)< -1)).mul_left _)
  have hsmall : e =o[atTop] (fun n : ℕ => treeLeading*(n:ℝ)^(-5/2:ℝ)) :=
    forestRemainderLimitPMF_asymptotic.isLittleO
  apply IsLittleO.isEquivalent
  apply isLittleO_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((isLittleO_iff.mp hsmall) hε)
  filter_upwards [eventually_ge_atTop N] with m hm
  have hes : Summable (fun j : ℕ=>e (m+j)) := by
    simpa only [Nat.add_comm m] using (summable_nat_add_iff m).2 he
  have hps : Summable (fun j : ℕ=>(forestRemainderLimitPMF (m+j)).toReal) := by
    simpa only [Nat.add_comm m] using (summable_nat_add_iff m).2
      (forestPMF_real_hasSum forestRemainderLimitPMF).summable
  have hrs := (treePowerTail_summable (beta:=(-5/2)) (by norm_num) m).mul_left treeLeading
  have heq : forestRemainderLimitTail m-treeLeading*treePowerTail (-5/2) m = ∑' j : ℕ,e (m+j) := by
    unfold e forestRemainderLimitTail treePowerTail
    rw [hps.tsum_sub hrs,tsum_mul_left]
  have htail : 0≤treeLeading*treePowerTail (-5/2) m := by
    unfold treePowerTail
    exact mul_nonneg treeLeading_pos.le (tsum_nonneg (fun _ => by positivity))
  change ‖forestRemainderLimitTail m-treeLeading*treePowerTail (-5/2) m‖ ≤
    ε*‖treeLeading*treePowerTail (-5/2) m‖
  rw [heq,Real.norm_eq_abs (treeLeading*treePowerTail (-5/2) m),abs_of_nonneg htail]
  calc
    ‖∑' j : ℕ,e (m+j)‖ ≤ ∑' j : ℕ,‖e (m+j)‖ := norm_tsum_le_tsum_norm hes.norm
    _ ≤ ∑' j : ℕ,ε*(treeLeading*((m+j:ℕ):ℝ)^(-5/2:ℝ)) := by
      apply Summable.tsum_le_tsum _ hes.norm (hrs.mul_left ε)
      intro j
      have hh := hN (m+j) (hm.trans (Nat.le_add_right _ _))
      simpa only [Real.norm_eq_abs (treeLeading*((m+j:ℕ):ℝ)^(-5/2:ℝ)),
        abs_of_nonneg (mul_nonneg treeLeading_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))] using hh
    _ = _ := by rw [tsum_mul_left,tsum_mul_left,treePowerTail]

/-- Integral-comparison error for the exponent -5/2. Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestTail_power_error :
    (fun m : ℕ => treePowerTail (-5/2) m-(2/3:ℝ)*(m:ℝ)^(-3/2:ℝ))
      =O[atTop] (fun m : ℕ => (m:ℝ)^(-5/2:ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with m hm
  obtain ⟨hl,hu⟩ := treePowerTail_integral_bounds (beta:=(-5/2)) (by norm_num) hm
  norm_num at hl hu
  have h0 : 0≤treePowerTail (-5/2) m-(2/3:ℝ)*(m:ℝ)^(-3/2:ℝ) := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg h0,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),one_mul]
  linarith

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestTail_power_asymptotic :
    treePowerTail (-5/2) ~[atTop] (fun m : ℕ => (2/3:ℝ)*(m:ℝ)^(-3/2:ℝ)) := by
  apply IsLittleO.isEquivalent
  exact (forestTail_power_error.trans_isLittleO
    (treePower_littleO (by norm_num : (-5/2:ℝ)< -3/2))).const_mul_right (by norm_num : (2/3:ℝ)≠0)

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
def forestRemainderTailLeading : ℝ := 2/(3*Real.sqrt (2*Real.pi))

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderTailLeading_pos : 0<forestRemainderTailLeading := by
  unfold forestRemainderTailLeading
  positivity

/-- The exact requested leading tail constant for the genuine limit distribution. Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimitTail_asymptotic :
    forestRemainderLimitTail ~[atTop] (fun m : ℕ => forestRemainderTailLeading*(m:ℝ)^(-3/2:ℝ)) := by
  apply forestRemainderLimitTail_equiv_power.trans
  have h := (IsEquivalent.refl (u:=fun _ : ℕ => treeLeading)).mul forestTail_power_asymptotic
  apply h.congr_right
  filter_upwards with m
  change treeLeading*((2/3:ℝ)*(m:ℝ)^(-3/2:ℝ))=_
  rw [←mul_assoc]
  congr 1
  unfold treeLeading forestRemainderTailLeading
  ring

/-- The discrete layer-cake formula for genuine probability mass and arbitrary nonnegative increments. Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimit_layerCake (w : ℕ → ENNReal) :
    (∑' k : ℕ,(∑ j∈range k,w j)*forestRemainderLimitPMF k) =
      ∑' j : ℕ,w j*forestRemainderLimitTailENNReal (j+1) := by
  calc
    _ = ∑' k : ℕ,∑' j : ℕ,if j<k then w j*forestRemainderLimitPMF k else 0 := by
      apply tsum_congr
      intro k
      rw [tsum_eq_sum (s:=range k) (by intro j hj; simp at hj; simp [hj]),Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      simp [mem_range.mp hj]
    _ = ∑' j : ℕ,∑' k : ℕ,if j<k then w j*forestRemainderLimitPMF k else 0 := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro j
      rw [forestRemainderLimitTailENNReal,←ENNReal.tsum_mul_left]
      apply tsum_congr
      intro k
      by_cases h : j<k
      · simp [h,Nat.succ_le_iff.mpr h]
      · simp [h,show ¬j+1≤k by omega]

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimit_first_tail_identity :
    (∑' k : ℕ,(k:ENNReal)*forestRemainderLimitPMF k)=
      ∑' j : ℕ,forestRemainderLimitTailENNReal (j+1) := by
  simpa using forestRemainderLimit_layerCake (fun _ => 1)

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimit_odd_sum (k : ℕ) :
    (∑ j∈range k,((2*j+1:ℕ):ENNReal))=(k:ENNReal)^2 := by
  have h : (∑ j∈range k,(2*j+1))=k^2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  exact_mod_cast h

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimit_second_tail_identity :
    (∑' k : ℕ,(k:ENNReal)^2*forestRemainderLimitPMF k)=
      ∑' j : ℕ,((2*j+1:ℕ):ENNReal)*forestRemainderLimitTailENNReal (j+1) := by
  simpa only [forestRemainderLimit_odd_sum] using
    forestRemainderLimit_layerCake (fun j => ((2*j+1:ℕ):ENNReal))

/-- Consequence of the *tail* asymptotic: the complete tail series is summable. Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimitTail_summable : Summable forestRemainderLimitTail :=
  forestRemainderLimitTail_asymptotic.summable_iff_nat.mpr
    ((Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ)< -1)).mul_left _)

/-- First moment is finite independently from the mean calculation in Proposition 15.3. Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimit_first_finite :
    (∑' k : ℕ,(k:ENNReal)*forestRemainderLimitPMF k)<⊤ := by
  rw [forestRemainderLimit_first_tail_identity]
  simp_rw [forestRemainderLimitTailENNReal_ofReal]
  exact ((summable_nat_add_iff 1).2 forestRemainderLimitTail_summable).tsum_ofReal_lt_top

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimitWeightedTail_asymptotic :
    (fun m : ℕ => (m:ℝ)*forestRemainderLimitTail m) ~[atTop]
      (fun m : ℕ => forestRemainderTailLeading*(m:ℝ)^(-1/2:ℝ)) := by
  have h := (IsEquivalent.refl (u:=fun m : ℕ => (m:ℝ))).mul forestRemainderLimitTail_asymptotic
  apply h.congr_right
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  change (m:ℝ)*(forestRemainderTailLeading*(m:ℝ)^(-3/2:ℝ))=_
  rw [mul_left_comm]
  congr 1
  nth_rw 1 [←Real.rpow_one (m:ℝ)]
  rw [←Real.rpow_add (by exact_mod_cast hm)]
  norm_num

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimitWeightedTail_not_summable :
    ¬Summable (fun m : ℕ => (m:ℝ)*forestRemainderLimitTail m) := by
  intro h
  have h' := forestRemainderLimitWeightedTail_asymptotic.summable_iff_nat.mp h
  rw [summable_mul_left_iff forestRemainderTailLeading_pos.ne',Real.summable_nat_rpow] at h'
  norm_num at h'

/-- The weighted tail series for the second moment truly has infinite mass. Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimit_second_infinite :
    (∑' k : ℕ,(k:ENNReal)^2*forestRemainderLimitPMF k)=⊤ := by
  rw [forestRemainderLimit_second_tail_identity]
  by_contra h
  have hsum := ENNReal.summable_toReal h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,forestRemainderLimitTailENNReal_toReal] at hsum
  have hs : Summable (fun j : ℕ => ((j+1:ℕ):ℝ)*forestRemainderLimitTail (j+1)) :=
    hsum.of_nonneg_of_le (fun j => mul_nonneg (Nat.cast_nonneg _) (forestRemainderLimitTail_nonneg _))
      (fun j => mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+1≤2*j+1 by omega))
        (forestRemainderLimitTail_nonneg _))
  exact forestRemainderLimitWeightedTail_not_summable
    ((summable_nat_add_iff (f:=fun m : ℕ => (m:ℝ)*forestRemainderLimitTail m) 1).mp hs)

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimit_true_first_finite :
    (∫⁻ k : ℕ,(k:ENNReal) ∂forestRemainderLimitPMF.toMeasure)<⊤ := by
  rw [lintegral_countable']
  simp_rw [fun k : ℕ => PMF.toMeasure_apply_singleton forestRemainderLimitPMF k (MeasurableSet.singleton _)]
  exact forestRemainderLimit_first_finite

/-- Math Workspace anchor: h-3348088d79d51ed9 -/
theorem forestRemainderLimit_true_second_infinite :
    (∫⁻ k : ℕ,(k:ENNReal)^2 ∂forestRemainderLimitPMF.toMeasure)=⊤ := by
  rw [lintegral_countable']
  simp_rw [fun k : ℕ => PMF.toMeasure_apply_singleton forestRemainderLimitPMF k (MeasurableSet.singleton _)]
  exact forestRemainderLimit_second_infinite

end
end MathLibrary.AnalyticCombinatorics
