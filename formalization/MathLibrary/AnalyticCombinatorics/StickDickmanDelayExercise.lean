import MathLibrary.AnalyticCombinatorics.StickLongestDickmanBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace MathLibrary.AnalyticCombinatorics
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal Classical
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable (U : ℕ→Ω→ℝ)

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-b9d07481178da54b -/
theorem stickDickman_initial (v : ℝ) (hv : v≤1) :
    stickDickman U (μ:=μ) v=1 := by simp [stickDickman,hv]

/-- The actual sliding identity also holds at its junction v=1, as
required for matching the initial constant continuously. Math Workspace anchor: h-b9d07481178da54b -/
theorem stickDickman_sliding_closed (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (v : ℝ) (hv : 1≤v) :
    v*stickDickman U (μ:=μ) v=∫ w in v-1..v,stickDickman U (μ:=μ) w := by
  rcases hv.eq_or_lt with hv'|hv'
  · subst v
    rw [stickDickman_initial U 1 le_rfl]
    norm_num
    have h : (∫ w in (0:ℝ)..1,stickDickman U (μ:=μ) w)=∫ _w in (0:ℝ)..1,(1:ℝ) := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [uIcc_of_le zero_le_one] at hw
      exact stickDickman_initial U w hw.2
    rw [h]
    simp
  · exact stickDickman_sliding U hU hLaw hInd v hv'

/-- A genuine primitive of the particular reciprocal stick CDF. Math Workspace anchor: h-b9d07481178da54b -/
def stickDickmanPrimitive (v : ℝ) : ℝ :=
  ∫ w in (0:ℝ)..v,stickDickman U (μ:=μ) w

/-- Math Workspace anchor: h-b9d07481178da54b -/
theorem stickDickmanPrimitive_continuous : Continuous (stickDickmanPrimitive U (μ:=μ)) :=
  intervalIntegral.continuous_primitive (fun _ _=>(stickDickman_antitone U (μ:=μ)).intervalIntegrable) 0

/-- Math Workspace anchor: h-b9d07481178da54b -/
theorem stickDickman_primitive_difference (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (v : ℝ) (hv : 1≤v) :
    stickDickmanPrimitive U (μ:=μ) v-stickDickmanPrimitive U (μ:=μ) (v-1)
      =v*stickDickman U (μ:=μ) v := by
  unfold stickDickmanPrimitive
  rw [intervalIntegral.integral_interval_sub_left
    (stickDickman_antitone U (μ:=μ)).intervalIntegrable
    (stickDickman_antitone U (μ:=μ)).intervalIntegrable]
  exact (stickDickman_sliding_closed U hU hLaw hInd v hv).symm

/-- Math Workspace anchor: h-b9d07481178da54b -/
theorem stickDickman_primitive_quotient (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (v : ℝ) (hv : 1≤v) :
    stickDickman U (μ:=μ) v=(stickDickmanPrimitive U (μ:=μ) v-
      stickDickmanPrimitive U (μ:=μ) (v-1))/v := by
  rw [stickDickman_primitive_difference U hU hLaw hInd v hv]
  field_simp [show v≠0 by linarith]

/-- Actual continuity at every point, including v=1. This derives from
the primitive of the actual probability and the closed sliding identity,
not an independently postulated solution of the delay equation. Math Workspace anchor: h-b9d07481178da54b -/
theorem stickDickman_continuous (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) :
    Continuous (stickDickman U (μ:=μ)) := by
  have hL : ContinuousOn (stickDickman U (μ:=μ)) (Iic 1) :=
    continuousOn_const.congr (fun v hv=>stickDickman_initial U v hv)
  have hA := stickDickmanPrimitive_continuous U (μ:=μ)
  have hB : Continuous (fun v=>stickDickmanPrimitive U (μ:=μ) (v-1)) :=
    hA.comp (continuous_id.sub continuous_const)
  have hR : ContinuousOn (stickDickman U (μ:=μ)) (Ici 1) := by
    apply ((hA.sub hB).continuousOn.div continuousOn_id
      (fun v hv=>show v≠0 by have h : 1≤v:=hv; linarith)).congr
    intro v hv
    exact stickDickman_primitive_quotient U hU hLaw hInd v hv
  rw [←continuousOn_univ,←Iic_union_Ici (a:=(1:ℝ))]
  exact hL.union_of_isClosed hR isClosed_Iic isClosed_Ici

/-- Math Workspace anchor: h-b9d07481178da54b -/
theorem stickDickmanPrimitive_hasDerivAt (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (v : ℝ) :
    HasDerivAt (stickDickmanPrimitive U (μ:=μ)) (stickDickman U (μ:=μ) v) v :=
  intervalIntegral.integral_hasDerivAt_right
    (stickDickman_antitone U (μ:=μ)).intervalIntegrable
    (stickDickman_continuous U hU hLaw hInd).measurable.stronglyMeasurable.stronglyMeasurableAtFilter
    (stickDickman_continuous U hU hLaw hInd).continuousAt

/-- Genuine derivative of the actual reciprocal stick CDF, for all
real v>1, exactly the source's delay equation. Math Workspace anchor: h-b9d07481178da54b -/
theorem stickDickman_hasDerivAt (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (v : ℝ) (hv : 1<v) :
    HasDerivAt (stickDickman U (μ:=μ)) (-stickDickman U (μ:=μ) (v-1)/v) v := by
  have hv0 : v≠0 := by linarith
  have hA := stickDickmanPrimitive_hasDerivAt U hU hLaw hInd v
  have hB : HasDerivAt (fun t=>stickDickmanPrimitive U (μ:=μ) (t-1))
      (stickDickman U (μ:=μ) (v-1)) v := by
    simpa only [Function.comp_def,mul_one] using
      (stickDickmanPrimitive_hasDerivAt U hU hLaw hInd (v-1)).comp v
        ((hasDerivAt_id v).sub_const 1)
  have hd := (hA.sub hB).fun_div (hasDerivAt_id v) hv0
  have hval : ((stickDickman U (μ:=μ) v-stickDickman U (μ:=μ) (v-1))*v-
      (stickDickmanPrimitive U (μ:=μ) v-stickDickmanPrimitive U (μ:=μ) (v-1))*1)/v^2
      = -stickDickman U (μ:=μ) (v-1)/v := by
    rw [stickDickman_primitive_difference U hU hLaw hInd v hv.le]
    field_simp [hv0]
    ring
  change HasDerivAt (fun y=>(stickDickmanPrimitive U (μ:=μ) y-stickDickmanPrimitive U (μ:=μ) (y-1))/y)
    (((stickDickman U (μ:=μ) v-stickDickman U (μ:=μ) (v-1))*v-
      (stickDickmanPrimitive U (μ:=μ) v-stickDickmanPrimitive U (μ:=μ) (v-1))*1)/v^2) v at hd
  rw [hval] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hv] with t ht
  exact stickDickman_primitive_quotient U hU hLaw hInd t ht.le

/-- Math Workspace anchor: h-b9d07481178da54b -/
theorem stickDickman_delay_equation (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (v : ℝ) (hv : 1<v) :
    v*deriv (stickDickman U (μ:=μ)) v= -stickDickman U (μ:=μ) (v-1) := by
  rw [(stickDickman_hasDerivAt U hU hLaw hInd v hv).deriv]
  field_simp [show v≠0 by linarith]

/-- Integrate a genuine preceding segment to advance to any subsequent
unit interval, retaining all endpoint values. Math Workspace anchor: h-b9d07481178da54b -/
theorem stickDickman_step_integral (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (a b : ℝ) (ha : 1≤a) (hab : a≤b) :
    stickDickman U (μ:=μ) b=stickDickman U (μ:=μ) a-
      ∫ v in a..b,stickDickman U (μ:=μ) (v-1)/v := by
  have hc := stickDickman_continuous U hU hLaw hInd
  have hi : ContinuousOn (fun v=>stickDickman U (μ:=μ) (v-1)/v) (Icc a b) :=
    (hc.comp (continuous_id.sub continuous_const)).continuousOn.div continuousOn_id
      (fun v hv=>show v≠0 by have h : a≤v:=hv.1; linarith)
  have hder (v : ℝ) (hv : v∈Ioo a b) : HasDerivAt (stickDickman U (μ:=μ))
      (-(stickDickman U (μ:=μ) (v-1)/v)) v := by
    have hv' : 1<v := ha.trans_lt hv.1
    simpa only [neg_div] using stickDickman_hasDerivAt U hU hLaw hInd v hv'
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc.continuousOn
      hder (hi.neg.intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_neg] at hInt
  linarith

/-- The first nonconstant interval is exactly 1-log v. Math Workspace anchor: h-b9d07481178da54b -/
theorem stickDickman_one_two (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (v : ℝ) (hv : v∈Icc (1:ℝ) 2) :
    stickDickman U (μ:=μ) v=1-Real.log v := by
  rw [stickDickman_step_integral U hU hLaw hInd 1 v le_rfl hv.1,
    stickDickman_initial U 1 le_rfl]
  have he : (∫ t in (1:ℝ)..v,stickDickman U (μ:=μ) (t-1)/t)=
      ∫ t in (1:ℝ)..v,(1:ℝ)/t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hv.1] at ht
    change stickDickman U (μ:=μ) (t-1)/t=1/t
    rw [stickDickman_initial U (t-1) (by linarith [ht.2,hv.2])]
  rw [he]
  have hcont : ContinuousOn (fun t : ℝ=>(1:ℝ)/t) (Icc 1 v) :=
    continuousOn_const.div continuousOn_id (fun t ht=>show t≠0 by linarith [ht.1])
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1
      (Real.continuousOn_log.mono (fun t ht=>show t∈{0}ᶜ from by
        simp; linarith [ht.1]))
      (fun t ht=>by simpa only [one_div] using Real.hasDerivAt_log (show t≠0 by linarith [ht.1]))
      (hcont.intervalIntegrable_of_Icc hv.1)
  rw [h,Real.log_one,sub_zero]

/-- The full original exercise: real explicit integral representation
on the next segment [2,3], using only ordinary logarithm and integration. Math Workspace anchor: h-b9d07481178da54b -/
theorem stickDickman_two_three (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (v : ℝ) (hv : v∈Icc (2:ℝ) 3) :
    stickDickman U (μ:=μ) v=1-Real.log v+∫ t in (2:ℝ)..v,Real.log (t-1)/t := by
  have hρ := stickDickman_one_two U hU hLaw hInd 2 ⟨by norm_num,le_rfl⟩
  rw [stickDickman_step_integral U hU hLaw hInd 2 v (by norm_num) hv.1,hρ]
  have he : (∫ t in (2:ℝ)..v,stickDickman U (μ:=μ) (t-1)/t)=
      ∫ t in (2:ℝ)..v,((1:ℝ)/t-Real.log (t-1)/t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hv.1] at ht
    change stickDickman U (μ:=μ) (t-1)/t=1/t-Real.log (t-1)/t
    rw [stickDickman_one_two U hU hLaw hInd (t-1) ⟨by linarith [ht.1],by linarith [ht.2,hv.2]⟩,
      sub_div]
  have ha : ContinuousOn (fun t : ℝ=>(1:ℝ)/t) (uIcc 2 v) := by
    rw [uIcc_of_le hv.1]
    exact continuousOn_const.div continuousOn_id (fun t ht=>show t≠0 by linarith [ht.1])
  have hb : ContinuousOn (fun t : ℝ=>Real.log (t-1)/t) (uIcc 2 v) := by
    rw [uIcc_of_le hv.1]
    have hl : ContinuousOn (fun t : ℝ=>Real.log (t-1)) (Icc 2 v) :=
      Real.continuousOn_log.comp (continuous_id.sub continuous_const).continuousOn
        (fun t ht=>show t-1∈{0}ᶜ from by simp; linarith [ht.1])
    exact hl.div continuousOn_id (fun t ht=>show t≠0 by linarith [ht.1])
  rw [he,intervalIntegral.integral_sub ha.intervalIntegrable hb.intervalIntegrable]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.1
      (Real.continuousOn_log.mono (fun t ht=>show t∈{0}ᶜ from by
        simp; linarith [ht.1]))
      (fun t ht=>by simpa only [one_div] using Real.hasDerivAt_log (show t≠0 by linarith [ht.1]))
      ha.intervalIntegrable
  rw [h]
  ring

/-- Math Workspace anchor: h-b9d07481178da54b -/
theorem stickDickman_shared_endpoint_two (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) :
    stickDickman U (μ:=μ) 2=1-Real.log 2 ∧
      (1-Real.log 2+∫ t in (2:ℝ)..2,Real.log (t-1)/t)=1-Real.log 2 := by
  exact ⟨stickDickman_one_two U hU hLaw hInd 2 ⟨by norm_num,le_rfl⟩,by simp⟩

/-- The displayed next-segment representation differentiates to the
genuine source delay right-hand side throughout the open segment. Math Workspace anchor: h-b9d07481178da54b -/
theorem stickDickman_two_three_formula_derivative (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (v : ℝ) (hv : v∈Ioo (2:ℝ) 3) :
    HasDerivAt (fun x=>1-Real.log x+∫ t in (2:ℝ)..x,Real.log (t-1)/t)
      (-(1-Real.log (v-1))/v) v := by
  have h := stickDickman_hasDerivAt U hU hLaw hInd v (by linarith [hv.1])
  rw [stickDickman_one_two U hU hLaw hInd (v-1) ⟨by linarith [hv.1],by linarith [hv.2]⟩] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hv.1 hv.2] with t ht
  exact (stickDickman_two_three U hU hLaw hInd t ⟨ht.1.le,ht.2.le⟩).symm

end
end MathLibrary.AnalyticCombinatorics
