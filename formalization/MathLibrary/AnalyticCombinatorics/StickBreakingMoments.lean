import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed

namespace MathLibrary.AnalyticCombinatorics
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Topology ENNReal Classical
noncomputable section

/-- Actual continuous uniform law on the open unit interval. Math Workspace anchor: h-41763a289356cec2 -/
def stickUnitUniform : Measure ℝ := volume.restrict (Ioo (0:ℝ) 1)

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stickUnitUniform_power (s : ℝ) (hs : 0<s) :
    ∫ x, x^s ∂stickUnitUniform=1/(s+1) := by
  rw [stickUnitUniform,restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith : -1<s))]
  simp [Real.zero_rpow (by linarith : s+1≠0)]

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stickUnitUniform_complement_power (s : ℝ) (hs : 0<s) :
    ∫ x, (1-x)^s ∂stickUnitUniform=1/(s+1) := by
  rw [stickUnitUniform,restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le zero_le_one]
  change (∫ x in (0:ℝ)..1,(fun t:ℝ=>t^s) (1-x))=_
  rw [intervalIntegral.integral_comp_sub_left (fun t:ℝ=>t^s) 1]
  norm_num
  rw [integral_rpow (Or.inl (by linarith : -1<s))]
  simp [Real.zero_rpow (by linarith : s+1≠0)]

variable {Ω : Type*}
variable (U : ℕ→Ω→ℝ)

/-- Zero-based blocks: p_j here is the textbook's p_(j+1). Math Workspace anchor: h-41763a289356cec2 -/
def stickRemaining (j : ℕ) (ω : Ω) : ℝ :=
  ∏ i ∈ range j, (1-U i ω)

/-- Math Workspace anchor: h-41763a289356cec2 -/
def stickBlock (j : ℕ) (ω : Ω) : ℝ :=
  U j ω*stickRemaining U j ω

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stickRemaining_zero (ω : Ω) : stickRemaining U 0 ω=1 := by
  simp [stickRemaining]

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stickRemaining_succ (j : ℕ) (ω : Ω) :
    stickRemaining U (j+1) ω=stickRemaining U j ω*(1-U j ω) := by
  rw [stickRemaining,prod_range_succ,stickRemaining]

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stickBlock_telescoping (j : ℕ) (ω : Ω) :
    ∑ i ∈ range j,stickBlock U i ω=1-stickRemaining U j ω := by
  induction j with
  | zero => simp [stickRemaining_zero]
  | succ j ih =>
    rw [sum_range_succ,ih,stickRemaining_succ,stickBlock]
    ring

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stickRemaining_bounds (j : ℕ) (ω : Ω) (hu : ∀ i, U i ω∈Icc (0:ℝ) 1) :
    0≤stickRemaining U j ω ∧ stickRemaining U j ω≤1 := by
  unfold stickRemaining
  constructor
  · exact prod_nonneg fun i _=>sub_nonneg.mpr (hu i).2
  · exact prod_le_one (fun i _=>sub_nonneg.mpr (hu i).2) (fun i _=>by linarith [(hu i).1])

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stickBlock_bounds (j : ℕ) (ω : Ω) (hu : ∀ i, U i ω∈Icc (0:ℝ) 1) :
    0≤stickBlock U j ω ∧ stickBlock U j ω≤1 := by
  have hr:=stickRemaining_bounds U j ω hu
  unfold stickBlock
  exact ⟨mul_nonneg (hu j).1 hr.1,by
    simpa using mul_le_mul (hu j).2 hr.2 hr.1 (by norm_num : (0:ℝ)≤1)⟩

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stickBlock_sum_bounds (ω : Ω) (hu : ∀ i, U i ω∈Icc (0:ℝ) 1) :
    Summable (fun j=>stickBlock U j ω) ∧
      0≤(∑' j,stickBlock U j ω) ∧ (∑' j,stickBlock U j ω)≤1 := by
  have hnonneg : ∀ j,0≤stickBlock U j ω := fun j=>(stickBlock_bounds U j ω hu).1
  have hsum (j : ℕ) : ∑ i∈range j,stickBlock U i ω≤1 := by
    rw [stickBlock_telescoping]
    linarith [(stickRemaining_bounds U j ω hu).1]
  exact ⟨summable_of_sum_range_le hnonneg hsum,tsum_nonneg hnonneg,
    Real.tsum_le_of_sum_range_le hnonneg hsum⟩

variable [MeasurableSpace Ω] {μ : Measure Ω}

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stick_measurable (hU : ∀ i,Measurable (U i)) (j : ℕ) :
    Measurable (stickBlock U j) := by
  unfold stickBlock stickRemaining
  exact (hU j).mul (Finset.measurable_fun_prod _ (fun i _=>measurable_const.sub (hU i)))

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stick_ae_unit (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) :
    ∀ᵐ ω ∂μ, ∀ i, U i ω∈Icc (0:ℝ) 1 := by
  apply ae_all_iff.mpr
  intro i
  have hh : ∀ᵐ x ∂μ.map (U i), x∈Ioo (0:ℝ) 1 := by
    rw [hLaw i,stickUnitUniform]
    exact ae_restrict_mem measurableSet_Ioo
  have h := (ae_map_iff (hU i).aemeasurable measurableSet_Ioo).mp hh
  exact h.mono fun ω hω=>⟨hω.1.le,hω.2.le⟩

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stick_single_moment (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (s : ℝ) (hs : 0<s) (i : ℕ) :
    ∫ ω, (U i ω)^s ∂μ=1/(s+1) := by
  have hm : AEStronglyMeasurable (fun x:ℝ=>x^s) (μ.map (U i)) :=
    (Real.continuous_rpow_const hs.le).measurable.aestronglyMeasurable
  rw [← integral_map (hU i).aemeasurable hm,hLaw i,stickUnitUniform_power s hs]

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stick_complement_moment (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (s : ℝ) (hs : 0<s) (i : ℕ) :
    ∫ ω, (1-U i ω)^s ∂μ=1/(s+1) := by
  have hm : AEStronglyMeasurable (fun x:ℝ=>(1-x)^s) (μ.map (U i)) :=
    ((Real.continuous_rpow_const hs.le).comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable
  rw [← integral_map (hU i).aemeasurable hm,hLaw i,stickUnitUniform_complement_power s hs]

/-- The j-th factor selects U_j while all earlier factors use 1-U_i. Math Workspace anchor: h-41763a289356cec2 -/
def stickMomentFactor (s : ℝ) (j : ℕ) (i : Fin (j+1)) (x : ℝ) : ℝ :=
  if i.val=j then x^s else (1-x)^s

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stickMomentFactor_measurable (s : ℝ) (hs : 0<s) (j : ℕ) (i : Fin (j+1)) :
    Measurable (stickMomentFactor s j i) := by
  unfold stickMomentFactor
  split_ifs
  · exact (Real.continuous_rpow_const hs.le).measurable
  · exact ((Real.continuous_rpow_const hs.le).comp (continuous_const.sub continuous_id)).measurable

omit [MeasurableSpace Ω] in
/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stickBlock_power_product (s : ℝ) (j : ℕ) (ω : Ω)
    (hu : ∀ i, U i ω∈Icc (0:ℝ) 1) :
    (stickBlock U j ω)^s=∏ i:Fin (j+1),stickMomentFactor s j i (U i.val ω) := by
  unfold stickBlock
  rw [Real.mul_rpow (hu j).1 (stickRemaining_bounds U j ω hu).1,stickRemaining,
    ←Real.finset_prod_rpow (range j) (fun i=>1-U i ω)
      (fun i _=>sub_nonneg.mpr (hu i).2) s,Fin.prod_univ_castSucc]
  have he : (∏ i:Fin j,stickMomentFactor s j i.castSucc (U i.castSucc.val ω))=
      ∏ i∈range j,(1-U i ω)^s := by
    calc
      _ = ∏ i:Fin j,(1-U i.val ω)^s := by
        apply prod_congr rfl
        intro i _
        simp [stickMomentFactor,show i.val≠j by omega]
      _ = _ := Fin.prod_univ_eq_prod_range (fun i : ℕ=>(1-U i ω)^s) j
  rw [he]
  simp [stickMomentFactor,mul_comm]

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stickBlock_power_moment (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (s : ℝ) (hs : 0<s) (j : ℕ) :
    ∫ ω, (stickBlock U j ω)^s ∂μ=(1/(s+1))^(j+1) := by
  have hfin : iIndepFun (fun i : Fin (j+1)=>U i.val) μ :=
    hInd.precomp Fin.val_injective
  calc
    _ = ∫ ω,∏ i:Fin (j+1),stickMomentFactor s j i (U i.val ω) ∂μ := by
      apply integral_congr_ae
      filter_upwards [stick_ae_unit U hU hLaw] with ω hu
      exact stickBlock_power_product U s j ω hu
    _ = ∏ i:Fin (j+1),∫ ω,stickMomentFactor s j i (U i.val ω) ∂μ :=
      hfin.integral_fun_prod_comp (fun i=>(hU i.val).aemeasurable)
        (fun i=>(stickMomentFactor_measurable s hs j i).aestronglyMeasurable)
    _ = _ := by
      have hm (i : Fin (j+1)) :
          ∫ ω,stickMomentFactor s j i (U i.val ω) ∂μ=1/(s+1) := by
        by_cases hi : i.val=j
        · simpa only [stickMomentFactor,hi,if_pos] using stick_single_moment U hU hLaw s hs i.val
        · simpa only [stickMomentFactor,hi,if_neg] using stick_complement_moment U hU hLaw s hs i.val
      simp [hm]

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stickBlock_power_nonneg_ae (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (s : ℝ) (j : ℕ) :
    ∀ᵐ ω ∂μ, 0≤(stickBlock U j ω)^s := by
  filter_upwards [stick_ae_unit U hU hLaw] with ω hu
  exact Real.rpow_nonneg (stickBlock_bounds U j ω hu).1 _

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stickBlock_power_integrable [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (s : ℝ) (hs : 0<s) (j : ℕ) :
    Integrable (fun ω=>(stickBlock U j ω)^s) μ := by
  have hm : Measurable (fun ω=>(stickBlock U j ω)^s) :=
    (Real.continuous_rpow_const hs.le).measurable.comp (stick_measurable U hU j)
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards [stick_ae_unit U hU hLaw] with ω hu
  have hb:=stickBlock_bounds U j ω hu
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hb.1 _)]
  exact Real.rpow_le_one hb.1 hb.2 hs.le

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stick_geometric_summable (s : ℝ) (hs : 0<s) :
    Summable (fun j : ℕ=>(1/(s+1))^(j+1)) := by
  have hq : ‖(1:ℝ)/(s+1)‖<1 := by
    rw [Real.norm_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
    linarith
  simpa only [pow_succ] using (summable_geometric_of_norm_lt_one hq).mul_right (1/(s+1))

/-- Math Workspace anchor: h-41763a289356cec2 -/
theorem stick_geometric_sum (s : ℝ) (hs : 0<s) :
    ∑' j : ℕ, (1/(s+1))^(j+1)=1/s := by
  have hq : ‖(1:ℝ)/(s+1)‖<1 := by
    rw [Real.norm_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
    linarith
  simp_rw [pow_succ]
  rw [tsum_mul_right,tsum_geometric_of_norm_lt_one hq]
  have hs1 : s+1≠0 := by positivity
  have hsub : 1-1/(s+1)=s/(s+1) := by field_simp [hs1]; ring
  rw [hsub,inv_div]
  field_simp [hs.ne',hs1]

/-- Full real expectation of the actual infinite random stick sequence for
every positive real exponent, using actual iid and true integration. Math Workspace anchor: h-41763a289356cec2 -/
theorem stickBreaking_power_sum [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (s : ℝ) (hs : 0<s) :
    ∫ ω, ∑' j, (stickBlock U j ω)^s ∂μ=1/s := by
  have hfi (j : ℕ) : Integrable (fun ω=>(stickBlock U j ω)^s) μ :=
    stickBlock_power_integrable U hU hLaw s hs j
  have hnorm (j : ℕ) : ∫ ω, ‖(stickBlock U j ω)^s‖ ∂μ=(1/(s+1))^(j+1) := by
    calc
      _ = ∫ ω,(stickBlock U j ω)^s ∂μ := by
        apply integral_congr_ae
        filter_upwards [stickBlock_power_nonneg_ae U hU hLaw s j] with ω hω
        exact Real.norm_of_nonneg hω
      _ = _ := stickBlock_power_moment U hU hLaw hInd s hs j
  have hsum : Summable (fun j=>∫ ω, ‖(stickBlock U j ω)^s‖ ∂μ) := by
    simp_rw [hnorm]
    exact stick_geometric_summable s hs
  rw [←integral_tsum_of_summable_integral_norm hfi hsum]
  simp_rw [stickBlock_power_moment U hU hLaw hInd s hs]
  exact stick_geometric_sum s hs

/-- The original s=1 check, including the true almost-sure total mass. Math Workspace anchor: h-41763a289356cec2 -/
theorem stickBreaking_mass_one_ae [IsProbabilityMeasure μ] (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i, μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) :
    ∀ᵐ ω ∂μ, (∑' j,stickBlock U j ω)=1 := by
  have hlim : ∀ᵐ ω ∂μ,Tendsto (fun n=>∑ j∈range n,stickBlock U j ω) atTop
      (𝓝 (∑' j,stickBlock U j ω)) := by
    filter_upwards [stick_ae_unit U hU hLaw] with ω hu
    exact (stickBlock_sum_bounds U ω hu).1.hasSum.tendsto_sum_nat
  have hm : AEStronglyMeasurable (fun ω=>∑' j,stickBlock U j ω) μ := by
    apply aestronglyMeasurable_of_tendsto_ae atTop _ hlim
    intro n
    have hh : Measurable (fun ω=>∑ j∈range n,stickBlock U j ω) :=
      Finset.measurable_fun_sum _ (fun j _=>stick_measurable U hU j)
    exact hh.aestronglyMeasurable
  have hfi : Integrable (fun ω=>∑' j,stickBlock U j ω) μ := by
    apply (integrable_const (1:ℝ)).mono' hm
    filter_upwards [stick_ae_unit U hU hLaw] with ω hu
    have h := stickBlock_sum_bounds U ω hu
    rw [Real.norm_of_nonneg h.2.1]
    exact h.2.2
  have hle : (fun ω=>∑' j,stickBlock U j ω) ≤ᵐ[μ] (fun _=> (1:ℝ)) := by
    filter_upwards [stick_ae_unit U hU hLaw] with ω hu
    exact (stickBlock_sum_bounds U ω hu).2.2
  have he : ∫ ω,∑' j,stickBlock U j ω ∂μ=∫ _ω, (1:ℝ) ∂μ := by
    simpa using stickBreaking_power_sum U hU hLaw hInd 1 one_pos
  exact (integral_eq_iff_of_ae_le hfi (integrable_const (1:ℝ)) hle).mp he

omit [MeasurableSpace Ω] in
/-- A reordering of actual blocks leaves the series invariant. Math Workspace anchor: h-41763a289356cec2 -/
theorem stickBreaking_reindex (e : ℕ≃ℕ) (ω : Ω) (s : ℝ) :
    (∑' j,(stickBlock U (e j) ω)^s)=(∑' j,(stickBlock U j ω)^s) := by
  exact e.tsum_eq (fun j=>(stickBlock U j ω)^s)

end
end MathLibrary.AnalyticCombinatorics
