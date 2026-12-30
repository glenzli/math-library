import MathLibrary.AnalyticCombinatorics.StickBreakingMoments
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.MeasureTheory.Integral.Prod

namespace MathLibrary.AnalyticCombinatorics
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped Topology ENNReal Classical
noncomputable section
variable {Ω : Type*}
variable (U : ℕ→Ω→ℝ)

/-- The actual supremum over every stick block, not a finite truncation. Math Workspace anchor: h-43def69b5dda028e -/
def stickLongest (ω : Ω) : ℝ := ⨆ j,stickBlock U j ω

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickLongest_bdd (ω : Ω) (hu : ∀ i,U i ω∈Icc (0:ℝ) 1) :
    BddAbove (Set.range fun j=>stickBlock U j ω) :=
  ⟨1,by rintro _ ⟨j,rfl⟩; exact (stickBlock_bounds U j ω hu).2⟩

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickLongest_le_iff (ω : Ω) (hu : ∀ i,U i ω∈Icc (0:ℝ) 1) (x : ℝ) :
    stickLongest U ω≤x ↔ ∀ j,stickBlock U j ω≤x := by
  constructor
  · intro h j
    exact (le_ciSup (stickLongest_bdd U ω hu) j).trans h
  · intro h
    exact ciSup_le h

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickRemaining_antitone_path (ω : Ω) (hu : ∀ i,U i ω∈Icc (0:ℝ) 1) :
    Antitone (fun j=>stickRemaining U j ω) := by
  apply antitone_nat_of_succ_le
  intro j
  rw [stickRemaining_succ]
  exact mul_le_of_le_one_right (stickRemaining_bounds U j ω hu).1
    (by linarith [(hu j).1])

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickLongest_head_bdd (ω : Ω) (hu : ∀ i,U i ω∈Icc (0:ℝ) 1)
    (x : ℝ) (k : ℕ) (_hx : 0<x) (_hx1 : x<1)
    (hk : (1-x/2)^k≤x) (hprefix : ∀ i<k,U i ω∈Icc (x/2) x) :
    stickLongest U ω≤x := by
  apply (stickLongest_le_iff U ω hu x).mpr
  have hrem : stickRemaining U k ω≤x := by
    apply le_trans ?_ hk
    unfold stickRemaining
    calc
      _ ≤ ∏ i∈range k,(1-x/2) := prod_le_prod (fun i _=>sub_nonneg.mpr (hu i).2)
        (fun i hi=>by linarith [(hprefix i (mem_range.mp hi)).1])
      _ = _ := by simp
  intro j
  unfold stickBlock
  by_cases hj : j<k
  · exact (mul_le_of_le_one_right (hu j).1 (stickRemaining_bounds U j ω hu).2).trans
      (hprefix j hj).2
  · have hj' : k≤j := by omega
    have hr := stickRemaining_antitone_path U ω hu hj'
    exact (mul_le_of_le_one_left (stickRemaining_bounds U j ω hu).1 (hu j).2).trans
      (hr.trans hrem)

/-- Removing the first factor gives the actual shifted stick blocks. Math Workspace anchor: h-43def69b5dda028e -/
theorem stickBlock_shift (ω : Ω) (j : ℕ) :
    stickBlock U (j+1) ω=(1-U 0 ω)*stickBlock (fun i=>U (i+1)) j ω := by
  unfold stickBlock stickRemaining
  rw [Finset.prod_range_succ']
  ring

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickLongest_shift_event (ω : Ω) (hu : ∀ i,U i ω∈Icc (0:ℝ) 1)
    (x : ℝ) (h0 : U 0 ω<1) :
    stickLongest U ω≤x ↔ U 0 ω≤x ∧
      (1-U 0 ω)*stickLongest (fun j=>U (j+1)) ω≤x := by
  have hs := stickLongest_le_iff (fun j=>U (j+1)) ω (fun j=>hu (j+1))
    (x/(1-U 0 ω))
  rw [stickLongest_le_iff U ω hu x,mul_comm (1-U 0 ω),←le_div_iff₀ (by linarith : 0<1-U 0 ω),hs]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa [stickBlock,stickRemaining_zero] using h 0
    · intro j
      apply (le_div_iff₀ (by linarith : 0<1-U 0 ω)).mpr
      simpa only [stickBlock_shift,mul_comm] using h (j+1)
  · rintro ⟨h₀,h⟩ j
    cases j with
    | zero => simpa [stickBlock,stickRemaining_zero] using h₀
    | succ j =>
      rw [stickBlock_shift]
      simpa only [mul_comm] using (le_div_iff₀ (by linarith : 0<1-U 0 ω)).mp (h j)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickLongest_measurable (hU : ∀ i,Measurable (U i)) :
    Measurable (stickLongest U) :=
  Measurable.iSup (fun j=>stick_measurable U hU j)

/-- The genuine real probability of the complete longest-block event. Math Workspace anchor: h-43def69b5dda028e -/
def stickLongestCDF (x : ℝ) : ℝ :=
  μ.real {ω | stickLongest U ω≤x}

/-- The textbook positive-argument reciprocal CDF, extended by its
specified initial constant on the entire interval below one. Math Workspace anchor: h-43def69b5dda028e -/
def stickDickman (v : ℝ) : ℝ :=
  if v≤1 then 1 else stickLongestCDF U (μ:=μ) (1/v)

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickLongestCDF_mono : Monotone (stickLongestCDF U (μ:=μ)) := by
  intro x y hxy
  exact measureReal_mono (fun ω hω=>hω.trans hxy)

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickLongestCDF_le_one (x : ℝ) : stickLongestCDF U (μ:=μ) x≤1 := by
  unfold stickLongestCDF
  simpa using (measureReal_mono (μ:=μ) (Set.subset_univ {ω | stickLongest U ω≤x}))

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickLongestCDF_eq_one (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (x : ℝ) (hx : 1≤x) :
    stickLongestCDF U (μ:=μ) x=1 := by
  unfold stickLongestCDF
  have he : {ω | stickLongest U ω≤x}=ᵐ[μ] Set.univ := by
    filter_upwards [stick_ae_unit U hU hLaw] with ω hω
    apply propext
    change (stickLongest U ω≤x) ↔ True
    exact iff_true_intro ((stickLongest_le_iff U ω hω x).mpr
      (fun j=>(stickBlock_bounds U j ω hω).2.trans hx))
  rw [measureReal_congr he]
  simp

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickUniform_interval (a b : ℝ) (ha : 0<a) (_hab : a≤b) (hb : b<1) :
    stickUnitUniform (Icc a b)=ENNReal.ofReal (b-a) := by
  have hs : Icc a b ⊆ Ioo (0:ℝ) 1 := by
    intro x hx
    exact ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  rw [stickUnitUniform,Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr hs,Real.volume_Icc]

omit [IsProbabilityMeasure μ] in
/-- The exact finite independent head-event probability. Math Workspace anchor: h-43def69b5dda028e -/
theorem stickLongest_head_event (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (x : ℝ) (hx : 0<x) (hx1 : x<1) (k : ℕ) :
    μ {ω | ∀ i<k,U i ω∈Icc (x/2) x}=ENNReal.ofReal ((x/2)^k) := by
  have he : {ω | ∀ i<k,U i ω∈Icc (x/2) x}=
      ⋂ i∈range k,U i ⁻¹' Icc (x/2) x := by
    ext ω
    simp [Finset.mem_range]
  rw [he,hInd.measure_inter_preimage_eq_mul (range k) (fun _ _=>measurableSet_Icc)]
  have hsingle (i : ℕ) : μ (U i ⁻¹' Icc (x/2) x)=ENNReal.ofReal (x/2) := by
    rw [←Measure.map_apply (hU i) measurableSet_Icc,hLaw i,
      stickUniform_interval (x/2) x (by positivity) (by linarith) hx1]
    congr 1
    ring
  simp_rw [hsingle]
  rw [Finset.prod_const,Finset.card_range,←ENNReal.ofReal_pow (by positivity : 0≤x/2)]

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickLongestCDF_positive (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (x : ℝ) (hx : 0<x) : 0<stickLongestCDF U (μ:=μ) x := by
  by_cases hx1 : 1≤x
  · rw [stickLongestCDF_eq_one U hU hLaw x hx1]
    norm_num
  have hx1' : x<1 := lt_of_not_ge hx1
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hx (show 1-x/2<1 by linarith)
  have he : {ω | ∀ i<k,U i ω∈Icc (x/2) x} ≤ᵐ[μ]
      {ω | stickLongest U ω≤x} := by
    filter_upwards [stick_ae_unit U hU hLaw] with ω hω
    exact fun hp=>stickLongest_head_bdd U ω hω x k hx hx1' hk.le hp
  have hm := measure_mono_ae he
  rw [stickLongest_head_event U hU hLaw hInd x hx hx1' k] at hm
  have hr : ((x/2)^k:ℝ)≤stickLongestCDF U (μ:=μ) x := by
    unfold stickLongestCDF Measure.real
    simpa only [ENNReal.toReal_ofReal (by positivity : 0≤(x/2)^k)] using
      ENNReal.toReal_mono (measure_ne_top _ _) hm
  exact lt_of_lt_of_le (by positivity) hr

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickDickman_cdf (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (v : ℝ) (hv : 0<v) :
    stickDickman U (μ:=μ) v=stickLongestCDF U (μ:=μ) (1/v) := by
  unfold stickDickman
  split_ifs with h
  · symm
    exact stickLongestCDF_eq_one U hU hLaw _ ((le_div_iff₀ hv).mpr (by linarith))
  · rfl

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickDickman_antitone : Antitone (stickDickman U (μ:=μ)) := by
  intro v w hvw
  unfold stickDickman
  by_cases hv : v≤1
  · rw [if_pos hv]
    split_ifs
    · exact le_rfl
    · exact stickLongestCDF_le_one U _
  · have hw : ¬ w≤1 := by linarith
    rw [if_neg hv,if_neg hw]
    have hv' : 0<v := by linarith
    exact stickLongestCDF_mono U (one_div_le_one_div_of_le hv' hvw)

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickDickman_positive (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (v : ℝ) (hv : 0<v) : 0<stickDickman U (μ:=μ) v := by
  rw [stickDickman_cdf U hU hLaw v hv]
  exact stickLongestCDF_positive U hU hLaw hInd _ (by positivity)

/-- Shifted iid sequence has the exact same infinite joint law, not just
the same marginal distributions. Math Workspace anchor: h-43def69b5dda028e -/
theorem stickShift_same_joint_law (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) :
    μ.map (fun ω j=>U (j+1) ω)=μ.map (fun ω j=>U j ω) := by
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (fun j=>hU (j+1))).mp
        (hInd.precomp Nat.succ_injective),
    (iIndepFun_iff_map_fun_eq_infinitePi_map hU).mp hInd]
  simp_rw [hLaw]

/-- Math Workspace anchor: h-43def69b5dda028e -/
theorem stickShift_same_longest_law (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) :
    μ.map (stickLongest (fun j=>U (j+1)))=μ.map (stickLongest U) := by
  let G : (ℕ→ℝ)→ℝ := stickLongest (fun j z=>z j)
  have hG : Measurable G := stickLongest_measurable _ (fun j=>measurable_pi_apply j)
  have hA : Measurable (fun ω j=>U j ω) := measurable_pi_lambda _ hU
  have hB : Measurable (fun ω j=>U (j+1) ω) := measurable_pi_lambda _ (fun j=>hU (j+1))
  have h := congrArg (fun m : Measure (ℕ→ℝ)=>m.map G) (stickShift_same_joint_law U hU hLaw hInd)
  change (μ.map (fun ω j=>U (j+1) ω)).map G=(μ.map (fun ω j=>U j ω)).map G at h
  rw [Measure.map_map hG hB,Measure.map_map hG hA] at h
  exact h

/-- The first cut is independent of the entire shifted sequence and
hence of its actual infinite supremum. Math Workspace anchor: h-43def69b5dda028e -/
theorem stickShift_indep_longest (hU : ∀ i,Measurable (U i))
    (hInd : iIndepFun U μ) :
    IndepFun (U 0) (stickLongest (fun j=>U (j+1))) μ := by
  have hp : IndepFun (fun ω j=>U (j+1) ω) (U 0) μ := by
    apply IndepFun.process_indepFun (fun j=>hU (j+1)) (hU 0)
    intro I
    let J := I.image Nat.succ
    let T : Finset ℕ := {0}
    let G : (J→ℝ)→(I→ℝ) := fun z i=>z ⟨i.val+1,mem_image.mpr ⟨i.val,i.prop,rfl⟩⟩
    let H : (T→ℝ)→ℝ := fun z=>z ⟨0,by simp [T]⟩
    have hd : Disjoint J T := by
      simp [J,T,Finset.disjoint_singleton_right]
    have hG : Measurable G := measurable_pi_lambda _ (fun _=>measurable_pi_apply _)
    have hH : Measurable H := measurable_pi_apply _
    exact (hInd.indepFun_finset J T hd hU).comp hG hH
  let G : (ℕ→ℝ)→ℝ := stickLongest (fun j z=>z j)
  have hG : Measurable G := stickLongest_measurable _ (fun j=>measurable_pi_apply j)
  exact (hp.comp hG measurable_id).symm

/-- The true CDF's renewal identity, obtained by the independent full
tail law and Fubini for the actual joint event. Math Workspace anchor: h-43def69b5dda028e -/
theorem stickLongestCDF_renewal (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (x : ℝ) (hx : 0<x) (hx1 : x<1) :
    stickLongestCDF U (μ:=μ) x=∫ u in (0:ℝ)..x,stickLongestCDF U (μ:=μ) (x/(1-u)) := by
  let Z := stickLongest (fun j=>U (j+1))
  let ν := μ.map (stickLongest U)
  let E : Set (ℝ×ℝ) := {p | p.1≤x ∧ (1-p.1)*p.2≤x}
  have hZ : Measurable Z := stickLongest_measurable _ (fun j=>hU (j+1))
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le ((measurable_const.sub measurable_fst).mul measurable_snd) measurable_const)
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (hU 0).aemeasurable hZ.aemeasurable).mp
    (stickShift_indep_longest U hU hInd)
  rw [hLaw 0,stickShift_same_longest_law U hU hLaw hInd] at hmap
  have hEvent : {ω | stickLongest U ω≤x}=ᵐ[μ] (fun ω=>(U 0 ω,Z ω)) ⁻¹' E := by
    have hOpen : ∀ᵐ ω ∂μ,U 0 ω∈Ioo (0:ℝ) 1 := by
      have h : ∀ᵐ u ∂μ.map (U 0),u∈Ioo (0:ℝ) 1 := by
        rw [hLaw 0,stickUnitUniform]
        exact ae_restrict_mem measurableSet_Ioo
      exact (ae_map_iff (hU 0).aemeasurable measurableSet_Ioo).mp h
    filter_upwards [stick_ae_unit U hU hLaw,hOpen] with ω hω ho
    apply propext
    exact stickLongest_shift_event U ω hω x ho.2
  haveI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hSection : Measurable (fun u=>ν (Prod.mk u ⁻¹' E)) :=
    measurable_measure_prodMk_left hE
  have hmeasure : stickLongestCDF U (μ:=μ) x=(stickUnitUniform.prod ν).real E := by
    unfold stickLongestCDF Measure.real
    rw [measure_congr hEvent,←Measure.map_apply ((hU 0).prodMk hZ) hE,hmap]
  rw [hmeasure,Measure.real,Measure.prod_apply hE,←integral_toReal hSection.aemeasurable
    (ae_of_all _ (fun _=>measure_lt_top _ _))]
  change (∫ u,(ν (Prod.mk u ⁻¹' E)).toReal ∂stickUnitUniform)=_
  let f := fun u=>stickLongestCDF U (μ:=μ) (x/(1-u))
  have hsection : (fun u=>(ν (Prod.mk u ⁻¹' E)).toReal)=ᵐ[stickUnitUniform]
      (Ioc 0 x).indicator f := by
    have hu : ∀ᵐ u ∂stickUnitUniform,u∈Ioo (0:ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [hu] with u hu
    by_cases hux : u≤x
    · have he : Prod.mk u ⁻¹' E=Iic (x/(1-u)) := by
        ext y
        simp only [Set.mem_preimage,Set.mem_setOf_eq,E,Set.mem_Iic,hux,true_and]
        rw [le_div_iff₀ (sub_pos.mpr hu.2),mul_comm]
      change (ν (Prod.mk u ⁻¹' E)).toReal=(Ioc 0 x).indicator f u
      have hmem : u∈Ioc 0 x := ⟨hu.1,hux⟩
      rw [he,Set.indicator_of_mem hmem]
      unfold f stickLongestCDF Measure.real ν
      rw [Measure.map_apply (stickLongest_measurable U hU) measurableSet_Iic]
      rfl
    · have he : Prod.mk u ⁻¹' E=∅ := by ext y; simp [E,hux]
      change (ν (Prod.mk u ⁻¹' E)).toReal=(Ioc 0 x).indicator f u
      have hn : u∉Ioc 0 x := fun h=>hux h.2
      rw [he,Set.indicator_of_notMem hn,measure_empty,ENNReal.toReal_zero]
  have hsub : Ioc 0 x ⊆ Ioo (0:ℝ) 1 := by
    intro u hu
    exact ⟨hu.1,hu.2.trans_lt hx1⟩
  rw [integral_congr_ae hsection,integral_indicator measurableSet_Ioc,stickUnitUniform,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr hsub,
    ←intervalIntegral.integral_of_le hx.le]

/-- The genuine reciprocal-CDF sliding integral relation of the source. Math Workspace anchor: h-43def69b5dda028e -/
theorem stickDickman_sliding (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (v : ℝ) (hv : 1<v) :
    v*stickDickman U (μ:=μ) v=∫ w in v-1..v,stickDickman U (μ:=μ) w := by
  have hv0 : 0<v := by linarith
  have hx : 0<1/v := by positivity
  have hx1 : 1/v<1 := (div_lt_one hv0).mpr hv
  rw [stickDickman_cdf U hU hLaw v hv0,stickLongestCDF_renewal U hU hLaw hInd _ hx hx1]
  have he : (∫ u in (0:ℝ)..1/v,stickLongestCDF U (μ:=μ) ((1/v)/(1-u)))=
      ∫ u in (0:ℝ)..1/v,stickDickman U (μ:=μ) (v+(-v)*u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hx.le] at hu
    have huw : u<1 := hu.2.trans_lt hx1
    change stickLongestCDF U (μ:=μ) ((1/v)/(1-u))=stickDickman U (μ:=μ) (v+-v*u)
    have hprod : 0<v+-v*u := by nlinarith [mul_pos hv0 (sub_pos.mpr huw)]
    rw [stickDickman_cdf U hU hLaw _ hprod]
    congr 1
    rw [div_div]
    congr 1
    ring
  rw [he,intervalIntegral.integral_comp_add_mul _ (neg_ne_zero.mpr hv0.ne')]
  simp only [mul_zero,add_zero,smul_eq_mul]
  have hEnd : v+-v*(1/v)=v-1 := by field_simp [hv0.ne']; ring
  rw [hEnd,intervalIntegral.integral_symm (v-1) v]
  field_simp [hv0.ne']

/-- The integral relation and true monotonicity imply the factorial
recursion, with the integer case including its exact initial segment. Math Workspace anchor: h-43def69b5dda028e -/
theorem stickDickman_factorial_int (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (j : ℕ) : stickDickman U (μ:=μ) j≤1/(j.factorial:ℝ) := by
  induction j with
  | zero => simp [stickDickman]
  | succ j ih =>
    by_cases hj : j=0
    · subst j; simp [stickDickman]
    · have hv : 1<((j+1:ℕ):ℝ) := by exact_mod_cast (show 1<j+1 by omega)
      have h := stickDickman_sliding U hU hLaw hInd _ hv
      have hj' : ((j+1:ℕ):ℝ)-1=(j:ℝ) := by push_cast; ring
      rw [hj'] at h
      have hle : (∫ w in (j:ℝ)..((j+1:ℕ):ℝ),stickDickman U (μ:=μ) w)≤
          ∫ _w in (j:ℝ)..((j+1:ℕ):ℝ),stickDickman U (μ:=μ) j := by
        apply intervalIntegral.integral_mono_on (by exact_mod_cast (Nat.le_succ j))
          (stickDickman_antitone U).intervalIntegrable intervalIntegrable_const
        intro w hw
        exact stickDickman_antitone U hw.1
      rw [intervalIntegral.integral_const,smul_eq_mul] at hle
      have hsub : ((j+1:ℕ):ℝ)-(j:ℝ)=1 := by push_cast; ring
      rw [hsub,one_mul,←h] at hle
      have hpos : 0<((j+1:ℕ):ℝ) := by positivity
      apply (le_div_iff₀ (show 0<(Nat.factorial (j+1):ℝ) by positivity)).mpr
      rw [Nat.factorial_succ,Nat.cast_mul]
      calc
        _ = (((j+1:ℕ):ℝ)*stickDickman U (μ:=μ) ((j+1:ℕ):ℝ))*(j.factorial:ℝ) := by ring
        _ ≤ stickDickman U (μ:=μ) j*(j.factorial:ℝ) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ ≤ 1 := (le_div_iff₀ (by positivity : 0<(j.factorial:ℝ))).mp ih

/-- Full requested upper bound for every real argument greater than or
equal to one, for the actual infinite iid stick longest-block law. Math Workspace anchor: h-43def69b5dda028e -/
theorem stickDickman_factorial_bound (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (v : ℝ) (hv : 1≤v) : stickDickman U (μ:=μ) v≤1/((⌊v⌋₊).factorial:ℝ) :=
  (stickDickman_antitone U (Nat.floor_le (by linarith))).trans
    (stickDickman_factorial_int U hU hLaw hInd ⌊v⌋₊)

end
end MathLibrary.AnalyticCombinatorics
