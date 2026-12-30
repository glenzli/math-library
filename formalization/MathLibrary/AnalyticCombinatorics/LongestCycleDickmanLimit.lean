import MathLibrary.AnalyticCombinatorics.StickDickmanDelayExercise
import MathLibrary.AnalyticCombinatorics.RoundedStickCoupling
import MathLibrary.AnalyticCombinatorics.ShortCycleRecurrence

namespace MathLibrary.AnalyticCombinatorics
open MeasureTheory ProbabilityTheory Set Filter Finset Equiv
open scoped Classical Topology ENNReal
noncomputable section
variable {Ω : Type*} (U : ℕ→Ω→ℝ)

/-- Genuine shift of the rounded remainder, including the absorbing zero
states. Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundRemaining_shift (n j : ℕ) (ω : Ω) :
    roundRemaining U n (j+1) ω =
      roundRemaining (fun i=>U (i+1)) (n-roundLength U n 0 ω) j ω := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [roundRemaining_succ U n (j+1) ω,
      roundRemaining_succ (fun i=>U (i+1)) (n-roundLength U n 0 ω) j ω]
    unfold roundLength
    rw [ih]
    rfl

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundLength_shift (n j : ℕ) (ω : Ω) :
    roundLength U n (j+1) ω =
      roundLength (fun i=>U (i+1)) (n-roundLength U n 0 ω) j ω := by
  unfold roundLength
  rw [roundRemaining_shift]
  rfl

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundLength_zero_size (j : ℕ) (ω : Ω) : roundLength U 0 j ω=0 := by
  have h := roundRemaining_le U 0 j ω
  have hz : roundRemaining U 0 j ω=0 := by omega
  exact (roundLength_stop U 0 j ω hz).1

/-- Cutoff event over the entire actual rounded deletion sequence. Math Workspace anchor: h-7a92d8b93d119e4d -/
def roundedShortEvent (n m : ℕ) : Set Ω :=
  {ω | ∀ j,roundLength U n j ω≤m}

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedShortEvent_zero (m : ℕ) : roundedShortEvent U 0 m=Set.univ := by
  ext ω
  simp [roundedShortEvent,roundLength_zero_size]

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedShortEvent_first_tail (n m : ℕ) (ω : Ω) :
    ω∈roundedShortEvent U n m ↔ roundLength U n 0 ω≤m ∧
      ω∈roundedShortEvent (fun i=>U (i+1)) (n-roundLength U n 0 ω) m := by
  constructor
  · intro h
    refine ⟨h 0,?_⟩
    intro j
    rw [←roundLength_shift]
    exact h (j+1)
  · rintro ⟨h₀,h⟩ j
    cases j with
    | zero => exact h₀
    | succ j =>
      rw [roundLength_shift]
      exact h j

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedShortEvent_measurable (hU : ∀ i,Measurable (U i)) (n m : ℕ) :
    MeasurableSet (roundedShortEvent U n m) := by
  have he : roundedShortEvent U n m=⋂ j,{ω : Ω | roundLength U n j ω≤m} := by
    ext ω
    simp [roundedShortEvent]
  rw [he]
  exact MeasurableSet.iInter (fun j=>measurableSet_le (roundLength_measurable U hU n j)
    measurable_const)

/-- The actual probability of the full cutoff event, not a proposed
transition law. Math Workspace anchor: h-7a92d8b93d119e4d -/
def roundedShortProbability (n m : ℕ) : ℝ := μ.real (roundedShortEvent U n m)

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedShortProbability_zero (m : ℕ) : roundedShortProbability U (μ:=μ) 0 m=1 := by
  simp [roundedShortProbability,roundedShortEvent_zero]

/-- The complete shifted coordinate process is independent of the first
coordinate (not just pairwise independent coordinates). Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundShift_independent_sequence (hU : ∀ i,Measurable (U i))
    (hInd : iIndepFun U μ) :
    IndepFun (U 0) (fun ω j=>U (j+1) ω) μ := by
  apply IndepFun.indepFun_process (hU 0) (fun j=>hU (j+1))
  intro I
  let J := I.image Nat.succ
  let T : Finset ℕ := {0}
  let G : (J→ℝ)→(I→ℝ) := fun z i=>z ⟨i.val+1,mem_image.mpr ⟨i.val,i.prop,rfl⟩⟩
  let H : (T→ℝ)→ℝ := fun z=>z ⟨0,by simp [T]⟩
  have hd : Disjoint J T := by simp [J,T,Finset.disjoint_singleton_right]
  have hG : Measurable G := measurable_pi_lambda _ (fun _=>measurable_pi_apply _)
  have hH : Measurable H := measurable_pi_apply _
  exact ((hInd.indepFun_finset J T hd hU).comp hG hH).symm

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedShortEvent_eq_preimage (n m : ℕ) :
    roundedShortEvent U n m = (fun ω i=>U i ω) ⁻¹'
      roundedShortEvent (fun i (z : ℕ→ℝ)=>z i) n m := by
  ext ω
  change (∀ j,roundLength U n j ω≤m) ↔
    ∀ j,roundLength (fun i (z : ℕ→ℝ)=>z i) n j (fun i=>U i ω)≤m
  apply forall_congr'
  intro j
  have he := roundRemaining_prefix_congr U (fun i (z : ℕ→ℝ)=>z i)
    n j ω (fun i=>U i ω) (fun _ _=>rfl)
  unfold roundLength
  rw [he]

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedShortEvent_shift_law (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (n m : ℕ) :
    μ (roundedShortEvent (fun i=>U (i+1)) n m)=μ (roundedShortEvent U n m) := by
  let A := roundedShortEvent (fun i (z : ℕ→ℝ)=>z i) n m
  have hA : MeasurableSet A := roundedShortEvent_measurable _ (fun i=>measurable_pi_apply i) n m
  have h₁ : Measurable (fun ω i=>U i ω) := measurable_pi_lambda _ hU
  have h₂ : Measurable (fun ω i=>U (i+1) ω) := measurable_pi_lambda _ (fun i=>hU (i+1))
  rw [roundedShortEvent_eq_preimage (fun i=>U (i+1)) n m,roundedShortEvent_eq_preimage U n m]
  change μ ((fun ω i=>U (i+1) ω) ⁻¹' A)=μ ((fun ω i=>U i ω) ⁻¹' A)
  rw [←Measure.map_apply h₂ hA,←Measure.map_apply h₁ hA,stickShift_same_joint_law U hU hLaw hInd]

/-- Exact joint probability of the first rounded cut being l and the
actual fresh tail fulfilling the cutoff, for every admissible l. Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedShort_first_tail_measure (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (n m l : ℕ) (hl : 0<l) (hln : l≤n) :
    μ ({ω | roundLength U n 0 ω=l}∩roundedShortEvent (fun i=>U (i+1)) (n-l) m)
      =ENNReal.ofReal (1/(n:ℝ))*μ (roundedShortEvent U (n-l) m) := by
  let C : ℝ→ℕ := fun t=>⌈(n:ℝ)*t⌉₊
  let A := roundedShortEvent (fun i (z : ℕ→ℝ)=>z i) (n-l) m
  have hC : Measurable C := Nat.measurable_ceil.comp (measurable_const.mul measurable_id)
  have hA : MeasurableSet A := roundedShortEvent_measurable _ (fun i=>measurable_pi_apply i) _ _
  have hI := (roundShift_independent_sequence U hU hInd).comp hC measurable_id
  have h := hI.measure_inter_preimage_eq_mul ({l}:Set ℕ) A (measurableSet_singleton l) hA
  change μ ((C ∘ U 0) ⁻¹' {l} ∩ (fun ω i=>U (i+1) ω) ⁻¹' roundedShortEvent (fun i (z : ℕ→ℝ)=>z i) (n-l) m) =
    μ ((C ∘ U 0) ⁻¹' {l}) * μ ((fun ω i=>U (i+1) ω) ⁻¹' roundedShortEvent (fun i (z : ℕ→ℝ)=>z i) (n-l) m) at h
  rw [←roundedShortEvent_eq_preimage (fun i=>U (i+1)) (n-l) m] at h
  change μ ({ω | roundLength U n 0 ω=l}∩roundedShortEvent (fun i=>U (i+1)) (n-l) m)=
    μ {ω | roundLength U n 0 ω=l}*μ (roundedShortEvent (fun i=>U (i+1)) (n-l) m) at h
  rw [h,roundedShortEvent_shift_law U hU hLaw hInd]
  have he := roundCeil_event U hU hLaw 0 n l hl hln
  change μ {ω | roundLength U n 0 ω=l}=ENNReal.ofReal (1/(n:ℝ)) at he
  rw [he]

/-- The real cutoff probability of rounded sticks satisfies exactly the
same finite recurrence as the fully counted uniform permutation event. Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedShortProbability_recurrence (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (n m : ℕ) (hn : 0<n) :
    roundedShortProbability U (μ:=μ) n m=(1/(n:ℝ))*∑ l∈Finset.Icc 1 (min m n),
      roundedShortProbability U (μ:=μ) (n-l) m := by
  let S := Finset.Icc 1 (min m n)
  let E (l : ℕ) := {ω | roundLength U n 0 ω=l}∩roundedShortEvent (fun i=>U (i+1)) (n-l) m
  have hOpen : ∀ᵐ ω ∂μ,U 0 ω∈Set.Ioo (0:ℝ) 1 := by
    have h : ∀ᵐ x ∂μ.map (U 0),x∈Set.Ioo (0:ℝ) 1 := by
      rw [hLaw 0,stickUnitUniform]
      exact ae_restrict_mem measurableSet_Ioo
    exact (ae_map_iff (hU 0).aemeasurable measurableSet_Ioo).mp h
  have hE : roundedShortEvent U n m=ᵐ[μ] ⋃ l∈S,E l := by
    filter_upwards [hOpen] with ω hω
    apply propext
    change ω∈roundedShortEvent U n m ↔ ω∈⋃ l∈S,E l
    rw [roundedShortEvent_first_tail]
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq,E]
    constructor
    · rintro ⟨hcut,htail⟩
      refine ⟨roundLength U n 0 ω,?_ ,rfl,htail⟩
      have hpos : 0<roundLength U n 0 ω := by
        apply Nat.ceil_pos.mpr
        exact mul_pos (by exact_mod_cast hn) hω.1
      have hle : roundLength U n 0 ω≤n := roundLength_le U n 0 ω hω.2.le
      exact Finset.mem_Icc.mpr ⟨hpos,le_min hcut hle⟩
    · rintro ⟨l,hl,hfirst,htail⟩
      refine ⟨?_,?_⟩
      · rw [hfirst]
        exact (Finset.mem_Icc.mp hl).2.trans (min_le_left _ _)
      · simpa only [hfirst] using htail
  have hd : Set.PairwiseDisjoint (↑S) E := by
    intro l hl k hk hne
    apply Set.disjoint_left.mpr
    intro ω hL hK
    exact hne (hL.1.symm.trans hK.1)
  have hm (l : ℕ) (_ : l∈S) : MeasurableSet (E l) :=
    (measurableSet_eq_fun (roundLength_measurable U hU n 0) measurable_const).inter
      (roundedShortEvent_measurable _ (fun j=>hU (j+1)) _ _)
  unfold roundedShortProbability
  rw [measureReal_congr hE,measureReal_biUnion_finset hd hm,mul_sum]
  apply sum_congr rfl
  intro l hl
  have hpos : 0<l := (Finset.mem_Icc.mp hl).1
  have hle : l≤n := (Finset.mem_Icc.mp hl).2.trans (min_le_right _ _)
  unfold Measure.real
  rw [roundedShort_first_tail_measure U hU hLaw hInd n m l hpos hle,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity : 0≤1/(n:ℝ))]

/-- The exact finite event probability identifies the rounded cut model
with the actual uniform permutation's longest-cycle distribution. Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedShortProbability_eq_permutation (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (n m : ℕ) : roundedShortProbability U (μ:=μ) n m=shortCycleProbability n m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n
      rw [roundedShortProbability_zero,shortCycleProbability_zero]
    · have hn0 : 0<n := Nat.pos_of_ne_zero hn
      rw [roundedShortProbability_recurrence U hU hLaw hInd n m hn0,
        shortCycleProbability_recurrence n m hn0]
      congr 1
      apply sum_congr rfl
      intro l hl
      exact ih (n-l) (by have hp:=(Finset.mem_Icc.mp hl).1; omega)

/-- Actual largest normalized rounded block, over the whole integer sequence. Math Workspace anchor: h-7a92d8b93d119e4d -/
def roundedLongest (n : ℕ) (ω : Ω) : ℝ := ⨆ j,roundBlock U n j ω

omit [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedLongest_measurable (hU : ∀ i,Measurable (U i)) (n : ℕ) :
    Measurable (roundedLongest U n) :=
  Measurable.iSup (fun j=>roundBlock_measurable U hU n j)

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedLongest_bdd (n : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ j,U j ω∈Set.Icc (0:ℝ) 1) : BddAbove (Set.range fun j=>roundBlock U n j ω) :=
  ⟨1,by rintro _ ⟨j,rfl⟩; exact (roundBlock_unit_bound U n j hn ω hu).2⟩

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedLongest_cutoff (n : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ j,U j ω∈Set.Icc (0:ℝ) 1) (x : ℝ) (hx : 0≤x) :
    roundedLongest U n ω≤x ↔ ω∈roundedShortEvent U n ⌊(n:ℝ)*x⌋₊ := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hfloor (j : ℕ) : roundBlock U n j ω≤x ↔ roundLength U n j ω≤⌊(n:ℝ)*x⌋₊ := by
    unfold roundBlock
    rw [div_le_iff₀ hn',Nat.le_floor_iff (mul_nonneg hn'.le hx),mul_comm x]
  constructor
  · intro h j
    exact (hfloor j).mp ((le_ciSup (roundedLongest_bdd U n hn ω hu) j).trans h)
  · intro h
    exact ciSup_le (fun j=>(hfloor j).mpr (h j))

omit [MeasurableSpace Ω] [IsProbabilityMeasure μ] in
/-- Actual maximum is 1-Lipschitz for the true summable cut sequences. Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedLongest_distance (n : ℕ) (hn : 0<n) (ω : Ω)
    (hu : ∀ j,U j ω∈Set.Icc (0:ℝ) 1) :
    |roundedLongest U n ω-stickLongest U ω|≤roundDistance U n ω := by
  have hsum := (roundDistance_summable U n hn ω hu).1
  have h (j : ℕ) : |roundBlock U n j ω-stickBlock U j ω|≤roundDistance U n ω :=
    hsum.le_tsum j (fun k _=>abs_nonneg _)
  have hA : roundedLongest U n ω≤stickLongest U ω+roundDistance U n ω := by
    apply ciSup_le
    intro j
    have hj := le_ciSup (stickLongest_bdd U ω hu) j
    change stickBlock U j ω≤stickLongest U ω at hj
    linarith [le_abs_self (roundBlock U n j ω-stickBlock U j ω),h j]
  have hB : stickLongest U ω≤roundedLongest U n ω+roundDistance U n ω := by
    apply ciSup_le
    intro j
    have hj := le_ciSup (roundedLongest_bdd U n hn ω hu) j
    change roundBlock U n j ω≤roundedLongest U n ω at hj
    linarith [neg_le_abs (roundBlock U n j ω-stickBlock U j ω),h j]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedLongest_ae_limit (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ) :
    ∀ᵐ ω ∂μ,Tendsto (fun n=>roundedLongest U n ω) atTop (𝓝 (stickLongest U ω)) := by
  filter_upwards [stick_ae_unit U hU hLaw,roundDistance_ae_limit U hU hLaw hInd] with ω hω ht
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht ε hε
  refine ⟨max N 1,fun n hn=>?_⟩
  have h0 : 0<n := by omega
  have hh := hN n ((le_max_left _ _).trans hn)
  rw [Real.dist_eq,sub_zero] at hh
  rw [Real.dist_eq]
  exact (roundedLongest_distance U n h0 ω hω).trans_lt ((le_abs_self _).trans_lt hh)

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedLongest_probability (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (n : ℕ) (hn : 0<n) (x : ℝ) (hx : 0≤x) :
    μ.real {ω | roundedLongest U n ω≤x}=shortCycleProbability n ⌊(n:ℝ)*x⌋₊ := by
  have he : {ω | roundedLongest U n ω≤x}=ᵐ[μ] roundedShortEvent U n ⌊(n:ℝ)*x⌋₊ := by
    filter_upwards [stick_ae_unit U hU hLaw] with ω hω
    exact propext (roundedLongest_cutoff U n hn ω hω x hx)
  rw [measureReal_congr he]
  exact roundedShortProbability_eq_permutation U hU hLaw hInd n _

/-- At every strictly positive threshold the true maximum CDF is
continuous, because it is the reciprocal of the continuous Dickman law. Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem stickLongestCDF_continuousAt (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (x : ℝ) (hx : 0<x) : ContinuousAt (stickLongestCDF U (μ:=μ)) x := by
  have hc : ContinuousAt (fun z=>stickDickman U (μ:=μ) (1/z)) x :=
    (stickDickman_continuous U hU hLaw hInd).continuousAt.comp
      (continuousAt_const.div continuousAt_id hx.ne')
  apply hc.congr
  filter_upwards [eventually_gt_nhds hx] with t ht
  rw [stickDickman_cdf U hU hLaw _ (by positivity : 0<1/t),one_div_one_div]

/-- A genuine positive-threshold CDF atom vanishes: compare the atom
plus every lower cutoff with the exact cutoff at x and pass to the
continuous CDF limit. Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem stickLongest_no_atom (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (x : ℝ) (hx : 0<x) : ∀ᵐ ω ∂μ,stickLongest U ω≠x := by
  let A : Set Ω := {ω | stickLongest U ω=x}
  have hle (y : ℝ) (hy : y<x) :
      μ.real A≤stickLongestCDF U (μ:=μ) x-stickLongestCDF U (μ:=μ) y := by
    let B : Set Ω := {ω | stickLongest U ω≤y}
    have hd : Disjoint A B := by
      apply Set.disjoint_left.mpr
      intro ω hA hB
      change stickLongest U ω=x at hA
      change stickLongest U ω≤y at hB
      linarith
    have hm : MeasurableSet B := measurableSet_le (stickLongest_measurable U hU) measurable_const
    have hs : A∪B⊆{ω | stickLongest U ω≤x} := by
      rintro ω (hA|hB)
      · change stickLongest U ω=x at hA
        exact hA.le
      · change stickLongest U ω≤y at hB
        exact hB.trans hy.le
    have h := measureReal_mono (μ:=μ) hs
    rw [measureReal_union hd hm] at h
    change μ.real A+stickLongestCDF U (μ:=μ) y≤stickLongestCDF U (μ:=μ) x at h
    linarith
  let y : ℕ→ℝ := fun n=>x-1/((n:ℝ)+1)
  have hy : Tendsto y atTop (𝓝 x) := by
    simpa only [y,sub_zero] using
      (tendsto_const_nhds (x:=x)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := (stickLongestCDF_continuousAt U hU hLaw hInd x hx).tendsto.comp hy
  have ht0 : Tendsto (fun n=>stickLongestCDF U (μ:=μ) x-stickLongestCDF U (μ:=μ) (y n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self] using (tendsto_const_nhds (x:=stickLongestCDF U (μ:=μ) x)).sub ht
  have hylt (n : ℕ) : y n<x := by
    dsimp [y]
    exact sub_lt_self _ (by positivity)
  have h₀ : μ.real A≤0 := ge_of_tendsto ht0 (Eventually.of_forall (fun n=>hle (y n) (hylt n)))
  have hz : μ A=0 := (measureReal_eq_zero_iff).mp (le_antisymm h₀ measureReal_nonneg)
  rw [ae_iff]
  simpa only [not_ne_iff] using hz

/-- Actual probabilities converge by dominated convergence of measurable
indicators; at positive thresholds the absence of a real atom is proved. Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem roundedLongest_cdf_limit (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (x : ℝ) (hx : 0<x) :
    Tendsto (fun n=>μ.real {ω | roundedLongest U n ω≤x}) atTop (𝓝 (stickLongestCDF U (μ:=μ) x)) := by
  let A (n : ℕ) : Set Ω := {ω | roundedLongest U n ω≤x}
  let B : Set Ω := {ω | stickLongest U ω≤x}
  have hm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_le (roundedLongest_measurable U hU n) measurable_const
  have hmB : MeasurableSet B := measurableSet_le (stickLongest_measurable U hU) measurable_const
  have ht : Tendsto (fun n=>∫ ω,(A n).indicator (fun _=>(1:ℝ)) ω ∂μ) atTop
      (𝓝 (∫ ω,B.indicator (fun _=>(1:ℝ)) ω ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>(1:ℝ))
      (fun n=>(measurable_const.indicator (hm n)).aestronglyMeasurable)
      (integrable_const _)
    · intro n
      exact ae_of_all _ (fun ω=>by by_cases hw : ω∈A n <;> simp [Set.indicator,hw])
    · filter_upwards [roundedLongest_ae_limit U hU hLaw hInd,stickLongest_no_atom U hU hLaw hInd x hx] with ω hw hn
      by_cases hy : stickLongest U ω<x
      · have he := hw.eventually (eventually_lt_nhds hy)
        apply tendsto_const_nhds.congr'
        filter_upwards [he] with n hn'
        have hA : ω∈A n := hn'.le
        have hB : ω∈B := hy.le
        simp [Set.indicator,hA,hB]
      · have hy' : x<stickLongest U ω := lt_of_le_of_ne (le_of_not_gt hy) hn.symm
        have he := hw.eventually (eventually_gt_nhds hy')
        apply tendsto_const_nhds.congr'
        filter_upwards [he] with n hn'
        have hA : ω∉A n := not_le_of_gt hn'
        have hB : ω∉B := not_le_of_gt hy'
        simp [Set.indicator,hA,hB]
  have he (n : ℕ) : (∫ ω,(A n).indicator (fun _=>(1:ℝ)) ω ∂μ)=μ.real (A n) :=
    integral_indicator_one (hm n)
  have heB : (∫ ω,B.indicator (fun _=>(1:ℝ)) ω ∂μ)=μ.real B := integral_indicator_one hmB
  simp_rw [he,heB] at ht
  exact ht

/-- The finite actual longest-permutation-cycle cutoff normalized by n. Math Workspace anchor: h-7a92d8b93d119e4d -/
def permutationLongestCDF (n : ℕ) (x : ℝ) : ℝ :=
  deletionUniformEvent (fun σ : Perm (Fin n)=>(longestCycle σ:ℝ)/n≤x)

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem permutationLongestCDF_cutoff (n : ℕ) (hn : 0<n) (x : ℝ) (hx : 0≤x) :
    permutationLongestCDF n x=shortCycleProbability n ⌊(n:ℝ)*x⌋₊ := by
  unfold permutationLongestCDF shortCycleProbability
  congr 1
  funext σ
  apply propext
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  rw [div_le_iff₀ hn',Nat.le_floor_iff (mul_nonneg hn'.le hx),mul_comm x]

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem permutationLongestCDF_limit_iid (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (x : ℝ) (hx : 0<x) :
    Tendsto (fun n=>permutationLongestCDF n x) atTop (𝓝 (stickDickman U (μ:=μ) (1/x))) := by
  rw [stickDickman_cdf U hU hLaw _ (by positivity : 0<1/x),one_div_one_div]
  refine (roundedLongest_cdf_limit U hU hLaw hInd x hx).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [roundedLongest_probability U hU hLaw hInd n hn x hx.le,
    permutationLongestCDF_cutoff n hn x hx.le]


/-- Uniqueness on the exact source domain [0,infinity): continuous initial
data and the genuine delay ODE determine each successive interval. Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem stickDickman_unique_nonnegative (hU : ∀ i,Measurable (U i))
    (hLaw : ∀ i,μ.map (U i)=stickUnitUniform) (hInd : iIndepFun U μ)
    (g : ℝ→ℝ) (hg : ContinuousOn g (Set.Ici 0))
    (hinit : ∀ v∈Set.Icc (0:ℝ) 1,g v=1)
    (hder : ∀ v>1,HasDerivAt g (-g (v-1)/v) v) :
    Set.EqOn g (stickDickman U (μ:=μ)) (Set.Ici 0) := by
  have hc := stickDickman_continuous U hU hLaw hInd
  have hind (n : ℕ) : ∀ v∈Set.Icc (0:ℝ) ((n:ℝ)+1),g v=stickDickman U (μ:=μ) v := by
    induction n with
    | zero =>
      intro v hv
      have hv' : v∈Set.Icc (0:ℝ) 1 := by simpa using hv
      rw [hinit v hv',stickDickman_initial U v hv'.2]
    | succ n ih =>
      intro v hv
      let a : ℝ := (n:ℝ)+1
      have ha : 1≤a := by
        dsimp [a]
        have h : 0≤(n:ℝ) := by positivity
        linarith
      by_cases hv' : v≤a
      · exact ih v ⟨hv.1,hv'⟩
      · have hav : a<v := lt_of_not_ge hv'
        have hvle : v≤a+1 := by simpa [a,Nat.cast_succ,add_assoc] using hv.2
        have hAt : g a=stickDickman U (μ:=μ) a := ih a ⟨by linarith,le_rfl⟩
        have hcont : ContinuousOn (fun t=>g t-stickDickman U (μ:=μ) t) (Set.Icc a v) :=
          (hg.mono (fun t ht=>show 0≤t from (by linarith [ht.1]))).sub hc.continuousOn
        have hd (t : ℝ) (ht : t∈Set.Ioo a v) :
            HasDerivAt (fun t=>g t-stickDickman U (μ:=μ) t) 0 t := by
          have ht1 : 1<t := ha.trans_lt ht.1
          have he := ih (t-1) ⟨by linarith,by linarith [ht.2,hvle]⟩
          have hh := (hder t ht1).sub (stickDickman_hasDerivAt U hU hLaw hInd t ht1)
          rw [he,sub_self] at hh
          exact hh
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hav.le hcont hd
          (show IntervalIntegrable (fun _ : ℝ=> (0:ℝ)) volume a v from intervalIntegrable_const)
        simp only [intervalIntegral.integral_zero] at h
        linarith
  intro v hv
  exact hind ⌈v⌉₊ v ⟨hv,(Nat.le_ceil v).trans (by linarith)⟩

/-- The exact independent probability space exists: countable product
of the actual normalized interval Lebesgue measure. Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem stickUnitUniform_probability : IsProbabilityMeasure stickUnitUniform := by
  constructor
  rw [stickUnitUniform,Measure.restrict_apply_univ,Real.volume_Ioo]
  norm_num

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
def canonicalStickUniformMeasure : Measure (ℕ→ℝ) :=
  Measure.infinitePi (fun _ : ℕ=>stickUnitUniform)

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem canonicalStickUniform_probability : IsProbabilityMeasure canonicalStickUniformMeasure := by
  letI : IsProbabilityMeasure stickUnitUniform := stickUnitUniform_probability
  unfold canonicalStickUniformMeasure
  infer_instance

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem canonicalStickUniform_marginal (j : ℕ) :
    canonicalStickUniformMeasure.map (fun z=>z j)=stickUnitUniform := by
  letI : IsProbabilityMeasure stickUnitUniform := stickUnitUniform_probability
  exact Measure.infinitePi_map_eval (fun _ : ℕ=>stickUnitUniform) j

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem canonicalStickUniform_iid :
    iIndepFun (fun j (z : ℕ→ℝ)=>z j) canonicalStickUniformMeasure := by
  letI : IsProbabilityMeasure stickUnitUniform := stickUnitUniform_probability
  exact iIndepFun_infinitePi (P:=fun _ : ℕ=>stickUnitUniform) (X:=fun _=>id) (fun _=>measurable_id)

/-- The particular continuous Dickman probability function on a fully
specified iid space; no existence assumption is left in the final law. Math Workspace anchor: h-7a92d8b93d119e4d -/
def canonicalStickDickman (v : ℝ) : ℝ :=
  stickDickman (fun j (z : ℕ→ℝ)=>z j) (μ:=canonicalStickUniformMeasure) v

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem canonicalStickDickman_continuous : Continuous canonicalStickDickman := by
  letI : IsProbabilityMeasure canonicalStickUniformMeasure := canonicalStickUniform_probability
  exact stickDickman_continuous _ (fun j=>measurable_pi_apply j) canonicalStickUniform_marginal canonicalStickUniform_iid

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem canonicalStickDickman_initial (v : ℝ) (hv : v∈Set.Icc (0:ℝ) 1) :
    canonicalStickDickman v=1 := stickDickman_initial _ _ hv.2

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem canonicalStickDickman_delay (v : ℝ) (hv : 1<v) :
    HasDerivAt canonicalStickDickman (-canonicalStickDickman (v-1)/v) v := by
  letI : IsProbabilityMeasure canonicalStickUniformMeasure := canonicalStickUniform_probability
  exact stickDickman_hasDerivAt _ (fun j=>measurable_pi_apply j) canonicalStickUniform_marginal canonicalStickUniform_iid v hv

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem canonicalStickDickman_unique (g : ℝ→ℝ) (hg : ContinuousOn g (Set.Ici 0))
    (hinit : ∀ v∈Set.Icc (0:ℝ) 1,g v=1)
    (hder : ∀ v>1,HasDerivAt g (-g (v-1)/v) v) :
    Set.EqOn g canonicalStickDickman (Set.Ici 0) := by
  letI : IsProbabilityMeasure canonicalStickUniformMeasure := canonicalStickUniform_probability
  exact stickDickman_unique_nonnegative _ (fun j=>measurable_pi_apply j)
    canonicalStickUniform_marginal canonicalStickUniform_iid g hg hinit hder

/-- The original unconditional theorem for every positive threshold, in
the actual uniform finite permutation probability. Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem permutationLongestCDF_dickman_limit (x : ℝ) (hx : 0<x) :
    Tendsto (fun n=>permutationLongestCDF n x) atTop (𝓝 (canonicalStickDickman (1/x))) := by
  letI : IsProbabilityMeasure canonicalStickUniformMeasure := canonicalStickUniform_probability
  exact permutationLongestCDF_limit_iid _ (fun j=>measurable_pi_apply j)
    canonicalStickUniform_marginal canonicalStickUniform_iid x hx

/-- Math Workspace anchor: h-7a92d8b93d119e4d -/
theorem permutationLongestCDF_dickman_half (x : ℝ) (hx : x∈Set.Icc (1/2:ℝ) 1) :
    Tendsto (fun n=>permutationLongestCDF n x) atTop (𝓝 (1+Real.log x)) := by
  letI : IsProbabilityMeasure canonicalStickUniformMeasure := canonicalStickUniform_probability
  have hx0 : 0<x := by linarith [hx.1]
  have hv : 1/x∈Set.Icc (1:ℝ) 2 :=
    ⟨(le_div_iff₀ hx0).mpr (by linarith [hx.2]),(div_le_iff₀ hx0).mpr (by linarith [hx.1])⟩
  have he := stickDickman_one_two (fun j (z : ℕ→ℝ)=>z j) (μ:=canonicalStickUniformMeasure)
    (fun j=>measurable_pi_apply j) canonicalStickUniform_marginal canonicalStickUniform_iid (1/x) hv
  change canonicalStickDickman (1/x)=_ at he
  have ht := permutationLongestCDF_dickman_limit x hx0
  rw [he,Real.log_div one_ne_zero hx0.ne',Real.log_one,zero_sub,sub_neg_eq_add] at ht
  exact ht

end
end MathLibrary.AnalyticCombinatorics
