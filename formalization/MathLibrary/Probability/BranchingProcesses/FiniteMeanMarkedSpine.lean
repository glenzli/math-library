import MathLibrary.Probability.BranchingProcesses.CriticalMarkedSpine

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology

namespace MathLibrary.Probability.BranchingProcesses

private def finiteMeanSpinePickEquiv : (Σ k : ℕ, Fin k) ≃ SpinePick where
  toFun z := ⟨(z.1,z.2.val),z.2.2⟩
  invFun z := ⟨z.val.1,⟨z.val.2,z.2⟩⟩
  left_inv := by rintro ⟨k,j⟩; rfl
  right_inv := by rintro ⟨⟨k,j⟩,h⟩;rfl

/-- For nonzero finite mean m, the actual marked offspring-pair mass
is p_k/m at each legal pair (k,j), rather than the unnormalized p_k
of the critical construction. -/
noncomputable def finite_mean_spine_pick_pmf (ν : Measure ℕ)
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) : PMF SpinePick :=
  ⟨fun z=>ν {z.val.1}*(offspring_mean ν)⁻¹,by
    have hs : (∑' z : SpinePick,ν {z.val.1})=offspring_mean ν := by
      rw [← finiteMeanSpinePickEquiv.tsum_eq (fun z=>ν {z.val.1})]
      change (∑' z : (Σ k : ℕ,Fin k),ν {z.1})=_
      rw [ENNReal.tsum_sigma (fun k (_ : Fin k)=>ν {k})]
      simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rfl
    have ht : (∑' z : SpinePick,ν {z.val.1}*(offspring_mean ν)⁻¹)=1 := by
      rw [ENNReal.tsum_mul_right,hs,ENNReal.mul_inv_cancel hm0 hmfin]
    exact ht ▸ ENNReal.summable.hasSum⟩

noncomputable def finite_mean_spine_pick_measure (ν : Measure ℕ)
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) : Measure SpinePick :=
  (finite_mean_spine_pick_pmf ν hm0 hmfin).toMeasure

instance finite_mean_spine_pick_probability (ν : Measure ℕ)
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    IsProbabilityMeasure (finite_mean_spine_pick_measure ν hm0 hmfin) :=
  PMF.toMeasure.isProbabilityMeasure _

theorem finite_mean_spine_pick_mass (ν : Measure ℕ)
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (z : SpinePick) :
    finite_mean_spine_pick_measure ν hm0 hmfin {z} = ν {z.val.1}*(offspring_mean ν)⁻¹ := by
  rw [finite_mean_spine_pick_measure,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rfl

/-- The first coordinate is genuinely size-biased by k/m. -/
theorem finite_mean_spine_pick_count_mass (ν : Measure ℕ)
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (k : ℕ) :
    finite_mean_spine_pick_measure ν hm0 hmfin {z | z.val.1=k} =
      (k:ℝ≥0∞)*ν {k}*(offspring_mean ν)⁻¹ := by
  let e : Fin k ↪ SpinePick :=
    ⟨fun j=>⟨(k,j.val),j.2⟩,fun i j h=>Fin.ext (congrArg (fun z : SpinePick=>z.val.2) h)⟩
  let F := (Finset.univ : Finset (Fin k)).map e
  have he : {z : SpinePick | z.val.1=k} = (↑F : Set SpinePick) := by
    ext z
    simp only [Set.mem_setOf_eq,Finset.mem_coe,F,Finset.mem_map,Finset.mem_univ,true_and]
    constructor
    · intro hz
      refine ⟨⟨z.val.2,?_⟩,?_⟩
      · rw [← hz];exact z.2
      · apply Subtype.ext
        exact Prod.ext hz.symm rfl
    · rintro ⟨j,rfl⟩
      rfl
  rw [he,finite_mean_spine_pick_measure,PMF.toMeasure_apply_finset,Finset.sum_map]
  change (∑ j : Fin k,ν {k}*(offspring_mean ν)⁻¹)=_
  simp [mul_assoc]

/-- Given an offspring count of positive probability, each legal child
is actually selected uniformly under the size-biased pair law. -/
theorem finite_mean_spine_pick_uniform (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (z : SpinePick) (hpos : ν {z.val.1} ≠0) :
    (ProbabilityTheory.cond (finite_mean_spine_pick_measure ν hm0 hmfin)
      {y | y.val.1=z.val.1}).real {z}=1/(z.val.1:ℝ) := by
  have he : {y : SpinePick | y.val.1=z.val.1} ∩ {z}={z} := by ext y;simp
  rw [Measure.real,ProbabilityTheory.cond_apply (Set.to_countable _).measurableSet,he,
    finite_mean_spine_pick_count_mass,finite_mean_spine_pick_mass,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_natCast,ENNReal.toReal_inv]
  have hz : (0:ℝ)<z.val.1 := by exact_mod_cast (show 0<z.val.1 from Nat.zero_lt_of_lt z.2)
  have hν : (ν {z.val.1}).toReal ≠0 := ENNReal.toReal_ne_zero.mpr ⟨hpos,measure_ne_top _ _⟩
  have hm : (offspring_mean ν).toReal≠0 := ENNReal.toReal_ne_zero.mpr ⟨hm0,hmfin⟩
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv]
  field_simp [hz.ne',hν,hm]

/-- Actual infinite marked tree: independent marked pairs at each depth
and independent complete original offspring family, using the established
ordered label/spine construction of chapter seven. -/
noncomputable def finite_mean_marked_spine_space (ν : Measure ℕ)
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    Measure ((ℕ → SpinePick) × (Label → ℕ)) :=
  (infinitePi fun _ : ℕ=>finite_mean_spine_pick_measure ν hm0 hmfin).prod
    (infinitePi fun _ : Label=>ν)

instance finite_mean_marked_spine_probability (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    IsProbabilityMeasure (finite_mean_marked_spine_space ν hm0 hmfin) := by
  unfold finite_mean_marked_spine_space
  infer_instance

theorem finite_mean_marked_spine_independent (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    IndepFun Prod.fst Prod.snd (finite_mean_marked_spine_space ν hm0 hmfin) :=
  indepFun_prod (X:=id) (Y:=id) measurable_id measurable_id

/-- Marked depth-j constraints are independent and each contributes
exactly the ordinary offspring probability multiplied by 1/m. -/
theorem finite_mean_spine_pick_prefix_mass (ν : Measure ℕ)
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (l : ℕ) (x : Label → ℕ) (w : Label) (hw : w∈generation_labels l x) :
    (infinitePi (fun _ : ℕ => finite_mean_spine_pick_measure ν hm0 hmfin)) (spine_pick_prefix_event l x w) =
      (offspring_mean ν)⁻¹^l * ∏ i ∈ Finset.range l,ν {x (w.take i)} := by
  rw [spine_pick_prefix_event,infinitePi_pi _ (fun _ _=>(Set.to_countable _).measurableSet)]
  have he (i : ℕ) (hi : i∈Finset.range l) :
      finite_mean_spine_pick_measure ν hm0 hmfin (spine_pick_constraint x w i)=
      ν {x (w.take i)}*(offspring_mean ν)⁻¹ := by
    let p : SpinePick := ⟨(x (w.take i),w[i]!),marked_path_next_valid l x w hw i (Finset.mem_range.mp hi)⟩
    have he : spine_pick_constraint x w i={p} := by
      ext z
      simp only [spine_pick_constraint,Set.mem_setOf_eq,Set.mem_singleton_iff]
      exact ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
    rw [he,finite_mean_spine_pick_mass]
  rw [Finset.prod_congr rfl he,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,mul_comm]

/-- A specified valid endpoint has mass precisely m^-l times its
original unmarked ordered prefix probability in the genuine process. -/
theorem finite_mean_marked_prefix_endpoint_mass (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (l : ℕ) (x : Label → ℕ) (w : Label) (hw : w∈generation_labels l x) :
    finite_mean_marked_spine_space ν hm0 hmfin
      {z | observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x
        ∧ marked_spine_label z.1 l=w} =
        (offspring_mean ν)⁻¹^l *
        (infinitePi (fun _ : Label=>ν)) {y | observed_prefix l y=observed_prefix l x} := by
  rw [marked_prefix_endpoint_event l x w hw,finite_mean_marked_spine_space,Measure.prod_prod,
    finite_mean_spine_pick_prefix_mass ν hm0 hmfin l x w hw,spine_offpath_prefix_event,infinitePi_pi _
    (fun _ _=>measurableSet_singleton _),original_prefix_mass,mul_assoc]
  have hi := marked_path_ancestor_injective l w ((mem_generation_labels l x w).mp hw).1
  have hprod : (∏ v ∈ marked_path_ancestors l w,ν {x v})=
      ∏ i ∈ Finset.range l,ν {x (w.take i)} := by
    rw [marked_path_ancestors,Finset.prod_image hi]
  rw [← hprod]
  have hfilter : (prefix_ancestors l x).filter (fun v=>v∈marked_path_ancestors l w)=
      marked_path_ancestors l w := by
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h=>h.2,fun h=>⟨marked_path_ancestors_subset l x w hw h,h⟩⟩
  have heq : (∏ v ∈ (prefix_ancestors l x).filter (fun v=>v∈marked_path_ancestors l w),ν {x v})=
      ∏ v ∈ marked_path_ancestors l w,ν {x v} := by rw [hfilter]
  rw [← heq,Finset.prod_filter_mul_prod_filter_not]


/-- Forgetting the endpoint adds exactly the actual generation count
over all legal present vertices and gives the density Z_l/m^l. -/
theorem finite_mean_marked_prefix_mass (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (l : ℕ) (x : Label → ℕ) :
    finite_mean_marked_spine_space ν hm0 hmfin
      {z | observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x} =
      (generation_size l x:ℝ≥0∞)*((offspring_mean ν)⁻¹^l *
        (infinitePi (fun _ : Label=>ν)) {y | observed_prefix l y=observed_prefix l x}) := by
  let E := fun w : Label=>{z : (ℕ → SpinePick) × (Label → ℕ) |
    observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x∧marked_spine_label z.1 l=w}
  have he : {z : (ℕ → SpinePick) × (Label → ℕ) |
      observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x} =
      ⋃ w ∈ generation_labels l x,E w := by
    ext z
    simp only [Set.mem_setOf_eq,Set.mem_iUnion,E]
    constructor
    · intro h
      refine ⟨marked_spine_label z.1 l,?_,h,rfl⟩
      have h' := (observed_prefix_eq_iff l _ _).mp h (marked_spine_label z.1 l)
        (by rw [marked_spine_length])
      exact (mem_generation_labels l x _).mpr ⟨marked_spine_length _ _,h'.mp (marked_spine_present _ _ _)⟩
    · rintro ⟨w,hw,h,he⟩
      exact h
  have hEd : (↑(generation_labels l x) : Set Label).PairwiseDisjoint E := by
    intro v hv w hw hd
    exact Set.disjoint_left.mpr fun z hv' hw'=>hd (hv'.2.symm.trans hw'.2)
  have hmE (w : Label) : MeasurableSet (E w) :=
    ((measurableSet_observed_prefix l {observed_prefix l x}).preimage measurable_marked_spine_family).inter
      ((measurableSet_marked_spine_endpoint l w).preimage measurable_fst)
  rw [he,measure_biUnion_finset hEd (fun w _=>hmE w)]
  have hsum : (∑ w ∈ generation_labels l x,finite_mean_marked_spine_space ν hm0 hmfin (E w)) =
      ∑ _w ∈ generation_labels l x,(offspring_mean ν)⁻¹^l *
        (infinitePi (fun _ : Label=>ν)) {y | observed_prefix l y=observed_prefix l x} :=
    Finset.sum_congr rfl fun w hw=>finite_mean_marked_prefix_endpoint_mass ν hm0 hmfin l x w hw
  rw [hsum,Finset.sum_const,card_generation_labels,nsmul_eq_mul]

/-- Actual normalized population in the original independent-label model. -/
noncomputable def finite_mean_growth_weight (ν : Measure ℕ) (l : ℕ) (x : Label → ℕ) : ℝ :=
  (generation_size l x:ℝ)/(offspring_mean ν).toReal^l

/-- Real normalized growth is measurable and finite-valued. -/
theorem measurable_finite_mean_growth_weight (ν : Measure ℕ) (l : ℕ) :
    Measurable (finite_mean_growth_weight ν l) :=
  ((measurable_of_countable (fun k : ℕ=>(k:ℝ))).comp (measurable_generation_size l)).div_const _

/-- Density with respect to the actual ordinary independent-label family,
including prefixes which have died out (mass zero). -/
noncomputable def finite_mean_generation_biased_measure (ν : Measure ℕ) (l : ℕ) :
    Measure (Label → ℕ) :=
  (infinitePi (fun _ : Label=>ν)).withDensity
    (fun x=>(generation_size l x:ℝ≥0∞)*(offspring_mean ν)⁻¹^l)

theorem finite_mean_marked_prefix_density_mass (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (l : ℕ) (x : Label → ℕ) :
    finite_mean_marked_spine_space ν hm0 hmfin
      {z | observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x} =
      finite_mean_generation_biased_measure ν l {y | observed_prefix l y=observed_prefix l x} := by
  rw [finite_mean_marked_prefix_mass]
  let A := {y : Label → ℕ | observed_prefix l y=observed_prefix l x}
  have hA : MeasurableSet A := measurableSet_observed_prefix l {observed_prefix l x}
  rw [finite_mean_generation_biased_measure,withDensity_apply _ hA,
    setLIntegral_congr_fun hA (g:=fun _=>(generation_size l x:ℝ≥0∞)*(offspring_mean ν)⁻¹^l)
      (fun y hy=>by rw [generation_size_eq_of_prefix_eq l hy]),setLIntegral_const,mul_assoc]

/-- The density identity extends to every event of the complete
actual observed finite prefix, not merely individual chosen cylinders. -/
theorem finite_mean_marked_prefix_marginal (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (l : ℕ) (B : Set (ObservedPrefix l)) :
    finite_mean_marked_spine_space ν hm0 hmfin
      ((fun z=>observed_prefix l (marked_spine_family z.1 z.2)) ⁻¹' B) =
      finite_mean_generation_biased_measure ν l ((observed_prefix l) ⁻¹' B) := by
  let E := fun T : B=>{z : (ℕ → SpinePick) × (Label → ℕ) |
    observed_prefix l (marked_spine_family z.1 z.2)=T.val}
  let F := fun T : B=>{y : Label → ℕ | observed_prefix l y=T.val}
  have hE : (fun z=>observed_prefix l (marked_spine_family z.1 z.2)) ⁻¹' B=⋃ T,E T := by
    ext z
    simp only [Set.mem_preimage,Set.mem_iUnion,E,Set.mem_setOf_eq]
    exact ⟨fun h=>⟨⟨_,h⟩,rfl⟩,fun ⟨T,he⟩=>he.symm ▸ T.2⟩
  have hF : observed_prefix l ⁻¹' B=⋃ T,F T := by
    ext y
    simp only [Set.mem_preimage,Set.mem_iUnion,F,Set.mem_setOf_eq]
    exact ⟨fun h=>⟨⟨_,h⟩,rfl⟩,fun ⟨T,he⟩=>he.symm ▸ T.2⟩
  have hEd : Pairwise (Function.onFun Disjoint E) := by
    intro T S hTS
    exact Set.disjoint_left.mpr fun z hz hz'=>hTS (Subtype.ext (hz.symm.trans hz'))
  have hFd : Pairwise (Function.onFun Disjoint F) := by
    intro T S hTS
    exact Set.disjoint_left.mpr fun y hy hy'=>hTS (Subtype.ext (hy.symm.trans hy'))
  have hmE (T : B) : MeasurableSet (E T) :=
    (measurableSet_observed_prefix l {T.val}).preimage measurable_marked_spine_family
  have hmF (T : B) : MeasurableSet (F T) := measurableSet_observed_prefix l {T.val}
  rw [hE,hF,measure_iUnion hEd hmE,measure_iUnion hFd hmF]
  congr 1
  funext T
  by_cases hT : ∃ x : Label → ℕ,observed_prefix l x=T.val
  · obtain ⟨x,hx⟩ := hT
    simpa [E,F,hx] using finite_mean_marked_prefix_density_mass ν hm0 hmfin l x
  · have hE0 : E T=∅ := by
      ext z
      simp only [E,Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      exact fun hz=>hT ⟨marked_spine_family z.1 z.2,hz⟩
    have hF0 : F T=∅ := by
      ext y
      simp only [F,Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      exact fun hy=>hT ⟨y,hy⟩
    rw [hE0,hF0,measure_empty,measure_empty]

/-- Every finite-prefix marked probability is the actual expectation
of W_l times the original event indicator in the ordinary tree. -/
theorem finite_mean_marked_prefix_weighted_expectation (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (l : ℕ) (B : Set (ObservedPrefix l)) :
    (finite_mean_marked_spine_space ν hm0 hmfin).real
      ((fun z=>observed_prefix l (marked_spine_family z.1 z.2)) ⁻¹' B) =
      ∫ x,(observed_prefix l ⁻¹' B).indicator (finite_mean_growth_weight ν l) x
        ∂(infinitePi fun _ : Label=>ν) := by
  let A := (observed_prefix l) ⁻¹' B
  have hA : MeasurableSet A := measurableSet_observed_prefix l B
  have hf : Measurable (fun x : Label → ℕ=>(generation_size l x:ℝ≥0∞)*(offspring_mean ν)⁻¹^l) :=
    ((measurable_of_countable fun k : ℕ=>(k:ℝ≥0∞)).comp (measurable_generation_size l)).mul_const _
  have hfin : ∀ x : Label → ℕ,(generation_size l x:ℝ≥0∞)*(offspring_mean ν)⁻¹^l<∞ :=
    fun x=>ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (lt_top_iff_ne_top.mpr
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hm0)))
  rw [Measure.real,finite_mean_marked_prefix_marginal ν hm0 hmfin l B,
    finite_mean_generation_biased_measure,withDensity_apply _ hA,integral_indicator hA,
    ← integral_toReal hf.aemeasurable (ae_of_all _ hfin)]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>by
    change ((generation_size l x:ℝ≥0∞)*(offspring_mean ν)⁻¹^l).toReal=finite_mean_growth_weight ν l x
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.toReal_inv]
    simp [finite_mean_growth_weight,div_eq_mul_inv,inv_pow]

/-- On every positive-mass observed prefix, the actual marked endpoint
is uniform over its actual generation-l vertices. -/
theorem finite_mean_marked_prefix_endpoint_uniform (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (l : ℕ) (x : Label → ℕ) (w : Label) (hw : w∈generation_labels l x)
    (hpos : finite_mean_marked_spine_space ν hm0 hmfin
      {z | observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x}≠0) :
    (ProbabilityTheory.cond (finite_mean_marked_spine_space ν hm0 hmfin)
      {z | observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x}).real
      {z | marked_spine_label z.1 l=w}=1/(generation_size l x:ℝ) := by
  let A := {z : (ℕ → SpinePick) × (Label → ℕ) |
    observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x}
  have hA : MeasurableSet A :=
    (measurableSet_observed_prefix l {observed_prefix l x}).preimage measurable_marked_spine_family
  have hP := finite_mean_marked_prefix_mass ν hm0 hmfin l x
  have hE := finite_mean_marked_prefix_endpoint_mass ν hm0 hmfin l x w hw
  let P := infinitePi (fun _ : Label=>ν)
  let M := (offspring_mean ν)⁻¹^l*P {y | observed_prefix l y=observed_prefix l x}
  have hmass : finite_mean_marked_spine_space ν hm0 hmfin A=(generation_size l x:ℝ≥0∞)*M := hP
  have hM : M≠0 := fun he=>hpos (by rw [hmass,he,mul_zero])
  have hMt : M≠∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hm0)) (measure_ne_top _ _)
  have hMr : M.toReal≠0 := ENNReal.toReal_ne_zero.mpr ⟨hM,hMt⟩
  have hz : (0:ℝ)<generation_size l x := by
    exact_mod_cast (show 0<generation_size l x from by rw [← card_generation_labels];exact Finset.card_pos.mpr ⟨w,hw⟩)
  rw [Measure.real,ProbabilityTheory.cond_apply hA,hmass]
  change (((generation_size l x:ℝ≥0∞)*M)⁻¹ *
      finite_mean_marked_spine_space ν hm0 hmfin
      {z | observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x ∧
        marked_spine_label z.1 l=w}).toReal=_
  rw [hE]
  change (((generation_size l x:ℝ≥0∞)*M)⁻¹ * M).toReal=_
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_natCast]
  field_simp [hz.ne',hMr]


/-- Marginalizing the independent ordinary labels leaves exactly the
infinite product of the true normalized marked-pair law. -/
theorem finite_mean_marked_pick_stream_law (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    (finite_mean_marked_spine_space ν hm0 hmfin).map Prod.fst =
      infinitePi (fun _ : ℕ=>finite_mean_spine_pick_measure ν hm0 hmfin) := by
  rw [finite_mean_marked_spine_space,Measure.map_fst_prod,measure_univ,one_smul]

theorem finite_mean_marked_pick_coordinate_law (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (n : ℕ) :
    (finite_mean_marked_spine_space ν hm0 hmfin).map
      (fun z=>z.1 n)=finite_mean_spine_pick_measure ν hm0 hmfin := by
  calc
    _ = ((finite_mean_marked_spine_space ν hm0 hmfin).map Prod.fst).map
        (fun S : ℕ→SpinePick=>S n) := (Measure.map_map (measurable_pi_apply n) measurable_fst).symm
    _ = _ := by rw [finite_mean_marked_pick_stream_law ν hm0 hmfin,infinitePi_map_eval]

theorem finite_mean_marked_pick_coordinates_independent (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    iIndepFun (fun n (z : (ℕ → SpinePick) × (Label → ℕ))=>z.1 n)
      (finite_mean_marked_spine_space ν hm0 hmfin) := by
  have hm (n : ℕ) : Measurable (fun z : (ℕ→SpinePick) × (Label→ℕ)=>z.1 n) :=
    (measurable_pi_apply n).comp measurable_fst
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mpr
  simp_rw [finite_mean_marked_pick_coordinate_law ν hm0 hmfin]
  exact finite_mean_marked_pick_stream_law ν hm0 hmfin

/-- The actual normalized generation-bias measure is a probability
measure, not an artificially unnormalized prefix weight. -/
theorem finite_mean_generation_biased_probability (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (l : ℕ) :
    IsProbabilityMeasure (finite_mean_generation_biased_measure ν l) := by
  have h := finite_mean_marked_prefix_marginal ν hm0 hmfin l Set.univ
  simp only [preimage_univ,measure_univ] at h
  exact ⟨h.symm⟩

/-- The actual nonnegative normalized count has a true finite first
moment; the mean equals one for every generation. -/
theorem finite_mean_growth_weight_integrable (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (l : ℕ) :
    Integrable (finite_mean_growth_weight ν l) (infinitePi fun _ : Label=>ν) := by
  have h := (finite_mean_generation_biased_probability ν hm0 hmfin l).measure_univ
  rw [finite_mean_generation_biased_measure,withDensity_apply _
    MeasurableSet.univ,setLIntegral_univ] at h
  have hf : Measurable (fun x : Label → ℕ=>(generation_size l x:ℝ≥0∞)*(offspring_mean ν)⁻¹^l) :=
    ((measurable_of_countable fun k : ℕ=>(k:ℝ≥0∞)).comp (measurable_generation_size l)).mul_const _
  have hI := integrable_toReal_of_lintegral_ne_top hf.aemeasurable (h.trans_ne ENNReal.one_ne_top)
  simpa [finite_mean_growth_weight,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,
    ENNReal.toReal_inv,div_eq_mul_inv,inv_pow] using hI

theorem finite_mean_growth_weight_expectation (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (l : ℕ) :
    (∫ x,finite_mean_growth_weight ν l x ∂(infinitePi fun _ : Label=>ν))=1 := by
  have h := finite_mean_marked_prefix_weighted_expectation ν hm0 hmfin l Set.univ
  simpa only [preimage_univ,probReal_univ,indicator_univ] using h.symm

/-- Proposition 12.1: on the actual infinite noncritical spine
construction, forgetting the mark weights each complete observed ordered
prefix event by its authentic W_l; conditional on such a positive-mass
prefix, each actual endpoint is uniform. The spine is a genuine infinite
path. The positive finite-mean assumptions also cover the textbook's
supercritical case without requiring a second moment. -/
theorem finite_mean_marked_tree_weighted_prefix (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    (∀ l (B : Set (ObservedPrefix l)),
      (finite_mean_marked_spine_space ν hm0 hmfin).real
        ((fun z=>observed_prefix l (marked_spine_family z.1 z.2)) ⁻¹' B) =
        ∫ x,(observed_prefix l ⁻¹' B).indicator (finite_mean_growth_weight ν l) x
          ∂(infinitePi fun _ : Label=>ν)) ∧
    (∀ l x w, w∈generation_labels l x→
      finite_mean_marked_spine_space ν hm0 hmfin
        {z | observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x}≠0→
      (ProbabilityTheory.cond (finite_mean_marked_spine_space ν hm0 hmfin)
        {z | observed_prefix l (marked_spine_family z.1 z.2)=observed_prefix l x}).real
        {z | marked_spine_label z.1 l=w}=1/(generation_size l x:ℝ)) ∧
    (∀ z : (ℕ → SpinePick) × (Label → ℕ),
      InfiniteDownPath (marked_spine_family z.1 z.2) (marked_spine_label z.1)) :=
  ⟨finite_mean_marked_prefix_weighted_expectation ν hm0 hmfin,
    finite_mean_marked_prefix_endpoint_uniform ν hm0 hmfin,
    fun z=>marked_spine_is_infinite_path z.1 z.2⟩

end MathLibrary.Probability.BranchingProcesses
