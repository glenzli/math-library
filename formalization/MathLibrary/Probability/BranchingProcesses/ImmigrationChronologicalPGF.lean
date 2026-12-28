import MathLibrary.Probability.BranchingProcesses.NearCriticalFixedTime
import MathLibrary.Probability.BranchingProcesses.CriticalPrefixBias
import Mathlib.Probability.Independence.Integration
import Mathlib.Algebra.BigOperators.Intervals

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology MeasureTheory

namespace MathLibrary.Probability.BranchingProcesses

/-- Potential independent labeled ancestor trees, a countably infinite
stream so no bound is placed on the number of immigrants in a batch. -/
abbrev ImmigrationRootStream := ℕ → Label → ℕ

/-- A batch consists of its random count and a stream of independent
potential ancestor trees. -/
abbrev ImmigrationBatchSpace := ℕ × ImmigrationRootStream

/-- All initial and immigrant trees are realized on a single space:
the first component gives initial ancestors and the second component
gives cohorts, indexed by their chronological birth generation minus one. -/
abbrev ImmigrationChronologicalSpace := ImmigrationRootStream × (ℕ → ImmigrationBatchSpace)

noncomputable def immigration_root_tree_measure (ν : Measure ℕ) : Measure (Label→ℕ) :=
  infinitePi fun _ : Label=>ν

noncomputable def immigration_root_stream_measure (ν : Measure ℕ) : Measure ImmigrationRootStream :=
  infinitePi fun _ : ℕ=>immigration_root_tree_measure ν

noncomputable def immigration_batch_measure (ν ι : Measure ℕ) : Measure ImmigrationBatchSpace :=
  ι.prod (immigration_root_stream_measure ν)

noncomputable def immigration_chronological_measure (ν ι : Measure ℕ) :
    Measure ImmigrationChronologicalSpace :=
  (immigration_root_stream_measure ν).prod (infinitePi fun _ : ℕ=>immigration_batch_measure ν ι)

instance immigration_root_tree_probability (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (immigration_root_tree_measure ν) := by
  unfold immigration_root_tree_measure
  infer_instance

instance immigration_root_stream_probability (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (immigration_root_stream_measure ν) := by
  unfold immigration_root_stream_measure
  infer_instance

instance immigration_batch_probability (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] :
    IsProbabilityMeasure (immigration_batch_measure ν ι) := by
  unfold immigration_batch_measure
  infer_instance

instance immigration_chronological_probability (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] :
    IsProbabilityMeasure (immigration_chronological_measure ν ι) := by
  unfold immigration_chronological_measure
  infer_instance

/-- The genuine chronological cohort array is independently distributed
under the full product process. Its count coordinate has the specified
immigration law, independent across times. -/
theorem immigration_cohort_coordinate_law (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (i : ℕ) :
    (immigration_chronological_measure ν ι).map (fun z=>z.2 i)=immigration_batch_measure ν ι := by
  unfold immigration_chronological_measure
  change Measure.map ((fun S : ℕ→ImmigrationBatchSpace=>S i) ∘ Prod.snd)
    ((immigration_root_stream_measure ν).prod (infinitePi fun _ : ℕ=>immigration_batch_measure ν ι))=_
  rw [← Measure.map_map (measurable_pi_apply i) measurable_snd,
    Measure.map_snd_prod,measure_univ,one_smul,infinitePi_map_eval]

theorem immigration_cohorts_independent (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] :
    iIndepFun (fun i : ℕ=>fun z : ImmigrationChronologicalSpace=>z.2 i)
      (immigration_chronological_measure ν ι) := by
  have hme (i : ℕ) : Measurable (fun z : ImmigrationChronologicalSpace=>z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map hme).mpr
  change (immigration_chronological_measure ν ι).map Prod.snd =
    infinitePi (fun i : ℕ=>(immigration_chronological_measure ν ι).map (fun z=>z.2 i))
  simp_rw [immigration_cohort_coordinate_law]
  unfold immigration_chronological_measure
  rw [Measure.map_snd_prod,measure_univ,one_smul]

theorem immigration_birth_counts_iid (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] :
    iIndepFun (fun i : ℕ=>fun z : ImmigrationChronologicalSpace=>(z.2 i).1)
      (immigration_chronological_measure ν ι) ∧
    ∀ i : ℕ,(immigration_chronological_measure ν ι).map (fun z=>(z.2 i).1)=ι := by
  refine ⟨(immigration_cohorts_independent ν ι).comp (fun _=>Prod.fst) (fun _=>measurable_fst),?_⟩
  intro i
  change (immigration_chronological_measure ν ι).map (Prod.fst ∘ (fun z=>z.2 i))=_
  rw [← Measure.map_map measurable_fst ((measurable_pi_apply i).comp measurable_snd),
    immigration_cohort_coordinate_law,immigration_batch_measure,Measure.map_fst_prod,measure_univ,one_smul]

/-- Actual population of the first d independent root trees at age j. -/
def immigration_root_count (d j : ℕ) (S : ImmigrationRootStream) : ℕ :=
  ∑ i ∈ Finset.range d,generation_size j (S i)

theorem measurable_immigration_root_count (d j : ℕ) :
    Measurable (immigration_root_count d j) :=
  Finset.measurable_sum _ fun i _=>(measurable_generation_size j).comp (measurable_pi_apply i)

/-- Actual count of the realized number of roots in one immigrant batch. -/
def immigration_batch_count (j : ℕ) (z : ImmigrationBatchSpace) : ℕ :=
  immigration_root_count z.1 j z.2

theorem measurable_immigration_batch_count (j : ℕ) : Measurable (immigration_batch_count j) := by
  intro A hA
  have he : immigration_batch_count j ⁻¹' A=
      ⋃ d : ℕ,({d}:Set ℕ) ×ˢ (immigration_root_count d j ⁻¹' A) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_prod,Set.mem_singleton_iff,immigration_batch_count]
    constructor
    · intro h
      exact ⟨z.1,rfl,h⟩
    · rintro ⟨d,hd,h⟩
      rw [hd]
      exact h
  rw [he]
  exact MeasurableSet.iUnion fun d=>(measurableSet_singleton d).prod
    (hA.preimage (measurable_immigration_root_count d j))

/-- The next generation really is the total offspring count of actual
present labels: formula by cutting each root tree at its current age. -/
theorem immigration_root_count_next_children (d j : ℕ) (S : ImmigrationRootStream) :
    immigration_root_count d (j+1) S =
      ∑ i∈Finset.range d,∑ v∈generation_labels j (S i),S i v := by
  unfold immigration_root_count
  apply Finset.sum_congr rfl
  intro i _
  rw [generation_size_cut j 1]
  apply Finset.sum_congr rfl
  intro v _
  simp [generation_size]

/-- Chronological population: after k reproductions, the cohort born at
time i+1 has age k-1-i. The newest cohort is counted at age zero. This
definition on one entire infinite space constructs all generations jointly. -/
def immigration_population (d k : ℕ) (z : ImmigrationChronologicalSpace) : ℕ :=
  immigration_root_count d k z.1 +
    ∑ i ∈ Finset.range k,immigration_batch_count (k-1-i) (z.2 i)

theorem measurable_immigration_population (d k : ℕ) : Measurable (immigration_population d k) :=
  ((measurable_immigration_root_count d k).comp measurable_fst).add
    (Finset.measurable_sum _ fun i _ => (measurable_immigration_batch_count (k-1-i)).comp
      ((measurable_pi_apply i).comp measurable_snd))

theorem immigration_root_count_zero_age (d : ℕ) (S : ImmigrationRootStream) :
    immigration_root_count d 0 S=d := by
  simp [immigration_root_count,generation_size]

theorem immigration_batch_count_zero_age (z : ImmigrationBatchSpace) :
    immigration_batch_count 0 z=z.1 :=
  immigration_root_count_zero_age _ _

theorem immigration_population_zero (d : ℕ) (z : ImmigrationChronologicalSpace) :
    immigration_population d 0 z=d := by
  simp [immigration_population,immigration_root_count_zero_age]

theorem immigration_population_succ_birth (d k : ℕ) (z : ImmigrationChronologicalSpace) :
    immigration_population d (k+1) z=
      immigration_root_count d (k+1) z.1 +
        (∑ i ∈ Finset.range k,immigration_batch_count (k-i) (z.2 i))+(z.2 k).1 := by
  unfold immigration_population
  rw [Finset.sum_range_succ]
  simp [immigration_batch_count_zero_age,add_assoc]

/-- Pathwise reproduction-before-immigration rule on the actual shared
infinite genealogical space, with all current parent labels counted
exactly once and the newly arriving batch not reproduced early. -/
theorem immigration_population_next_children (d k : ℕ) (z : ImmigrationChronologicalSpace) :
    immigration_population d (k+1) z =
      (∑ i∈Finset.range d,∑ v∈generation_labels k (z.1 i),z.1 i v) +
      (∑ i∈Finset.range k,∑ r∈Finset.range (z.2 i).1,
        ∑ v∈generation_labels (k-1-i) ((z.2 i).2 r),(z.2 i).2 r v) + (z.2 k).1 := by
  rw [immigration_population_succ_birth,immigration_root_count_next_children]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  unfold immigration_batch_count
  rw [show k-i=k-1-i+1 by have := Finset.mem_range.mp hi; omega,
    immigration_root_count_next_children]

/-- Coordinate product integral on a genuinely iid stream. This local
proof directly reuses Mathlib independence and integration rather
than assuming factorization of the model's population counts. -/
private theorem immigration_stream_integral_prod {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ) (f : ℕ→Ω→ℝ)
    (hf : ∀ i,Measurable (f i)) :
    (∫ S : ℕ→Ω,∏ i∈Finset.range d,f i (S i) ∂infinitePi (fun _ : ℕ=>P)) =
      ∏ i∈Finset.range d,∫ x,f i x ∂P := by
  let μ := infinitePi fun _ : ℕ=>P
  let X := fun (i : Fin d) (S : ℕ→Ω)=>S i.val
  have hme (i : Fin d) : Measurable (X i) := measurable_pi_apply _
  have hX : iIndepFun X μ :=
    (iIndepFun_infinitePi (P:=fun _ : ℕ=>P) (fun _=>measurable_id)).precomp
      (show Function.Injective (fun i : Fin d=>i.val) from Fin.val_injective)
  have h := hX.integral_fun_prod_comp (f:=fun i : Fin d=>f i.val)
    (fun i=>(hme i).aemeasurable) (fun i=>(hf i).aestronglyMeasurable)
  simp only [X] at h
  have hprod : (fun S : ℕ→Ω=>∏ i : Fin d,f i.val (S i.val))=
      (fun S : ℕ→Ω=>∏ i∈Finset.range d,f i (S i)) :=
    funext fun S=>Fin.prod_univ_eq_prod_range (fun i=>f i (S i)) d
  rw [hprod] at h
  have he (i : ℕ) : (∫ S : ℕ→Ω,f i (S i) ∂μ) = ∫ x,f i x ∂P := by
    rw [← integral_map (measurable_pi_apply i).aemeasurable (hf i).aestronglyMeasurable,
      infinitePi_map_eval]
  simp_rw [he] at h
  rw [Fin.prod_univ_eq_prod_range (fun i=>∫ x,f i x ∂P) d] at h
  exact h

private theorem immigration_pgf_mem_Icc (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (j : ℕ) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    (pgf (fun i=>ν.real {i}))^[j] s∈Set.Icc 0 1 :=
  ((pgf_properties (fun _=>measureReal_nonneg) (offspring_mass_hasSum ν)).1.iterate j) hs

theorem immigration_root_count_pgf (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (d j : ℕ) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    (∫ S,s^(immigration_root_count d j S) ∂immigration_root_stream_measure ν) =
      ((pgf (fun i=>ν.real {i}))^[j] s)^d := by
  let P := immigration_root_tree_measure ν
  let f := fun (_ : ℕ) (x : Label→ℕ)=>s^generation_size j x
  have hme (i : ℕ) : Measurable (f i) :=
    (measurable_of_countable (fun k : ℕ=>s^k)).comp (measurable_generation_size j)
  have he : (fun S : ImmigrationRootStream=>s^(immigration_root_count d j S)) =
      (fun S : ImmigrationRootStream=>∏ i∈Finset.range d, f i (S i)) := by
    funext S
    exact (Finset.prod_pow_eq_pow_sum _ _ _).symm
  unfold immigration_root_stream_measure
  rw [he,immigration_stream_integral_prod P d f hme]
  have hpgf : (∫ x : Label→ℕ,f 0 x ∂P) = (pgf (fun i=>ν.real {i}))^[j] s := by
    exact generation_pgf_eq_iterate P ν (fun v x=>x v) (fun v=>measurable_pi_apply v)
      (iIndepFun_infinitePi (P:=fun _ : Label=>ν) (fun _=>measurable_id))
      (fun v=>infinitePi_map_eval _ _) j hs
  have he' (i : ℕ) : (∫ x,f i x ∂P)=(pgf (fun i=>ν.real {i}))^[j] s := hpgf
  simp_rw [he']
  simp

/-- Fixed-size slice: the batch count d is held fixed, and all d true
independent root trees are still sampled from their original law. -/
theorem immigration_batch_pgf_slice (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (d j : ℕ) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    (∫ S,s^(immigration_batch_count j (d,S)) ∂immigration_root_stream_measure ν)=
      ((pgf (fun i=>ν.real {i}))^[j] s)^d :=
  immigration_root_count_pgf ν d j hs

/-- True conditional expectation of a batch PGF given its random
immigration count: finite-size slice PGFs are not just formal powers. -/
theorem immigration_batch_conditional_pgf (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι]
    (j : ℕ) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    (immigration_batch_measure ν ι)[(fun z=>s^(immigration_batch_count j z)) |
      MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[immigration_batch_measure ν ι]
    (fun z=>((pgf (fun i=>ν.real {i}))^[j] s)^z.1) := by
  let Q := immigration_batch_measure ν ι
  have hle : MeasurableSpace.comap (Prod.fst : ImmigrationBatchSpace→ℕ) inferInstance ≤
      (inferInstance : MeasurableSpace ImmigrationBatchSpace) :=
    (show Measurable (Prod.fst : ImmigrationBatchSpace→ℕ) from measurable_fst).comap_le
  let f := fun z : ImmigrationBatchSpace=>s^(immigration_batch_count j z)
  let q := (pgf (fun i=>ν.real {i}))^[j] s
  let g := fun z : ImmigrationBatchSpace=>q^z.1
  have hq := immigration_pgf_mem_Icc ν j hs
  have hf : Integrable f Q :=
    Integrable.of_bound ((measurable_of_countable (fun k : ℕ=>s^k)).comp
      (measurable_immigration_batch_count j)).aestronglyMeasurable 1
      (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (pow_nonneg hs.1 _)]; exact pow_le_one₀ hs.1 hs.2)
  have hgme : Measurable[MeasurableSpace.comap (Prod.fst : ImmigrationBatchSpace→ℕ) inferInstance] g := (measurable_of_countable (fun d : ℕ=>q^d)).comp
    (measurable_iff_comap_le.mpr le_rfl)
  have hg : Integrable g Q :=
    Integrable.of_bound (hgme.mono hle le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (pow_nonneg hq.1 _)]; exact pow_le_one₀ hq.1 hq.2)
  have hQ : SigmaFinite (Q.trim hle) := by infer_instance
  change Q[f|MeasurableSpace.comap (Prod.fst : ImmigrationBatchSpace→ℕ) inferInstance]=ᵐ[Q] g
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hle hf
    (fun A _ _=>hg.integrableOn) ?_ hgme.stronglyMeasurable.aestronglyMeasurable
  intro A hA _
  obtain ⟨B,hB,rfl⟩ := (MeasurableSpace.measurableSet_comap).mp hA
  have hA' : MeasurableSet (Prod.fst ⁻¹' B : Set ImmigrationBatchSpace) := hB.preimage measurable_fst
  rw [← integral_indicator hA',← integral_indicator hA']
  have hfg : ∀ d : ℕ,
      (∫ S : ImmigrationRootStream,(Prod.fst ⁻¹' B : Set ImmigrationBatchSpace).indicator f (d,S)
        ∂immigration_root_stream_measure ν)=
      (∫ S : ImmigrationRootStream,(Prod.fst ⁻¹' B : Set ImmigrationBatchSpace).indicator g (d,S)
        ∂immigration_root_stream_measure ν) := by
    intro d
    by_cases hd : d∈B
    · simp only [Set.indicator,Set.mem_preimage,hd,if_true]
      exact (immigration_batch_pgf_slice ν d j hs).trans (by simp [g,q])
    · simp only [Set.indicator,Set.mem_preimage,hd,if_false]
  unfold Q immigration_batch_measure
  rw [integral_prod _ (hg.indicator hA'),integral_prod _ (hf.indicator hA')]
  apply integral_congr_ae
  exact ae_of_all _ fun d=>(hfg d).symm

/-- Real batch PGF, after integrating over its actual random count law
without any assumption on its variance or support. -/
theorem immigration_batch_pgf (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι]
    (j : ℕ) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    (∫ z,s^(immigration_batch_count j z) ∂immigration_batch_measure ν ι)=
      pgf (fun i=>ι.real {i}) ((pgf (fun i=>ν.real {i}))^[j] s) := by
  let f := fun z : ImmigrationBatchSpace=>s^(immigration_batch_count j z)
  have hf : Integrable f (immigration_batch_measure ν ι) :=
    Integrable.of_bound ((measurable_of_countable (fun k : ℕ=>s^k)).comp
      (measurable_immigration_batch_count j)).aestronglyMeasurable 1
      (ae_of_all _ fun z=>by rw [Real.norm_of_nonneg (pow_nonneg hs.1 _)]; exact pow_le_one₀ hs.1 hs.2)
  unfold immigration_batch_measure at hf ⊢
  rw [integral_prod f hf]
  simp_rw [show ∀ d : ℕ,(∫ S,f (d,S) ∂immigration_root_stream_measure ν)=
    ((pgf (fun i=>ν.real {i}))^[j] s)^d from fun d=>immigration_batch_pgf_slice ν d j hs]
  let q := (pgf (fun i=>ν.real {i}))^[j] s
  have hq := immigration_pgf_mem_Icc ν j hs
  have hI : Integrable (fun d : ℕ=>q^d) ι :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun d=>by rw [Real.norm_of_nonneg (pow_nonneg hq.1 _)]; exact pow_le_one₀ hq.1 hq.2)
  change (∫ d : ℕ,q^d ∂ι)=pgf (fun i=>ι.real {i}) q
  rw [integral_countable hI]
  rfl

/-- Actual generating function of the chronological birth cohorts.
The product's ages are reversed into exactly 0,...,k-1. -/
theorem immigration_chronological_pgf (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι]
    (d k : ℕ) {s : ℝ} (hs : s∈Set.Icc 0 1) :
    (∫ z,s^(immigration_population d k z) ∂immigration_chronological_measure ν ι)=
      ((pgf (fun i=>ν.real {i}))^[k] s)^d*
      ∏ j∈Finset.range k,pgf (fun i=>ι.real {i}) ((pgf (fun i=>ν.real {i}))^[j] s) := by
  let P := immigration_root_stream_measure ν
  let Q := immigration_batch_measure ν ι
  let f := fun S : ImmigrationRootStream=>s^(immigration_root_count d k S)
  let g := fun i : ℕ=>fun z : ImmigrationBatchSpace=>s^(immigration_batch_count (k-1-i) z)
  have hme (i : ℕ) : Measurable (g i) :=
    (measurable_of_countable (fun j : ℕ=>s^j)).comp (measurable_immigration_batch_count _)
  have he (z : ImmigrationChronologicalSpace) : s^(immigration_population d k z)=
      f z.1*(∏ i∈Finset.range k,g i (z.2 i)) := by
    rw [immigration_population,pow_add,← Finset.prod_pow_eq_pow_sum]
  unfold immigration_chronological_measure
  simp_rw [he]
  rw [integral_prod_mul f (fun S : ℕ→ImmigrationBatchSpace=>∏ i∈Finset.range k,g i (S i)),
    immigration_root_count_pgf ν d k hs,immigration_stream_integral_prod Q k g hme]
  have hpg (i : ℕ) : (∫ z,g i z ∂Q)=
      pgf (fun j=>ι.real {j}) ((pgf (fun j=>ν.real {j}))^[k-1-i] s) :=
    immigration_batch_pgf ν ι _ hs
  simp_rw [hpg]
  congr 1
  exact Finset.prod_range_reflect (fun j=>pgf (fun i=>ι.real {i}) ((pgf (fun i=>ν.real {i}))^[j] s)) k

/-- The normalized chronological population distribution is the genuine
pushforward of the whole common genealogy, not a transform-only law. -/
noncomputable def immigration_scaled_law (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (d k n : ℕ) : ProbabilityMeasure ℝ≥0 :=
  ⟨(immigration_chronological_measure ν ι).map
    (fun z=>(immigration_population d k z:ℝ≥0)/(n:ℝ≥0)),
    Measure.isProbabilityMeasure_map (((measurable_of_countable (fun j : ℕ=>(j:ℝ≥0))).comp
      (measurable_immigration_population d k)).div_const _).aemeasurable⟩

theorem immigration_scaled_laplace (ν ι : Measure ℕ)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ι] (d k n : ℕ) (ell : ℝ≥0) :
    (∫ y,nn_laplace_test ell y ∂(immigration_scaled_law ν ι d k n:Measure ℝ≥0))=
      ((pgf (fun i=>ν.real {i}))^[k] (Real.exp (-(ell:ℝ)/(n:ℝ))))^d *
        ∏ j∈Finset.range k,pgf (fun i=>ι.real {i})
          ((pgf (fun i=>ν.real {i}))^[j] (Real.exp (-(ell:ℝ)/(n:ℝ)))) := by
  change (∫ y,nn_laplace_test ell y ∂(immigration_chronological_measure ν ι).map
    (fun z=>(immigration_population d k z:ℝ≥0)/(n:ℝ≥0)))=_
  have hm : Measurable (fun z : ImmigrationChronologicalSpace=>(immigration_population d k z:ℝ≥0)/(n:ℝ≥0)) :=
    ((measurable_of_countable (fun j : ℕ=>(j:ℝ≥0))).comp
      (measurable_immigration_population d k)).div_const _
  rw [integral_map hm.aemeasurable (continuous_nn_laplace_test ell).aestronglyMeasurable]
  have he : (fun z : ImmigrationChronologicalSpace=>nn_laplace_test ell
      ((immigration_population d k z:ℝ≥0)/(n:ℝ≥0)))=
    (fun z=>Real.exp (-(ell:ℝ)/(n:ℝ))^(immigration_population d k z)) := by
    funext z
    unfold nn_laplace_test
    push_cast
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  exact immigration_chronological_pgf ν ι d k (s:=Real.exp (-(ell:ℝ)/(n:ℝ)))
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ell.2) (Nat.cast_nonneg _))⟩

end MathLibrary.Probability.BranchingProcesses
