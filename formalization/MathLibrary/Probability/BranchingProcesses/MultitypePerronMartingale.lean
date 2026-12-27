import MathLibrary.Probability.BranchingProcesses.MultitypeTotalMean
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory Matrix
open scoped BigOperators NNReal ENNReal Topology MeasureTheory

namespace MathLibrary.Probability.BranchingProcesses

abbrev TypedRound (d : ℕ) := TypedChild d → TypeCounts d
abbrev TypedRoundSpace (d : ℕ) := ℕ → TypedRound d

/-- Each potential individual of a known type samples the whole joint
offspring-count vector, independently of the other individuals. -/
noncomputable def typed_round_measure {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) : Measure (TypedRound d) :=
  infinitePi (fun c : TypedChild d => ν c.1)

instance typed_round_probability {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] : IsProbabilityMeasure (typed_round_measure ν) := by
  unfold typed_round_measure
  infer_instance

theorem typed_round_coordinate {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (c : TypedChild d) :
    (typed_round_measure ν).map (fun r => r c)=ν c.1 :=
  infinitePi_map_eval _ _

theorem typed_round_indep {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] :
    iIndepFun (fun c : TypedChild d => fun r : TypedRound d => r c) (typed_round_measure ν) :=
  iIndepFun_infinitePi (P:=fun c : TypedChild d => ν c.1) (fun _ => measurable_id)

/-- Independent fresh rounds of the actual joint offspring vector family. -/
noncomputable def typed_round_process_measure {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) : Measure (TypedRoundSpace d) :=
  infinitePi (fun _ : ℕ => typed_round_measure ν)

instance typed_round_process_probability {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] : IsProbabilityMeasure (typed_round_process_measure ν) := by
  unfold typed_round_process_measure
  infer_instance

theorem typed_round_process_coordinate {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (n : ℕ) :
    (typed_round_process_measure ν).map (fun r => r n)=typed_round_measure ν :=
  infinitePi_map_eval _ _

theorem typed_round_process_indep {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] :
    iIndepFun (fun n : ℕ => fun r : TypedRoundSpace d => r n) (typed_round_process_measure ν) :=
  iIndepFun_infinitePi (P:=fun _ : ℕ => typed_round_measure ν) (fun _ => measurable_id)

/-- For every deterministic finite population vector, the actually realized
next population is the sum of its distinct, present individuals' offspring. -/
def typed_round_next {d : ℕ} (z : TypeCounts d) (r : TypedRound d) : TypeCounts d :=
  fun j => ∑ c ∈ typed_children z,r c j

/-- Actual population process from arbitrary deterministic finite z, using
one fresh independent round at every generation. -/
def typed_round_population {d : ℕ} (z : TypeCounts d) :
    ℕ → TypedRoundSpace d → TypeCounts d
  | 0 => fun _ => z
  | n+1 => fun ω => typed_round_next (typed_round_population z n ω) (ω n)

/-- The past at n contains exactly every round strictly before n, including
the entire unused prefix of potential offspring vectors of these rounds;
the next round is independent of this larger filtration. -/
def typed_round_filtration (d : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (TypedRoundSpace d)) where
  seq n := ⨆ k < n,MeasurableSpace.comap (fun ω : TypedRoundSpace d => ω k) inferInstance
  mono' _ _ h := biSup_mono fun _ hk => hk.trans_le h
  le' _ := iSup₂_le fun k _ => (measurable_pi_apply k).comap_le

private theorem measurable_typed_round_next_state {d : ℕ} (z : TypeCounts d) :
    Measurable (fun r : TypedRound d => typed_round_next z r) := by
  apply measurable_pi_lambda
  intro j
  change Measurable (fun r : TypedRound d => ∑ c ∈ typed_children z,r c j)
  exact Finset.measurable_sum _ fun c _ => (measurable_pi_apply (X:=fun _ : Fin d => ℕ) j).comp
    (measurable_pi_apply (X:=fun _ : TypedChild d => TypeCounts d) c)

theorem measurable_typed_round_next {d : ℕ} :
    Measurable (fun p : TypeCounts d × TypedRound d => typed_round_next p.1 p.2) := by
  exact measurable_from_prod_countable_right measurable_typed_round_next_state

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem measurable_typed_round_population_past {d : ℕ} (z : TypeCounts d) (n : ℕ) :
    Measurable[typed_round_filtration d n] (typed_round_population z n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hzn : Measurable[typed_round_filtration d (n+1)] (typed_round_population z n) :=
      ih.mono ((typed_round_filtration d).mono (Nat.le_succ n)) le_rfl
    have hr : Measurable[typed_round_filtration d (n+1)] (fun ω : TypedRoundSpace d => ω n) := by
      apply measurable_iff_comap_le.mpr
      exact le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl
    change Measurable[typed_round_filtration d (n+1)]
      (fun ω : TypedRoundSpace d => typed_round_next (typed_round_population z n ω) (ω n))
    have hpair : Measurable[typed_round_filtration d (n+1)]
      (fun ω : TypedRoundSpace d => (typed_round_population z n ω,ω n)) := hzn.prodMk hr
    exact @Measurable.comp (TypedRoundSpace d) (TypeCounts d × TypedRound d) (TypeCounts d)
      (typed_round_filtration d (n+1)) inferInstance inferInstance
      (fun p => typed_round_next p.1 p.2) (fun ω => (typed_round_population z n ω,ω n))
      (measurable_typed_round_next (d:=d)) hpair

theorem measurable_typed_round_population {d : ℕ} (z : TypeCounts d) (n : ℕ) :
    Measurable (typed_round_population z n) :=
  (measurable_typed_round_population_past z n).mono ((typed_round_filtration d).le n) le_rfl

theorem typed_round_past_independent {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (n : ℕ) :
    Indep (typed_round_filtration d n)
      (MeasurableSpace.comap (fun ω : TypedRoundSpace d => ω n) inferInstance)
      (typed_round_process_measure ν) := by
  have hi := typed_round_process_indep ν
  suffices h : Indep (⨆ k ∈ ({k : ℕ | k<n}),MeasurableSpace.comap
      (fun ω : TypedRoundSpace d => ω k) inferInstance)
      (⨆ k ∈ ({n} : Set ℕ),MeasurableSpace.comap
      (fun ω : TypedRoundSpace d => ω k) inferInstance)
      (typed_round_process_measure ν) by
    simpa [typed_round_filtration,_root_.iSup_singleton] using h
  exact indep_iSup_of_disjoint (fun k => (measurable_pi_apply k).comap_le) hi (by simp)

/-- The exact conditional integration identity against every measurable
past event, for an arbitrary nonnegative function of current population
and next round. It follows from actual independence of the two σ-fields,
not from an assumed transition law. -/
theorem typed_round_conditional_lintegral {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (z : TypeCounts d) (n : ℕ) (A : Set (TypedRoundSpace d))
    (hA : MeasurableSet[typed_round_filtration d n] A)
    (f : TypeCounts d → TypedRound d → ℝ≥0∞) (hf : ∀ k,Measurable (f k)) :
    (∫⁻ ω in A,f (typed_round_population z n ω) (ω n) ∂typed_round_process_measure ν)=
      ∫⁻ ω in A,(∫⁻ r,f (typed_round_population z n ω) r ∂typed_round_measure ν)
        ∂typed_round_process_measure ν := by
  let P := typed_round_process_measure ν
  let Q := typed_round_measure ν
  let Z := typed_round_population z n
  let R := fun ω : TypedRoundSpace d => ω n
  let E := fun k : TypeCounts d => A∩{ω | Z ω=k}
  have hZ := measurable_typed_round_population_past z n
  have hFm := (typed_round_filtration d).le n
  have hEpast (k : TypeCounts d) : MeasurableSet[typed_round_filtration d n] (E k) :=
    hA.inter ((MeasurableSet.singleton k).preimage hZ)
  have hE (k : TypeCounts d) : MeasurableSet (E k) := hFm _ (hEpast k)
  have hU : (⋃ k,E k)=A := by ext ω; simp [E]
  have hd : Pairwise (fun k l => Disjoint (E k) (E l)) := by
    intro k l hkl
    exact Set.disjoint_left.mpr fun ω hk hl => hkl (hk.2.symm.trans hl.2)
  have hR : Measurable R := measurable_pi_apply n
  have hI := typed_round_past_independent ν n
  have hfact (k : TypeCounts d) :
      (∫⁻ ω in E k,f k (R ω) ∂P)=P (E k)*∫⁻ r,f k r ∂Q := by
    have hm1 : Measurable[typed_round_filtration d n] ((E k).indicator (1 : TypedRoundSpace d → ℝ≥0∞)) :=
      measurable_const.indicator (hEpast k)
    have hm2 : Measurable[MeasurableSpace.comap R inferInstance] (fun ω => f k (R ω)) :=
      (hf k).comp (measurable_iff_comap_le.mpr le_rfl)
    have hind : (E k).indicator (1 : TypedRoundSpace d → ℝ≥0∞) ⟂ᵢ[P] (fun ω => f k (R ω)) :=
      indep_of_indep_of_le_right (indep_of_indep_of_le_left hI hm1.comap_le) hm2.comap_le
    rw [← lintegral_indicator (hE k)]
    have heq : (E k).indicator (fun ω => f k (R ω)) =
        (E k).indicator (1 : TypedRoundSpace d → ℝ≥0∞) * (fun ω => f k (R ω)) := by
      funext ω; by_cases h : ω∈E k <;> simp [Set.indicator,h]
    have hflag : Measurable ((E k).indicator (1 : TypedRoundSpace d → ℝ≥0∞)) :=
      measurable_const.indicator (hE k)
    rw [heq]
    have hh : (∫⁻ ω : TypedRoundSpace d, (E k).indicator (1 : TypedRoundSpace d → ℝ≥0∞) ω * f k (R ω) ∂P)=
      (∫⁻ ω,(E k).indicator (1 : TypedRoundSpace d → ℝ≥0∞) ω ∂P)*(∫⁻ ω,f k (R ω) ∂P) :=
      lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hflag ((hf k).comp hR) hind
    simp only [Pi.mul_apply]
    rw [hh,lintegral_indicator_one (hE k),← lintegral_map (hf k) hR,typed_round_process_coordinate]
  rw [← hU,lintegral_iUnion hE hd,lintegral_iUnion hE hd]
  congr 1
  funext k
  have hl : (∫⁻ ω in E k,f (Z ω) (R ω) ∂P) = ∫⁻ ω in E k,f k (R ω) ∂P :=
    setLIntegral_congr_fun (hE k) (fun ω hω => by rw [show Z ω=k from hω.2])
  have hr : (∫⁻ ω in E k,∫⁻ r,f (Z ω) r ∂Q ∂P)=
      ∫⁻ ω in E k,∫⁻ r,f k r ∂Q ∂P :=
    setLIntegral_congr_fun (hE k) (fun ω hω => by rw [show Z ω=k from hω.2])
  rw [hl,hr,hfact,lintegral_const,Measure.restrict_apply_univ,mul_comm]



/-- Finite second moment of the total offspring count of every type,
exactly the source hypothesis. -/
def typed_finite_second {d : ℕ} (ν : Fin d → Measure (TypeCounts d)) : Prop :=
  ∀ i, MemLp (fun k : TypeCounts d => ∑ j : Fin d,(k j:ℝ)) 2 (ν i)

/-- Individual coordinates are square integrable whenever the total is. -/
theorem typed_offspring_coordinate_memLp {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    (hfin : typed_finite_second ν) (i j : Fin d) :
    MemLp (fun k : TypeCounts d => (k j:ℝ)) 2 (ν i) := by
  apply (hfin i).mono' (measurable_of_countable _).aestronglyMeasurable
  exact ae_of_all _ fun k => by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)

theorem typed_finite_mean_of_second {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν) :
    typed_finite_mean ν := by
  intro i j
  have hi := memLp_one_iff_integrable.mp
    ((typed_offspring_coordinate_memLp ν hfin i j).mono_exponent (by norm_num : (1:ℝ≥0∞)≤2))
  have he : (fun k : TypeCounts d => (k j:ℝ≥0∞))=
      (fun k : TypeCounts d => ENNReal.ofReal (k j:ℝ)) := by
    funext k
    simp
  unfold typed_mean_extended
  rw [he]
  exact (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (ae_of_all _ fun k => Nat.cast_nonneg (k j))).2 hi

/-- The weighted mass of a finite population count vector. -/
noncomputable def typed_perron_weight {d : ℕ} (v : Fin d → ℝ) (z : TypeCounts d) : ℝ :=
  ∑ j : Fin d,(z j:ℝ)*v j

theorem typed_perron_weight_nonneg {d : ℕ} (v : Fin d → ℝ)
    (hv : ∀ j,0≤v j) (z : TypeCounts d) : 0≤typed_perron_weight v z :=
  Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hv j)

theorem typed_perron_weight_memLp {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (i : Fin d) :
    MemLp (typed_perron_weight v) 2 (ν i) := by
  unfold typed_perron_weight
  apply memLp_finset_sum
  intro j _
  exact (typed_offspring_coordinate_memLp ν hfin i j).mul_const (v j)

/-- The full offspring vector law, including all cross-type correlations,
determines the actual weighted offspring variance. -/
noncomputable def typed_perron_variance {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    (v : Fin d → ℝ) (i : Fin d) : ℝ := variance (typed_perron_weight v) (ν i)

theorem typed_perron_weight_integral {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (i : Fin d) :
    (∫ k,typed_perron_weight v k ∂ν i)=(typed_mean_matrix ν *ᵥ v) i := by
  unfold typed_perron_weight
  rw [integral_finset_sum]
  · simp only [Matrix.mulVec, dotProduct,integral_mul_const,typed_mean_matrix_eq_integral]
  · intro j _
    exact memLp_one_iff_integrable.mp
      (((typed_offspring_coordinate_memLp ν hfin i j).mul_const (v j)).mono_exponent (by norm_num))

theorem typed_round_weight_eq_sum {d : ℕ} (v : Fin d → ℝ)
    (z : TypeCounts d) (r : TypedRound d) :
    typed_perron_weight v (typed_round_next z r)=
      ∑ c ∈ typed_children z,typed_perron_weight v (r c) := by
  unfold typed_perron_weight typed_round_next
  simp_rw [Nat.cast_sum,Finset.sum_mul]
  exact Finset.sum_comm

private theorem typed_round_weight_X_memLp {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (c : TypedChild d) :
    MemLp (fun r : TypedRound d => typed_perron_weight v (r c)) 2 (typed_round_measure ν) := by
  have h := typed_perron_weight_memLp ν hfin v c.1
  rw [← typed_round_coordinate ν c] at h
  exact h.comp_of_map (measurable_pi_apply c).aemeasurable

theorem typed_round_weight_memLp {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (z : TypeCounts d) :
    MemLp (fun r : TypedRound d => typed_perron_weight v (typed_round_next z r))
      2 (typed_round_measure ν) := by
  simp only [typed_round_weight_eq_sum]
  exact memLp_finset_sum _ fun c _ => typed_round_weight_X_memLp ν hfin v c

theorem typed_round_weight_integral {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (z : TypeCounts d) :
    (∫ r,typed_perron_weight v (typed_round_next z r) ∂typed_round_measure ν)=
      typed_perron_weight ((typed_mean_matrix ν)*ᵥv) z := by
  simp only [typed_round_weight_eq_sum]
  rw [integral_finset_sum]
  · have h (c : TypedChild d) :
        (∫ r,typed_perron_weight v (r c) ∂typed_round_measure ν) =
          (typed_mean_matrix ν *ᵥ v) c.1 := by
      rw [← integral_map (measurable_pi_apply c).aemeasurable
        (measurable_of_countable (typed_perron_weight v)).aestronglyMeasurable,
        typed_round_coordinate,typed_perron_weight_integral ν hfin]
    simp_rw [h]
    unfold typed_children typed_perron_weight
    rw [Finset.sum_sigma]
    simp [nsmul_eq_mul]
  · intro c _
    exact memLp_one_iff_integrable.mp
      ((typed_round_weight_X_memLp ν hfin v c).mono_exponent (by norm_num))

/-- The actual variance for a deterministic current vector is the sum of
the individual weighted variances; no independence of entries of an
offspring vector was assumed. -/
theorem typed_round_weight_variance {d : ℕ} (ν : Fin d → Measure (TypeCounts d))
    [∀ i,IsProbabilityMeasure (ν i)] (hfin : typed_finite_second ν)
    (v : Fin d → ℝ) (z : TypeCounts d) :
    variance (fun r => typed_perron_weight v (typed_round_next z r)) (typed_round_measure ν)=
      typed_perron_weight (typed_perron_variance ν v) z := by
  let X := fun c : TypedChild d => fun r : TypedRound d => typed_perron_weight v (r c)
  have hI : iIndepFun X (typed_round_measure ν) :=
    (typed_round_indep ν).comp (fun _ => typed_perron_weight v)
      (fun _ => measurable_of_countable _)
  have he : (fun r : TypedRound d => typed_perron_weight v (typed_round_next z r)) =
      ∑ c ∈ typed_children z,X c := by
    funext r
    rw [typed_round_weight_eq_sum,Finset.sum_apply]
  rw [he,IndepFun.variance_sum (X:=X)
    (fun c _ => typed_round_weight_X_memLp ν hfin v c)
    (fun _ _ _ _ hne => hI.indepFun hne)]
  have hc (c : TypedChild d) : variance (X c) (typed_round_measure ν)=typed_perron_variance ν v c.1 := by
    change variance (typed_perron_weight v ∘ (fun r : TypedRound d => r c)) (typed_round_measure ν)=
      variance (typed_perron_weight v) (ν c.1)
    rw [← variance_map (measurable_of_countable (typed_perron_weight v)).aemeasurable
      (measurable_pi_apply c).aemeasurable,typed_round_coordinate]
  simp_rw [hc]
  unfold typed_children typed_perron_weight
  rw [Finset.sum_sigma]
  simp [nsmul_eq_mul]



/-- Actual extended conditional expectation of a population coordinate
when the current population vector is fixed. -/
theorem typed_round_next_coordinate_lintegral {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (z : TypeCounts d) (j : Fin d) :
    (∫⁻ r,(typed_round_next z r j:ℝ≥0∞) ∂typed_round_measure ν)=
      ∑ i : Fin d,(z i:ℝ≥0∞)*typed_mean_extended ν i j := by
  simp only [typed_round_next,Nat.cast_sum]
  rw [lintegral_finset_sum]
  · have he (c : TypedChild d) :
        (∫⁻ r,(r c j:ℝ≥0∞) ∂typed_round_measure ν)=typed_mean_extended ν c.1 j := by
      rw [← lintegral_map (measurable_of_countable (fun k : TypeCounts d => (k j:ℝ≥0∞)))
        (measurable_pi_apply c),typed_round_coordinate]
      rfl
    simp_rw [he]
    rw [typed_children,Finset.sum_sigma]
    simp [nsmul_eq_mul]
  · intro c _
    exact (measurable_of_countable (fun k : TypeCounts d => (k j:ℝ≥0∞))).comp
      (measurable_pi_apply c)

/-- Actual extended expected population row vector for arbitrary initial
counts. -/
noncomputable def typed_round_population_mean_extended {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) (z : TypeCounts d) (n : ℕ) : Fin d → ℝ≥0∞ :=
  fun j => ∫⁻ ω,(typed_round_population z n ω j:ℝ≥0∞) ∂typed_round_process_measure ν

theorem typed_round_population_mean_extended_succ {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (z : TypeCounts d) (n : ℕ) :
    typed_round_population_mean_extended ν z (n+1)=
      typed_round_population_mean_extended ν z n ᵥ* typed_mean_matrix_extended ν := by
  ext j
  unfold typed_round_population_mean_extended
  change (∫⁻ ω,(typed_round_next (typed_round_population z n ω) (ω n) j:ℝ≥0∞) ∂
    typed_round_process_measure ν)=_
  have h := typed_round_conditional_lintegral ν z n Set.univ MeasurableSet.univ
    (fun k r => (typed_round_next k r j:ℝ≥0∞)) (fun k => by
      have hm := measurable_typed_round_next_state k
      exact (measurable_of_countable (fun l : TypeCounts d => (l j:ℝ≥0∞))).comp hm)
  simp only [Measure.restrict_univ,typed_round_next_coordinate_lintegral] at h
  rw [h,lintegral_finset_sum]
  · simp only [Matrix.vecMul,dotProduct,typed_mean_matrix_extended]
    apply Finset.sum_congr rfl
    intro i _
    exact lintegral_mul_const _ ((measurable_of_countable (fun k : TypeCounts d => (k i:ℝ≥0∞))).comp
      (measurable_typed_round_population z n))
  · intro i _
    exact ((measurable_of_countable (fun k : TypeCounts d => (k i:ℝ≥0∞))).comp
      (measurable_typed_round_population z n)).mul_const _

/-- Derived actual matrix powers, not an imposed mean recurrence. -/
theorem typed_round_population_mean_extended_eq_pow {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (z : TypeCounts d) (n : ℕ) :
    typed_round_population_mean_extended ν z n=
      (fun j => (z j:ℝ≥0∞)) ᵥ* (typed_mean_matrix_extended ν)^n := by
  induction n with
  | zero => ext j; simp [typed_round_population_mean_extended,typed_round_population]
  | succ n ih =>
    rw [typed_round_population_mean_extended_succ,ih,pow_succ,Matrix.vecMul_vecMul]

theorem typed_round_population_mean_ne_top {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (z : TypeCounts d) (n : ℕ) (j : Fin d) :
    typed_round_population_mean_extended ν z n j≠∞ := by
  induction n generalizing j with
  | zero => simp [typed_round_population_mean_extended,typed_round_population]
  | succ n ih =>
    rw [typed_round_population_mean_extended_succ,Matrix.vecMul,dotProduct]
    exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top (ih i) (hfin i j)

theorem typed_round_population_coordinate_integrable {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (z : TypeCounts d) (n : ℕ) (j : Fin d) :
    Integrable (fun ω => (typed_round_population z n ω j:ℝ)) (typed_round_process_measure ν) := by
  have h := integrable_toReal_of_lintegral_ne_top
    (μ:=typed_round_process_measure ν)
    (((measurable_of_countable (fun k : TypeCounts d => (k j:ℝ≥0∞))).comp
      (measurable_typed_round_population z n)).aemeasurable)
    (typed_round_population_mean_ne_top ν hfin z n j)
  simpa using h

noncomputable def typed_round_population_mean {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) (z : TypeCounts d) (n : ℕ) : Fin d → ℝ :=
  fun j => (typed_round_population_mean_extended ν z n j).toReal

theorem typed_round_population_mean_eq_integral {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) (z : TypeCounts d) (n : ℕ) (j : Fin d) :
    typed_round_population_mean ν z n j=∫ ω,(typed_round_population z n ω j:ℝ)
      ∂typed_round_process_measure ν := by
  symm
  simpa [typed_round_population_mean,typed_round_population_mean_extended] using
    (integral_toReal (μ:=typed_round_process_measure ν)
      (((measurable_of_countable (fun k : TypeCounts d => (k j:ℝ≥0∞))).comp
        (measurable_typed_round_population z n)).aemeasurable)
      (ae_of_all _ fun ω => ENNReal.natCast_lt_top (typed_round_population z n ω j)))

/-- The actual finite mean population row is z M^n. -/
theorem typed_round_population_mean_eq_pow {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (z : TypeCounts d) (n : ℕ) :
    typed_round_population_mean ν z n=(fun j => (z j:ℝ)) ᵥ* (typed_mean_matrix ν)^n := by
  induction n with
  | zero => ext j; simp [typed_round_population_mean,typed_round_population_mean_extended,
      typed_round_population]
  | succ n ih =>
    ext j
    rw [pow_succ,← Matrix.vecMul_vecMul,← ih,Matrix.vecMul,dotProduct]
    unfold typed_round_population_mean
    rw [typed_round_population_mean_extended_succ,Matrix.vecMul,dotProduct]
    simp only [typed_mean_matrix_extended]
    rw [ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top
      (typed_round_population_mean_ne_top ν hfin z n i) (hfin i j))]
    simp only [ENNReal.toReal_mul,typed_mean_matrix]

theorem typed_round_population_weight_integrable {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (v : Fin d → ℝ) (z : TypeCounts d) (n : ℕ) :
    Integrable (fun ω => typed_perron_weight v (typed_round_population z n ω))
      (typed_round_process_measure ν) := by
  unfold typed_perron_weight
  exact integrable_finset_sum _ fun j _ =>
    (typed_round_population_coordinate_integrable ν hfin z n j).mul_const (v j)

theorem typed_round_population_weight_integral {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_mean ν) (v : Fin d → ℝ) (z : TypeCounts d) (n : ℕ) :
    (∫ ω,typed_perron_weight v (typed_round_population z n ω) ∂typed_round_process_measure ν)=
      ((fun j => (z j:ℝ)) ᵥ* (typed_mean_matrix ν)^n) ⬝ᵥ v := by
  unfold typed_perron_weight
  rw [integral_finset_sum]
  · simp only [integral_mul_const,← typed_round_population_mean_eq_integral,
      typed_round_population_mean_eq_pow ν hfin, dotProduct]
  · intro j _
    exact (typed_round_population_coordinate_integrable ν hfin z n j).mul_const (v j)



/-- A conditional integral formula with nonnegative real-valued f, given
its exact fixed-state integral. Finiteness of the actual random f is not
needed for this extended-integral identity. -/
theorem typed_round_conditional_ofReal_lintegral {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (z : TypeCounts d) (n : ℕ) (A : Set (TypedRoundSpace d))
    (hA : MeasurableSet[typed_round_filtration d n] A)
    (f : TypeCounts d → TypedRound d → ℝ) (g : TypeCounts d → ℝ)
    (hfm : ∀ k,Measurable (f k)) (hf0 : ∀ k r,0≤f k r)
    (hfi : ∀ k,Integrable (f k) (typed_round_measure ν))
    (hfg : ∀ k,(∫ r,f k r ∂typed_round_measure ν)=g k) :
    (∫⁻ ω in A,ENNReal.ofReal (f (typed_round_population z n ω) (ω n))
      ∂typed_round_process_measure ν)=
      ∫⁻ ω in A,ENNReal.ofReal (g (typed_round_population z n ω)) ∂typed_round_process_measure ν := by
  have h := typed_round_conditional_lintegral ν z n A hA
    (fun k r => ENNReal.ofReal (f k r))
    (fun k => ENNReal.measurable_ofReal.comp (hfm k))
  have he (k : TypeCounts d) :
      (∫⁻ r,ENNReal.ofReal (f k r) ∂typed_round_measure ν)=ENNReal.ofReal (g k) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi k) (ae_of_all _ (hf0 k)),hfg]
  simpa only [he] using h



private theorem typed_round_conditional_nonnegative_integral {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (z : TypeCounts d) (n : ℕ) (A : Set (TypedRoundSpace d))
    (hA : MeasurableSet[typed_round_filtration d n] A)
    (f : TypeCounts d → TypedRound d → ℝ) (g : TypeCounts d → ℝ)
    (hfm : ∀ k,Measurable (f k)) (hf0 : ∀ k r,0≤f k r)
    (hfi : ∀ k,Integrable (f k) (typed_round_measure ν))
    (hfg : ∀ k,(∫ r,f k r ∂typed_round_measure ν)=g k)
    (hfa : Integrable (fun ω => f (typed_round_population z n ω) (ω n)) (typed_round_process_measure ν))
    (hga : Integrable (fun ω => g (typed_round_population z n ω)) (typed_round_process_measure ν)) :
    (∫ ω in A,f (typed_round_population z n ω) (ω n) ∂typed_round_process_measure ν)=
      ∫ ω in A,g (typed_round_population z n ω) ∂typed_round_process_measure ν := by
  have hg0 (k : TypeCounts d) : 0≤g k := by
    rw [← hfg]
    exact integral_nonneg (hf0 k)
  have h := typed_round_conditional_ofReal_lintegral ν z n A hA f g hfm hf0 hfi hfg
  rw [← ofReal_integral_eq_lintegral_ofReal hfa.integrableOn (ae_of_all _ fun ω => hf0 _ _),
    ← ofReal_integral_eq_lintegral_ofReal hga.integrableOn (ae_of_all _ fun ω => hg0 _)] at h
  apply_fun ENNReal.toReal at h
  rwa [ENNReal.toReal_ofReal (integral_nonneg (fun ω => hf0 _ _)),
    ENNReal.toReal_ofReal (integral_nonneg (fun ω => hg0 _))] at h

private theorem typed_perron_weight_smul {d : ℕ} (v : Fin d → ℝ) (ρ : ℝ) (z : TypeCounts d) :
    typed_perron_weight (ρ • v) z=ρ*typed_perron_weight v z := by
  unfold typed_perron_weight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem typed_round_weight_eigen_integral {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (ρ : ℝ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (k : TypeCounts d) :
    (∫ r,typed_perron_weight v (typed_round_next k r) ∂typed_round_measure ν)=
      ρ*typed_perron_weight v k := by
  rw [typed_round_weight_integral ν hfin,heig,typed_perron_weight_smul]

/-- Exact raw second moment in a fixed state, from the genuine conditional
weighted-offspring variance and the Perron eigenvalue identity. -/
theorem typed_round_weight_second_integral {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (ρ : ℝ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (k : TypeCounts d) :
    (∫ r,(typed_perron_weight v (typed_round_next k r))^2 ∂typed_round_measure ν)=
      (ρ*typed_perron_weight v k)^2+typed_perron_weight (typed_perron_variance ν v) k := by
  have h := typed_round_weight_variance ν hfin v k
  rw [variance_eq_sub (typed_round_weight_memLp ν hfin v k),
    typed_round_weight_eigen_integral ν hfin v ρ heig] at h
  change (∫ r,(typed_perron_weight v (typed_round_next k r))^2 ∂typed_round_measure ν)-
    (ρ*typed_perron_weight v k)^2=typed_perron_weight (typed_perron_variance ν v) k at h
  linarith

/-- Conditional centering is with the actual weighted-offspring expectation,
and the fixed-state centered square has precisely the full-vector variance. -/
theorem typed_round_weight_centered_second_integral {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (ρ : ℝ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (k : TypeCounts d) :
    (∫ r,(typed_perron_weight v (typed_round_next k r)-ρ*typed_perron_weight v k)^2
      ∂typed_round_measure ν)=typed_perron_weight (typed_perron_variance ν v) k := by
  have h := typed_round_weight_variance ν hfin v k
  rw [variance_eq_integral (typed_round_weight_memLp ν hfin v k).aemeasurable,
    typed_round_weight_eigen_integral ν hfin v ρ heig] at h
  exact h

private theorem measurable_typed_round_weight_fixed {d : ℕ}
    (v : Fin d → ℝ) (k : TypeCounts d) :
    Measurable (fun r : TypedRound d => typed_perron_weight v (typed_round_next k r)) :=
  (measurable_of_countable (typed_perron_weight v)).comp (measurable_typed_round_next_state k)

/-- The full actual generation weight is square integrable at every time;
this follows by induction using genuine next-round second moments and the
already derived finite first generation means. -/
theorem typed_round_population_weight_memLp {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (ρ : ℝ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) (n : ℕ) :
    MemLp (fun ω => typed_perron_weight v (typed_round_population z n ω))
      2 (typed_round_process_measure ν) := by
  let P := typed_round_process_measure ν
  let W := fun n ω => typed_perron_weight v (typed_round_population z n ω)
  let c := typed_perron_variance ν v
  have hfm (n : ℕ) : Measurable (W n) :=
    (measurable_of_countable (typed_perron_weight v)).comp (measurable_typed_round_population z n)
  have hfin1 := typed_finite_mean_of_second ν hfin
  change MemLp (W n) 2 P
  induction n with
  | zero => exact memLp_const (typed_perron_weight v z)
  | succ n ih =>
    apply (memLp_two_iff_integrable_sq (hfm (n+1)).aestronglyMeasurable).2
    have hcond := typed_round_conditional_ofReal_lintegral ν z n Set.univ MeasurableSet.univ
      (fun k r => (typed_perron_weight v (typed_round_next k r))^2)
      (fun k => (ρ*typed_perron_weight v k)^2+typed_perron_weight c k)
      (fun k => (measurable_typed_round_weight_fixed v k).pow_const 2)
      (fun k r => sq_nonneg _)
      (fun k => (memLp_two_iff_integrable_sq
        (typed_round_weight_memLp ν hfin v k).aestronglyMeasurable).mp
        (typed_round_weight_memLp ν hfin v k))
      (typed_round_weight_second_integral ν hfin v ρ heig)
    simp only [Measure.restrict_univ] at hcond
    have hf : Integrable (fun ω => (ρ*W n ω)^2) P :=
      (memLp_two_iff_integrable_sq (ih.const_mul ρ).aestronglyMeasurable).mp (ih.const_mul ρ)
    have hg := typed_round_population_weight_integrable ν hfin1 c z n
    have hsum : Integrable (fun ω => (ρ*W n ω)^2+typed_perron_weight c (typed_round_population z n ω)) P :=
      hf.add hg
    have hsum0 : ∀ᵐ ω ∂P,0≤(ρ*W n ω)^2+typed_perron_weight c (typed_round_population z n ω) :=
      ae_of_all _ fun ω => add_nonneg (sq_nonneg _) (typed_perron_weight_nonneg c
        (fun i => variance_nonneg _ _) _)
    have hfinite := (lintegral_ofReal_ne_top_iff_integrable hsum.aestronglyMeasurable hsum0).2 hsum
    apply (lintegral_ofReal_ne_top_iff_integrable
      ((hfm (n+1)).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => sq_nonneg _)).1
    change (∫⁻ ω, ENNReal.ofReal ((typed_perron_weight v
        (typed_round_next (typed_round_population z n ω) (ω n)))^2) ∂P)≠∞
    rw [hcond]
    exact hfinite

/-- The conditional first moment against every past event, derived from
the finite independent rounds and actual Perron weight. -/
theorem typed_round_population_weight_setIntegral_succ {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0≤v i)
    (ρ : ℝ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) (A : Set (TypedRoundSpace d))
    (hA : MeasurableSet[typed_round_filtration d n] A) :
    (∫ ω in A,typed_perron_weight v (typed_round_population z (n+1) ω) ∂typed_round_process_measure ν)=
      ρ*(∫ ω in A,typed_perron_weight v (typed_round_population z n ω) ∂typed_round_process_measure ν) := by
  let P := typed_round_process_measure ν
  have hi := typed_round_population_weight_integrable ν (typed_finite_mean_of_second ν hfin) v z
  have h := typed_round_conditional_nonnegative_integral ν z n A hA
    (fun k r => typed_perron_weight v (typed_round_next k r))
    (fun k => ρ*typed_perron_weight v k)
    (measurable_typed_round_weight_fixed v)
    (fun k r => typed_perron_weight_nonneg v hv _)
    (fun k => memLp_one_iff_integrable.mp
      ((typed_round_weight_memLp ν hfin v k).mono_exponent (by norm_num)))
    (typed_round_weight_eigen_integral ν hfin v ρ heig)
    (hi (n+1)) ((hi n).const_mul ρ)
  simpa only [typed_round_population,integral_const_mul] using h

/-- The actual generation-to-generation unnormalized, centered Perron mass
increment has second moment z M^n c. -/
theorem typed_round_population_centered_second_integral {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (ρ : ℝ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) (n : ℕ) :
    (∫ ω,(typed_perron_weight v (typed_round_population z (n+1) ω)-
        ρ*typed_perron_weight v (typed_round_population z n ω))^2
      ∂typed_round_process_measure ν)=
      ((fun j => (z j:ℝ)) ᵥ* (typed_mean_matrix ν)^n) ⬝ᵥ typed_perron_variance ν v := by
  let c := typed_perron_variance ν v
  let P := typed_round_process_measure ν
  have hL := typed_round_population_weight_memLp ν hfin v ρ heig z
  have hdiff := (hL (n+1)).sub ((hL n).const_mul ρ)
  have hdiff' : Integrable (fun ω => (typed_perron_weight v (typed_round_population z (n+1) ω)-
        ρ*typed_perron_weight v (typed_round_population z n ω))^2) P :=
    (memLp_two_iff_integrable_sq hdiff.aestronglyMeasurable).mp hdiff
  have hf (k : TypeCounts d) : Integrable (fun r => (typed_perron_weight v (typed_round_next k r)-
      ρ*typed_perron_weight v k)^2) (typed_round_measure ν) :=
    (memLp_two_iff_integrable_sq ((typed_round_weight_memLp ν hfin v k).sub
      (memLp_const _)).aestronglyMeasurable).mp ((typed_round_weight_memLp ν hfin v k).sub (memLp_const _))
  have h := typed_round_conditional_nonnegative_integral ν z n Set.univ MeasurableSet.univ
    (fun k r => (typed_perron_weight v (typed_round_next k r)-ρ*typed_perron_weight v k)^2)
    (fun k => typed_perron_weight c k)
    (fun k => ((measurable_typed_round_weight_fixed v k).sub measurable_const).pow_const 2)
    (fun k r => sq_nonneg _) hf
    (typed_round_weight_centered_second_integral ν hfin v ρ heig)
    hdiff' (typed_round_population_weight_integrable ν (typed_finite_mean_of_second ν hfin) c z n)
  simpa only [Measure.restrict_univ,typed_round_population,
    typed_round_population_weight_integral ν (typed_finite_mean_of_second ν hfin)] using h



/-- The normalized actual Perron population weight. -/
noncomputable def typed_perron_martingale_weight {d : ℕ} (v : Fin d → ℝ)
    (ρ : ℝ) (z : TypeCounts d) (n : ℕ) (ω : TypedRoundSpace d) : ℝ :=
  typed_perron_weight v (typed_round_population z n ω)/ρ^n

theorem typed_perron_martingale_weight_memLp {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (ρ : ℝ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v) (z : TypeCounts d) (n : ℕ) :
    MemLp (typed_perron_martingale_weight v ρ z n) 2 (typed_round_process_measure ν) := by
  simpa only [typed_perron_martingale_weight,div_eq_mul_inv] using
    (typed_round_population_weight_memLp ν hfin v ρ heig z n).mul_const (ρ^n)⁻¹

theorem typed_perron_martingale_weight_is_martingale {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0≤v i)
    (ρ : ℝ) (hρ : 0<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) :
    Martingale (typed_perron_martingale_weight v ρ z) (typed_round_filtration d)
      (typed_round_process_measure ν) := by
  have had : StronglyAdapted (typed_round_filtration d) (typed_perron_martingale_weight v ρ z) := by
    intro n
    have hm : Measurable[typed_round_filtration d n] (fun ω =>
        typed_perron_weight v (typed_round_population z n ω)) :=
      (measurable_of_countable (typed_perron_weight v)).comp (measurable_typed_round_population_past z n)
    exact (hm.div_const _).stronglyMeasurable
  have hint (n : ℕ) : Integrable (typed_perron_martingale_weight v ρ z n)
      (typed_round_process_measure ν) :=
    memLp_one_iff_integrable.mp
      ((typed_perron_martingale_weight_memLp ν hfin v ρ heig z n).mono_exponent (by norm_num))
  refine martingale_of_setIntegral_eq_succ had hint fun n A hA => ?_
  simp only [typed_perron_martingale_weight,integral_div,
    typed_round_population_weight_setIntegral_succ ν hfin v hv ρ heig z n A hA]
  rw [pow_succ]
  field_simp [hρ.ne']

/-- All the normalized means are the deterministic initial weight. -/
theorem typed_perron_martingale_weight_mean {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0≤v i)
    (ρ : ℝ) (hρ : 0<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) :
    (∫ ω,typed_perron_martingale_weight v ρ z n ω ∂typed_round_process_measure ν)=
      typed_perron_weight v z := by
  have hM := typed_perron_martingale_weight_is_martingale ν hfin v hv ρ hρ heig z
  have he := integral_congr_ae (hM.condExp_ae_eq (Nat.zero_le n))
  rw [integral_condExp ((typed_round_filtration d).le 0)] at he
  rw [he]
  simp [typed_perron_martingale_weight,typed_round_population]

/-- The exact centered second moment of a single normalized increment,
equal to rho^(-2 n - 2) z M^n c as in equation (10.1). -/
theorem typed_perron_martingale_increment_second {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (ρ : ℝ) (hρ : 0<ρ)
    (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) (n : ℕ) :
    (∫ ω,(typed_perron_martingale_weight v ρ z (n+1) ω-
      typed_perron_martingale_weight v ρ z n ω)^2 ∂typed_round_process_measure ν)=
      (((fun j => (z j:ℝ)) ᵥ* (typed_mean_matrix ν)^n) ⬝ᵥ typed_perron_variance ν v)/ρ^(2*n+2) := by
  have he : (fun ω => (typed_perron_martingale_weight v ρ z (n+1) ω-
      typed_perron_martingale_weight v ρ z n ω)^2)=
      fun ω => (typed_perron_weight v (typed_round_population z (n+1) ω)-
        ρ*typed_perron_weight v (typed_round_population z n ω))^2/(ρ^(n+1))^2 := by
    funext ω
    unfold typed_perron_martingale_weight
    have hbase (a b : ℝ) : a/ρ^(n+1)-b/ρ^n=(a-ρ*b)/ρ^(n+1) := by
      rw [pow_succ]
      field_simp [hρ.ne']
    rw [hbase,div_pow]
  rw [he,integral_div,typed_round_population_centered_second_integral ν hfin v ρ heig,
    ← pow_mul]
  congr 2
  omega

/-- Proposition 10.1: for the actual multitype branching model with
arbitrary deterministic finite initial population, positive right Perron
eigenvector and finite total offspring second moment, the normalized
weight is a nonnegative square-integrable martingale of fixed mean and
has exactly equation (10.1). The statements hold with an arbitrary
positive eigenvalue/vector, hence in particular for the irreducible
supercritical Perron pair stipulated in the textbook. -/
theorem multitype_perron_square_integrable_martingale {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) :
    Martingale (typed_perron_martingale_weight v ρ z) (typed_round_filtration d)
      (typed_round_process_measure ν) ∧
    (∀ n,MemLp (typed_perron_martingale_weight v ρ z n) 2 (typed_round_process_measure ν)) ∧
    (∀ n ω,0≤typed_perron_martingale_weight v ρ z n ω) ∧
    (∀ n,(∫ ω,typed_perron_martingale_weight v ρ z n ω ∂typed_round_process_measure ν)=
      typed_perron_weight v z) ∧
    (∀ n,(∫ ω,(typed_perron_martingale_weight v ρ z (n+1) ω-
        typed_perron_martingale_weight v ρ z n ω)^2 ∂typed_round_process_measure ν)=
      (((fun j => (z j:ℝ)) ᵥ* (typed_mean_matrix ν)^n) ⬝ᵥ typed_perron_variance ν v)/ρ^(2*n+2)) := by
  have hpos : 0<ρ := zero_lt_one.trans hρ
  refine ⟨typed_perron_martingale_weight_is_martingale ν hfin v (fun i => (hv i).le) ρ hpos heig z,
    typed_perron_martingale_weight_memLp ν hfin v ρ heig z,?_,
    typed_perron_martingale_weight_mean ν hfin v (fun i => (hv i).le) ρ hpos heig z,
    typed_perron_martingale_increment_second ν hfin v ρ hpos heig z⟩
  intro n ω
  exact div_nonneg (typed_perron_weight_nonneg v (fun i => (hv i).le) _) (pow_nonneg hpos.le _)



/-- The geometric increment bound immediately following proposition 10.1.
A single uniform C is sufficient because the type set is finite and every
Perron weight is strictly positive. -/
theorem typed_perron_martingale_increment_geometric_bound {d : ℕ}
    (ν : Fin d → Measure (TypeCounts d)) [∀ i,IsProbabilityMeasure (ν i)]
    (hfin : typed_finite_second ν) (v : Fin d → ℝ) (hv : ∀ i,0<v i)
    (ρ : ℝ) (hρ : 1<ρ) (heig : typed_mean_matrix ν *ᵥ v=ρ • v)
    (z : TypeCounts d) :
    ∃ C≥0,∀ n,
      (∫ ω,(typed_perron_martingale_weight v ρ z (n+1) ω-
        typed_perron_martingale_weight v ρ z n ω)^2 ∂typed_round_process_measure ν)≤
        C*typed_perron_weight v z/ρ^(n+2) := by
  let c := typed_perron_variance ν v
  let P := typed_round_process_measure ν
  obtain ⟨D,hD⟩ := Finite.bddAbove_range (fun i => c i/v i)
  let C := max D 0
  have hC : 0≤C := le_max_right _ _
  have hc (i : Fin d) : c i≤C*v i :=
    (div_le_iff₀ (hv i)).mp ((hD (Set.mem_range_self i)).trans (le_max_left _ _))
  have hw (k : TypeCounts d) : typed_perron_weight c k≤C*typed_perron_weight v k := by
    rw [← typed_perron_weight_smul]
    unfold typed_perron_weight
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (Nat.cast_nonneg _)
  refine ⟨C,hC,fun n => ?_⟩
  have hpos : 0<ρ := zero_lt_one.trans hρ
  have hfin1 := typed_finite_mean_of_second ν hfin
  have hi := typed_round_population_weight_integrable ν hfin1 v z n
  have hcI := typed_round_population_weight_integrable ν hfin1 c z n
  have hbound := integral_mono hcI (hi.const_mul C) (fun ω => hw (typed_round_population z n ω))
  rw [integral_const_mul] at hbound
  have hmean := typed_perron_martingale_weight_mean ν hfin v (fun i => (hv i).le) ρ hpos heig z n
  unfold typed_perron_martingale_weight at hmean
  rw [integral_div] at hmean
  have hmean' : (∫ ω,typed_perron_weight v (typed_round_population z n ω) ∂P)=
      typed_perron_weight v z*ρ^n :=
    (div_eq_iff (pow_ne_zero _ hpos.ne')).mp hmean
  rw [hmean',typed_round_population_weight_integral ν hfin1 c z n] at hbound
  rw [typed_perron_martingale_increment_second ν hfin v ρ hpos heig]
  calc
    _ ≤ (C*(typed_perron_weight v z*ρ^n))/ρ^(2*n+2) :=
      div_le_div_of_nonneg_right hbound (pow_nonneg hpos.le _)
    _ = C*typed_perron_weight v z/ρ^(n+2) := by
      rw [show 2*n+2=n+(n+2) by omega,pow_add]
      field_simp [hpos.ne']

end MathLibrary.Probability.BranchingProcesses
