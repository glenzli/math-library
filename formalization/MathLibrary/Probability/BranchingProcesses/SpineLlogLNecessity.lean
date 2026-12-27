import MathLibrary.Probability.BranchingProcesses.SpineLlogLSufficiency
import Mathlib.Probability.BorelCantelli

open Set Filter Finset MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators NNReal ENNReal Topology MeasureTheory

namespace MathLibrary.Probability.BranchingProcesses

local instance necessityObservedPrefixSpace (n : ℕ) : MeasurableSpace (ObservedPrefix n) := ⊤

/-- The actual unmarked size-biased infinite tree law, obtained by forgetting
the mark in the finite-mean spine construction. -/
noncomputable def finite_mean_unmarked_spine_law (ν : Measure ℕ)
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) : Measure (Label→ℕ) :=
  (finite_mean_marked_spine_space ν hm0 hmfin).map
    (fun z=>marked_spine_family z.1 z.2)

instance finite_mean_unmarked_spine_probability (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    IsProbabilityMeasure (finite_mean_unmarked_spine_law ν hm0 hmfin) :=
  Measure.isProbabilityMeasure_map measurable_marked_spine_family.aemeasurable

/-- Finite-depth marginal equivalence, not a putative infinite-depth
absolute continuity assertion. -/
theorem finite_mean_unmarked_spine_trim (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (n : ℕ) :
    (finite_mean_unmarked_spine_law ν hm0 hmfin).trim (finite_mean_observed_filtration.le n) =
      (finite_mean_generation_biased_measure ν n).trim (finite_mean_observed_filtration.le n) := by
  refine @Measure.ext (Label→ℕ) (finite_mean_observed_filtration n) _ _ ?_
  intro A hA
  rw [trim_measurableSet_eq _ hA,trim_measurableSet_eq _ hA]
  have hA' := finite_mean_observed_filtration.le n A hA
  rw [finite_mean_unmarked_spine_law,Measure.map_apply measurable_marked_spine_family hA']
  obtain ⟨B,_,rfl⟩ := (MeasurableSpace.measurableSet_comap).mp hA
  exact finite_mean_marked_prefix_marginal ν hm0 hmfin n B

private theorem growth_density_toReal (ν : Measure ℕ) (n : ℕ) (x : Label→ℕ) :
    ((generation_size n x:ℝ≥0∞)*(offspring_mean ν)⁻¹^n).toReal =
      finite_mean_growth_weight ν n x := by
  simp [finite_mean_growth_weight,ENNReal.toReal_mul,ENNReal.toReal_natCast,
    ENNReal.toReal_pow,ENNReal.toReal_inv,div_eq_mul_inv,inv_pow]

private theorem growth_density_finite (ν : Measure ℕ) (hm0 : offspring_mean ν≠0)
    (n : ℕ) (x : Label→ℕ) :
    (generation_size n x:ℝ≥0∞)*(offspring_mean ν)⁻¹^n<∞ :=
  lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hm0)))

private theorem growth_density_measurable (ν : Measure ℕ) (n : ℕ) :
    Measurable (fun x : Label→ℕ=>(generation_size n x:ℝ≥0∞)*(offspring_mean ν)⁻¹^n) :=
  ((measurable_of_countable fun k : ℕ=>(k:ℝ≥0∞)).comp (measurable_generation_size n)).mul_const _

/-- The change of measure for any true finite-prefix observable. -/
theorem finite_mean_spine_setIntegral (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (n : ℕ)
    (g : (Label→ℕ)→ℝ) (hg : StronglyMeasurable[finite_mean_observed_filtration n] g)
    (A : Set (Label→ℕ)) (hA : MeasurableSet[finite_mean_observed_filtration n] A) :
    (∫ x in A,g x ∂finite_mean_unmarked_spine_law ν hm0 hmfin) =
      ∫ x in A,finite_mean_growth_weight ν n x*g x ∂infinitePi (fun _ : Label=>ν) := by
  have hle := finite_mean_observed_filtration.le n
  rw [setIntegral_trim hle hg hA,finite_mean_unmarked_spine_trim ν hm0 hmfin n,
    ← setIntegral_trim hle hg hA,finite_mean_generation_biased_measure,
    restrict_withDensity (hle A hA),
    integral_withDensity_eq_integral_toReal_smul (growth_density_measurable ν n)
      (ae_of_all _ fun x=>growth_density_finite ν hm0 n x)]
  simp only [growth_density_toReal,smul_eq_mul]

theorem finite_mean_spine_integrable_iff (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (n : ℕ)
    (g : (Label→ℕ)→ℝ) (hg : StronglyMeasurable[finite_mean_observed_filtration n] g) :
    Integrable g (finite_mean_unmarked_spine_law ν hm0 hmfin) ↔
      Integrable (fun x=>finite_mean_growth_weight ν n x*g x) (infinitePi fun _ : Label=>ν) := by
  have hle := finite_mean_observed_filtration.le n
  have h := finite_mean_unmarked_spine_trim ν hm0 hmfin n
  have he : Integrable g (finite_mean_unmarked_spine_law ν hm0 hmfin) ↔
      Integrable g (finite_mean_generation_biased_measure ν n) := by
    constructor
    · intro hi
      apply integrable_of_integrable_trim hle
      rw [← h]
      exact hi.trim hle hg
    · intro hi
      apply integrable_of_integrable_trim hle
      rw [h]
      exact hi.trim hle hg
  rw [he,finite_mean_generation_biased_measure,
    integrable_withDensity_iff_integrable_smul' (growth_density_measurable ν n)
      (ae_of_all _ fun x=>growth_density_finite ν hm0 n x)]
  simp only [growth_density_toReal,smul_eq_mul]

/-- The ordinary nonextinction indicator at a fixed generation. -/
def generation_alive_indicator (n : ℕ) : (Label→ℕ)→ℝ :=
  fun x=> if generation_size n x>0 then 1 else 0

theorem generation_alive_indicator_adapted (n : ℕ) :
    StronglyMeasurable[finite_mean_observed_filtration n] (generation_alive_indicator n) := by
  let j : Fin (n+1) := ⟨n,Nat.lt_succ_self n⟩
  have h : Measurable[finite_mean_observed_filtration n] (observed_prefix n) :=
    measurable_iff_comap_le.mpr le_rfl
  have h' : Measurable[finite_mean_observed_filtration n]
      (fun x=>if (observed_prefix n x j).card>0 then (1:ℝ) else 0) :=
    (measurable_of_countable (fun T : ObservedPrefix n=>if (T j).card>0 then (1:ℝ) else 0)).comp h
  have he : (fun x=>if (observed_prefix n x j).card>0 then (1:ℝ) else 0)=
      generation_alive_indicator n := by
    funext x
    change (if (typed_frontier n x).card>0 then (1:ℝ) else 0)=_
    rw [typed_frontier_card]
    rfl
  exact he ▸ h'.stronglyMeasurable

private theorem generation_alive_indicator_integrable {P : Measure (Label→ℕ)}
    [IsFiniteMeasure P] (n : ℕ) : Integrable (generation_alive_indicator n) P := by
  apply Integrable.mono' (integrable_const (1:ℝ))
    ((generation_alive_indicator_adapted n).mono (finite_mean_observed_filtration.le n)).aestronglyMeasurable
  exact ae_of_all _ fun x=>by by_cases hx : generation_size n x>0 <;> simp [generation_alive_indicator,hx]

private theorem generation_alive_indicator_nonneg (n : ℕ) (x : Label→ℕ) :
    0≤generation_alive_indicator n x := by
  unfold generation_alive_indicator
  split <;> norm_num

private theorem generation_alive_indicator_succ_le (n : ℕ) (x : Label→ℕ) :
    generation_alive_indicator (n+1) x≤generation_alive_indicator n x := by
  by_cases hn : generation_size n x>0
  · simp [generation_alive_indicator,hn]
    split <;> norm_num
  · have hz : generation_size n x=0 := by omega
    have hnext : generation_size (n+1) x=0 := by
      rw [generation_size_cut]
      have hs : generation_labels n x=∅ := Finset.card_eq_zero.mp (by rwa [card_generation_labels])
      simp [hs]
    simp [generation_alive_indicator,hz,hnext]

/-- Reciprocal at all finite generations, with 0⁻¹=0 only on the
ordinary extinction set absent from the actual marked law. -/
noncomputable def finite_mean_spine_reciprocal (ν : Measure ℕ) (n : ℕ) (x : Label→ℕ) : ℝ :=
  (finite_mean_growth_weight ν n x)⁻¹

theorem finite_mean_spine_reciprocal_adapted (ν : Measure ℕ) :
    StronglyAdapted finite_mean_observed_filtration (finite_mean_spine_reciprocal ν) :=
  fun n=>(finite_mean_growth_adapted ν n).measurable.inv.stronglyMeasurable

private theorem growth_weight_pos_iff (ν : Measure ℕ) (hm0 : offspring_mean ν≠0)
    (hmfin : offspring_mean ν≠∞) (n : ℕ) (x : Label→ℕ) :
    0<finite_mean_growth_weight ν n x ↔ 0<generation_size n x := by
  have hmean : 0<(offspring_mean ν).toReal := ENNReal.toReal_pos hm0 hmfin
  unfold finite_mean_growth_weight
  rw [div_pos_iff_of_pos_right (pow_pos hmean _)]
  exact_mod_cast Iff.rfl

private theorem growth_weight_mul_reciprocal (ν : Measure ℕ) (hm0 : offspring_mean ν≠0)
    (hmfin : offspring_mean ν≠∞) (n : ℕ) (x : Label→ℕ) :
    finite_mean_growth_weight ν n x*finite_mean_spine_reciprocal ν n x =
      generation_alive_indicator n x := by
  by_cases h : generation_size n x>0
  · have hp := (growth_weight_pos_iff ν hm0 hmfin n x).mpr h
    simp [finite_mean_spine_reciprocal,generation_alive_indicator,h,ne_of_gt hp]
  · have hz : generation_size n x=0 := by omega
    simp [finite_mean_spine_reciprocal,generation_alive_indicator,finite_mean_growth_weight,hz]

theorem finite_mean_spine_reciprocal_integrable (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (n : ℕ) :
    Integrable (finite_mean_spine_reciprocal ν n) (finite_mean_unmarked_spine_law ν hm0 hmfin) := by
  rw [finite_mean_spine_integrable_iff ν hm0 hmfin n _ (finite_mean_spine_reciprocal_adapted ν n)]
  simp_rw [growth_weight_mul_reciprocal ν hm0 hmfin]
  exact generation_alive_indicator_integrable n

theorem finite_mean_spine_reciprocal_setIntegral (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (n : ℕ)
    (A : Set (Label→ℕ)) (hA : MeasurableSet[finite_mean_observed_filtration n] A) :
    (∫ x in A,finite_mean_spine_reciprocal ν n x ∂finite_mean_unmarked_spine_law ν hm0 hmfin) =
      ∫ x in A,generation_alive_indicator n x ∂infinitePi (fun _ : Label=>ν) := by
  rw [finite_mean_spine_setIntegral ν hm0 hmfin n _ (finite_mean_spine_reciprocal_adapted ν n) A hA]
  simp_rw [growth_weight_mul_reciprocal ν hm0 hmfin]

theorem finite_mean_spine_reciprocal_supermartingale (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    Supermartingale (finite_mean_spine_reciprocal ν) finite_mean_observed_filtration
      (finite_mean_unmarked_spine_law ν hm0 hmfin) := by
  apply supermartingale_of_setIntegral_succ_le (finite_mean_spine_reciprocal_adapted ν)
    (finite_mean_spine_reciprocal_integrable ν hm0 hmfin)
  intro n A hA
  rw [finite_mean_spine_reciprocal_setIntegral ν hm0 hmfin (n+1) A
    (finite_mean_observed_filtration.mono (Nat.le_succ n) A hA),
    finite_mean_spine_reciprocal_setIntegral ν hm0 hmfin n A hA]
  exact integral_mono ((generation_alive_indicator_integrable (n+1)).integrableOn)
    ((generation_alive_indicator_integrable n).integrableOn)
    (generation_alive_indicator_succ_le n)

/-- The conditional probability of a nonempty next generation under
the original law, conditional on the genuine observed tree prefix. -/
noncomputable def finite_mean_next_generation_alive_conditional (ν : Measure ℕ) (n : ℕ) :
    (Label→ℕ)→ℝ :=
  (infinitePi (fun _ : Label=>ν))[generation_alive_indicator (n+1) | finite_mean_observed_filtration n]

private theorem finite_mean_conditional_alive_bounds (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (n : ℕ) :
    ∀ᵐ x ∂infinitePi (fun _ : Label=>ν),
      0≤finite_mean_next_generation_alive_conditional ν n x ∧
      finite_mean_next_generation_alive_conditional ν n x≤generation_alive_indicator n x := by
  let P := infinitePi (fun _ : Label=>ν)
  have h0 : 0≤ᵐ[P] P[generation_alive_indicator (n+1)|finite_mean_observed_filtration n] :=
    condExp_nonneg (ae_of_all _ (generation_alive_indicator_nonneg (n+1)))
  have h1 : P[generation_alive_indicator (n+1)|finite_mean_observed_filtration n]≤ᵐ[P]
      P[generation_alive_indicator n|finite_mean_observed_filtration n] :=
    condExp_mono (generation_alive_indicator_integrable (n+1))
      (generation_alive_indicator_integrable n) (ae_of_all _ (generation_alive_indicator_succ_le n))
  rw [condExp_of_stronglyMeasurable (finite_mean_observed_filtration.le n)
    (generation_alive_indicator_adapted n) (generation_alive_indicator_integrable n)] at h1
  filter_upwards [h0,h1] with x hx hy
  exact ⟨hx,hy⟩

private theorem conditional_alive_cancel (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (n : ℕ) :
    (fun x=>finite_mean_growth_weight ν n x *
      (finite_mean_next_generation_alive_conditional ν n x /finite_mean_growth_weight ν n x)) =ᵐ[
      infinitePi (fun _ : Label=>ν)] finite_mean_next_generation_alive_conditional ν n := by
  filter_upwards [finite_mean_conditional_alive_bounds ν n] with x hx
  by_cases h : generation_size n x>0
  · have hp := (growth_weight_pos_iff ν hm0 hmfin n x).mpr h
    field_simp [ne_of_gt hp]
  · have hz : generation_size n x=0 := by omega
    have hc : finite_mean_next_generation_alive_conditional ν n x=0 :=
      le_antisymm (by simpa [generation_alive_indicator,hz] using hx.2) hx.1
    simp [hc,finite_mean_growth_weight,hz]

/-- Proposition 13.1, exact conditional identity under the actual
unmarked spine law. The ordinary conditional probability is divided
only on the positive-count paths, which have full marked measure. -/
theorem finite_mean_spine_reciprocal_conditional (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (n : ℕ) :
    (finite_mean_unmarked_spine_law ν hm0 hmfin)[finite_mean_spine_reciprocal ν (n+1) |
      finite_mean_observed_filtration n] =ᵐ[finite_mean_unmarked_spine_law ν hm0 hmfin]
    (fun x=>finite_mean_next_generation_alive_conditional ν n x /finite_mean_growth_weight ν n x) := by
  let P := infinitePi (fun _ : Label=>ν)
  let Q := finite_mean_unmarked_spine_law ν hm0 hmfin
  let C := finite_mean_next_generation_alive_conditional ν n
  let g := fun x=>C x /finite_mean_growth_weight ν n x
  have hg : StronglyMeasurable[finite_mean_observed_filtration n] g :=
    (stronglyMeasurable_condExp.measurable.div
      (finite_mean_growth_adapted ν n).measurable).stronglyMeasurable
  have hc : Integrable C P := integrable_condExp
  have hcancel := conditional_alive_cancel ν hm0 hmfin n
  have hgi : Integrable g Q := by
    rw [finite_mean_spine_integrable_iff ν hm0 hmfin n _ hg]
    exact hc.congr hcancel.symm
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (finite_mean_observed_filtration.le n)
    (finite_mean_spine_reciprocal_integrable ν hm0 hmfin (n+1))
    (fun A _ _=>hgi.integrableOn) ?_ hg.aestronglyMeasurable
  intro A hA _
  rw [finite_mean_spine_setIntegral ν hm0 hmfin n g hg A hA,
    finite_mean_spine_reciprocal_setIntegral ν hm0 hmfin (n+1) A
      (finite_mean_observed_filtration.mono (Nat.le_succ n) A hA)]
  calc
    _ = ∫ x in A,C x ∂P := integral_congr_ae (ae_restrict_of_ae hcancel)
    _ = _ := setIntegral_condExp (finite_mean_observed_filtration.le n)
      (generation_alive_indicator_integrable (n+1)) hA

theorem finite_mean_spine_reciprocal_expectation (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (n : ℕ) :
    (∫ x,finite_mean_spine_reciprocal ν n x ∂finite_mean_unmarked_spine_law ν hm0 hmfin) =
      (infinitePi (fun _ : Label=>ν)).real {x | 0<generation_size n x} := by
  have h := finite_mean_spine_reciprocal_setIntegral ν hm0 hmfin n Set.univ MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at h
  rw [h]
  have he : generation_alive_indicator n =
      {x : Label→ℕ | 0<generation_size n x}.indicator (fun _=> (1:ℝ)) := by
    funext x
    simp [generation_alive_indicator,Set.indicator]
  rw [he,integral_indicator (measurableSet_lt measurable_const (measurable_generation_size n))]
  simp

theorem finite_mean_marked_generation_positive (ν : Measure ℕ) (hm0 : offspring_mean ν≠0)
    (hmfin : offspring_mean ν≠∞) (n : ℕ) (z : FiniteMeanMarkedSpace) :
    0<finite_mean_growth_weight ν n (marked_spine_family z.1 z.2) := by
  apply (growth_weight_pos_iff ν hm0 hmfin n _).mpr
  rw [← card_generation_labels]
  exact Finset.card_pos.mpr ⟨marked_spine_label z.1 n,
    (mem_generation_labels n _ _).mpr ⟨marked_spine_length _ _,marked_spine_present _ _ _⟩⟩

theorem finite_mean_unmarked_generation_positive (ν : Measure ℕ) (hm0 : offspring_mean ν≠0)
    (hmfin : offspring_mean ν≠∞) (n : ℕ) :
    ∀ᵐ x ∂finite_mean_unmarked_spine_law ν hm0 hmfin,0<finite_mean_growth_weight ν n x := by
  rw [finite_mean_unmarked_spine_law,ae_map_iff measurable_marked_spine_family.aemeasurable
    (measurableSet_lt measurable_const (measurable_finite_mean_growth_weight ν n))]
  exact ae_of_all _ (finite_mean_marked_generation_positive ν hm0 hmfin n)

/-- Proposition 13.1 in its full conditional-mean and supermartingale form. -/
theorem finite_mean_spine_reciprocal_formula (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (n : ℕ) :
    (∀ᵐ x ∂finite_mean_unmarked_spine_law ν hm0 hmfin,
       (finite_mean_unmarked_spine_law ν hm0 hmfin)[finite_mean_spine_reciprocal ν (n+1) |
         finite_mean_observed_filtration n] x =
       finite_mean_next_generation_alive_conditional ν n x /finite_mean_growth_weight ν n x ∧
       finite_mean_next_generation_alive_conditional ν n x /finite_mean_growth_weight ν n x≤
         finite_mean_spine_reciprocal ν n x) ∧
    (∫ x,finite_mean_spine_reciprocal ν n x ∂finite_mean_unmarked_spine_law ν hm0 hmfin) =
      (infinitePi (fun _ : Label=>ν)).real {x | 0<generation_size n x} := by
  refine ⟨?_,finite_mean_spine_reciprocal_expectation ν hm0 hmfin n⟩
  have he := finite_mean_spine_reciprocal_conditional ν hm0 hmfin n
  have hle := (finite_mean_spine_reciprocal_supermartingale ν hm0 hmfin).2.1 n (n+1) (Nat.le_succ n)
  filter_upwards [he,hle] with x hx hy
  exact ⟨hx,hx ▸ hy⟩

/-- The reciprocal supermartingale has an actual finite a.s. limit. -/
theorem finite_mean_spine_reciprocal_ae_tendsto (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) :
    ∀ᵐ x ∂finite_mean_unmarked_spine_law ν hm0 hmfin,
      ∃ y : ℝ,Tendsto (fun n=>finite_mean_spine_reciprocal ν n x) atTop (𝓝 y) := by
  let Q := finite_mean_unmarked_spine_law ν hm0 hmfin
  have hLp (n : ℕ) : eLpNorm (-(finite_mean_spine_reciprocal ν) n) 1 Q≤(1:ℝ≥0∞) := by
    rw [eLpNorm_neg,eLpNorm_one_eq_lintegral_enorm,← ofReal_integral_norm_eq_lintegral_enorm
      (finite_mean_spine_reciprocal_integrable ν hm0 hmfin n)]
    have he : (fun x=>‖finite_mean_spine_reciprocal ν n x‖)=finite_mean_spine_reciprocal ν n :=
      funext fun x=>Real.norm_of_nonneg (inv_nonneg.mpr (finite_mean_growth_nonneg ν n x))
    rw [he,finite_mean_spine_reciprocal_expectation ν hm0 hmfin n]
    exact (ENNReal.ofReal_le_ofReal (show (infinitePi (fun _ : Label=>ν)).real
      {x | 0<generation_size n x}≤1 from measureReal_le_one)).trans (by simp)
  have h := (finite_mean_spine_reciprocal_supermartingale ν hm0 hmfin).neg.ae_tendsto_limitProcess
    (R:=1) hLp
  filter_upwards [h] with x hx
  exact ⟨_,by simpa using hx.neg⟩

private theorem spine_log_tail_tsum_eq_top {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω→ℝ) (hU : Measurable U)
    (hU0 : ∀ ω,0≤U ω) (hUinf : (∫⁻ ω,ENNReal.ofReal (U ω) ∂P)=∞)
    {a : ℝ} (ha : 0<a) :
    (∑' n : ℕ,P {ω | a*((n+1:ℕ):ℝ)≤U ω})=∞ := by
  let E := fun n : ℕ=>{ω | a*((n+1:ℕ):ℝ)≤U ω}
  let f := fun n : ℕ=> (E n).indicator (fun _ : Ω=>(1:ℝ≥0∞))
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_le measurable_const hU
  have hf (n : ℕ) : Measurable (f n) := measurable_const.indicator (hE n)
  have hpoint (ω : Ω) : ENNReal.ofReal (U ω)≤ENNReal.ofReal a*(1+∑' n,f n ω) := by
    let N := ⌊U ω/a⌋₊
    let g := fun n : ℕ=>if n<N then (1:ℝ≥0∞) else 0
    have hle (n : ℕ) : g n≤f n ω := by
      by_cases hn : n<N
      · have hs : ((n+1:ℕ):ℝ)≤U ω/a := by
          exact (show ((n+1:ℕ):ℝ)≤(N:ℝ) by exact_mod_cast hn).trans
            (Nat.floor_le (div_nonneg (hU0 ω) ha.le))
        have hm : ω∈E n := by simpa [E,mul_comm] using (le_div_iff₀ ha).mp hs
        simp [g,hn,f,hm]
      · simp [g,hn]
    have hg : (∑' n,g n)=(N:ℝ≥0∞) := by
      rw [tsum_eq_sum (s:=Finset.range N) (fun n hn=>by have hn' : ¬ n<N := fun h=>hn (Finset.mem_range.mpr h); simp [g,hn'])]
      calc
        _ = ∑ _n ∈ Finset.range N,(1:ℝ≥0∞) := Finset.sum_congr rfl fun n hn=>if_pos (Finset.mem_range.mp hn)
        _ = _ := by simp
    have hsum : (N:ℝ≥0∞)≤∑' n,f n ω := hg ▸ ENNReal.tsum_le_tsum hle
    refine le_trans ?_ (mul_le_mul_right (add_le_add_right hsum 1) _)
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1) (Nat.cast_nonneg N),
      ← ENNReal.ofReal_mul ha.le]
    apply ENNReal.ofReal_le_ofReal
    have h := Nat.lt_floor_add_one (U ω/a)
    have h' := (div_lt_iff₀ ha).mp h
    dsimp [N]
    linarith [mul_comm (a : ℝ) (1+(⌊U ω/a⌋₊:ℝ))]
  have hsum : (∑' n,P (E n))=∫⁻ ω,∑' n,f n ω ∂P := by
    simp_rw [← lintegral_indicator_one (hE _)]
    exact (lintegral_tsum (fun n=>(hf n).aemeasurable)).symm
  have hbound : ∞≤ENNReal.ofReal a*(1+∑' n,P (E n)) := by
    calc
      ∞ = ∫⁻ ω,ENNReal.ofReal (U ω) ∂P := hUinf.symm
      _ ≤ ∫⁻ ω,ENNReal.ofReal a*(1+∑' n,f n ω) ∂P := lintegral_mono hpoint
      _ = _ := by
        rw [lintegral_const_mul _ (measurable_const.add (Measurable.ennreal_tsum hf)),
          lintegral_add_left measurable_const,← hsum,lintegral_const,measure_univ,mul_one]
  by_contra h
  exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,h⟩))
    (top_le_iff.mp hbound)

/-- For infinite X log⁺X moment, the actual independent size-biased
offspring counts have infinitely many exponentially large spikes. -/
theorem finite_mean_marked_count_frequent_exponential (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞)
    (hlog : offspring_xlogx_moment ν=∞) {a : ℝ} (ha : 0<a) :
    ∀ᵐ z ∂finite_mean_marked_spine_space ν hm0 hmfin,
      ∃ᶠ n : ℕ in atTop, Real.exp (a*((n+1:ℕ):ℝ))≤((z.1 n).val.1:ℝ) := by
  let P := finite_mean_spine_pick_measure ν hm0 hmfin
  let Q := finite_mean_marked_spine_space ν hm0 hmfin
  let U := fun p : SpinePick=>Real.log (p.val.1:ℝ)
  have hU0 (p : SpinePick) : 0≤U p := Real.log_nonneg (by exact_mod_cast Nat.zero_lt_of_lt p.2)
  have hinf : (∫⁻ p,ENNReal.ofReal (U p) ∂P)=∞ := by
    rw [show (∫⁻ p,ENNReal.ofReal (U p) ∂P)=_ from finite_mean_spine_log_moment ν hm0 hmfin,
      hlog,ENNReal.top_mul (ENNReal.inv_ne_zero.mpr hmfin)]
  let B := fun n : ℕ=>{p : SpinePick | a*((n+1:ℕ):ℝ)≤U p}
  let E := fun n : ℕ=> (fun z : FiniteMeanMarkedSpace=>z.1 n) ⁻¹' B n
  have hB (n : ℕ) : MeasurableSet (B n) := measurableSet_le measurable_const (measurable_of_countable U)
  have hcoord (n : ℕ) : Measurable (fun z : FiniteMeanMarkedSpace=>z.1 n) :=
    (measurable_pi_apply n).comp measurable_fst
  have hE (n : ℕ) : MeasurableSet (E n) := (hB n).preimage (hcoord n)
  have hmass (n : ℕ) : Q (E n)=P (B n) := by
    rw [← Measure.map_apply (hcoord n) (hB n),finite_mean_marked_pick_coordinate_law]
  have hsum : (∑' n,Q (E n))=∞ := by
    simp_rw [hmass]
    exact spine_log_tail_tsum_eq_top P U (measurable_of_countable _) hU0 hinf ha
  have hind : iIndepSet E Q := by
    apply (iIndepSet_iff_meas_biInter hE).mpr
    intro s
    exact (finite_mean_marked_pick_coordinates_independent ν hm0 hmfin).measure_inter_preimage_eq_mul
      s (fun i _=>hB i)
  have h := measure_limsup_eq_one hE hind hsum
  have hae := (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hE)).mpr h
  filter_upwards [hae] with z hz
  apply (mem_limsup_iff_frequently_mem.mp hz).mono
  intro n hn
  have hc : 0<((z.1 n).val.1:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (z.1 n).2
  have hh : a*((n+1:ℕ):ℝ)≤Real.log ((z.1 n).val.1:ℝ) := hn
  simpa [Real.exp_log hc] using Real.exp_le_exp.mpr hh

theorem finite_mean_marked_count_le_generation (S : ℕ→SpinePick) (O : Label→ℕ) (n : ℕ) :
    (S n).val.1≤generation_size (n+1) (marked_spine_family S O) := by
  rw [generation_size_cut n 1]
  have hv : marked_spine_label S n ∈ generation_labels n (marked_spine_family S O) :=
    (mem_generation_labels n _ _).mpr ⟨marked_spine_length _ _,marked_spine_present _ _ _⟩
  have h := Finset.single_le_sum (s:=generation_labels n (marked_spine_family S O))
    (f:=fun v=>generation_size 1 (fun w=>marked_spine_family S O (v++w)))
    (fun _ _=>Nat.zero_le _) hv
  simpa [generation_size,marked_spine_family,marked_spine_length] using h

/-- Unbounded spikes under the marked law, transferred to the true
unmarked marginal (not to the ordinary measure). -/
theorem finite_mean_spine_weight_frequent_large (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<(offspring_mean ν).toReal) (hlog : offspring_xlogx_moment ν=∞) (M : ℝ) :
    ∀ᵐ x ∂finite_mean_unmarked_spine_law ν (by intro h; norm_num [h] at hm)
      (by intro h; norm_num [h] at hm),
      ∃ᶠ n : ℕ in atTop,M<finite_mean_growth_weight ν n x := by
  have hm0 : offspring_mean ν≠0 := by intro h; norm_num [h] at hm
  have hmfin : offspring_mean ν≠∞ := by intro h; norm_num [h] at hm
  let m := (offspring_mean ν).toReal
  let Q := finite_mean_marked_spine_space ν hm0 hmfin
  let R := finite_mean_unmarked_spine_law ν hm0 hmfin
  have ha : 0<2*Real.log m := mul_pos (by norm_num) (Real.log_pos hm)
  have hf := finite_mean_marked_count_frequent_exponential ν hm0 hmfin hlog ha
  have hlarge : ∀ᶠ n : ℕ in atTop,M<m^(n+1) :=
    ((tendsto_pow_atTop_atTop_of_one_lt hm).comp (tendsto_add_atTop_nat 1)).eventually_gt_atTop M
  have hmpos : 0<m := zero_lt_one.trans hm
  have hmark : ∀ᵐ z ∂Q,∃ᶠ n : ℕ in atTop,M<finite_mean_growth_weight ν n (marked_spine_family z.1 z.2) := by
    filter_upwards [hf] with z hz
    have h1 : ∃ᶠ n : ℕ in atTop,M<finite_mean_growth_weight ν (n+1) (marked_spine_family z.1 z.2) := by
      apply (hz.and_eventually hlarge).mono
      intro n ⟨hn,hM⟩
      have hpow : Real.exp (2*Real.log m*((n+1:ℕ):ℝ))=m^(n+1)*m^(n+1) := by
        rw [show 2*Real.log m*((n+1:ℕ):ℝ)=
          Real.log m*((n+1:ℕ):ℝ)+Real.log m*((n+1:ℕ):ℝ) by ring,
          Real.exp_add,← Real.rpow_def_of_pos hmpos,Real.rpow_natCast]
      rw [hpow] at hn
      have hc : ((z.1 n).val.1:ℝ)≤(generation_size (n+1) (marked_spine_family z.1 z.2):ℝ) := by
        exact_mod_cast finite_mean_marked_count_le_generation z.1 z.2 n
      have hW : m^(n+1)≤finite_mean_growth_weight ν (n+1) (marked_spine_family z.1 z.2) :=
        (le_div_iff₀ (pow_pos hmpos _)).mpr (hn.trans hc)
      exact hM.trans_le hW
    intro he
    exact h1 ((tendsto_add_atTop_nat 1).eventually he)
  rw [finite_mean_unmarked_spine_law,ae_map_iff measurable_marked_spine_family.aemeasurable
    (show MeasurableSet {x : Label→ℕ | ∃ᶠ n : ℕ in atTop,M<finite_mean_growth_weight ν n x} by
      convert MeasurableSet.measurableSet_limsup (s:=fun n=>{x | M<finite_mean_growth_weight ν n x})
        (fun n=>measurableSet_lt measurable_const (measurable_finite_mean_growth_weight ν n)) using 1
      ext x
      change (∃ᶠ n : ℕ in atTop,x∈{x | M<finite_mean_growth_weight ν n x}) ↔ _
      exact mem_limsup_iff_frequently_mem.symm)]
  exact hmark

/-- The true unmarked biased process diverges along the whole sequence
when its offspring logarithmic moment is infinite. -/
theorem finite_mean_spine_weight_tendsto_top (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<(offspring_mean ν).toReal) (hlog : offspring_xlogx_moment ν=∞) :
    ∀ᵐ x ∂finite_mean_unmarked_spine_law ν (by intro h; norm_num [h] at hm)
      (by intro h; norm_num [h] at hm),
      Tendsto (fun n=>finite_mean_growth_weight ν n x) atTop atTop := by
  have hm0 : offspring_mean ν≠0 := by intro h; norm_num [h] at hm
  have hmfin : offspring_mean ν≠∞ := by intro h; norm_num [h] at hm
  let Q := finite_mean_unmarked_spine_law ν hm0 hmfin
  have hf : ∀ᵐ x ∂Q,∀ k : ℕ,∃ᶠ n : ℕ in atTop,(k:ℝ)<finite_mean_growth_weight ν n x :=
    ae_all_iff.mpr (fun k=>finite_mean_spine_weight_frequent_large ν hm hlog k)
  have hp : ∀ᵐ x ∂Q,∀ n : ℕ,0<finite_mean_growth_weight ν n x :=
    ae_all_iff.mpr (finite_mean_unmarked_generation_positive ν hm0 hmfin)
  filter_upwards [hf,hp,finite_mean_spine_reciprocal_ae_tendsto ν hm0 hmfin] with x hx hpos hy
  obtain ⟨y,hy⟩ := hy
  have hy0 : y=0 := by
    by_contra hne
    have ht : Tendsto (fun n=>finite_mean_growth_weight ν n x) atTop (𝓝 y⁻¹) := by
      simpa [finite_mean_spine_reciprocal] using hy.inv₀ hne
    obtain ⟨k,hk⟩ := exists_nat_gt y⁻¹
    have hbelow : ∀ᶠ n in atTop,finite_mean_growth_weight ν n x<(k:ℝ) :=
      ht.eventually (gt_mem_nhds hk)
    exact (hx k) (hbelow.mono fun n hn=>not_lt_of_ge hn.le)
  subst y
  have ht : Tendsto (fun n=>finite_mean_spine_reciprocal ν n x) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy,Eventually.of_forall fun n=>inv_pos.mpr (hpos n)⟩
  convert ht.inv_tendsto_nhdsGT_zero using 1
  funext n
  change finite_mean_growth_weight ν n x=(finite_mean_spine_reciprocal ν n x)⁻¹
  simp [finite_mean_spine_reciprocal]

/-- Actual ordinary expectation of the clipped growth, computed from
the reciprocal clipped at one under the true size-biased law. -/
theorem finite_mean_growth_clipped_expectation (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm0 : offspring_mean ν≠0) (hmfin : offspring_mean ν≠∞) (n : ℕ) :
    (∫ x,min (finite_mean_spine_reciprocal ν n x) 1 ∂finite_mean_unmarked_spine_law ν hm0 hmfin) =
      ∫ x,min (finite_mean_growth_weight ν n x) 1 ∂infinitePi (fun _ : Label=>ν) := by
  let g := fun x=>min (finite_mean_spine_reciprocal ν n x) 1
  have hg : StronglyMeasurable[finite_mean_observed_filtration n] g :=
    ((finite_mean_spine_reciprocal_adapted ν n).measurable.min measurable_const).stronglyMeasurable
  have h := finite_mean_spine_setIntegral ν hm0 hmfin n g hg Set.univ MeasurableSet.univ
  rw [setIntegral_univ,setIntegral_univ] at h
  rw [h]
  apply integral_congr_ae (ae_of_all _ fun x=>?_ )
  change finite_mean_growth_weight ν n x*min (finite_mean_spine_reciprocal ν n x) 1 =
    min (finite_mean_growth_weight ν n x) 1
  let w := finite_mean_growth_weight ν n x
  have hw : 0≤w := finite_mean_growth_nonneg ν n x
  change w*min w⁻¹ 1=min w 1
  rcases hw.eq_or_lt with hw0 | hwpos
  · simp [← hw0]
  · rw [mul_min_of_nonneg _ _ hwpos.le,mul_inv_cancel₀ hwpos.ne',mul_one,min_comm]

/-- The ordinary a.s. martingale limit is zero, using the true
finite-depth change of measure and two bounded convergence arguments. -/
theorem finite_mean_growth_limit_zero_of_infinite_xlogx (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<(offspring_mean ν).toReal) (hlog : offspring_xlogx_moment ν=∞) :
    ∀ᵐ x ∂infinitePi (fun _ : Label=>ν),finite_mean_growth_limit ν x=0 := by
  have hm0 : offspring_mean ν≠0 := by intro h; norm_num [h] at hm
  have hmfin : offspring_mean ν≠∞ := by intro h; norm_num [h] at hm
  let P := infinitePi (fun _ : Label=>ν)
  let Q := finite_mean_unmarked_spine_law ν hm0 hmfin
  let W := finite_mean_growth_weight ν
  let Y := finite_mean_spine_reciprocal ν
  let L := finite_mean_growth_limit ν
  have htQ : Tendsto (fun n=>∫ x,min (Y n x) 1 ∂Q) atTop (𝓝 0) := by
    have hz : (∫ x : Label→ℕ,(0:ℝ) ∂Q)=0 := integral_zero _ _
    rw [← hz]
    apply tendsto_integral_of_dominated_convergence (fun _=>1)
    · intro n
      exact (((finite_mean_spine_reciprocal_adapted ν n).measurable.mono
        (finite_mean_observed_filtration.le n) le_rfl).min measurable_const).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun x=>by
        change ‖min ((finite_mean_growth_weight ν n x)⁻¹) 1‖≤1
        rw [Real.norm_of_nonneg (le_min (inv_nonneg.mpr (finite_mean_growth_nonneg ν n x)) zero_le_one)]
        exact min_le_right _ _
    · filter_upwards [finite_mean_spine_weight_tendsto_top ν hm hlog] with x hx
      have h : Tendsto (fun n=>Y n x) atTop (𝓝 0) := hx.inv_tendsto_atTop
      simpa using h.min (tendsto_const_nhds (x:=(1:ℝ)))
  have htP : Tendsto (fun n=>∫ x,min (W n x) 1 ∂P) atTop
      (𝓝 (∫ x,min (L x) 1 ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>1)
    · intro n
      exact ((measurable_finite_mean_growth_weight ν n).min measurable_const).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun x=>by
        rw [Real.norm_of_nonneg (le_min (finite_mean_growth_nonneg ν n x) zero_le_one)]
        exact min_le_right _ _
    · filter_upwards [finite_mean_growth_ae_tendsto ν hm0 hmfin] with x hx
      exact hx.min tendsto_const_nhds
  have ht0 : Tendsto (fun n=>∫ x,min (W n x) 1 ∂P) atTop (𝓝 0) := by
    simpa only [W,Y,Q,P,finite_mean_growth_clipped_expectation ν hm0 hmfin] using htQ
  have hzero : (∫ x,min (L x) 1 ∂P)=0 := tendsto_nhds_unique htP ht0
  have hL0 := finite_mean_growth_limit_nonneg ν hm0 hmfin
  have hLmin : 0≤ᵐ[P] (fun x=>min (L x) 1) := hL0.mono fun x hx=>le_min hx zero_le_one
  have hI : Integrable (fun x=>min (L x) 1) P := by
    apply Integrable.mono' (integrable_const (1:ℝ))
      ((measurable_finite_mean_growth_limit ν).min measurable_const).aestronglyMeasurable
    filter_upwards [hLmin] with x hx
    rw [Real.norm_of_nonneg hx]
    exact min_le_right _ _
  have he := (integral_eq_zero_iff_of_nonneg_ae hLmin hI).mp hzero
  filter_upwards [he,hL0] with x hx hx0
  change min (L x) 1=0 at hx
  change L x=0
  rcases min_choice (L x) 1 with h | h <;> rw [h] at hx
  · exact hx
  · norm_num at hx

/-- Theorem 13.2: the normalized count tends to +∞ under the genuine
size-biased infinite law and to zero under the original iid tree law. -/
theorem supercritical_branching_llogl_necessity (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hm : 1<(offspring_mean ν).toReal) (hlog : offspring_xlogx_moment ν=∞) :
    (∀ᵐ x ∂finite_mean_unmarked_spine_law ν (by intro h; norm_num [h] at hm)
      (by intro h; norm_num [h] at hm),Tendsto (fun n=>finite_mean_growth_weight ν n x) atTop atTop) ∧
    (∀ᵐ x ∂infinitePi (fun _ : Label=>ν),
      Tendsto (fun n=>finite_mean_growth_weight ν n x) atTop (𝓝 0)) := by
  have hm0 : offspring_mean ν≠0 := by intro h; norm_num [h] at hm
  have hmfin : offspring_mean ν≠∞ := by intro h; norm_num [h] at hm
  refine ⟨finite_mean_spine_weight_tendsto_top ν hm hlog,?_⟩
  filter_upwards [finite_mean_growth_ae_tendsto ν hm0 hmfin,
    finite_mean_growth_limit_zero_of_infinite_xlogx ν hm hlog] with x hx hz
  rwa [hz] at hx

end MathLibrary.Probability.BranchingProcesses
