import MathLibrary.Probability.ConditionalExpectation.ObservedMean
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.CondVar
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace MathLibrary.Probability.JointDistributions

noncomputable section

variable {α β : Type*}

/-- Summing the joint mass over all entries of a column gives its marginal mass. -/
theorem joint_snd_mass (p : PMF (α × β)) (b : β) : p.map Prod.snd b = ∑' a, p (a, b) := by
  classical
  rw [PMF.map_apply, ENNReal.tsum_prod']
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single b (fun j hj => if_neg (Ne.symm hj)), if_pos rfl]

/-- Summing the joint mass over all entries of a row gives its marginal mass. -/
theorem joint_fst_mass (p : PMF (α × β)) (a : α) : p.map Prod.fst a = ∑' b, p (a, b) := by
  classical
  rw [PMF.map_apply, ENNReal.tsum_prod']
  have he (x : α) : (∑' b, if a = x then p (x, b) else 0) =
      if a = x then ∑' b, p (x, b) else 0 := by
    by_cases h : a = x <;> simp [h]
  simp_rw [he]
  rw [tsum_eq_single a (fun x hx => if_neg (Ne.symm hx)), if_pos rfl]

/-- The conditional first-coordinate law in a positive-mass column. -/
def conditionalColumn (p : PMF (α × β)) (b : β) (hb : p.map Prod.snd b ≠ 0) : PMF α :=
  PMF.normalize (fun a => p (a,b)) ((joint_snd_mass p b) ▸ hb)
    ((joint_snd_mass p b) ▸ (p.map Prod.snd).apply_ne_top b)

theorem conditionalColumn_mass (p : PMF (α × β)) (b : β) (hb : p.map Prod.snd b ≠ 0) (a : α) :
    conditionalColumn p b hb a = p (a,b) / p.map Prod.snd b := by
  rw [conditionalColumn, PMF.normalize_apply, ← joint_snd_mass, div_eq_mul_inv]

section DiscreteMeasures

variable [Countable α] [Countable β] [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β]

omit [Countable β] in
/-- The normalized column equals the first-coordinate law under conditioning on the second. -/
theorem conditionalColumn_toMeasure (p : PMF (α × β)) (b : β) (hb : p.map Prod.snd b ≠ 0) :
    (p.toMeasure[|Prod.snd ⁻¹' {b}]).map Prod.fst = (conditionalColumn p b hb).toMeasure := by
  apply Measure.ext_of_singleton
  intro a
  have hB : MeasurableSet (Prod.snd ⁻¹' ({b} : Set β) : Set (α × β)) :=
    measurable_snd (measurableSet_singleton _)
  have hMass : p.toMeasure (Prod.snd ⁻¹' {b}) = p.map Prod.snd b := by
    rw [← PMF.toMeasure_map_apply _ _ _ measurable_snd (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hPair : Prod.snd ⁻¹' ({b} : Set β) ∩ Prod.fst ⁻¹' ({a} : Set α) = {(a,b)} := by
    ext ⟨x,y⟩
    simp [and_comm]
  rw [Measure.map_apply measurable_fst (measurableSet_singleton _), cond_apply hB,
    hPair, hMass, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), conditionalColumn_mass, div_eq_mul_inv,
    mul_comm]

/-- A countable joint table is independent exactly when every cell factors into its marginals. -/
theorem joint_independent_iff_cells (p : PMF (α × β)) :
    IndepFun Prod.fst Prod.snd p.toMeasure ↔ ∀ a b, p (a,b) = p.map Prod.fst a * p.map Prod.snd b := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    show (fun z : α × β => (z.1,z.2)) = id from rfl, Measure.map_id,
    PMF.toMeasure_map _ _ measurable_fst, PMF.toMeasure_map _ _ measurable_snd]
  let ν := (p.map Prod.fst).toMeasure.prod (p.map Prod.snd).toMeasure
  have hCell (a : α) (b : β) :
      p.toMeasure {(a,b)} = ν {(a,b)} ↔ p (a,b) = p.map Prod.fst a * p.map Prod.snd b := by
    dsimp only [ν]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ← singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  constructor
  · intro h a b
    exact (hCell a b).mp (congrArg (fun μ : Measure (α × β) => μ {(a,b)}) h)
  · intro h
    apply Measure.ext_of_singleton
    rintro ⟨a,b⟩
    exact (hCell a b).mpr (h a b)

/-- Independence makes every positive-mass conditional column equal to the first marginal. -/
theorem conditionalColumn_eq_marginal_of_indep (p : PMF (α × β))
    (hi : IndepFun Prod.fst Prod.snd p.toMeasure) (b : β) (hb : p.map Prod.snd b ≠ 0) :
    conditionalColumn p b hb = p.map Prod.fst := by
  ext a
  rw [conditionalColumn_mass, (joint_independent_iff_cells p).mp hi a b,
    ENNReal.mul_div_cancel_right hb ((p.map Prod.snd).apply_ne_top b)]

/-- Independence is also equivalent to equality of every supported conditional column with
its first marginal. The null columns have zero joint mass and need no conditional law. -/
theorem joint_independent_iff_conditional_columns (p : PMF (α × β)) :
    IndepFun Prod.fst Prod.snd p.toMeasure ↔
      ∀ b (hb : p.map Prod.snd b ≠ 0), conditionalColumn p b hb = p.map Prod.fst := by
  constructor
  · exact conditionalColumn_eq_marginal_of_indep p
  · intro h
    apply (joint_independent_iff_cells p).mpr
    intro a b
    by_cases hb : p.map Prod.snd b = 0
    · have hle : p (a,b) ≤ p.map Prod.snd b := by
        rw [joint_snd_mass]
        exact ENNReal.le_tsum a
      rw [hb] at hle
      rw [hb, mul_zero]
      exact le_antisymm hle bot_le
    · have he := congrArg (fun q : PMF α => q a) (h b hb)
      change conditionalColumn p b hb a = p.map Prod.fst a at he
      rw [conditionalColumn_mass] at he
      rw [← he, mul_comm, ENNReal.mul_div_cancel hb ((p.map Prod.snd).apply_ne_top b)]

/-- Off positive columns the conditional mean is set to zero. -/
def columnMean (p : PMF (α × β)) (f : α → ℝ) (b : β) : ℝ := by
  classical
  exact if hb : p.map Prod.snd b ≠ 0 then ∫ a, f a ∂(conditionalColumn p b hb).toMeasure else 0

omit [Countable β] in
/-- Absolute integrability of the readout gives absolute integrability in every positive column. -/
theorem integrable_conditionalColumn (p : PMF (α × β)) (f : α → ℝ)
    (hf : Integrable (f ∘ Prod.fst) p.toMeasure) (b : β) (hb : p.map Prod.snd b ≠ 0) :
    Integrable f (conditionalColumn p b hb).toMeasure := by
  rw [← conditionalColumn_toMeasure p b hb,
    integrable_map_measure (Measurable.of_discrete (f := f)).aestronglyMeasurable measurable_fst.aemeasurable,
    ProbabilityTheory.cond]
  have hp : p.toMeasure (Prod.snd ⁻¹' {b}) ≠ 0 := by
    rw [← PMF.toMeasure_map_apply _ _ _ measurable_snd (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    exact hb
  exact hf.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr hp)

omit [Countable β] in
/-- The positive column mean is precisely the sum against the normalized cell weights. -/
theorem columnMean_eq_weighted_sum (p : PMF (α × β)) (f : α → ℝ)
    (hf : Integrable (f ∘ Prod.fst) p.toMeasure) (b : β) (hb : p.map Prod.snd b ≠ 0) :
    columnMean p f b = ∑' a, (p (a,b) / p.map Prod.snd b).toReal * f a := by
  rw [columnMean, dif_pos hb, PMF.integral_eq_tsum _ _ (integrable_conditionalColumn p f hf b hb)]
  simp only [conditionalColumn_mass, smul_eq_mul]

omit [Countable α] [Countable β] [MeasurableSingletonClass α] in
private theorem ae_observed_positive (p : PMF (α × β)) :
    ∀ᵐ z ∂p.toMeasure, p.map Prod.snd z.2 ≠ 0 := by
  let q := p.map Prod.snd
  have hq : ∀ᵐ b ∂q.toMeasure, b ∈ q.support := by
    apply (ae_mem_iff_measure_eq q.support_countable.measurableSet.nullMeasurableSet).mpr
    rw [measure_univ]
    exact (q.toMeasure_apply_eq_one_iff q.support_countable.measurableSet).mpr (Subset.rfl)
  have hmap : p.toMeasure.map Prod.snd = q.toMeasure := PMF.toMeasure_map _ _ measurable_snd
  exact ae_of_ae_map measurable_snd.aemeasurable (hmap.symm ▸ hq)

private abbrev columnInfo := MeasurableSpace.comap (Prod.snd : α × β → β) inferInstance

omit [Countable β] in
/-- The discrete column average gives the conditional expectation of the readout under the joint law. -/
theorem columnMean_ae_eq_condExp (p : PMF (α × β)) (f : α → ℝ)
    (hf : Integrable (f ∘ Prod.fst) p.toMeasure) :
    (columnMean p f ∘ Prod.snd) =ᵐ[p.toMeasure] p.toMeasure[f ∘ Prod.fst | columnInfo] := by
  classical
  let v := observedMean p.toMeasure (f ∘ Prod.fst) Prod.snd
  have hv : (v ∘ Prod.snd) =ᵐ[p.toMeasure] p.toMeasure[f ∘ Prod.fst | columnInfo] :=
    observedMean_ae_eq_condExp hf measurable_snd
  refine Filter.EventuallyEq.trans ?_ hv
  filter_upwards [ae_observed_positive p] with z hz
  have hpMap : (p.toMeasure.map Prod.snd) {z.2} = p.map Prod.snd z.2 := by
    rw [PMF.toMeasure_map _ _ measurable_snd, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hpositive : (p.toMeasure.map Prod.snd) {z.2} ≠ 0 := by rwa [hpMap]
  have hvz := observedMean_at_atom hf measurable_snd hpositive observedMean_measurable hv
  change columnMean p f z.2 = observedMean p.toMeasure (f ∘ Prod.fst) Prod.snd z.2
  rw [hvz, columnMean, dif_pos hz, ← conditionalColumn_toMeasure p z.2 hz,
    integral_map measurable_fst.aemeasurable Measurable.of_discrete.aestronglyMeasurable,
    ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, mul_comm,
    ← div_eq_mul_inv]
  have he : (p.toMeasure.map Prod.snd).real {z.2} = p.toMeasure.real (Prod.snd ⁻¹' {z.2}) := by
    change ((p.toMeasure.map Prod.snd) {z.2}).toReal = (p.toMeasure (Prod.snd ⁻¹' {z.2})).toReal
    rw [Measure.map_apply measurable_snd (measurableSet_singleton _)]
  rw [he]
  rfl

/-- Under independence every supported column has the overall mean. -/
theorem columnMean_eq_expectation_of_indep (p : PMF (α × β)) (f : α → ℝ)
    (hi : IndepFun Prod.fst Prod.snd p.toMeasure) (b : β) (hb : p.map Prod.snd b ≠ 0) :
    columnMean p f b = ∫ z, f z.1 ∂p.toMeasure := by
  rw [columnMean, dif_pos hb, conditionalColumn_eq_marginal_of_indep p hi b hb,
    ← PMF.toMeasure_map _ _ measurable_fst,
    integral_map measurable_fst.aemeasurable (Measurable.of_discrete (f := f)).aestronglyMeasurable]

/-- In a finite observation space the expectation is the marginal-weighted sum of the column averages. -/
theorem expectation_eq_sum_of_column_means [Fintype β] (p : PMF (α × β)) (f : α → ℝ)
    (hf : Integrable (f ∘ Prod.fst) p.toMeasure) :
    (∫ z, f z.1 ∂p.toMeasure) = ∑ b, (p.map Prod.snd b).toReal * columnMean p f b := by
  calc
    _ = ∫ z, (p.toMeasure[f ∘ Prod.fst | columnInfo]) z ∂p.toMeasure :=
      (integral_condExp (m := columnInfo) measurable_snd.comap_le).symm
    _ = ∫ z, columnMean p f z.2 ∂p.toMeasure := integral_congr_ae (columnMean_ae_eq_condExp p f hf).symm
    _ = _ := by
      rw [← integral_map measurable_snd.aemeasurable
        (Measurable.of_discrete (f := columnMean p f)).aestronglyMeasurable,
        PMF.toMeasure_map _ _ measurable_snd, PMF.integral_eq_sum]
      simp [smul_eq_mul]

/-- The variance in a positive-mass column. Zero records the null-column convention. -/
def columnVariance (p : PMF (α × β)) (f : α → ℝ) (b : β) : ℝ := by
  classical
  exact if hb : p.map Prod.snd b ≠ 0 then Var[f; (conditionalColumn p b hb).toMeasure] else 0

/-- The conditional variance agrees with the variance of the actual normalized column. -/
theorem columnVariance_ae_eq_condVar [Fintype α] [Fintype β] (p : PMF (α × β)) (f : α → ℝ) :
    (columnVariance p f ∘ Prod.snd) =ᵐ[p.toMeasure] Var[f ∘ Prod.fst; p.toMeasure | columnInfo] := by
  classical
  have hv := condVar_ae_eq_condExp_sq_sub_sq_condExp (m := columnInfo) measurable_snd.comap_le
    (MemLp.of_discrete (μ := p.toMeasure) (f := f ∘ Prod.fst) (p := 2))
  have hmean := columnMean_ae_eq_condExp p f Integrable.of_finite
  have hsquare := columnMean_ae_eq_condExp p (f ^ 2) Integrable.of_finite
  filter_upwards [ae_observed_positive p, hmean, hsquare, hv] with z hb hm hs hvz
  change columnVariance p f z.2 = Var[f ∘ Prod.fst; p.toMeasure | columnInfo] z
  rw [hvz]
  change columnVariance p f z.2 = (p.toMeasure[(f ^ 2) ∘ Prod.fst | columnInfo]) z -
    (p.toMeasure[f ∘ Prod.fst | columnInfo]) z ^ 2
  rw [← hs, ← hm]
  change columnVariance p f z.2 = columnMean p (f ^ 2) z.2 - columnMean p f z.2 ^ 2
  rw [columnVariance, dif_pos hb, columnMean, columnMean, dif_pos hb, dif_pos hb,
    variance_eq_sub MemLp.of_discrete]

/-- In a finite joint law, total variance decomposes into the marginal mean of column variances
and the marginal variance of the column means. -/
theorem variance_eq_column_decomposition [Fintype α] [Fintype β] (p : PMF (α × β)) (f : α → ℝ) :
    Var[f ∘ Prod.fst; p.toMeasure] =
      (∫ b, columnVariance p f b ∂(p.map Prod.snd).toMeasure) +
        Var[columnMean p f; (p.map Prod.snd).toMeasure] := by
  have hm := columnMean_ae_eq_condExp p f Integrable.of_finite
  have hv := columnVariance_ae_eq_condVar p f
  have hmap : p.toMeasure.map Prod.snd = (p.map Prod.snd).toMeasure :=
    PMF.toMeasure_map Prod.snd p measurable_snd
  rw [← hmap, integral_map measurable_snd.aemeasurable
    (Measurable.of_discrete (f := columnVariance p f)).aestronglyMeasurable,
    variance_map (Measurable.of_discrete (f := columnMean p f)).aemeasurable measurable_snd.aemeasurable]
  change Var[f ∘ Prod.fst; p.toMeasure] =
    (∫ z, (columnVariance p f ∘ Prod.snd) z ∂p.toMeasure) +
      Var[columnMean p f ∘ Prod.snd; p.toMeasure]
  rw [integral_congr_ae hv, variance_congr hm]
  exact (integral_condVar_add_variance_condExp (m := columnInfo) measurable_snd.comap_le
    MemLp.of_discrete).symm

private theorem pmf_ae_iff_on_support (p : PMF α) (s : α → Prop) :
    (∀ᵐ a ∂p.toMeasure, s a) ↔ ∀ a, p a ≠ 0 → s a := by
  classical
  rw [ae_iff, p.toMeasure_apply_eq_zero_iff MeasurableSet.of_discrete, Set.disjoint_left]
  simp only [PMF.mem_support_iff, Set.mem_setOf_eq]
  exact ⟨fun h _ ha => not_not.mp (h ha), fun h a ha hn => hn (h a ha)⟩

private theorem pmf_variance_eq_zero_iff_on_support [Fintype α] (p : PMF α) (f : α → ℝ) :
    Var[f; p.toMeasure] = 0 ↔ ∃ c : ℝ, ∀ a, p a ≠ 0 → f a = c := by
  constructor
  · intro h
    refine ⟨∫ a, f a ∂p.toMeasure, (pmf_ae_iff_on_support p _).mp ?_⟩
    exact ae_eq_integral_of_variance_eq_zero MemLp.of_discrete h
  · rintro ⟨c, hc⟩
    have he : f =ᵐ[p.toMeasure] fun _ => c := (pmf_ae_iff_on_support p _).mpr hc
    rw [variance_congr he, variance_eq_integral aemeasurable_const]
    simp

omit [Countable β] in
/-- The average within-column variance vanishes exactly for deterministic supported columns. -/
theorem within_column_variance_eq_zero_iff [Fintype α] [Fintype β] (p : PMF (α × β))
    (f : α → ℝ) :
    (∫ b, columnVariance p f b ∂(p.map Prod.snd).toMeasure) = 0 ↔
      ∀ b (hb : p.map Prod.snd b ≠ 0), ∃ c : ℝ, ∀ a, conditionalColumn p b hb a ≠ 0 → f a = c := by
  classical
  rw [PMF.integral_eq_sum]
  simp only [smul_eq_mul]
  have hn (b : β) : 0 ≤ columnVariance p f b := by
    rw [columnVariance]
    split
    · exact variance_nonneg _ _
    · exact le_rfl
  constructor
  · intro h b hb
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ =>
      mul_nonneg ENNReal.toReal_nonneg (hn b))).mp h b (Finset.mem_univ b)
    have hp := ENNReal.toReal_pos hb ((p.map Prod.snd).apply_ne_top b)
    have hv : columnVariance p f b = 0 := (mul_eq_zero.mp hz).resolve_left hp.ne'
    rw [columnVariance, dif_pos hb] at hv
    exact (pmf_variance_eq_zero_iff_on_support _ f).mp hv
  · intro h
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : p.map Prod.snd b = 0
    · simp [hb]
    · rw [columnVariance, dif_pos hb, (pmf_variance_eq_zero_iff_on_support _ f).mpr (h b hb), mul_zero]

omit [Countable α] [MeasurableSingletonClass α] in
/-- The between-column variance vanishes exactly when all supported means are equal. -/
theorem between_column_variance_eq_zero_iff [Fintype β] (p : PMF (α × β)) (f : α → ℝ) :
    Var[columnMean p f; (p.map Prod.snd).toMeasure] = 0 ↔
      ∃ c : ℝ, ∀ b, p.map Prod.snd b ≠ 0 → columnMean p f b = c :=
  pmf_variance_eq_zero_iff_on_support _ _

end DiscreteMeasures

end

end MathLibrary.Probability.JointDistributions
