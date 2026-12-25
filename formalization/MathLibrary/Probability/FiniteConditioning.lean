import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Nat.Lattice
import Mathlib.Tactic

/-!
# Finite probability and event conditioning
Source correspondence is recorded in `SOURCE_INDEX.jsonl`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal Classical

namespace MathLibrary.Probability

/-- The real event probabilities of the normalization of finite nonnegative weights. -/
theorem exists_pmf_real_apply_eq_weight_sum_div {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (w : Ω → ℝ≥0)
    (hw : 0 < ∑ i, w i) :
    ∃ p : PMF Ω, ∀ A : Finset Ω,
      p.toMeasure.real (A : Set Ω) = (∑ i ∈ A, (w i : ℝ)) / ∑ i, (w i : ℝ) := by
  have hsum : (∑' i, (w i : ℝ≥0∞)) = ((∑ i, w i : ℝ≥0) : ℝ≥0∞) := by
    rw [tsum_fintype, ENNReal.coe_finset_sum]
  have h0 : (∑' i, (w i : ℝ≥0∞)) ≠ 0 := by simpa [hsum] using (ne_of_gt hw)
  have htop : (∑' i, (w i : ℝ≥0∞)) ≠ ⊤ := by simp
  let p := PMF.normalize (fun i ↦ (w i : ℝ≥0∞)) h0 htop
  refine ⟨p, fun A ↦ ?_⟩
  rw [measureReal_def, PMF.toMeasure_apply_finset, ENNReal.toReal_sum (fun i _ ↦ p.apply_ne_top i)]
  simp only [p, PMF.normalize_apply, hsum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.coe_toReal]
  rw [← Finset.sum_mul, div_eq_mul_inv]
  push_cast
  rfl

/-- The real-valued version of measure conditioning. Use at positive conditioning mass. -/
private theorem conditional_real_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {B : Set Ω} (hB : MeasurableSet B) (A : Set Ω) :
    (μ[|B]).real A = μ.real (B ∩ A) / μ.real B := by
  simp only [measureReal_def, cond_apply hB, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
  exact mul_comm _ _

/-- The multiplication rule for a finite sequence with positive conditioning prefixes. -/
theorem measure_real_prefix_inter_eq_prod_cond {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : ℕ → Set Ω)
    (hA : ∀ j, MeasurableSet (A j)) (n : ℕ)
    (hpositive : ∀ j < n, 0 < μ.real (⋂ i < j, A i)) :
    μ.real (⋂ i < n, A i) = ∏ j ∈ Finset.range n, (μ[|⋂ i < j, A i]).real (A j) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hB : MeasurableSet (⋂ i < n, A i) := .iInter fun i ↦ .iInter fun _ ↦ hA i
      rw [Set.biInter_lt_succ, Finset.prod_range_succ,
        ← ih (fun j hj ↦ hpositive j (Nat.lt_succ_of_lt hj)), conditional_real_apply μ hB]
      field_simp [ne_of_gt (hpositive n (Nat.lt_succ_self n))]

/-- Total probability over a finite measurable partition, excluding all zero-mass cells. -/
theorem measure_real_eq_sum_mul_cond {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsFiniteMeasure μ] (H : ι → Set Ω)
    (hH : ∀ i, MeasurableSet (H i)) (hdisj : Pairwise (fun i j ↦ Disjoint (H i) (H j)))
    (hcover : (⋃ i, H i) = univ) {D : Set Ω} (hD : MeasurableSet D) :
    μ.real D =
      ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < μ.real (H i)),
        μ.real (H i) * (μ[|H i]).real D := by
  have hunion : (⋃ i, H i ∩ D) = D := by rw [← iUnion_inter, hcover, univ_inter]
  have hp : Pairwise (fun i j ↦ Disjoint (H i ∩ D) (H j ∩ D)) := by
    intro i j hij
    exact (hdisj hij).mono inter_subset_left inter_subset_left
  have hmass : μ.real D = ∑ i, μ.real (H i ∩ D) := by
    calc
      μ.real D = μ.real (⋃ i, H i ∩ D) := congrArg μ.real hunion.symm
      _ = ∑ i, μ.real (H i ∩ D) :=
        measureReal_iUnion_fintype (μ := μ) hp (fun i ↦ (hH i).inter hD)
  rw [hmass, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < μ.real (H i)
  · simp only [if_pos hi, conditional_real_apply μ (hH i)]
    field_simp [ne_of_gt hi]
  · have hzero : μ.real (H i) = 0 := le_antisymm (le_of_not_gt hi) measureReal_nonneg
    simp [hi, measureReal_mono_null inter_subset_left hzero]

/-- Bayes' rule over a finite partition, including the zero-prior case. -/
theorem conditional_real_eq_bayes_finite_partition {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (H : ι → Set Ω) (hH : ∀ i, MeasurableSet (H i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (H i) (H j))) (hcover : (⋃ i, H i) = univ)
    {D : Set Ω} (hD : MeasurableSet D) (_hpos : 0 < μ.real D) (i : ι) :
    (μ[|D]).real (H i) =
      if 0 < μ.real (H i) then
        (μ.real (H i) * (μ[|H i]).real D) /
          ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < μ.real (H j)),
            μ.real (H j) * (μ[|H j]).real D
      else 0 := by
  rw [← measure_real_eq_sum_mul_cond μ H hH hdisj hcover hD, conditional_real_apply μ hD]
  by_cases hi : 0 < μ.real (H i)
  · simp only [if_pos hi, conditional_real_apply μ (hH i), inter_comm D (H i)]
    congr 1
    field_simp [ne_of_gt hi]
  · have hzero : μ.real (H i) = 0 := le_antisymm (le_of_not_gt hi) measureReal_nonneg
    simp [hi, measureReal_mono_null inter_subset_right hzero]

private theorem generateFrom_singleton_compl {Ω : Type*} (t : Set Ω) :
    MeasurableSpace.generateFrom {tᶜ} = MeasurableSpace.generateFrom {t} := by
  apply le_antisymm
  · refine MeasurableSpace.generateFrom_singleton_le ?_
    exact (MeasurableSpace.GenerateMeasurable.basic t (mem_singleton t)).compl
  · refine MeasurableSpace.generateFrom_singleton_le ?_
    simpa only [compl_compl] using
      (MeasurableSpace.GenerateMeasurable.basic tᶜ (mem_singleton tᶜ)).compl

/-- Complementing the second event preserves independence, including zero-mass events. -/
theorem indepSet_iff_indepSet_compl_right {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (s t : Set Ω) :
    IndepSet s t μ ↔ IndepSet s tᶜ μ := by
  rw [IndepSet_iff_Indep, IndepSet_iff_Indep, generateFrom_singleton_compl]

/-- Independence of real variables on a finite space can be checked on pairs of atoms. -/
theorem indepFun_iff_finite_atomic_factorization {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) :
    X ⟂ᵢ[μ] Y ↔ ∀ a b : ℝ,
      μ {ω | X ω = a ∧ Y ω = b} = μ {ω | X ω = a} * μ {ω | Y ω = b} := by
  constructor
  · intro h a b
    exact h.measure_inter_preimage_eq_mul {a} {b} (measurableSet_singleton a)
      (measurableSet_singleton b)
  · intro h
    let Xr : Ω → range X := fun ω ↦ ⟨X ω, mem_range_self ω⟩
    let Yr : Ω → range Y := fun ω ↦ ⟨Y ω, mem_range_self ω⟩
    have hX : Measurable Xr := Measurable.of_discrete
    have hY : Measurable Yr := Measurable.of_discrete
    haveI : Finite (range X) := (finite_range X).to_subtype
    haveI : Finite (range Y) := (finite_range Y).to_subtype
    suffices hInd : Xr ⟂ᵢ[μ] Yr by
      exact hInd.comp measurable_subtype_coe measurable_subtype_coe
    rw [indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    refine Measure.ext_of_singleton ?_
    rintro ⟨a, b⟩
    rw [Measure.map_apply (hX.prodMk hY) (measurableSet_singleton _),
      ← singleton_prod_singleton, Measure.prod_prod,
      Measure.map_apply hX (measurableSet_singleton _),
      Measure.map_apply hY (measurableSet_singleton _)]
    have ha : Xr ⁻¹' {a} = {ω | X ω = a.1} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_setOf_eq, Xr]
      exact Subtype.ext_iff
    have hb : Yr ⁻¹' {b} = {ω | Y ω = b.1} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_setOf_eq, Yr]
      exact Subtype.ext_iff
    rw [Set.mk_preimage_prod, ha, hb]
    exact h a.1 b.1

end MathLibrary.Probability
