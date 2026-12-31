import MathLibrary.InformationTheory.NaturalRelativeEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-! # Relative entropy of a finite measurable partition -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory

namespace MathLibrary.MeasureIntegration

noncomputable section

/-- Math Workspace anchor: h-e525f11fc92b4e4b
Pushing forward to finitely many measurable labels gives the finite natural-log KL sum. -/
theorem grouped_kl_formula {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [mι : MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : α → ι) (hf : Measurable f) (hPQ : P ≪ Q) :
    _root_.InformationTheory.klDiv (P.map f) (Q.map f) ≠ ∞ ∧
      (_root_.InformationTheory.klDiv (P.map f) (Q.map f)).toReal =
        ∑ i : ι, P.real (f ⁻¹' {i}) * Real.log (P.real (f ⁻¹' {i}) / Q.real (f ⁻¹' {i})) := by
  classical
  have htop : mι = (⊤ : MeasurableSpace ι) := by
    exact eq_top_iff.2 fun s _ ↦ (Set.to_countable s).measurableSet
  subst mι
  letI : MeasurableSpace ι := ⊤
  letI : IsProbabilityMeasure (P.map f) :=
    Measure.isProbabilityMeasure_map (μ := P) hf.aemeasurable
  letI : IsProbabilityMeasure (Q.map f) :=
    Measure.isProbabilityMeasure_map (μ := Q) hf.aemeasurable
  let p : PMF ι := (P.map f).toPMF
  let q : PMF ι := (Q.map f).toPMF
  have hp (i : ι) : p i = P (f ⁻¹' {i}) := by
    change (P.map f).toPMF i = _
    rw [Measure.toPMF_apply, Measure.map_apply hf (measurableSet_singleton i)]
  have hq (i : ι) : q i = Q (f ⁻¹' {i}) := by
    change (Q.map f).toPMF i = _
    rw [Measure.toPMF_apply, Measure.map_apply hf (measurableSet_singleton i)]
  have hp_zero (i : ι) (hi : Q (f ⁻¹' {i}) = 0) : P (f ⁻¹' {i}) = 0 := hPQ hi
  have hsupport : p.support ⊆ q.support := by
    intro i hi
    rw [PMF.mem_support_iff, hq i]
    intro hi_zero
    exact ((PMF.mem_support_iff p i).1 hi) ((hp i).trans (hp_zero i hi_zero))
  have hp_measure : p.toMeasure = P.map f := Measure.toPMF_toMeasure (P.map f)
  have hq_measure : q.toMeasure = Q.map f := Measure.toPMF_toMeasure (Q.map f)
  constructor
  · simpa only [hp_measure, hq_measure] using
      (MathLibrary.InformationTheory.klDiv_nats_ne_top_iff_support p q).2 hsupport
  · simpa only [hp_measure, hq_measure, hp, hq, measureReal_def] using
      MathLibrary.InformationTheory.klDiv_nats_toReal_sum p q hsupport

/-- Math Workspace anchor: h-e525f11fc92b4e4b
Jensen's inequality on one grouping cell. At a positive-mass cell, equality
holds exactly when the Radon–Nikodym density is almost everywhere constant for
the restricted reference measure. -/
theorem grouped_kl_cell {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q)
    (hInt : Integrable (fun x => (P.rnDeriv Q x).toReal * Real.log (P.rnDeriv Q x).toReal) Q)
    (s : Set α) (hs : MeasurableSet s) :
    let t := fun x => (P.rnDeriv Q x).toReal
    let p := P.real s
    let q := Q.real s
    p * Real.log (p / q) ≤ (∫ x in s, t x * Real.log (t x) ∂Q) ∧
      ((∫ x in s, t x * Real.log (t x) ∂Q) = p * Real.log (p / q) ↔
        (Q s ≠ 0 → ∃ c : ℝ, ∀ᵐ x ∂(Q.restrict s), t x = c)) := by
  classical
  intro t p q
  by_cases hQ_zero : Q s = 0
  · have hP_zero : P s = 0 := hPQ hQ_zero
    have hp_zero : p = 0 := by
      change (P s).toReal = 0
      rw [hP_zero, ENNReal.toReal_zero]
    have h_restrict_zero : Q.restrict s = 0 := Measure.restrict_eq_zero.mpr hQ_zero
    simp [hp_zero, h_restrict_zero, hQ_zero]

  letI : NeZero (Q.restrict s) :=
    ⟨fun h => hQ_zero (Measure.restrict_eq_zero.mp h)⟩
  let φ : ℝ → ℝ := fun r => r * Real.log r
  have hQ_finite : Q s ≠ ∞ := measure_ne_top Q s
  have hq_pos : 0 < q := ENNReal.toReal_pos hQ_zero hQ_finite
  have ht_range : ∀ᵐ x ∂(Q.restrict s), t x ∈ Set.Ici (0 : ℝ) :=
    Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have ht_int : Integrable t (Q.restrict s) :=
    (Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q)).restrict
  have hφ_int : Integrable (φ ∘ t) (Q.restrict s) := hInt.restrict
  have ht_integral : (∫ x in s, t x ∂Q) = p :=
    Measure.setIntegral_toReal_rnDeriv' hPQ hs
  have ht_average : (⨍ x in s, t x ∂Q) = p / q := by
    rw [setAverage_eq, smul_eq_mul, ht_integral]
    exact (div_eq_inv_mul p q).symm

  have h_scaled_t : q * φ (⨍ x in s, t x ∂Q) = p * Real.log (p / q) := by
    rw [ht_average]
    change q * ((p / q) * Real.log (p / q)) = _
    rw [← mul_assoc, mul_comm q (p / q), div_mul_cancel₀ p hq_pos.ne']
  have h_scaled_φ : q * (⨍ x in s, φ (t x) ∂Q) = (∫ x in s, φ (t x) ∂Q) := by
    simpa only [smul_eq_mul] using
      (measure_smul_setAverage (μ := Q) (s := s) (fun x => φ (t x)) hQ_finite)
  have h_jensen : φ (⨍ x in s, t x ∂Q) ≤ ⨍ x in s, φ (t x) ∂Q :=
    Real.strictConvexOn_mul_log.convexOn.map_average_le
      Real.continuous_mul_log.continuousOn isClosed_Ici ht_range ht_int hφ_int
  constructor
  · calc
      p * Real.log (p / q) = q * φ (⨍ x in s, t x ∂Q) := h_scaled_t.symm
      _ ≤ q * (⨍ x in s, φ (t x) ∂Q) := mul_le_mul_of_nonneg_left h_jensen hq_pos.le
      _ = ∫ x in s, φ (t x) ∂Q := h_scaled_φ
  · constructor
    · intro h_eq _
      have h_strict :
          t =ᵐ[Q.restrict s] Function.const α (⨍ x in s, t x ∂Q) ∨
            φ (⨍ x in s, t x ∂Q) < ⨍ x in s, φ (t x) ∂Q :=
        Real.strictConvexOn_mul_log.ae_eq_const_or_map_average_lt
          Real.continuous_mul_log.continuousOn isClosed_Ici ht_range ht_int hφ_int
      rcases h_strict with h_const | h_lt
      · refine ⟨p / q, ?_⟩
        simpa only [Filter.EventuallyEq, Function.const_apply, ht_average] using h_const
      · have h_scaled_lt := mul_lt_mul_of_pos_left h_lt hq_pos
        rw [h_scaled_t, h_scaled_φ] at h_scaled_lt
        exact ((ne_of_lt h_scaled_lt) h_eq.symm).elim
    · intro h_exists
      obtain ⟨c, hc⟩ := h_exists hQ_zero
      have ht_const : t =ᵐ[Q.restrict s] (fun _ : α => c) := hc
      have hφ_const : (fun x => φ (t x)) =ᵐ[Q.restrict s] (fun _ : α => φ c) :=
        hc.mono fun _ hx => congrArg φ hx
      have ht_average_const : (⨍ x in s, t x ∂Q) = c :=
        (average_congr ht_const).trans (average_const (Q.restrict s) c)
      have hφ_average_const : (⨍ x in s, φ (t x) ∂Q) = φ c :=
        (average_congr hφ_const).trans (average_const (Q.restrict s) (φ c))
      calc
        (∫ x in s, t x * Real.log (t x) ∂Q) = q * (⨍ x in s, φ (t x) ∂Q) :=
          h_scaled_φ.symm
        _ = q * φ (⨍ x in s, t x ∂Q) := by rw [ht_average_const, hφ_average_const]
        _ = p * Real.log (p / q) := h_scaled_t

/-- Math Workspace anchor: h-e525f11fc92b4e4b
A cell with zero mass under the original measure has zero density almost
everywhere for the restricted reference measure. -/
theorem grouped_kl_cell_ae_zero_of_zero_mass {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] (hPQ : P ≪ Q)
    (s : Set α) (hs : MeasurableSet s) (hP_zero : P s = 0) :
    ∀ᵐ x ∂(Q.restrict s), (P.rnDeriv Q x).toReal = 0 := by
  have h_nonneg : 0 ≤ᵐ[Q.restrict s] (fun x => (P.rnDeriv Q x).toReal) :=
    Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg
  have h_int : Integrable (fun x => (P.rnDeriv Q x).toReal) (Q.restrict s) :=
    (Measure.integrable_toReal_rnDeriv (μ := P) (ν := Q)).restrict
  have h_integral_zero : (∫ x in s, (P.rnDeriv Q x).toReal ∂Q) = 0 := by
    rw [Measure.setIntegral_toReal_rnDeriv' hPQ hs, measureReal_def, hP_zero, ENNReal.toReal_zero]
  simpa only [Filter.EventuallyEq, Pi.zero_apply] using
    (integral_eq_zero_iff_of_nonneg_ae h_nonneg h_int).mp h_integral_zero

private theorem finite_partition_labels {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [MeasurableSpace ι] (cells : ι → Set α) (hMeas : ∀ i, MeasurableSet (cells i))
    (hDisjoint : Pairwise (fun i j => Disjoint (cells i) (cells j)))
    (hCover : (⋃ i, cells i) = univ) :
    ∃ f : α → ι, Measurable f ∧ ∀ i, f ⁻¹' {i} = cells i := by
  classical
  have hExists (x : α) : ∃ i, x ∈ cells i := by
    have hx : x ∈ ⋃ i, cells i := by
      rw [hCover]
      exact mem_univ x
    exact mem_iUnion.mp hx
  let f (x : α) : ι := Classical.choose (hExists x)
  have hMember (x : α) : x ∈ cells (f x) := Classical.choose_spec (hExists x)
  have hFiber (i : ι) : f ⁻¹' {i} = cells i := by
    ext x
    change f x = i ↔ x ∈ cells i
    refine ⟨fun h => h ▸ hMember x, fun hx => ?_⟩
    by_contra hne
    exact (Set.disjoint_left.mp (hDisjoint hne)) (hMember x) hx
  refine ⟨f, measurable_to_countable' ?_, hFiber⟩
  intro i
  rw [hFiber i]
  exact hMeas i

/-- The finite logarithmic sum over cells of positive reference mass. -/
def partition_relative_entropy_sum {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (P Q : Measure α) (cells : ι → Set α) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun i => Q (cells i) ≠ 0),
    P.real (cells i) * Real.log (P.real (cells i) / Q.real (cells i))

private theorem partition_relative_entropy_sum_eq_univ {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] (P Q : Measure α) (hPQ : P ≪ Q) (cells : ι → Set α) :
    partition_relative_entropy_sum P Q cells =
      ∑ i, P.real (cells i) * Real.log (P.real (cells i) / Q.real (cells i)) := by
  classical
  unfold partition_relative_entropy_sum
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro i _ hi
  have hQzero : Q (cells i) = 0 := by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi
  have hPzero : P (cells i) = 0 := hPQ hQzero
  have hPRealZero : P.real (cells i) = 0 := by
    rw [measureReal_def, hPzero, ENNReal.toReal_zero]
  rw [hPRealZero, zero_mul]

/-- Math Workspace anchor: h-e525f11fc92b4e4b
A finite measurable partition admits measurable labels. The extended KL divergence
of the two label laws is finite, is computed by the positive-reference-cell sum,
and equals the original divergence just when the likelihood ratio is constant
almost everywhere in each cell of positive reference mass. -/
theorem finite_partition_relative_entropy {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (cells : ι → Set α) (hMeas : ∀ i, MeasurableSet (cells i))
    (hDisjoint : Pairwise (fun i j => Disjoint (cells i) (cells j)))
    (hCover : (⋃ i, cells i) = univ) (hFinite : _root_.InformationTheory.klDiv P Q ≠ ∞) :
    ∃ f : α → ι, Measurable f ∧ (∀ i, f ⁻¹' {i} = cells i) ∧
      let grouped := _root_.InformationTheory.klDiv (P.map f) (Q.map f)
      grouped ≠ ∞ ∧ grouped.toReal = partition_relative_entropy_sum P Q cells ∧
        grouped ≤ _root_.InformationTheory.klDiv P Q ∧
        (grouped = _root_.InformationTheory.klDiv P Q ↔
          ∀ i, Q (cells i) ≠ 0 → ∃ c : ℝ, ∀ᵐ x ∂(Q.restrict (cells i)), (P.rnDeriv Q x).toReal = c) ∧
        (∀ i, Q (cells i) = 0 → P (cells i) = 0) ∧
        (∀ i, P (cells i) = 0 → ∀ᵐ x ∂(Q.restrict (cells i)), (P.rnDeriv Q x).toReal = 0) := by
  classical
  obtain ⟨f, hf, hFibers⟩ := finite_partition_labels cells hMeas hDisjoint hCover
  refine ⟨f, hf, hFibers, ?_⟩
  dsimp only
  obtain ⟨hPQ, hLLR⟩ := _root_.InformationTheory.klDiv_ne_top_iff.1 hFinite
  let t (x : α) := (P.rnDeriv Q x).toReal
  let phi (x : α) := t x * Real.log (t x)
  let term (i : ι) := P.real (cells i) * Real.log (P.real (cells i) / Q.real (cells i))
  let cellIntegral (i : ι) := ∫ x in cells i, phi x ∂Q
  have hPhi : Integrable phi Q := (integrable_rnDeriv_mul_log_iff hPQ).2 hLLR
  have hCell (i : ι) := grouped_kl_cell P Q hPQ hPhi (cells i) (hMeas i)
  have hTermLe (i : ι) : term i ≤ cellIntegral i := (hCell i).1
  have hTermEq (i : ι) : cellIntegral i = term i ↔
      (Q (cells i) ≠ 0 → ∃ c : ℝ, ∀ᵐ x ∂(Q.restrict (cells i)), t x = c) := (hCell i).2
  obtain ⟨hGroupedFinite, hGroupedFormula⟩ := grouped_kl_formula P Q f hf hPQ
  have hGroupedSum : (_root_.InformationTheory.klDiv (P.map f) (Q.map f)).toReal = ∑ i, term i := by
    simpa only [term, hFibers] using hGroupedFormula
  have hPositiveSum : partition_relative_entropy_sum P Q cells = ∑ i, term i :=
    partition_relative_entropy_sum_eq_univ P Q hPQ cells
  have hOriginalSum : (_root_.InformationTheory.klDiv P Q).toReal = ∑ i, cellIntegral i := calc
    (_root_.InformationTheory.klDiv P Q).toReal = ∫ x, phi x ∂Q :=
      (_root_.InformationTheory.toReal_klDiv_of_measure_eq hPQ
        (by simp only [measure_univ])).trans (integral_rnDeriv_mul_log hPQ).symm
    _ = ∫ x in ⋃ i, cells i, phi x ∂Q := by rw [hCover, setIntegral_univ]
    _ = ∑ i, cellIntegral i :=
      integral_iUnion_fintype hMeas hDisjoint (fun _ => hPhi.integrableOn)
  have hSumEq : (∑ i, term i) = (∑ i, cellIntegral i) ↔ ∀ i, term i = cellIntegral i := by
    have hNonnegative (i : ι) : 0 ≤ cellIntegral i - term i := sub_nonneg.mpr (hTermLe i)
    constructor
    · intro h i
      have hGapsZero : ∑ j, (cellIntegral j - term j) = 0 := by
        rw [Finset.sum_sub_distrib, h, sub_self]
      have hGapZero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hNonnegative j)).1
        hGapsZero i (Finset.mem_univ i)
      exact (sub_eq_zero.mp hGapZero).symm
    · intro h
      exact Finset.sum_congr rfl (fun i _ => h i)
  have hGroupedLe : _root_.InformationTheory.klDiv (P.map f) (Q.map f) ≤
      _root_.InformationTheory.klDiv P Q := by
    apply (ENNReal.toReal_le_toReal hGroupedFinite hFinite).1
    rw [hGroupedSum, hOriginalSum]
    exact Finset.sum_le_sum (fun i _ => hTermLe i)
  have hGroupedEq : _root_.InformationTheory.klDiv (P.map f) (Q.map f) =
      _root_.InformationTheory.klDiv P Q ↔
      ∀ i, Q (cells i) ≠ 0 → ∃ c : ℝ, ∀ᵐ x ∂(Q.restrict (cells i)), t x = c := by
    constructor
    · intro he i
      have hEqSum := hGroupedSum.symm.trans ((congrArg ENNReal.toReal he).trans hOriginalSum)
      exact (hTermEq i).1 ((hSumEq.1 hEqSum i).symm)
    · intro h
      apply (ENNReal.toReal_eq_toReal_iff' hGroupedFinite hFinite).1
      have hEqSum := hSumEq.2 (fun i => ((hTermEq i).2 (h i)).symm)
      exact hGroupedSum.trans (hEqSum.trans hOriginalSum.symm)
  refine ⟨hGroupedFinite, hGroupedSum.trans hPositiveSum.symm, hGroupedLe, hGroupedEq, ?_, ?_⟩
  · intro i hQzero
    exact hPQ hQzero
  · intro i hPzero
    exact grouped_kl_cell_ae_zero_of_zero_mass P Q hPQ (cells i) (hMeas i) hPzero

end

end MathLibrary.MeasureIntegration
