import MathLibrary.InformationTheory.ChannelCoding.ReferenceConverse.ReferenceBound
import MathLibrary.InformationTheory.BlockCoding.RandomCoding.Empirical

/-!
# Moments for possibly different rows of a fixed codeword
-/

open scoped BigOperators ENNReal
open Classical Set Filter MeasureTheory ProbabilityTheory

namespace MathLibrary.InformationTheory.ChannelCoding

open BlockCoding PrefixCoding.ArithmeticCoding

noncomputable section

variable {α β : Type*} [Fintype β] {n : ℕ}

local instance referenceDiscrete (β : Type*) : MeasurableSpace β := ⊤
local instance referenceSingletons (β : Type*) : MeasurableSingletonClass β := ⟨fun _ => trivial⟩

def referenceSum (W : α → PMF β) (q : PMF β) (x : Fin n → α) (y : Fin n → β) : ℝ :=
  ∑ i, referenceBits (W (x i)) q (y i)

theorem referenceWordDensity_of_supported (W : α → PMF β) (q : PMF β) (h : CoversChannelOutput W q)
    (x : Fin n → α) (y : Fin n → β) (hy : y ∈ (blockRows W x).support) :
    referenceWordDensity W q x y = (referenceSum W q x y : WithBot ℝ) := by
  have hb (i : Fin n) : referenceDensity (W (x i)) q (y i) = (referenceBits (W (x i)) q (y i) : WithBot ℝ) :=
    referenceDensity_of_supported _ _ _ ((blockRows_supported_iff W x y).1 hy i) (h (x i))
  simp only [referenceWordDensity, referenceSum, hb]
  let coeMap : ℝ →+ WithBot ℝ :=
    { toFun := fun x => x, map_zero' := rfl, map_add' := fun a b => WithBot.coe_add a b }
  exact (map_sum coeMap _ _).symm

theorem blockRows_toMeasure_pi (W : α → PMF β) (x : Fin n → α) :
    (blockRows W x).toMeasure = Measure.pi (fun i => (W (x i)).toMeasure) := by
  apply Measure.ext_of_singleton
  intro y
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), Measure.pi_singleton]
  rw [blockRows_mass]
  simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

theorem referenceBits_integral (v q : PMF β) (h : v.support ⊆ q.support) :
    (∫ y, referenceBits v q y ∂v.toMeasure) = (klDivergence v q).toReal := by
  rw [PMF.integral_eq_sum, klDivergence_toReal _ _ h, Finset.sum_div]
  simp only [smul_eq_mul, referenceBits, Real.logb, mul_div_assoc]

private theorem finiteMemLpTwo {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ : Measure γ) [IsFiniteMeasure μ] (f : γ → ℝ) :
    MemLp f 2 μ := by
  refine MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable
    (∑ x, ‖f x‖) (Filter.Eventually.of_forall fun x => ?_)
  exact Finset.single_le_sum (f := fun y => ‖f y‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ x)

/-- A one-row variance is computed under the actual conditional law. -/
def referenceRowVariance (v q : PMF β) : ℝ :=
  variance (referenceBits v q) v.toMeasure

variable [Fintype α] [Nonempty α]

/-- A uniform variance envelope over all single-use rows. -/
def referenceVarianceMaximum (W : α → PMF β) (q : PMF β) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun x => referenceRowVariance (W x) q)

omit [Fintype β] in
theorem referenceRowVariance_le_maximum (W : α → PMF β) (q : PMF β) (a : α) :
    referenceRowVariance (W a) q ≤ referenceVarianceMaximum W q :=
  Finset.le_sup' (fun x => referenceRowVariance (W x) q) (Finset.mem_univ a)

omit [Fintype β] in
theorem referenceVarianceMaximum_nonneg (W : α → PMF β) (q : PMF β) :
    0 ≤ referenceVarianceMaximum W q := by
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  exact (variance_nonneg _ _).trans (referenceRowVariance_le_maximum W q a)

omit [Fintype α] [Nonempty α] in
theorem referenceSum_integral (W : α → PMF β) (q : PMF β) (h : CoversChannelOutput W q)
    (x : Fin n → α) :
    (∫ y, referenceSum W q x y ∂(blockRows W x).toMeasure) =
      ∑ i, (klDivergence (W (x i)) q).toReal := by
  rw [blockRows_toMeasure_pi]
  simp only [referenceSum]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← referenceBits_integral _ _ (h (x i))]
    let μ := fun j : Fin n => (W (x j)).toMeasure
    have hEval := measurePreserving_eval μ i
    change (∫ w, (referenceBits (W (x i)) q ∘ Function.eval i) w ∂Measure.pi μ) =
      (∫ y, referenceBits (W (x i)) q y ∂μ i)
    rw [← hEval.map_eq]
    exact (integral_map hEval.measurable.aemeasurable
      (measurable_of_countable (referenceBits (W (x i)) q)).aestronglyMeasurable).symm
  · exact fun _ _ => Integrable.of_finite

omit [Fintype α] [Nonempty α] in
theorem referenceSum_variance (W : α → PMF β) (q : PMF β) (x : Fin n → α) :
    variance (referenceSum W q x) (blockRows W x).toMeasure =
      ∑ i, referenceRowVariance (W (x i)) q := by
  rw [blockRows_toMeasure_pi]
  rw [show referenceSum W q x = ∑ i : Fin n, (fun y : Fin n → β => referenceBits (W (x i)) q (y i)) by
    funext y
    simp only [referenceSum, Finset.sum_apply]]
  exact variance_sum_pi (X := fun i : Fin n => referenceBits (W (x i)) q)
    (fun i => finiteMemLpTwo (W (x i)).toMeasure (referenceBits (W (x i)) q))

theorem referenceSum_variance_le (W : α → PMF β) (q : PMF β) (x : Fin n → α) :
    variance (referenceSum W q x) (blockRows W x).toMeasure ≤ n * referenceVarianceMaximum W q := by
  rw [referenceSum_variance]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ =>
    referenceRowVariance_le_maximum W q (x i)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

omit [Fintype α] [Nonempty α] in
theorem referenceDensity_supported_event_le (W : α → PMF β) (q : PMF β) (h : CoversChannelOutput W q)
    (x : Fin n → α) (a eta : ℝ) (heta : 0 < eta)
    (ha : (∫ y, referenceSum W q x y ∂(blockRows W x).toMeasure) + eta ≤ a) :
    eventProb (blockRows W x) {y | (a : WithBot ℝ) < referenceWordDensity W q x y} ≤
      variance (referenceSum W q x) (blockRows W x).toMeasure / eta ^ 2 := by
  let P := blockRows W x
  let f := referenceSum W q x
  let m := ∫ y, f y ∂P.toMeasure
  let s := {y | (a : WithBot ℝ) < referenceWordDensity W q x y}
  let b := {y | eta ≤ |f y - m|}
  have hsubset : s ∩ P.support ⊆ b := by
    intro y hy
    have hd : (a : WithBot ℝ) < (f y : WithBot ℝ) := by
      simpa only [s, Set.mem_setOf_eq, referenceWordDensity_of_supported W q h x y hy.2, f] using hy.1
    have hr := WithBot.coe_lt_coe.mp hd
    change eta ≤ |f y - m|
    have hma : m + eta ≤ a := ha
    exact (by linarith : eta ≤ f y - m).trans (le_abs_self _)
  have hfin : P.toOuterMeasure b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (outerMeasure_univ P ▸ P.toOuterMeasure.mono (subset_univ b))
  have hCheb := meas_ge_le_variance_div_sq (finiteMemLpTwo P.toMeasure f) heta
  have hdiv : 0 ≤ variance f P.toMeasure / eta^2 := div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCheb
  rw [ENNReal.toReal_ofReal hdiv] at hreal
  calc
    eventProb P s ≤ eventProb P b :=
      ENNReal.toReal_mono hfin (P.toOuterMeasure_mono hsubset)
    _ ≤ _ := by simpa only [eventProb, ← PMF.toMeasure_apply_eq_toOuterMeasure, b, m] using hreal

end

end MathLibrary.InformationTheory.ChannelCoding
