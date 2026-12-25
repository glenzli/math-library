import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set
open scoped MeasureTheory

namespace MathLibrary.Probability

/-- The conditional event probability for a square observed together with its
input is its indicator, and changing the value at a null zero input preserves
the conditional-probability version. -/
theorem square_observation_indicator_versions {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hZero : μ {0} = 0) {A : Set ℝ} (hA : MeasurableSet A) :
    let event := {y : ℝ | y ^ 2 ∈ A}
    let original := event.indicator (fun _ ↦ (1 : ℝ))
    let modified := ({(0 : ℝ)} : Set ℝ).piecewise
      (fun _ ↦ A.indicator (fun _ ↦ (1 : ℝ)) 1) original
    Measurable original ∧ Measurable modified ∧
      original =ᵐ[μ] μ[original | borel ℝ] ∧
      modified =ᵐ[μ] μ[original | borel ℝ] := by
  classical
  dsimp only
  let event := {y : ℝ | y ^ 2 ∈ A}
  let original := event.indicator (fun _ ↦ (1 : ℝ))
  let modified := ({(0 : ℝ)} : Set ℝ).piecewise
    (fun _ ↦ A.indicator (fun _ ↦ (1 : ℝ)) 1) original
  change Measurable original ∧ Measurable modified ∧
    original =ᵐ[μ] μ[original | borel ℝ] ∧
    modified =ᵐ[μ] μ[original | borel ℝ]
  have he : MeasurableSet event := hA.preimage (measurable_id.pow_const 2)
  have horiginal : Measurable original := measurable_const.indicator he
  have hmodified : Measurable modified := measurable_const.piecewise
    (MeasurableSet.singleton 0) horiginal
  have hInt : Integrable original μ := (integrable_const (1 : ℝ)).indicator he
  have hCond : μ[original | borel ℝ] = original :=
    condExp_of_stronglyMeasurable le_rfl horiginal.stronglyMeasurable hInt
  have ha : ∀ᵐ y ∂μ, y ∉ ({(0 : ℝ)} : Set ℝ) := ae_iff.mpr (by simpa using hZero)
  refine ⟨horiginal, hmodified, ?_, ?_⟩
  · rw [hCond]
  · rw [hCond]
    filter_upwards [ha] with y hy
    exact piecewise_eq_of_notMem _ _ _ hy

/-- Each vertical slice of the graph of the square is a singleton, so the
joint law of the square and its observed input cannot have a plane density. -/
theorem square_observation_joint_not_absolutelyContinuous {μ : Measure ℝ}
    [IsProbabilityMeasure μ] :
    ¬ (Measure.map (fun y : ℝ ↦ (y ^ 2, y)) μ).AbsolutelyContinuous
      ((volume : Measure ℝ).prod volume) := by
  intro h
  let graph : Set (ℝ × ℝ) := {xy | xy.1 = xy.2 ^ 2}
  have hGraph : MeasurableSet graph :=
    (isClosed_eq continuous_fst (continuous_snd.pow 2)).measurableSet
  have hSection (y : ℝ) : (fun x : ℝ ↦ (x, y)) ⁻¹' graph = {y ^ 2} := by
    ext x
    simp [graph]
  have hNull : ((volume : Measure ℝ).prod volume) graph = 0 := by
    rw [Measure.prod_apply_symm hGraph]
    simp [hSection]
  have hOnGraph : (fun y : ℝ ↦ (y ^ 2, y)) ⁻¹' graph = univ := by
    ext y
    simp [graph]
  have hPair : Measurable (fun y : ℝ ↦ (y ^ 2, y)) :=
    (measurable_id.pow_const 2).prodMk measurable_id
  have hImpossible := h hNull
  rw [Measure.map_apply hPair hGraph, hOnGraph, measure_univ] at hImpossible
  exact one_ne_zero hImpossible

/-- The symmetric uniform interval law gives the two versions of the observed
square's conditional probabilities and puts its joint law on a plane-null graph. -/
theorem uniform_square_observation_versions_and_singular_joint {A : Set ℝ}
    (hA : MeasurableSet A) :
    let law := ProbabilityTheory.cond (volume : Measure ℝ) (Icc (-1) 1)
    let event := {y : ℝ | y ^ 2 ∈ A}
    let original := event.indicator (fun _ ↦ (1 : ℝ))
    let modified := ({(0 : ℝ)} : Set ℝ).piecewise
      (fun _ ↦ A.indicator (fun _ ↦ (1 : ℝ)) 1) original
    Measurable original ∧ Measurable modified ∧
      original =ᵐ[law] law[original | borel ℝ] ∧
      modified =ᵐ[law] law[original | borel ℝ] ∧
      ¬ (Measure.map (fun y : ℝ ↦ (y ^ 2, y)) law).AbsolutelyContinuous
        ((volume : Measure ℝ).prod volume) := by
  let law := ProbabilityTheory.cond (volume : Measure ℝ) (Icc (-1) 1)
  have hVol : (volume : Measure ℝ) (Icc (-1) 1) = 2 := by
    rw [Real.volume_Icc]
    norm_num
  haveI : IsProbabilityMeasure law := ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (by rw [hVol]; norm_num) (by rw [hVol]; simp)
  have hZero : law {0} = 0 := by
    simp [law, ProbabilityTheory.cond]
  obtain ⟨hOriginal, hModified, hFirst, hSecond⟩ :=
    square_observation_indicator_versions (μ := law) hZero hA
  exact ⟨hOriginal, hModified, hFirst, hSecond,
    square_observation_joint_not_absolutelyContinuous (μ := law)⟩

end MathLibrary.Probability
