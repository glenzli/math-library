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

/-- Each vertical slice of a measurable graph is a singleton. A joint law on
that graph has no density with respect to plane Lebesgue measure. -/
theorem graph_observation_joint_not_absolutelyContinuous {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {f : ℝ → ℝ} (hf : Measurable f) :
    ¬ (Measure.map (fun y : ℝ ↦ (f y, y)) μ).AbsolutelyContinuous
      ((volume : Measure ℝ).prod volume) := by
  intro h
  let graph : Set (ℝ × ℝ) := {xy | xy.1 = f xy.2}
  have hGraph : MeasurableSet graph := measurableSet_eq_fun measurable_fst (hf.comp measurable_snd)
  have hSection (y : ℝ) : (fun x : ℝ ↦ (x, y)) ⁻¹' graph = {f y} := by
    ext x
    simp [graph]
  have hNull : ((volume : Measure ℝ).prod volume) graph = 0 := by
    rw [Measure.prod_apply_symm hGraph]
    simp [hSection]
  have hOnGraph : (fun y : ℝ ↦ (f y, y)) ⁻¹' graph = univ := by
    ext y
    simp [graph]
  have hPair : Measurable (fun y : ℝ ↦ (f y, y)) := hf.prodMk measurable_id
  have hImpossible := h hNull
  rw [Measure.map_apply hPair hGraph, hOnGraph, measure_univ] at hImpossible
  exact one_ne_zero hImpossible

/-- The square and its input give a joint law carried by the graph of the square. -/
theorem square_observation_joint_not_absolutelyContinuous {μ : Measure ℝ}
    [IsProbabilityMeasure μ] :
    ¬ (Measure.map (fun y : ℝ ↦ (y ^ 2, y)) μ).AbsolutelyContinuous
      ((volume : Measure ℝ).prod volume) :=
  graph_observation_joint_not_absolutelyContinuous (measurable_id.pow_const 2)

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

/-- Observing a uniform coordinate exactly leaves that coordinate as its
conditional mean. A null point admits arbitrary version values, and the joint
law of the two identical records has no plane density. -/
theorem uniform_diagonal_observation (y v : ℝ) :
    let law := (volume : Measure ℝ).restrict (Ioo 0 1)
    let modified := ({y} : Set ℝ).piecewise (fun _ ↦ v) id
    law[id | borel ℝ] = id ∧ Measurable modified ∧ modified y = v ∧
      modified =ᵐ[law] law[id | borel ℝ] ∧
      ¬ (law.map (fun x : ℝ ↦ (x, x))).AbsolutelyContinuous ((volume : Measure ℝ).prod volume) := by
  classical
  let law := (volume : Measure ℝ).restrict (Ioo 0 1)
  let modified := ({y} : Set ℝ).piecewise (fun _ ↦ v) id
  haveI : IsProbabilityMeasure law := ⟨by
    change (volume.restrict (Ioo (0 : ℝ) 1)) univ = 1
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num⟩
  have hInt : Integrable (id : ℝ → ℝ) law := by
    refine (integrable_const (1 : ℝ)).mono measurable_id.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))] with x hx
    rw [id_eq, Real.norm_of_nonneg hx.1.le, norm_one]
    exact hx.2.le
  have hCond : law[id | borel ℝ] = id :=
    condExp_of_stronglyMeasurable le_rfl measurable_id.stronglyMeasurable hInt
  have hmod : Measurable modified := measurable_const.piecewise (MeasurableSet.singleton y) measurable_id
  have hnull : law {y} = 0 := by simp [law]
  have hne : ∀ᵐ x ∂law, x ∉ ({y} : Set ℝ) := ae_iff.mpr (by simp [hnull])
  change law[id | borel ℝ] = id ∧ Measurable modified ∧ modified y = v ∧
    modified =ᵐ[law] law[id | borel ℝ] ∧
      ¬ (law.map (fun x : ℝ ↦ (x, x))).AbsolutelyContinuous ((volume : Measure ℝ).prod volume)
  refine ⟨hCond, hmod, by simp [modified], ?_, graph_observation_joint_not_absolutelyContinuous measurable_id⟩
  rw [hCond]
  filter_upwards [hne] with x hx
  exact piecewise_eq_of_notMem _ _ _ hx

end MathLibrary.Probability
