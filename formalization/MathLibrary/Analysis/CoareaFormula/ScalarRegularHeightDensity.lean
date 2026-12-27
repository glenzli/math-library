import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Measure.WithDensity
import MathLibrary.Analysis.Coarea.PositivePartCoarea

namespace MathLibrary.Analysis

open Filter MeasureTheory Set
open scoped ENNReal Gradient

noncomputable section

local notation "Space[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The points in the domain with an actual and nonzero scalar gradient. -/
def scalar_coarea_regular_set {n : ℕ} (u : Space[n] → ℝ) (U : Set Space[n]) : Set Space[n] :=
  {x ∈ U | DifferentiableAt ℝ u x ∧ 0 < ‖∇ u x‖}

private theorem measurable_euclidean_scalar_gradient {n : ℕ} (u : Space[n] → ℝ) :
    Measurable (gradient u) := by
  exact (InnerProductSpace.toDual ℝ Space[n]).symm.continuous.measurable.comp
    (measurable_fderiv ℝ u)

theorem measurableSet_scalar_coarea_regular_set {n : ℕ} {u : Space[n] → ℝ}
    {U : Set Space[n]} (hU : MeasurableSet U) :
    MeasurableSet (scalar_coarea_regular_set u U) :=
  hU.inter ((measurableSet_of_differentiableAt ℝ u).inter
    (measurableSet_lt measurable_const (measurable_euclidean_scalar_gradient u).norm))

/-- The reciprocal-gradient integral over the regular portion of a level. -/
def scalar_regular_height_density {d : ℕ} (u : Space[d + 1] → ℝ) (U : Set Space[d + 1])
    (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x ∈ scalar_coarea_regular_set u U | u x = t},
    (ENNReal.ofReal ‖∇ u x‖)⁻¹ ∂μHE[d]

/-- Weighted scalar coarea implies the exact Lebesgue density of the
pushforward of unweighted source volume restricted to the regular set. -/
theorem scalar_regular_height_density_of_coarea
    {d : ℕ} {u : Space[d + 1] → ℝ} {U : Set Space[d + 1]}
    (hU : MeasurableSet U) (hu : ContinuousOn u U)
    (hCoarea : ∀ w : Space[d + 1] → ℝ≥0∞, Measurable w →
      AEMeasurable (fun t : ℝ => ∫⁻ x in {x ∈ U | u x = t}, w x ∂μHE[d]) volume ∧
      (∫⁻ x in U, w x * ENNReal.ofReal ‖∇ u x‖) =
        ∫⁻ t : ℝ, ∫⁻ x in {x ∈ U | u x = t}, w x ∂μHE[d]) :
    AEMeasurable (scalar_regular_height_density u U) volume ∧
      Measure.map u (volume.restrict (scalar_coarea_regular_set u U)) =
        volume.withDensity (scalar_regular_height_density u U) := by
  classical
  let R := scalar_coarea_regular_set u U
  let J (x : Space[d + 1]) := ENNReal.ofReal ‖∇ u x‖
  let uB := U.piecewise u (fun _ => (0 : ℝ))
  let B (A : Set ℝ) := R ∩ u ⁻¹' A
  let w (A : Set ℝ) : Space[d + 1] → ℝ≥0∞ := (B A).indicator (fun x => (J x)⁻¹)
  have hR : MeasurableSet R := measurableSet_scalar_coarea_regular_set hU
  have hRU : R ⊆ U := fun _ hx => hx.1
  have hUB : Measurable uB := hu.measurable_piecewise continuous_const.continuousOn hU
  have huEq (x : Space[d + 1]) (hx : x ∈ R) : uB x = u x :=
    piecewise_eq_of_mem _ _ _ (hRU hx)
  have hUae : AEMeasurable u (volume.restrict R) :=
    hUB.aemeasurable.congr ((ae_restrict_mem hR).mono fun x hx => huEq x hx)
  have hB (A : Set ℝ) (hA : MeasurableSet A) : MeasurableSet (B A) := by
    have hEq : B A = R ∩ uB ⁻¹' A := by
      ext x
      by_cases hx : x ∈ R <;> simp [B, hx, huEq]
    rw [hEq]
    exact hR.inter (hUB hA)
  have hw (A : Set ℝ) (hA : MeasurableSet A) : Measurable (w A) :=
    (measurable_euclidean_scalar_gradient u).norm.ennreal_ofReal.inv.indicator (hB A hA)
  have hSource (A : Set ℝ) (hA : MeasurableSet A) :
      (∫⁻ x in U, w A x * J x) = volume (B A) := by
    have hCancel (x : Space[d + 1]) : w A x * J x = (B A).indicator (fun _ => 1) x := by
      by_cases hx : x ∈ B A
      · simp only [w, indicator_of_mem hx]
        have hJ : J x ≠ 0 := (ENNReal.ofReal_pos.mpr hx.1.2.2).ne'
        exact ENNReal.inv_mul_cancel hJ ENNReal.ofReal_ne_top
      · simp only [w, indicator_of_notMem hx, zero_mul]
    have hSub : B A ⊆ U := fun _ hx => hRU hx.1
    simp_rw [hCancel, lintegral_indicator_const (hB A hA), one_mul,
      Measure.restrict_apply (hB A hA), inter_eq_left.mpr hSub]
  have hTarget (A : Set ℝ) (hA : MeasurableSet A) :
      (fun t : ℝ => ∫⁻ x in {x ∈ U | u x = t}, w A x ∂μHE[d]) =
        A.indicator (scalar_regular_height_density u U) := by
    funext t
    rw [show w A = (B A).indicator (fun x => (J x)⁻¹) from rfl,
      lintegral_indicator (hB A hA), Measure.restrict_restrict (hB A hA)]
    by_cases ht : t ∈ A
    · have hEq : B A ∩ {x ∈ U | u x = t} = {x ∈ R | u x = t} := by
        ext x
        constructor
        · intro hx
          exact ⟨hx.1.1, hx.2.2⟩
        · intro hx
          refine ⟨⟨hx.1, ?_⟩, hRU hx.1, hx.2⟩
          change u x ∈ A
          rwa [hx.2]
      rw [hEq, indicator_of_mem ht]
      rfl
    · have hEq : B A ∩ {x ∈ U | u x = t} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ht ?_
        have hxA : u x ∈ A := hx.1.2
        rwa [hx.2.2] at hxA
      rw [hEq, indicator_of_notMem ht, Measure.restrict_empty, lintegral_zero_measure]
  constructor
  · have h := (hCoarea (w univ) (hw univ MeasurableSet.univ)).1
    rw [hTarget univ MeasurableSet.univ, indicator_univ] at h
    exact h
  · ext A hA
    have h := (hCoarea (w A) (hw A hA)).2
    change (∫⁻ x in U, w A x * J x) =
      ∫⁻ t : ℝ, (fun s : ℝ => ∫⁻ x in {x ∈ U | u x = s}, w A x ∂μHE[d]) t at h
    rw [hSource A hA, hTarget A hA, lintegral_indicator hA] at h
    change Measure.map u (volume.restrict R) A =
      volume.withDensity (scalar_regular_height_density u U) A
    rw [Measure.map_apply_of_aemeasurable hUae hA, Measure.restrict_apply' hR,
      inter_comm, withDensity_apply _ hA]
    exact h

/-- The full-volume pushforward in the positive-part example has an atom
of mass one at height zero and is singular there with respect to Lebesgue measure.

Math Workspace anchor: h-0df2d58f455ed1a6
-/
theorem positive_part_full_volume_pushforward_has_atom (d : ℕ) :
    let ν := Measure.map (PositivePartCoarea.positivePart d)
      (volume.restrict (PositivePartCoarea.domain d))
    ν {0} = 1 ∧ ¬ ν ≪ (volume : Measure ℝ) := by
  let ν := Measure.map (PositivePartCoarea.positivePart d)
    (volume.restrict (PositivePartCoarea.domain d))
  have hAtom : ν {0} = 1 := PositivePartCoarea.unweighted_pushforward_zero d
  refine ⟨hAtom, fun hAC => ?_⟩
  have hZero := hAC (show (volume : Measure ℝ) {0} = 0 by simp)
  exact one_ne_zero (hAtom.symm.trans hZero)

end

end MathLibrary.Analysis
