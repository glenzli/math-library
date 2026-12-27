import MathLibrary.Analysis.MetricCurveLipschitzObservables
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Metrizable.Basic

namespace MathLibrary.Analysis.MetricCurveDistanceReadouts

open Set Filter MeasureTheory TopologicalSpace
open scoped NNReal Topology

noncomputable section

variable {X : Type*} [PseudoMetricSpace X]

/-- The compact image of a controlled curve on a nonempty closed interval has a dense
sequence whose terms are points of the image. -/
theorem exists_dense_image_sequence {γ : ℝ → X} {g : ℝ → ℝ} {a b : ℝ}
    (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b) :
    ∃ q : ℕ → (γ '' Icc a b), DenseRange q := by
  have hContinuous : ContinuousOn γ (Icc a b) := by
    intro t ht
    have hObs : HasIntervalIntegralControlOn (fun r => dist (γ r) (γ t)) a b g := by
      simpa only [Function.comp_apply, NNReal.coe_one, one_mul] using
        h.comp_lipschitzWith (LipschitzWith.dist_left (γ t))
    have hReadout : ContinuousOn (fun r => dist (γ r) (γ t)) (Icc a b) := by
      simpa only [uIcc_of_le hab] using (hObs.absolutelyContinuousOnInterval hab).continuousOn
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hLimit : Tendsto (fun r => dist (γ r) (γ t)) (𝓝[Icc a b] t) (𝓝 (dist (γ t) (γ t))) :=
      hReadout t ht
    simpa only [dist_self] using hLimit
  have hCompact : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hContinuous
  letI : SeparableSpace (γ '' Icc a b) := hCompact.isSeparable.separableSpace
  letI : Nonempty (γ '' Icc a b) := ⟨⟨γ a, ⟨a, left_mem_Icc.mpr hab, rfl⟩⟩⟩
  exact exists_dense_seq _

/-- On a subspace with a dense sequence, its ambient distance is the supremum of the
absolute differences of the distance readouts. -/
theorem dist_eq_iSup_abs_readouts {S : Set X} {q : ℕ → S} (hq : DenseRange q) (x y : S) :
    dist (x : X) (y : X) = ⨆ j, |dist (x : X) (q j : X) - dist (y : X) (q j : X)| := by
  let v (j : ℕ) := |dist (x : X) (q j : X) - dist (y : X) (q j : X)|
  have hv (j : ℕ) : v j ≤ dist (x : X) (y : X) := abs_dist_sub_le _ _ _
  have hBdd : BddAbove (range v) := ⟨dist (x : X) (y : X), by rintro _ ⟨j, rfl⟩; exact hv j⟩
  change dist (x : X) (y : X) = ⨆ j, v j
  refine le_antisymm ?_ (ciSup_le hv)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.mp (hq x) (ε / 2) (half_pos hε)
  change dist (x : X) (q j : X) < ε / 2 at hj
  have hDifference : dist (y : X) (q j : X) - dist (x : X) (q j : X) ≤ ⨆ k, v k := by
    calc
      _ ≤ |dist (y : X) (q j : X) - dist (x : X) (q j : X)| := le_abs_self _
      _ = v j := abs_sub_comm _ _
      _ ≤ _ := le_ciSup hBdd j
  have hTriangle := dist_triangle (x : X) (q j : X) (y : X)
  rw [dist_comm (q j : X) (y : X)] at hTriangle
  linarith

private def derivativeMagnitude (γ : ℝ → X) (q : ℕ → X) (j : ℕ) (t : ℝ) : ℝ :=
  |deriv (fun s => dist (γ s) (q j)) t|

private theorem measurable_derivativeMagnitude (γ : ℝ → X) (q : ℕ → X) (j : ℕ) :
    Measurable (derivativeMagnitude γ q j) := by
  simpa only [derivativeMagnitude, Real.norm_eq_abs] using
    (measurable_deriv (fun s => dist (γ s) (q j))).norm

private def readoutRegularSet (γ : ℝ → X) (a b : ℝ) (q : ℕ → X) : Set ℝ :=
  Ioo a b ∩ ((⋂ j : ℕ, {t | DifferentiableAt ℝ (fun s => dist (γ s) (q j)) t}) ∩
    {t | BddAbove (range fun j => derivativeMagnitude γ q j t)})

/-- The supremum of the scalar readout derivative magnitudes, set to zero outside
the open interval or wherever the derivatives do not all exist with bounded magnitudes. -/
def readoutSpeed (γ : ℝ → X) (a b : ℝ) (q : ℕ → X) : ℝ → ℝ :=
  (readoutRegularSet γ a b q).indicator (fun t => ⨆ j, derivativeMagnitude γ q j t)

/-- The speed built from countably many readouts is a measurable representative. -/
theorem measurable_readoutSpeed (γ : ℝ → X) (a b : ℝ) (q : ℕ → X) :
    Measurable (readoutSpeed γ a b q) := by
  have hDifferentiable : MeasurableSet (⋂ j : ℕ, {t | DifferentiableAt ℝ (fun s => dist (γ s) (q j)) t}) :=
    MeasurableSet.iInter fun _ => measurableSet_of_differentiableAt ℝ _
  have hBdd : MeasurableSet {t | BddAbove (range fun j => derivativeMagnitude γ q j t)} :=
    measurableSet_bddAbove_range (measurable_derivativeMagnitude γ q)
  exact (Measurable.iSup (measurable_derivativeMagnitude γ q)).indicator
    (measurableSet_Ioo.inter (hDifferentiable.inter hBdd))

/-- A closed singleton parameter interval has the identically zero representative. -/
theorem readoutSpeed_singleton (γ : ℝ → X) (a : ℝ) (q : ℕ → X) : readoutSpeed γ a a q = 0 := by
  funext t
  simp [readoutSpeed, readoutRegularSet]

private theorem readoutSpeed_nonneg (γ : ℝ → X) (a b : ℝ) (q : ℕ → X) (t : ℝ) :
    0 ≤ readoutSpeed γ a b q t := by
  by_cases ht : t ∈ readoutRegularSet γ a b q
  · rw [readoutSpeed, indicator_of_mem ht]
    exact (abs_nonneg _).trans (le_ciSup ht.2.2 0)
  · rw [readoutSpeed, indicator_of_notMem ht]

/-- On one common full-measure set all readouts have their actual scalar derivatives.
The speed is their supremum there and does not exceed the original control. -/
theorem ae_readoutSpeed_spec {γ : ℝ → X} {a b : ℝ} {g : ℝ → ℝ}
    (h : HasIntervalIntegralControlOn γ a b g) (q : ℕ → X) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      (∀ j : ℕ, HasDerivAt (fun r => dist (γ r) (q j)) (deriv (fun r => dist (γ r) (q j)) t) t ∧
        |deriv (fun r => dist (γ r) (q j)) t| ≤ readoutSpeed γ a b q t) ∧
      readoutSpeed γ a b q t = (⨆ j : ℕ, |deriv (fun r => dist (γ r) (q j)) t|) ∧
      readoutSpeed γ a b q t ≤ g t := by
  have hEach (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo a b),
      HasDerivAt (fun r => dist (γ r) (q j)) (deriv (fun r => dist (γ r) (q j)) t) t ∧
        derivativeMagnitude γ q j t ≤ g t := by
    simpa only [Function.comp_apply, NNReal.coe_one, one_mul, derivativeMagnitude] using
      h.ae_deriv_comp_lipschitzWith_le (LipschitzWith.dist_left (q j))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_all_iff.mpr hEach] with t ht hAll
  have hBdd : BddAbove (range fun j => derivativeMagnitude γ q j t) :=
    ⟨g t, by rintro _ ⟨j, rfl⟩; exact (hAll j).2⟩
  have hRegular : t ∈ readoutRegularSet γ a b q :=
    ⟨ht, mem_iInter.mpr (fun j => (hAll j).1.differentiableAt), hBdd⟩
  have hm : readoutSpeed γ a b q t = ⨆ j, derivativeMagnitude γ q j t := indicator_of_mem hRegular _
  refine ⟨fun j => ⟨(hAll j).1, ?_⟩, hm, hm.trans_le (ciSup_le fun j => (hAll j).2)⟩
  rw [hm]
  exact le_ciSup hBdd j

/-- For a dense family in the curve image, the supremum of the readout derivatives
is an integrable control on every chord of the original curve. -/
theorem readoutSpeed_intervalControl {γ : ℝ → X} {a b : ℝ} {g : ℝ → ℝ}
    (h : HasIntervalIntegralControlOn γ a b g) (hab : a ≤ b)
    {q : ℕ → (γ '' Icc a b)} (hq : DenseRange q) :
    HasIntervalIntegralControlOn γ a b (readoutSpeed γ a b fun j => (q j : X)) := by
  let points (j : ℕ) := (q j : X)
  let m := readoutSpeed γ a b points
  have hSpec := ae_readoutSpeed_spec h points
  have hNonneg : ∀ t, 0 ≤ m t := readoutSpeed_nonneg γ a b points
  have hInt : IntervalIntegrable m volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    have hg := (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp h.integrable
    exact hg.mono_nonneg (measurable_readoutSpeed γ a b points).aestronglyMeasurable
      (.of_forall hNonneg) (hSpec.mono fun _ ht => ht.2.2)
  have hReadoutBound (j : ℕ) : ∀ᵐ r ∂volume.restrict (Icc a b),
      |deriv (fun t => dist (γ t) (points j)) r| ≤ m r := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact hSpec.mono fun _ ht => (ht.1 j).2
  refine ⟨hInt, .of_forall hNonneg, ?_⟩
  intro s t hs ht hst
  have hSub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hSubU : uIcc s t ⊆ uIcc a b := by rwa [uIcc_of_le hst, uIcc_of_le hab]
  have hDist : dist (γ s) (γ t) = ⨆ j, |dist (γ s) (points j) - dist (γ t) (points j)| :=
    dist_eq_iSup_abs_readouts hq ⟨γ s, ⟨s, hs, rfl⟩⟩ ⟨γ t, ⟨t, ht, rfl⟩⟩
  rw [hDist]
  apply ciSup_le
  intro j
  let u (r : ℝ) := dist (γ r) (points j)
  have hObs : HasIntervalIntegralControlOn u a b g := by
    simpa only [Function.comp_apply, NNReal.coe_one, one_mul] using
      h.comp_lipschitzWith (LipschitzWith.dist_left (points j))
  have hAC := (hObs.absolutelyContinuousOnInterval hab).mono hSubU
  calc
    |u s - u t| = |u t - u s| := abs_sub_comm _ _
    _ = |∫ r in s..t, deriv u r| := by rw [hAC.integral_deriv_eq_sub]
    _ ≤ ∫ r in s..t, |deriv u r| := intervalIntegral.abs_integral_le_integral_abs hst
    _ ≤ ∫ r in s..t, m r := intervalIntegral.integral_mono_ae_restrict hst
      hAC.intervalIntegrable_deriv.abs (hInt.mono_set hSubU)
      (ae_restrict_of_ae_restrict_of_subset hSub (hReadoutBound j))


end
end MathLibrary.Analysis.MetricCurveDistanceReadouts
