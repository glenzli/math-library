import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

/-- Extended nonnegative weight associated with the prescribed affine source
density.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
noncomputable def affineHeightWeight (c : ℝ) (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + c * s)

theorem affineHeightWeight_measurable (c : ℝ) : Measurable (affineHeightWeight c) := by
  unfold affineHeightWeight
  fun_prop

/-- The density from one genuine increasing square branch with affine
weight in the original height coordinate.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
noncomputable def weightedSquareBranchDensity (r c : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioo (0 : ℝ) (r ^ 2)).indicator (fun t => ENNReal.ofReal ((1 + c * Real.sqrt t) / (2 * Real.sqrt t)))

theorem weightedSquareBranchDensity_measurable (r c : ℝ) :
    Measurable (weightedSquareBranchDensity r c) := by
  unfold weightedSquareBranchDensity
  apply Measurable.indicator _ measurableSet_Ioo
  fun_prop

private theorem measurable_real_square : Measurable (fun s : ℝ => s ^ 2) :=
  (continuous_id.pow 2).measurable

/-- For arbitrary Borel test sets, the positive square branch pushes its
weighted restricted Lebesgue measure to the inverse-derivative density.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem weightedSquareBranch_pushforward {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Measure.map (fun s : ℝ => s ^ 2)
      (((volume : Measure ℝ).restrict (Ioo 0 r)).withDensity (affineHeightWeight c)) =
      (volume : Measure ℝ).withDensity (weightedSquareBranchDensity r c) := by
  ext S hS
  rw [Measure.map_apply measurable_real_square hS, withDensity_apply _ (hS.preimage measurable_real_square),
    Measure.restrict_restrict (hS.preimage measurable_real_square), withDensity_apply _ hS]
  let A := Ioo (0 : ℝ) (r ^ 2) ∩ S
  have hA : MeasurableSet A := measurableSet_Ioo.inter hS
  have hImage : Real.sqrt '' A = (fun s : ℝ => s ^ 2) ⁻¹' S ∩ Ioo 0 r := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by simpa only [mem_preimage, Real.sq_sqrt ht.1.1.le] using ht.2,
        ⟨Real.sqrt_pos.2 ht.1.1, (Real.sqrt_lt' hr).2 ht.1.2⟩⟩
    · intro hs
      refine ⟨s ^ 2, ⟨⟨sq_pos_of_pos hs.2.1, (sq_lt_sq₀ hs.2.1.le hr.le).2 hs.2.2⟩, hs.1⟩, ?_⟩
      exact Real.sqrt_sq hs.2.1.le
  have hDerivative (t : ℝ) (ht : t ∈ A) :
      HasDerivWithinAt Real.sqrt (1 / (2 * Real.sqrt t)) A t :=
    (Real.hasDerivAt_sqrt (ne_of_gt ht.1.1)).hasDerivWithinAt
  have hInj : InjOn Real.sqrt A := fun t ht u hu h =>
    (Real.sq_sqrt ht.1.1.le).symm.trans ((congrArg (fun v : ℝ => v ^ 2) h).trans (Real.sq_sqrt hu.1.1.le))
  calc
    _ = ∫⁻ t in Real.sqrt '' A, affineHeightWeight c t := by rw [hImage]
    _ = ∫⁻ t in A, ENNReal.ofReal (|(1 / (2 * Real.sqrt t) : ℝ)|) * affineHeightWeight c (Real.sqrt t) :=
      lintegral_image_eq_lintegral_abs_deriv_mul hA hDerivative hInj _
    _ = ∫⁻ t in A, ENNReal.ofReal ((1 + c * Real.sqrt t) / (2 * Real.sqrt t)) := by
      apply setLIntegral_congr_fun hA
      intro t _
      have hNonneg : 0 ≤ (1 / (2 * Real.sqrt t) : ℝ) := by positivity
      change ENNReal.ofReal (|(1 / (2 * Real.sqrt t) : ℝ)|) *
        ENNReal.ofReal (1 + c * Real.sqrt t) = ENNReal.ofReal _
      rw [abs_of_nonneg hNonneg, ← ENNReal.ofReal_mul hNonneg]
      congr 1
      ring
    _ = _ := by
      rw [weightedSquareBranchDensity, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo]

private theorem reflect_affineHeightWeight (a c : ℝ) :
    Measure.map (fun s : ℝ => -s)
      (((volume : Measure ℝ).restrict (Ioo (-a) 0)).withDensity (affineHeightWeight c)) =
      ((volume : Measure ℝ).restrict (Ioo 0 a)).withDensity (affineHeightWeight (-c)) := by
  ext S hS
  rw [Measure.map_apply measurable_neg hS, withDensity_apply _ (hS.preimage measurable_neg),
    Measure.restrict_restrict (hS.preimage measurable_neg), withDensity_apply _ hS, Measure.restrict_restrict hS]
  have hPre : (fun s : ℝ => -s) ⁻¹' S ∩ Ioo (-a) 0 =
      (fun s : ℝ => -s) ⁻¹' (S ∩ Ioo 0 a) := by
    ext s
    simp only [mem_inter_iff, mem_preimage, mem_Ioo, neg_pos, neg_lt]
    exact and_congr_right fun _ => and_comm
  have hWeight (s : ℝ) : affineHeightWeight c s = affineHeightWeight (-c) (-s) := by
    simp [affineHeightWeight]
  rw [hPre]
  simp_rw [hWeight]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
    (hS.inter measurableSet_Ioo) (affineHeightWeight_measurable (-c))

/-- Reflection sends the negative square branch to the positive one, with
the opposite sign in the affine source density.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem weightedNegativeSquareBranch_pushforward {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Measure.map (fun s : ℝ => s ^ 2)
      (((volume : Measure ℝ).restrict (Ioo (-a) 0)).withDensity (affineHeightWeight c)) =
      (volume : Measure ℝ).withDensity (weightedSquareBranchDensity a (-c)) := by
  rw [← weightedSquareBranch_pushforward ha, ← reflect_affineHeightWeight,
    Measure.map_map measurable_real_square measurable_neg]
  simp only [Function.comp_def, neg_sq]

/-- The elementary one-dimensional integral in the source and in each
reflected branch.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem affineHeight_intervalIntegral (c u v : ℝ) :
    (∫ s in u..v, 1 + c * s) = v - u + c * (v ^ 2 - u ^ 2) / 2 := by
  have hCont : Continuous (fun s : ℝ => 1 + c * s) := by fun_prop
  have hDerivative (s : ℝ) : HasDerivAt (fun x : ℝ => x + c * x ^ 2 / 2) (1 + c * s) s := by
    convert (hasDerivAt_id s).add (((hasDerivAt_id s).pow 2).const_mul c |>.div_const 2) using 1
    simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hDerivative s) (hCont.intervalIntegrable _ _)]
  ring

/-- The weighted mass of an actual open interval agrees with the ordinary
one-dimensional integral when the prescribed affine weight is nonnegative.

Math Workspace anchor: h-62468e56b1a6cb3e
-/
theorem affineHeightWeight_interval_mass {u v : ℝ} (huv : u ≤ v) (c : ℝ)
    (hWeight : ∀ s ∈ Ioo u v, 0 ≤ 1 + c * s) :
    (((volume : Measure ℝ).restrict (Ioo u v)).withDensity (affineHeightWeight c)) univ =
      ENNReal.ofReal (∫ s in u..v, 1 + c * s) := by
  have hCont : Continuous (fun s : ℝ => 1 + c * s) := by fun_prop
  have hInt : IntegrableOn (fun s : ℝ => 1 + c * s) (Ioo u v) :=
    hCont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hNN : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Ioo u v)] (fun s => 1 + c * s) :=
    (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ hWeight)
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  change (∫⁻ s in Ioo u v, ENNReal.ofReal (1 + c * s)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt hNN, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le huv]

end MathLibrary.GeometricMeasureTheory
