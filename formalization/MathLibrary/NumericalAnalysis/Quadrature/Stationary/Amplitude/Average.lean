import MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal.Composite
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Averaged derivatives along the segment from the stationary point -/

open Filter MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal
open scoped Topology Interval

namespace MathLibrary.NumericalAnalysis.Quadrature.Stationary

noncomputable section

/-- A weighted mean on the segment from c to u, defined also when u equals c. -/
def segmentAverage (f w : ℝ → ℝ) (c u : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..1, w r * f (c + r * (u - c))

theorem segment_closed {a b c u r : ℝ} (hc : c ∈ Icc a b) (hu : u ∈ Icc a b)
    (hr : r ∈ Icc (0 : ℝ) 1) : c + r * (u - c) ∈ Icc a b := by
  have r₁ : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
  have lower := add_nonneg (mul_nonneg r₁ (sub_nonneg.mpr hc.1)) (mul_nonneg hr.1 (sub_nonneg.mpr hu.1))
  have upper := add_nonneg (mul_nonneg r₁ (sub_nonneg.mpr hc.2)) (mul_nonneg hr.1 (sub_nonneg.mpr hu.2))
  exact ⟨by nlinarith, by nlinarith⟩

theorem segment_inside {a b c u r : ℝ} (hc : c ∈ Ioo a b) (hu : u ∈ Icc a b)
    (hr : r ∈ Ico (0 : ℝ) 1) : c + r * (u - c) ∈ Ioo a b := by
  have r₁ : 0 < 1 - r := sub_pos.mpr hr.2
  have lower := add_pos_of_pos_of_nonneg (mul_pos r₁ (sub_pos.mpr hc.1)) (mul_nonneg hr.1 (sub_nonneg.mpr hu.1))
  have upper := add_pos_of_pos_of_nonneg (mul_pos r₁ (sub_pos.mpr hc.2)) (mul_nonneg hr.1 (sub_nonneg.mpr hu.2))
  exact ⟨by nlinarith, by nlinarith⟩

private theorem segment_open {a b c u r : ℝ} (hc : c ∈ Ioo a b) (hu : u ∈ Ioo a b)
    (hr : r ∈ Icc (0 : ℝ) 1) : c + r * (u - c) ∈ Ioo a b := by
  rcases lt_or_eq_of_le hr.2 with less | last
  · exact segment_inside hc (Ioo_subset_Icc_self hu) ⟨hr.1, less⟩
  · simpa [last] using hu

private theorem integrand_continuousOn {f w : ℝ → ℝ} {a b c u : ℝ} (hf : ContinuousOn f (Icc a b))
    (hw : Continuous w) (hc : c ∈ Icc a b) (hu : u ∈ Icc a b) :
    ContinuousOn (fun r => w r * f (c + r * (u - c))) (Icc (0 : ℝ) 1) :=
  hw.continuousOn.mul (hf.comp (by fun_prop) (fun r hr => segment_closed hc hu hr))

/-- Continuity up to both endpoints uses only the original closed-interval regularity. -/
theorem segmentAverage_continuousOn {f w : ℝ → ℝ} {a b c : ℝ} (hf : ContinuousOn f (Icc a b))
    (hw : Continuous w) (hc : c ∈ Icc a b) : ContinuousOn (segmentAverage f w c) (Icc a b) := by
  let clip := fun x : ℝ => max a (min b x)
  have order : a ≤ b := hc.1.trans hc.2
  have clip_range : MapsTo clip univ (Icc a b) :=
    fun _ _ => ⟨le_max_left _ _, max_le order (min_le_left _ _)⟩
  have clip_cont : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have ext : Continuous (f ∘ clip) :=
    continuousOn_univ.mp (hf.comp clip_cont.continuousOn clip_range)
  have integrated : Continuous (segmentAverage (f ∘ clip) w c) := by
    unfold segmentAverage
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) _ 0 1
    change Continuous (fun p : ℝ × ℝ => w p.2 * (f ∘ clip) (c + p.2 * (p.1 - c)))
    exact (hw.comp continuous_snd).mul (ext.comp (by fun_prop))
  apply integrated.continuousOn.congr
  intro x hx
  unfold segmentAverage
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  obtain ⟨cl, cr⟩ := segment_closed hc hx hr
  simp [clip, min_eq_right cr, max_eq_right cl]

/-- Math Workspace anchor: h-9793b05984cac56c
Differentiate the compact segment average, gaining the weight r. -/
theorem segmentAverage_deriv {f df w : ℝ → ℝ} {a b c u : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hdf : ContinuousOn df (Icc a b))
    (derivative : ∀ x ∈ Ioo a b, HasDerivAt f (df x) x)
    (hw : Continuous w) (hc : c ∈ Ioo a b) (hu : u ∈ Ioo a b) :
    HasDerivAt (segmentAverage f w c) (segmentAverage df (fun r => w r * r) c u) u := by
  let F := fun (x r : ℝ) => w r * f (c + r * (x - c))
  let D := fun (x r : ℝ) => (w r * r) * df (c + r * (x - c))
  have compact : IsCompact ((fun x : ℝ => |df x|) '' Icc a b) := isCompact_Icc.image_of_continuousOn hdf.abs
  obtain ⟨M, bound⟩ := compact.bddAbove
  have contF (x : ℝ) (hx : x ∈ Ioo a b) : ContinuousOn (F x) (Icc (0 : ℝ) 1) :=
    integrand_continuousOn hf hw (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hx)
  have contD : ContinuousOn (D u) (Icc (0 : ℝ) 1) :=
    integrand_continuousOn hdf (hw.mul continuous_id) (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hu)
  have measurable (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
      AEStronglyMeasurable g (volume.restrict (Ι (0 : ℝ) 1)) :=
    (hg.mono (by rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
  have dom : Continuous (fun r => |w r * r| * M) := (hw.mul continuous_id).abs.mul continuous_const
  have differentiated := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (s := Ioo a b) (F := F) (F' := D)
    (bound := fun r => |w r * r| * M) (isOpen_Ioo.mem_nhds hu)
    (by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
      exact measurable _ (contF x hx))
    ((contF u hu).intervalIntegrable_of_Icc zero_le_one) (measurable _ contD) ?_
    (dom.intervalIntegrable 0 1) ?_
  · exact differentiated.2
  · refine Eventually.of_forall (fun r hr x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hr
    rw [Real.norm_eq_abs]
    change |(w r * r) * df (c + r * (x - c))| ≤ |w r * r| * M
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (bound ⟨_, segment_closed (Ioo_subset_Icc_self hc) (Ioo_subset_Icc_self hx) (Ioc_subset_Icc_self hr), rfl⟩)
      (abs_nonneg _)
  · refine Eventually.of_forall (fun r hr x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hr
    have target := segment_open hc hx (Ioc_subset_Icc_self hr)
    have affine : HasDerivAt (fun y : ℝ => c + r * (y - c)) r x := by
      simpa using (((hasDerivAt_id x).sub_const c).const_mul r).const_add c
    convert ((derivative _ target).comp x affine).const_mul (w r) using 1
    dsimp [D]
    ring

/-- The actual mean splits off the first-order factor without division by u−c. -/
theorem segment_first_decomposition {f first : ℝ → ℝ} {a b c u : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfirst : ContinuousOn first (Icc a b))
    (derivative : ∀ x ∈ Ioo a b, HasDerivAt f (first x) x)
    (hc : c ∈ Ioo a b) (hu : u ∈ Icc a b) :
    f u - f c = (u - c) * segmentAverage first (fun _ => 1) c u := by
  let p := fun r : ℝ => c + r * (u - c)
  have cont : Continuous p := by unfold p; fun_prop
  have maps : MapsTo p (Icc (0 : ℝ) 1) (Icc a b) :=
    fun r hr => segment_closed (Ioo_subset_Icc_self hc) hu hr
  have diff (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (f ∘ p) ((u - c) * first (p r)) r := by
    have hp : HasDerivAt p (u - c) r := by
      simpa [p] using ((hasDerivAt_id r).mul_const (u - c)).const_add c
    have inside : p r ∈ Ioo a b := segment_inside hc hu ⟨hr.1.le, hr.2⟩
    simpa only [mul_comm] using (derivative (p r) inside).comp r hp
  have ftc := integral_eq_sub_of_hasDerivAt_of_le (a := (0 : ℝ)) (b := 1) zero_le_one
    (hf.comp cont.continuousOn maps) diff (continuousOn_const.mul (hfirst.comp cont.continuousOn maps)
       |>.intervalIntegrable_of_Icc zero_le_one)
  have factor : (∫ y in (0 : ℝ)..1, (u - c) * first (p y)) =
      (u - c) * ∫ y in (0 : ℝ)..1, first (p y) :=
    intervalIntegral.integral_const_mul (u - c) (first ∘ p)
  rw [factor] at ftc
  simpa [p, segmentAverage] using ftc.symm

/-- An integrable nonnegative pointwise majorant controls the weighted average. -/
theorem segmentAverage_abs_bound {f w G : ℝ → ℝ} {a b c u : ℝ} (hf : ContinuousOn f (Icc a b))
    (hw : Continuous w) (hG : Continuous G) (hc : c ∈ Icc a b) (hu : u ∈ Icc a b)
    (bound : ∀ r ∈ Icc (0 : ℝ) 1, |f (c + r * (u - c))| ≤ G r) :
    |segmentAverage f w c u| ≤ ∫ r in (0 : ℝ)..1, |w r| * G r := by
  have c₁ := (integrand_continuousOn hf hw hc hu).norm.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have c₂ := (hw.abs.mul hG).intervalIntegrable (μ := volume) 0 1
  calc
    _ ≤ ∫ r in (0 : ℝ)..1, ‖w r * f (c + r * (u - c))‖ := by
      simpa only [segmentAverage, Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (f := fun r => w r * f (c + r * (u - c))) (a := 0) (b := 1) zero_le_one)
    _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one c₁ c₂ (fun r hr => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (bound r hr) (abs_nonneg _))

end
end MathLibrary.NumericalAnalysis.Quadrature.Stationary
