import MathLibrary.GeometricMeasureTheory.FractionalRectangleVariation.RectangleBoundaryFlux
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The scalar tests defining direction-specific distributional total variation. -/
def PlanarDirectionalAdmissible (φ : Plane → ℝ) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ p, |φ p| ≤ 1

/-- The vector fields defining ordinary Euclidean perimeter. The norm is the
Euclidean norm of the physical vector, rather than the coordinate maximum. -/
def PlanarPerimeterAdmissible (F : Plane → Plane) : Prop :=
  ContDiff ℝ 1 F ∧ HasCompactSupport F ∧ ∀ p, ‖F p‖ ≤ 1

/-- The variation supremum for the directional distributional derivative of
the indicator of the actual region. The zero test is admissible. -/
def planarDirectionalTestVariation (E : Set Plane) (θ : Plane) : ℝ≥0∞ :=
  ⨆ φ : {φ : Plane → ℝ // PlanarDirectionalAdmissible φ},
    ENNReal.ofReal (∫ p in E, fderiv ℝ φ.val p θ)

/-- Ordinary perimeter as the divergence supremum over genuine test fields. -/
def planarTestPerimeter (E : Set Plane) : ℝ≥0∞ :=
  ⨆ F : {F : Plane → Plane // PlanarPerimeterAdmissible F},
    ENNReal.ofReal (∫ p in E, planarTestDivergence F.val p)

private theorem face_integral_difference_le {L c : ℝ} (hL : 0 ≤ L) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hfBound : ∀ x, |f x| ≤ c) (hgBound : ∀ x, |g x| ≤ c) :
    (∫ x in Ioo 0 L, f x) - (∫ x in Ioo 0 L, g x) ≤ 2 * L * c := by
  have hfi : IntegrableOn f (Ioo (0 : ℝ) L) :=
    (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hgi : IntegrableOn g (Ioo (0 : ℝ) L) :=
    (hg.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hci : IntegrableOn (fun _ : ℝ => (2 * c)) (Ioo (0 : ℝ) L) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  rw [← integral_sub hfi hgi]
  calc
    _ ≤ ∫ _x in Ioo 0 L, 2 * c := by
      apply setIntegral_mono_on (hfi.sub hgi) hci measurableSet_Ioo
      intro x _
      change f x - g x ≤ 2 * c
      linarith [(abs_le.mp (hfBound x)).2, (abs_le.mp (hgBound x)).1]
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hL]
      ring

theorem open_rectangle_integral_divergence_le {a b c₀ c₁ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {F : Plane → Plane} (hF : ContDiff ℝ 1 F)
    (h₀ : ∀ p, |F p 0| ≤ c₀) (h₁ : ∀ p, |F p 1| ≤ c₁) :
    (∫ p in rounded_open_rectangle a b, planarTestDivergence F p) ≤ 2 * b * c₀ + 2 * a * c₁ := by
  have hv (x : ℝ) : Continuous (fun y => F (rectangle_point x y) 0) :=
    (rectangle_coordinate 0).continuous.comp (hF.continuous.comp
      (rectangle_cartesian_coordinates.symm.continuous.comp (continuous_const.prodMk continuous_id)))
  have hh (y : ℝ) : Continuous (fun x => F (rectangle_point x y) 1) :=
    (rectangle_coordinate 1).continuous.comp (hF.continuous.comp
      (rectangle_cartesian_coordinates.symm.continuous.comp (continuous_id.prodMk continuous_const)))
  rw [open_rectangle_integral_divergence ha hb hF]
  exact add_le_add (face_integral_difference_le hb (hv a) (hv 0) (fun y => h₀ _) (fun y => h₀ _))
    (face_integral_difference_le ha (hh b) (hh 0) (fun x => h₁ _) (fun x => h₁ _))

theorem open_rectangle_directional_test_variation_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (θ : Plane) :
    planarDirectionalTestVariation (rounded_open_rectangle a b) θ ≤
      ENNReal.ofReal (2 * b * |θ 0| + 2 * a * |θ 1|) := by
  refine iSup_le fun φ => ENNReal.ofReal_le_ofReal ?_
  let F (p : Plane) := φ.val p • θ
  have hF : ContDiff ℝ 1 F := φ.property.1.smul contDiff_const
  have hDiv (p) : planarTestDivergence F p = fderiv ℝ φ.val p θ :=
    planarTestDivergence_smul_const φ.property.1 θ p
  have hBound (p : Plane) (i : Fin 2) : |F p i| ≤ |θ i| := by
    change |φ.val p * θ i| ≤ _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (φ.property.2.2 p)
  simpa only [hDiv] using open_rectangle_integral_divergence_le ha hb hF
    (fun p => hBound p 0) (fun p => hBound p 1)

theorem open_rectangle_test_perimeter_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    planarTestPerimeter (rounded_open_rectangle a b) ≤ ENNReal.ofReal (2 * (a + b)) := by
  refine iSup_le fun F => ENNReal.ofReal_le_ofReal ?_
  have hCoord (p : Plane) (i : Fin 2) : |F.val p i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (F.val p) i).trans (F.property.2.2 p)
  linarith only [open_rectangle_integral_divergence_le ha hb F.property.1
    (fun p => hCoord p 0) (fun p => hCoord p 1)]

end MathLibrary.GeometricMeasureTheory
