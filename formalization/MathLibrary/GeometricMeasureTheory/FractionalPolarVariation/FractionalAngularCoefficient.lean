import MathLibrary.GeometricMeasureTheory.RadialFirstHarmonic.RadialSphereCovariance
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Prod

/-! # The anisotropic angular coefficient for the weighted fractional limit -/

open Filter MeasureTheory Metric Set
open scoped InnerProductSpace ENNReal

namespace MathLibrary.GeometricMeasureTheory

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "𝕊[" m "]" => sphere (0 : 𝔼[m + 1]) 1

/-- The weighted angular factor associated with an actual normal vector. -/
noncomputable def fractionalAngularNormalCoefficient {m : ℕ}
    (w : 𝕊[m] → ℝ) (v : 𝔼[m + 1]) : ℝ :=
  ∫ θ, w θ * |⟪(θ : 𝔼[m + 1]), v⟫_ℝ| ∂radialSphereArea m

/-- Given a polar vector field on a finite measure space, the true integrable
angular product can be integrated in either order. -/
theorem fractional_angular_integral_eq_polar {m : ℕ} {X : Type*} [MeasurableSpace X]
    {ρ : Measure X} [IsFiniteMeasure ρ]
    {w : 𝕊[m] → ℝ} (hw : Integrable w (radialSphereArea m))
    {N : X → 𝔼[m + 1]} (hMeas : AEMeasurable N ρ)
    (hUnit : ∀ᵐ x ∂ρ, ‖N x‖ ≤ 1) :
    (∫ θ, w θ * (∫ x, |⟪(θ : 𝔼[m + 1]), N x⟫_ℝ| ∂ρ) ∂radialSphereArea m) =
      ∫ x, fractionalAngularNormalCoefficient w (N x) ∂ρ := by
  let σ := radialSphereArea m
  let F (p : 𝕊[m] × X) := w p.1 * |⟪(p.1 : 𝔼[m + 1]), N p.2⟫_ℝ|
  have hWProd : AEMeasurable (fun p : 𝕊[m] × X => w p.1) (σ.prod ρ) :=
    hw.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hNProd : AEMeasurable (fun p : 𝕊[m] × X => N p.2) (σ.prod ρ) :=
    hMeas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hTheta : Measurable (fun p : 𝕊[m] × X => (p.1 : 𝔼[m + 1])) :=
    measurable_subtype_coe.comp measurable_fst
  have hInner : AEMeasurable (fun p : 𝕊[m] × X => ⟪(p.1 : 𝔼[m + 1]), N p.2⟫_ℝ) (σ.prod ρ) :=
    hTheta.aemeasurable.inner hNProd
  have hFP : AEMeasurable F (σ.prod ρ) := by
    simpa only [F, Real.norm_eq_abs] using hWProd.mul hInner.norm
  have hNP : ∀ᵐ p : 𝕊[m] × X ∂σ.prod ρ, ‖N p.2‖ ≤ 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := σ) (ν := ρ)).tendsto_ae.eventually hUnit
  have hInt : Integrable F (σ.prod ρ) := by
    apply (hw.norm.comp_fst ρ).mono' hFP.aestronglyMeasurable
    filter_upwards [hNP] with p hp
    have hUnitTheta := mem_sphere_zero_iff_norm.mp p.1.property
    change ‖w p.1 * |⟪(p.1 : 𝔼[m + 1]), N p.2⟫_ℝ|‖ ≤ ‖w p.1‖
    simp only [norm_mul, Real.norm_eq_abs, abs_abs]
    apply mul_le_of_le_one_right (abs_nonneg _)
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [hUnitTheta, one_mul] using hp)
  calc
    _ = ∫ θ, ∫ x, F (θ, x) ∂ρ ∂σ :=
      integral_congr_ae (Eventually.of_forall (fun θ => (integral_const_mul _ _).symm))
    _ = ∫ p, F p ∂σ.prod ρ := (integral_prod F hInt).symm
    _ = _ := integral_prod_symm F hInt

/-- An explicit nonnegative, continuous angular weight on the physical unit circle. -/
noncomputable def fractionalHorizontalCircleWeight (θ : 𝕊[1]) : ℝ :=
  |θ.val 0|

private theorem continuous_radial_circle_coord (i : Fin 2) :
    Continuous (fun θ : 𝕊[1] => θ.val i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i).comp continuous_subtype_val

theorem continuous_fractional_horizontal_circle_weight : Continuous fractionalHorizontalCircleWeight :=
  (continuous_radial_circle_coord 0).abs

private theorem inner_unit_axis (θ : 𝕊[1]) (i : Fin 2) :
    ⟪(θ : 𝔼[2]), (PiLp.single 2 i (1 : ℝ) : 𝔼[2])⟫_ℝ = θ.val i := by
  simpa using EuclideanSpace.inner_single_right i (1 : ℝ) θ.val

/-- The same nonnegative integrable weight gives different coefficients
for two concrete unit normals.

Math Workspace anchor: h-6bde6e1f90820165
-/
theorem fractional_horizontal_weight_anisotropic :
    Integrable fractionalHorizontalCircleWeight (radialSphereArea 1) ∧
      (∀ θ, 0 ≤ fractionalHorizontalCircleWeight θ) ∧
      fractionalAngularNormalCoefficient fractionalHorizontalCircleWeight (PiLp.single 2 (1 : Fin 2) (1 : ℝ)) <
        fractionalAngularNormalCoefficient fractionalHorizontalCircleWeight (PiLp.single 2 (0 : Fin 2) (1 : ℝ)) := by
  let μ := radialSphereArea 1
  let f (θ : 𝕊[1]) := |θ.val 0| * |θ.val 1|
  let g (θ : 𝕊[1]) := (1 / 2 : ℝ) - f θ
  have hFw : Continuous f := (continuous_radial_circle_coord 0).abs.mul (continuous_radial_circle_coord 1).abs
  have hGw : Continuous g := continuous_const.sub hFw
  have hFInt : Integrable f μ :=
    hFw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGInt : Integrable g μ :=
    hGw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPointwise (θ : 𝕊[1]) : 0 ≤ g θ := by
    have hUnit : ‖(θ : 𝔼[2])‖ = 1 := mem_sphere_zero_iff_norm.mp θ.property
    have hCoords : θ.val 0 ^ 2 + θ.val 1 ^ 2 = 1 := by
      calc
        _ = ‖(θ : 𝔼[2])‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        _ = _ := by rw [hUnit, one_pow]
    have hSquare : 0 ≤ (|θ.val 0| - |θ.val 1|) ^ 2 := sq_nonneg _
    simp only [sub_sq, sq_abs] at hSquare
    change (0 : ℝ) ≤ (1 / 2 : ℝ) - |θ.val 0| * |θ.val 1|
    linarith only [hSquare, hCoords]
  let p : 𝕊[1] := ⟨PiLp.single 2 (0 : Fin 2) (1 : ℝ), by simp⟩
  have hAt : g p ≠ 0 := by norm_num [g, f, p]
  letI : μ.IsOpenPosMeasure := by
    change (radialSphereArea 1).IsOpenPosMeasure
    have hArea : (volume : Measure 𝔼[2]).toSphere = radialSphereArea 1 :=
      volume_unitSphere_measure_eq_normalized_hausdorff 1
    rw [← hArea]
    infer_instance
  have hGap : 0 < ∫ θ, g θ ∂μ :=
    integral_pos_of_integrable_nonneg_nonzero hGw hGInt hPointwise hAt
  have hCross : (∫ θ, f θ ∂μ) < μ.real univ / 2 := by
    change 0 < ∫ θ, (1 / 2 : ℝ) - f θ ∂μ at hGap
    rw [integral_sub (integrable_const _) hFInt, integral_const, smul_eq_mul] at hGap
    linarith only [hGap]
  have hSquareIntegral : (∫ θ : 𝕊[1], |θ.val 0| * |θ.val 0| ∂μ) = μ.real univ / 2 := by
    calc
      _ = ∫ θ : 𝕊[1], θ.val 0 * θ.val 0 ∂μ :=
        integral_congr_ae (Eventually.of_forall (fun _ => abs_mul_abs_self _))
      _ = _ := by simpa [μ] using integral_radialSphereArea_coord_mul_coord (m := 1) 0 0
  refine ⟨continuous_fractional_horizontal_circle_weight.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), fun _ => abs_nonneg _, ?_⟩
  have hVertical :
      fractionalAngularNormalCoefficient fractionalHorizontalCircleWeight (PiLp.single 2 (1 : Fin 2) (1 : ℝ)) =
        ∫ θ, f θ ∂μ :=
    integral_congr_ae (Eventually.of_forall (fun θ =>
      congrArg (fun x : ℝ => |θ.val 0| * |x|) (inner_unit_axis θ 1)))
  have hHorizontal :
      fractionalAngularNormalCoefficient fractionalHorizontalCircleWeight (PiLp.single 2 (0 : Fin 2) (1 : ℝ)) =
        ∫ θ : 𝕊[1], |θ.val 0| * |θ.val 0| ∂μ :=
    integral_congr_ae (Eventually.of_forall (fun θ =>
      congrArg (fun x : ℝ => |θ.val 0| * |x|) (inner_unit_axis θ 0)))
  rw [hVertical, hHorizontal, hSquareIntegral]
  exact hCross

end MathLibrary.GeometricMeasureTheory
