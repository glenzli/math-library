import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarPolarFrame
import MathLibrary.GeometricMeasureTheory.NormalizedPlanarQuadrupole.PlanarQuadrupoleBoundarySpeed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A true smooth admissible vector field attaining the quadrupole boundary flux -/

open MathLibrary.Analysis Metric
open scoped ContDiff InnerProductSpace

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem exists_smooth_unit_normalization_on_annulus (W : Plane → Plane)
    (hW : ContDiff ℝ ∞ W) (hWne : ∀ x ≠ 0, W x ≠ 0)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∃ F : Plane → Plane, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀ x, ‖F x‖ ≤ 1) ∧
      ∀ x, r ≤ ‖x‖ → ‖x‖ ≤ R → F x = ‖W x‖⁻¹ • W x := by
  let innerBump : ContDiffBump (0 : Plane) := ⟨r / 2, r, by positivity, by linarith⟩
  let outerBump : ContDiffBump (0 : Plane) := ⟨R, R + 1, hr.trans_le hrR, lt_add_one R⟩
  let H (x : Plane) : ℝ := ⟪W x, W x⟫_ℝ + (innerBump x) ^ 2
  let G (x : Plane) : Plane := (Real.sqrt (H x))⁻¹ • W x
  let F (x : Plane) : Plane := outerBump x • G x
  have hH : ContDiff ℝ ∞ H := (hW.inner ℝ hW).add (innerBump.contDiff.pow 2)
  have hHP (x : Plane) : 0 < H x := by
    rw [show H x = ‖W x‖ ^ 2 + innerBump x ^ 2 from
      congrArg (fun a : ℝ => a + innerBump x ^ 2) (real_inner_self_eq_norm_sq (W x))]
    by_cases hx : x = 0
    · subst x
      have hi : innerBump (0 : Plane) = 1 :=
        innerBump.one_of_mem_closedBall (by simpa using innerBump.rIn_pos.le)
      rw [hi, one_pow]
      positivity
    · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr (hWne x hx)) _) (sq_nonneg _)
  have hG : ContDiff ℝ ∞ G :=
    ((hH.sqrt fun x => (hHP x).ne').inv fun x => (Real.sqrt_pos.2 (hHP x)).ne').smul hW
  have hF : ContDiff ℝ ∞ F := outerBump.contDiff.smul hG
  have hSupport : HasCompactSupport F := outerBump.hasCompactSupport.smul_right
  refine ⟨F, hF, hSupport, ?_, ?_⟩
  · intro x
    have hRootNonneg := Real.sqrt_nonneg (H x)
    have hRootPos := Real.sqrt_pos.2 (hHP x)
    have hWLe : ‖W x‖ ≤ Real.sqrt (H x) := by
      apply Real.le_sqrt_of_sq_le
      change ‖W x‖ ^ 2 ≤ ⟪W x, W x⟫_ℝ + innerBump x ^ 2
      rw [real_inner_self_eq_norm_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hGLe : (Real.sqrt (H x))⁻¹ * ‖W x‖ ≤ 1 := calc
      _ ≤ (Real.sqrt (H x))⁻¹ * Real.sqrt (H x) :=
        mul_le_mul_of_nonneg_left hWLe (inv_nonneg.mpr hRootNonneg)
      _ = 1 := inv_mul_cancel₀ hRootPos.ne'
    change ‖outerBump x • ((Real.sqrt (H x))⁻¹ • W x)‖ ≤ 1
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg outerBump.nonneg,
      abs_of_nonneg (inv_nonneg.mpr hRootNonneg)]
    exact mul_le_one₀ outerBump.le_one (mul_nonneg (inv_nonneg.mpr hRootNonneg) (norm_nonneg _)) hGLe
  · intro x hx hR
    have hi : innerBump x = 0 := innerBump.zero_of_le_dist (by simpa using hx)
    have ho : outerBump x = 1 := outerBump.one_of_mem_closedBall (by simpa using hR)
    simp [F, G, H, hi, ho, Real.sqrt_sq (norm_nonneg _)]

private def quadrupoleRadialCoefficient (t : ℝ) (x : Plane) : ℝ :=
  x 0 ^ 2 + x 1 ^ 2 + t * (x 0 ^ 2 - x 1 ^ 2)

private def homogeneousQuadrupoleOutward (t : ℝ) (x : Plane) : Plane :=
  planarRadialFluxVector x (quadrupoleRadialCoefficient t x) (-4 * t * x 0 * x 1)

private theorem homogeneous_quadrupole_outward_contDiff (t : ℝ) :
    ContDiff ℝ ∞ (homogeneousQuadrupoleOutward t) := by
  have hCoord (i : Fin 2) : ContDiff ℝ ∞ (fun x : Plane => x i) :=
    (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : Plane →L[ℝ] ℝ).contDiff
  have hRadial : ContDiff ℝ ∞ (quadrupoleRadialCoefficient t) := by
    unfold quadrupoleRadialCoefficient
    fun_prop
  have hAngular : ContDiff ℝ ∞ (fun x : Plane => -4 * t * x 0 * x 1) := by fun_prop
  exact (hRadial.smul contDiff_id).sub (hAngular.smul planar_quarter_turn_contDiff)

private theorem quadrupole_radial_coefficient_pos {t : ℝ} (ht : |t| < 1)
    {x : Plane} (hx : x ≠ 0) : 0 < quadrupoleRadialCoefficient t x := by
  have hSq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hp : 0 < (1 - |t|) * (x 0 ^ 2 + x 1 ^ 2) := by
    rw [hSq]
    exact mul_pos (sub_pos.mpr ht) (pow_pos (norm_pos_iff.mpr hx) 2)
  have hLeft : 1 - |t| ≤ 1 + t := by linarith only [neg_abs_le t]
  have hRight : 1 - |t| ≤ 1 - t := by linarith only [le_abs_self t]
  refine hp.trans_le ?_
  calc
    _ = (1 - |t|) * x 0 ^ 2 + (1 - |t|) * x 1 ^ 2 := by ring
    _ ≤ (1 + t) * x 0 ^ 2 + (1 - t) * x 1 ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hLeft (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hRight (sq_nonneg _))
    _ = _ := by unfold quadrupoleRadialCoefficient; ring

private theorem homogeneous_quadrupole_outward_ne_zero {t : ℝ} (ht : |t| < 1)
    (x : Plane) (hx : x ≠ 0) : homogeneousQuadrupoleOutward t x ≠ 0 := by
  have hOther : ⟪planarQuarterTurn x, x⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans (planar_quarter_turn_frame x).2
  have hDot : ⟪homogeneousQuadrupoleOutward t x, x⟫_ℝ =
      quadrupoleRadialCoefficient t x * ‖x‖ ^ 2 := by
    unfold homogeneousQuadrupoleOutward planarRadialFluxVector
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hOther, mul_zero, sub_zero]
  intro hZero
  rw [hZero, inner_zero_left] at hDot
  exact (mul_pos (quadrupole_radial_coefficient_pos ht hx) (pow_pos (norm_pos_iff.mpr hx) 2)).ne hDot

/-- The outward flux vector in the actual orthogonal radial frame, with the scalar
angular derivative appearing in its tangential component. -/
def planarQuadrupoleBoundaryFluxVector (t θ : ℝ) : Plane :=
  planarRadialFluxVector (unit_circle_parametrization θ)
    (planarQuadrupoleNormalization t * (1 + t * Real.cos (2 * θ)))
    (planarQuadrupoleNormalization t * (t * (-Real.sin (2 * θ) * 2)))

theorem norm_planar_quadrupole_boundary_flux_vector (t θ : ℝ) :
    ‖planarQuadrupoleBoundaryFluxVector t θ‖ = planarQuadrupoleAngularSpeed t θ := by
  have hγ : ‖unit_circle_parametrization θ‖ = 1 := norm_planeUnitDirection θ
  let A := planarQuadrupoleNormalization t
  let Q := (1 + t * Real.cos (2 * θ)) ^ 2 + 4 * t ^ 2 * (Real.sin (2 * θ)) ^ 2
  have hRoot : Real.sqrt (A ^ 2 * Q) = A * Real.sqrt Q := by
    rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq (planar_quadrupole_normalization_pos t).le]
  rw [planarQuadrupoleBoundaryFluxVector, planar_radial_flux_vector_norm hγ,
    planarQuadrupoleAngularSpeed]
  change Real.sqrt ((A * (1 + t * Real.cos (2 * θ))) ^ 2 +
    (A * (t * (-Real.sin (2 * θ) * 2))) ^ 2) = A * Real.sqrt Q
  rw [← hRoot]
  congr 1
  dsimp only [Q]
  ring

private theorem quadrupole_quarter_turn_smul (r : ℝ) (x : Plane) :
    planarQuarterTurn (r • x) = r • planarQuarterTurn x := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change -(r * x 1) = r * (-x 1)
    ring
  · rfl

private theorem homogeneous_quadrupole_outward_on_boundary (t θ : ℝ) :
    homogeneousQuadrupoleOutward t (planarQuadrupoleBoundaryCurve t θ) =
      ((planarQuadrupoleNormalization t * (1 + t * Real.cos (2 * θ))) ^ 3 /
        planarQuadrupoleNormalization t) • planarQuadrupoleBoundaryFluxVector t θ := by
  let A := planarQuadrupoleNormalization t
  let ρ := A * (1 + t * Real.cos (2 * θ))
  let x := planarQuadrupoleBoundaryCurve t θ
  have hX (i : Fin 2) : x i = ρ * unit_circle_parametrization θ i := rfl
  have hCos : unit_circle_parametrization θ 0 = Real.cos θ := rfl
  have hSin : unit_circle_parametrization θ 1 = Real.sin θ := rfl
  have hUnit : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by rw [add_comm, Real.sin_sq_add_cos_sq]
  have hRad : quadrupoleRadialCoefficient t x = ρ ^ 2 * (1 + t * Real.cos (2 * θ)) := by
    rw [quadrupoleRadialCoefficient, hX, hX, hCos, hSin, Real.cos_two_mul']
    calc
      _ = ρ ^ 2 * ((Real.cos θ ^ 2 + Real.sin θ ^ 2) +
          t * (Real.cos θ ^ 2 - Real.sin θ ^ 2)) := by ring
      _ = _ := by rw [hUnit]
  have hAngular : -4 * t * x 0 * x 1 = ρ ^ 2 * (t * (-Real.sin (2 * θ) * 2)) := by
    rw [hX, hX, hCos, hSin, Real.sin_two_mul]
    ring
  have hScaled : A • homogeneousQuadrupoleOutward t x = ρ ^ 3 • planarQuadrupoleBoundaryFluxVector t θ := by
    rw [homogeneousQuadrupoleOutward, hRad, hAngular, planarQuadrupoleBoundaryFluxVector]
    change A • planarRadialFluxVector (ρ • unit_circle_parametrization θ)
      (ρ ^ 2 * (1 + t * Real.cos (2 * θ))) (ρ ^ 2 * (t * (-Real.sin (2 * θ) * 2))) =
      ρ ^ 3 • planarRadialFluxVector (unit_circle_parametrization θ)
        (A * (1 + t * Real.cos (2 * θ))) (A * (t * (-Real.sin (2 * θ) * 2)))
    rw [planarRadialFluxVector, planarRadialFluxVector, quadrupole_quarter_turn_smul]
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have hA : A ≠ 0 := (planar_quadrupole_normalization_pos t).ne'
  change homogeneousQuadrupoleOutward t x = (ρ ^ 3 / A) • _
  calc
    _ = A⁻¹ • (A • homogeneousQuadrupoleOutward t x) := by
      rw [smul_smul, inv_mul_cancel₀ hA, one_smul]
    _ = _ := by rw [hScaled, smul_smul, div_eq_inv_mul]

/-- A smooth admissible divergence test which equals the actual unit outward normal along
the entire quadrupole boundary and attains its true angular speed in the flux pairing. -/
theorem exists_planar_quadrupole_bv_outward_test {t : ℝ} (ht : |t| < 1) :
    ∃ F : Plane → Plane, BVVectorTestAdmissible F ∧ ContDiff ℝ ∞ F ∧
      ∀ θ : ℝ, F (planarQuadrupoleBoundaryCurve t θ) =
        ‖planarQuadrupoleBoundaryFluxVector t θ‖⁻¹ • planarQuadrupoleBoundaryFluxVector t θ ∧
        ⟪F (planarQuadrupoleBoundaryCurve t θ), planarQuadrupoleBoundaryFluxVector t θ⟫_ℝ =
          planarQuadrupoleAngularSpeed t θ := by
  let A := planarQuadrupoleNormalization t
  let r := A * (1 - |t|)
  let R := A * (1 + |t|)
  have hA : 0 < A := planar_quadrupole_normalization_pos t
  have hr : 0 < r := mul_pos hA (sub_pos.mpr ht)
  have hrR : r ≤ R := mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg t]) hA.le
  obtain ⟨F, hSmooth, hSupport, hNorm, hOn⟩ :=
    exists_smooth_unit_normalization_on_annulus (homogeneousQuadrupoleOutward t)
      (homogeneous_quadrupole_outward_contDiff t) (homogeneous_quadrupole_outward_ne_zero ht) hr hrR
  refine ⟨F, ⟨hSmooth.of_le (by simp), hSupport, hNorm⟩, hSmooth, ?_⟩
  intro θ
  let ρ := A * (1 + t * Real.cos (2 * θ))
  let x := planarQuadrupoleBoundaryCurve t θ
  let N := planarQuadrupoleBoundaryFluxVector t θ
  have hProd : |t * Real.cos (2 * θ)| ≤ |t| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg t)
  have hLower : r ≤ ρ :=
    mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hProd).1]) hA.le
  have hUpper : ρ ≤ R :=
    mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hProd).2]) hA.le
  have hρ : 0 < ρ := hr.trans_le hLower
  have hγ : ‖unit_circle_parametrization θ‖ = 1 := norm_planeUnitDirection θ
  have hXNorm : ‖x‖ = ρ := by
    change ‖ρ • unit_circle_parametrization θ‖ = ρ
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ, hγ, mul_one]
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (hXNorm.trans_ne hρ.ne')
  let k := ρ ^ 3 / A
  have hk : 0 < k := div_pos (pow_pos hρ _) hA
  have hW : homogeneousQuadrupoleOutward t x = k • N :=
    homogeneous_quadrupole_outward_on_boundary t θ
  have hN : N ≠ 0 := by
    intro hZero
    have hWZero : homogeneousQuadrupoleOutward t x = 0 := by rw [hW, hZero, smul_zero]
    exact homogeneous_quadrupole_outward_ne_zero ht x hx hWZero
  have hField : F x = ‖N‖⁻¹ • N := by
    have hCut := hOn x (hLower.trans_eq hXNorm.symm) (hXNorm.trans_le hUpper)
    rw [hCut, hW, norm_smul, Real.norm_eq_abs, abs_of_pos hk,
      mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]
  refine ⟨hField, ?_⟩
  change ⟪F x, N⟫_ℝ = planarQuadrupoleAngularSpeed t θ
  rw [hField, real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hN), one_mul]
  exact norm_planar_quadrupole_boundary_flux_vector t θ

end MathLibrary.GeometricMeasureTheory
