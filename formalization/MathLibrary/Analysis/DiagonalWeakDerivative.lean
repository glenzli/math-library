import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Weak differentiation in the diagonal coordinates of Exercise 24.1

The ordered transverse and diagonal directions give orthogonal
coordinates with signed determinant minus one. Lebesgue measure in
these coordinates is the product of the two one-dimensional volumes.
-/

namespace MathLibrary.Analysis.DiagonalWeakDerivative

open MeasureTheory
open scoped InnerProductSpace NNReal

noncomputable section

local notation "Plane" => WithLp 2 (ℝ × ℝ)

def diagonalScale : ℝ := 1 / Real.sqrt 2

def diagonalDirection : Plane :=
  WithLp.toLp 2 (diagonalScale, diagonalScale)

def transverseDirection : Plane :=
  WithLp.toLp 2 (-diagonalScale, diagonalScale)

private theorem diagonalScale_sq : diagonalScale ^ 2 = 1 / 2 := by
  rw [diagonalScale, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private def frameMap (p : Plane) : Plane :=
  WithLp.toLp 2 (diagonalScale * (p.snd - p.fst), diagonalScale * (p.fst + p.snd))

private theorem frameMap_involutive : Function.Involutive frameMap := by
  intro p
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change diagonalScale * (diagonalScale * (p.fst + p.snd) -
      diagonalScale * (p.snd - p.fst)) = p.fst
    calc
      _ = 2 * diagonalScale ^ 2 * p.fst := by ring
      _ = _ := by rw [diagonalScale_sq]; ring
  · change diagonalScale * (diagonalScale * (p.snd - p.fst) +
      diagonalScale * (p.fst + p.snd)) = p.snd
    calc
      _ = 2 * diagonalScale ^ 2 * p.snd := by ring
      _ = _ := by rw [diagonalScale_sq]; ring

private def diagonalFrame : Plane ≃ₗᵢ[ℝ] Plane where
  toLinearEquiv :=
    { toFun := frameMap
      invFun := frameMap
      left_inv := frameMap_involutive
      right_inv := frameMap_involutive
      map_add' := by
        intro p q
        apply WithLp.ofLp_injective 2
        apply Prod.ext <;>
          simp only [frameMap, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.toLp_fst,
            WithLp.toLp_snd, WithLp.add_fst, WithLp.add_snd] <;> ring
      map_smul' := by
        intro a p
        apply WithLp.ofLp_injective 2
        apply Prod.ext <;>
          simp only [frameMap, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.toLp_fst,
            WithLp.toLp_snd, WithLp.smul_fst, WithLp.smul_snd, RingHom.id_apply, smul_eq_mul] <;> ring }
  norm_map' := by
    intro p
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖frameMap p‖ ^ 2 = ‖p‖ ^ 2
    simp only [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    change (diagonalScale * (p.snd - p.fst)) ^ 2 + (diagonalScale * (p.fst + p.snd)) ^ 2 =
      p.fst ^ 2 + p.snd ^ 2
    calc
      _ = 2 * diagonalScale ^ 2 * (p.fst ^ 2 + p.snd ^ 2) := by ring
      _ = _ := by rw [diagonalScale_sq]; ring

/-- The frame has ordered columns w and v, in the order of the two real coordinates. -/
def diagonalCoordinates : (ℝ × ℝ) ≃ᵐ Plane :=
  (MeasurableEquiv.toLp 2 (ℝ × ℝ)).trans diagonalFrame.toMeasurableEquiv

theorem diagonalCoordinates_apply (s t : ℝ) :
    diagonalCoordinates (s, t) = s • transverseDirection + t • diagonalDirection := by
  change frameMap (WithLp.toLp 2 (s, t)) = _
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;>
    simp only [frameMap, transverseDirection, diagonalDirection, WithLp.ofLp_fst, WithLp.ofLp_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
      WithLp.smul_snd, smul_eq_mul] <;> ring

theorem diagonalDirections_orthonormal :
    ‖transverseDirection‖ = 1 ∧ ‖diagonalDirection‖ = 1 ∧
      ⟪transverseDirection, diagonalDirection⟫_ℝ = 0 := by
  refine ⟨(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_,
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_, ?_⟩
  · simp only [transverseDirection, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst,
      WithLp.toLp_snd, Real.norm_eq_abs, abs_neg, sq_abs, diagonalScale_sq]
    norm_num
  · simp only [diagonalDirection, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      Real.norm_eq_abs, sq_abs, diagonalScale_sq]
    norm_num
  · rw [WithLp.prod_inner_apply]
    change diagonalScale * (-diagonalScale) + diagonalScale * diagonalScale = 0
    ring

/-- The actual coordinate matrix, with columns w and v, has absolute Jacobian one. -/
theorem abs_det_diagonalCoordinates :
    |Matrix.det !![transverseDirection.fst, diagonalDirection.fst;
       transverseDirection.snd, diagonalDirection.snd]| = 1 := by
  rw [Matrix.det_fin_two_of]
  change |(-diagonalScale) * diagonalScale - diagonalScale * diagonalScale| = 1
  rw [show (-diagonalScale) * diagonalScale - diagonalScale * diagonalScale =
    -(2 * diagonalScale ^ 2) by ring, diagonalScale_sq]
  norm_num

theorem measurePreserving_diagonalCoordinates : MeasurePreserving diagonalCoordinates :=
  (WithLp.volume_preserving_toLp ℝ ℝ).trans diagonalFrame.measurePreserving

/-- Lebesgue change of variables followed by Fubini in the order ds after dt. -/
theorem integral_diagonalCoordinates {h : Plane → ℝ} (hInt : Integrable h) :
    (∫ x, h x) = ∫ s : ℝ, ∫ t : ℝ, h (diagonalCoordinates (s, t)) := by
  have hComp : Integrable (fun p : ℝ × ℝ => h (diagonalCoordinates p))
      ((volume : Measure ℝ).prod volume) :=
    (measurePreserving_diagonalCoordinates.integrable_comp_emb
      diagonalCoordinates.measurableEmbedding).mpr hInt
  calc
    _ = ∫ p : ℝ × ℝ, h (diagonalCoordinates p) :=
      (measurePreserving_diagonalCoordinates.integral_comp' h).symm
    _ = _ := integral_prod _ hComp

/-- The derivative in the second coordinate is the actual line derivative along v. -/
theorem lineDeriv_diagonalCoordinates (f : Plane → ℝ) (s t : ℝ) :
    lineDeriv ℝ f (diagonalCoordinates (s, t)) diagonalDirection =
      deriv (fun u : ℝ => f (diagonalCoordinates (s, u))) t := by
  rw [lineDeriv]
  have hEq : (fun u : ℝ => f (diagonalCoordinates (s, t) + u • diagonalDirection)) =
      fun u : ℝ => f (diagonalCoordinates (s, t + u)) := by
    funext u
    rw [diagonalCoordinates_apply, diagonalCoordinates_apply, add_smul, add_assoc]
  rw [hEq]
  simpa only [add_zero] using
    (deriv_comp_const_add (fun u : ℝ => f (diagonalCoordinates (s, u))) t 0)

private theorem diagonalSlice_isometry (s : ℝ) :
    Isometry (fun t : ℝ => diagonalCoordinates (s, t)) := by
  apply Isometry.of_dist_eq
  intro t u
  rw [diagonalCoordinates_apply, diagonalCoordinates_apply, dist_eq_norm,
    add_sub_add_left_eq_sub, ← sub_smul, norm_smul, diagonalDirections_orthonormal.2.1, mul_one,
    Real.norm_eq_abs, Real.dist_eq]

/-- The one-dimensional integration by parts on each fixed transverse slice. -/
theorem integral_diagonalSlice_deriv_mul {f φ : Plane → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hSupp : HasCompactSupport φ)
    (s : ℝ) :
    (∫ t : ℝ, deriv (fun u : ℝ => f (diagonalCoordinates (s, u))) t * φ (diagonalCoordinates (s, t))) =
      -(∫ t : ℝ, f (diagonalCoordinates (s, t)) *
        deriv (fun u : ℝ => φ (diagonalCoordinates (s, u))) t) := by
  let F : ℝ → ℝ := fun t => f (diagonalCoordinates (s, t))
  let G : ℝ → ℝ := fun t => φ (diagonalCoordinates (s, t))
  have hSlice := diagonalSlice_isometry s
  obtain ⟨D, hD⟩ := hφ.lipschitzWith_of_hasCompactSupport hSupp (by simp)
  have hF : LipschitzWith (L * 1) F := hf.comp hSlice.lipschitz
  have hG : LipschitzWith (D * 1) G := hD.comp hSlice.lipschitz
  have hGComp : HasCompactSupport G := hSupp.comp_isClosedEmbedding hSlice.isClosedEmbedding
  have hParts := hF.integral_lineDeriv_mul_eq (μ := (volume : Measure ℝ)) hG hGComp 1
  change (∫ t, deriv F t * G t) = -(∫ t, F t * deriv G t)
  simp_rw [lineDeriv_neg] at hParts
  simpa only [lineDeriv, smul_eq_mul, mul_one, deriv_comp_const_add, add_zero, neg_mul,
    integral_neg, mul_comm (deriv G _)] using hParts

/-- The weak diagonal derivative and its rotated iterated integral, for every smooth compact test. -/
theorem integral_diagonal_weakDerivative {f φ : Plane → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hSupp : HasCompactSupport φ) :
    let I := ∫ s : ℝ, ∫ t : ℝ,
      deriv (fun u : ℝ => f (diagonalCoordinates (s, u))) t * φ (diagonalCoordinates (s, t))
    (∫ x, lineDeriv ℝ f x diagonalDirection * φ x) = I ∧
      I = -(∫ x, f x * fderiv ℝ φ x diagonalDirection) := by
  dsimp only
  have hLeft : Integrable (fun x => lineDeriv ℝ f x diagonalDirection * φ x) :=
    (hφ.continuous.integrable_of_hasCompactSupport hSupp).mul_of_top_right
      (hf.memLp_lineDeriv diagonalDirection)
  have hCont : Continuous (fun x => fderiv ℝ φ x diagonalDirection) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDerivSupp : HasCompactSupport (fun x => fderiv ℝ φ x diagonalDirection) :=
    hSupp.fderiv_apply ℝ diagonalDirection
  have hRight : Integrable (fun x => f x * fderiv ℝ φ x diagonalDirection) :=
    (hf.continuous.mul hCont).integrable_of_hasCompactSupport hDerivSupp.mul_left
  constructor
  · simpa only [lineDeriv_diagonalCoordinates] using integral_diagonalCoordinates hLeft
  · calc
      _ = ∫ s : ℝ, -(∫ t : ℝ, f (diagonalCoordinates (s, t)) *
          deriv (fun u : ℝ => φ (diagonalCoordinates (s, u))) t) :=
        integral_congr_ae (Filter.Eventually.of_forall (integral_diagonalSlice_deriv_mul hf hφ hSupp))
      _ = -(∫ s : ℝ, ∫ t : ℝ, f (diagonalCoordinates (s, t)) *
          fderiv ℝ φ (diagonalCoordinates (s, t)) diagonalDirection) := by
        simp_rw [← lineDeriv_diagonalCoordinates,
          (hφ.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv, integral_neg]
      _ = _ := congrArg Neg.neg (integral_diagonalCoordinates hRight).symm

/-- The directional derivative is the normalized sum of the two coordinate derivatives a.e. -/
theorem ae_diagonal_lineDeriv_eq_coordinate_sum {f : Plane → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) :
    ∀ᵐ x ∂(volume : Measure Plane), lineDeriv ℝ f x diagonalDirection =
      (lineDeriv ℝ f x (WithLp.toLp 2 (1, 0)) + lineDeriv ℝ f x (WithLp.toLp 2 (0, 1))) /
        Real.sqrt 2 := by
  let e : Fin 2 → Plane := ![WithLp.toLp 2 (1, 0), WithLp.toLp 2 (0, 1)]
  have hSum : diagonalScale • e 0 + diagonalScale • e 1 = diagonalDirection := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [e, diagonalDirection, smul_eq_mul]
  have hAe := hf.ae_lineDeriv_sum_eq (μ := (volume : Measure Plane))
    (Finset.univ : Finset (Fin 2)) (fun _ => diagonalScale) e
  simp only [Fin.sum_univ_two, hSum] at hAe
  filter_upwards [hAe] with x hx
  rw [hx]
  simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, diagonalScale]
  ring

end

end MathLibrary.Analysis.DiagonalWeakDerivative
