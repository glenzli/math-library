import MathLibrary.MathematicalRelativity.FutureLorentzFactorization
import Mathlib.Analysis.InnerProductSpace.TwoDim

/-! # A planar orthogonal factor and readings of a spacelike displacement -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set
open scoped EuclideanSpace

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev planarBasis := EuclideanSpace.basisFun (Fin 2) ℝ

/-- The positively oriented Mathlib quarter-turn on the textbook's spatial coordinates.
Math Workspace anchor: h-cf99fd67127f07ae -/
abbrev planarQuarterTurn : Plane ≃ₗᵢ[ℝ] Plane := planarBasis.toBasis.orientation.rightAngleRotation

private theorem planar_area_coordinates (x y : Plane) :
    planarBasis.toBasis.orientation.areaForm x y = x 0 * y 1 - y 0 * x 1 := by
  have hvol := Orientation.volumeForm_robust (planarBasis.toBasis.orientation) planarBasis rfl
  calc
    _ = planarBasis.toBasis.det ![x, y] :=
      (Orientation.areaForm_to_volumeForm _ x y).trans (DFunLike.congr_fun hvol ![x, y])
    _ = _ := by rw [Module.Basis.det_apply, Matrix.det_fin_two]; rfl

/-- In the stated axis order, the library quarter-turn sends `(x,y)` to `(-y,x)`.
Math Workspace anchor: h-cf99fd67127f07ae -/
theorem planarQuarterTurn_coordinates (x : Plane) :
    (planarQuarterTurn x) 0 = -x 1 ∧ (planarQuarterTurn x) 1 = x 0 := by
  have h (i : Fin 2) : (planarQuarterTurn x) i = planarBasis.toBasis.orientation.areaForm x (planarBasis i) := by
    exact (EuclideanSpace.inner_basisFun_real (Fin 2) (planarQuarterTurn x) i).symm.trans
      (Orientation.inner_rightAngleRotation_left _ x _)
  constructor
  · rw [h, planar_area_coordinates]
    simp [EuclideanSpace.basisFun_apply]
  · rw [h, planar_area_coordinates]
    simp [EuclideanSpace.basisFun_apply]

/-- The explicit textbook coordinate map, specified independently of its factorization.
Math Workspace anchor: h-cf99fd67127f07ae -/
def planarTextbookLorentz : (ℝ × Plane) →ₗ[ℝ] (ℝ × Plane) where
  toFun w := planarEvent (5 * w.1 / 4 - 3 * w.2 1 / 4) (3 * w.1 / 4 - 5 * w.2 1 / 4) (w.2 0)
  map_add' a b := by
    refine Prod.ext ?_ ?_
    · change 5 * (a.1 + b.1) / 4 - 3 * (a.2 1 + b.2 1) / 4 =
        (5 * a.1 / 4 - 3 * a.2 1 / 4) + (5 * b.1 / 4 - 3 * b.2 1 / 4)
      ring
    · ext i
      fin_cases i
      · change 3 * (a.1 + b.1) / 4 - 5 * (a.2 1 + b.2 1) / 4 =
          (3 * a.1 / 4 - 5 * a.2 1 / 4) + (3 * b.1 / 4 - 5 * b.2 1 / 4)
        ring
      · rfl
  map_smul' k a := by
    refine Prod.ext ?_ ?_
    · change 5 * (k * a.1) / 4 - 3 * (k * a.2 1) / 4 =
        k * (5 * a.1 / 4 - 3 * a.2 1 / 4)
      ring
    · ext i
      fin_cases i
      · change 3 * (k * a.1) / 4 - 5 * (k * a.2 1) / 4 =
          k * (3 * a.1 / 4 - 5 * a.2 1 / 4)
        ring
      · rfl

/-- The spatial quarter-turn has determinant one in the actual ordered Euclidean basis.
Math Workspace anchor: h-cf99fd67127f07ae -/
theorem planarQuarterTurn_det : LinearMap.det planarQuarterTurn.toLinearEquiv.toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix planarBasis.toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply]
  change (planarQuarterTurn (planarBasis 0)) 0 * (planarQuarterTurn (planarBasis 1)) 1 -
    (planarQuarterTurn (planarBasis 1)) 0 * (planarQuarterTurn (planarBasis 0)) 1 = 1
  have h0 (x : Plane) := (planarQuarterTurn_coordinates x).1
  have h1 (x : Plane) := (planarQuarterTurn_coordinates x).2
  simp [h0, h1, EuclideanSpace.basisFun_apply]

private theorem speed_factor_three_fifths : velocityFactor (3 / 5) = 5 / 4 := by
  have hroot : Real.sqrt (1 - ((3 : ℝ) / 5) ^ 2) = 4 / 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
    norm_num
  rw [velocityFactor, hroot]
  norm_num

private theorem planar_factor_coordinates (w : ℝ × Plane) :
    planarTextbookLorentz w = pureSpatialBoost (-((3 / 5 : ℝ) • planarBasis 0))
      (orthogonalSpatialLift planarQuarterTurn w) := by
  let e := planarBasis 0
  let α := -((3 / 5 : ℝ) • e)
  let p := orthogonalSpatialLift planarQuarterTurn w
  let W := pureSpatialBoost α p
  have hb : ‖α‖ = 3 / 5 := by
    change ‖-((3 / 5 : ℝ) • e)‖ = _
    rw [norm_neg, norm_smul, planarBasis.norm_eq_one 0, mul_one]
    norm_num [Real.norm_eq_abs]
  have ha : α ≠ 0 := norm_pos_iff.mp (by norm_num [hb])
  have hAxis : ‖α‖⁻¹ • α = -e := by
    rw [hb]
    change ((3 / 5 : ℝ)⁻¹) • (-((3 / 5 : ℝ) • e)) = -e
    rw [smul_neg, smul_smul]
    norm_num
  have hγ : velocityFactor ‖α‖ = 5 / 4 := hb ▸ speed_factor_three_fifths
  have hpT : p.1 = w.1 := rfl
  have hx : p.2 0 = -w.2 1 := (planarQuarterTurn_coordinates w.2).1
  have hy : p.2 1 = w.2 0 := (planarQuarterTurn_coordinates w.2).2
  have hDot (z : Plane) : inner ℝ (-e) z = -z 0 := by
    rw [inner_neg_left]
    exact congrArg Neg.neg (EuclideanSpace.basisFun_inner (Fin 2) ℝ z 0)
  obtain ⟨hT, hP, hPerp⟩ := pureSpatialBoost_components ha p
  change W.1 = velocityFactor ‖α‖ * (p.1 - ‖α‖ * inner ℝ (‖α‖⁻¹ • α) p.2) at hT
  change inner ℝ (‖α‖⁻¹ • α) W.2 =
    velocityFactor ‖α‖ * (inner ℝ (‖α‖⁻¹ • α) p.2 - ‖α‖ * p.1) at hP
  rw [hAxis, hDot, hx, neg_neg, hpT, hγ, hb] at hT
  rw [hAxis, hDot, hDot, hx, neg_neg, hpT, hγ, hb] at hP
  change W.2 - inner ℝ (‖α‖⁻¹ • α) W.2 • (‖α‖⁻¹ • α) =
    p.2 - inner ℝ (‖α‖⁻¹ • α) p.2 • (‖α‖⁻¹ • α) at hPerp
  rw [hAxis] at hPerp
  have hY := congrArg (fun z : Plane => z 1) hPerp
  change W.2 1 - inner ℝ (-e) W.2 * (-e 1) = p.2 1 - inner ℝ (-e) p.2 * (-e 1) at hY
  have heY : e 1 = 0 := by simp [e, EuclideanSpace.basisFun_apply]
  simp only [heY, neg_zero, mul_zero, sub_zero, hy] at hY
  change planarTextbookLorentz w = W
  refine Prod.ext ?_ ?_
  · change 5 * w.1 / 4 - 3 * w.2 1 / 4 = W.1
    rw [hT]
    ring
  · ext i
    fin_cases i
    · change 3 * w.1 / 4 - 5 * w.2 1 / 4 = W.2 0
      linarith only [hP]
    · exact hY.symm

/-- The displayed linear map has the specified velocity and positive quarter-turn factor.
The explicit factorization gives pairing, determinant, and full future-cone preservation.
Math Workspace anchor: h-cf99fd67127f07ae -/
theorem planar_textbook_lorentz_factorization :
    let β := (3 / 5 : ℝ) • planarBasis 0
    ‖β‖ < 1 ∧ planarTextbookLorentz (unitTimeAxis Plane) = planarEvent (5 / 4) (3 / 4) 0 ∧
    planarTextbookLorentz = (pureSpatialBoost (-β)).comp (orthogonalSpatialLift planarQuarterTurn) ∧
    (pureSpatialBoost β).comp planarTextbookLorentz = orthogonalSpatialLift planarQuarterTurn ∧
    PreservesSpacetimePairing planarTextbookLorentz ∧
    planarTextbookLorentz '' futureCausalCone Plane = futureCausalCone Plane ∧
    LinearMap.det planarTextbookLorentz = 1 := by
  intro β
  have hb : ‖β‖ < 1 := by
    change ‖(3 / 5 : ℝ) • planarBasis 0‖ < 1
    rw [norm_smul, planarBasis.norm_eq_one 0, mul_one]
    norm_num [Real.norm_eq_abs]
  have hn : ‖-β‖ < 1 := by simpa only [norm_neg]
  have hForm : planarTextbookLorentz = (pureSpatialBoost (-β)).comp (orthogonalSpatialLift planarQuarterTurn) :=
    LinearMap.ext planar_factor_coordinates
  have hAxis : planarTextbookLorentz (unitTimeAxis Plane) = planarEvent (5 / 4) (3 / 4) 0 := by
    change planarEvent (5 * 1 / 4 - 3 * 0 / 4) (3 * 1 / 4 - 5 * 0 / 4) 0 = _
    norm_num
  refine ⟨hb, hAxis, hForm, ?_, ?_, ?_, ?_⟩
  · rw [hForm]
    apply LinearMap.ext
    intro x
    simpa only [LinearMap.comp_apply, neg_neg] using pureSpatialBoost_inverse hn (orthogonalSpatialLift planarQuarterTurn x)
  · intro u v
    rw [hForm, LinearMap.comp_apply, LinearMap.comp_apply, pureSpatialBoost_preserves_pairing hn]
    exact orthogonalSpatialLift_pairing planarQuarterTurn u v
  · rw [hForm]
    change (fun w => pureSpatialBoost (-β) (orthogonalSpatialLift planarQuarterTurn w)) '' futureCausalCone Plane = _
    rw [← Set.image_image (pureSpatialBoost (-β)) (orthogonalSpatialLift planarQuarterTurn),
      orthogonalSpatialLift_future, pureSpatialBoost_future_cone hn]
  · rw [hForm, LinearMap.det_comp, pureSpatialBoost_det hn, orthogonalSpatialLift,
      LinearMap.det_prodMap, LinearMap.det_id, planarQuarterTurn_det, mul_one, mul_one]

private theorem planar_spacelike_spatial_norm : ‖(planarEvent 2 3 4).2‖ = 5 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)).1
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2
  norm_num

/-- The three actual time readings, their signs in seconds, and the fixed spacelike interval.
Math Workspace anchor: h-0320a7f00f18c3b6 -/
theorem planar_spacelike_time_readings (c : ℝ) (hc : 0 < c) :
    let e := (planarEvent 0 (3 / 5) (4 / 5)).2
    let w := planarEvent 2 3 4
    let read := fun b : ℝ => (pureSpatialBoost (b • e) w).1
    ‖e‖ = 1 ∧ inner ℝ e w.2 = 5 ∧ (∀ b, read b = velocityFactor b * (2 - 5 * b)) ∧
      read 0 = 2 ∧ read (2 / 5) = 0 ∧ read (3 / 5) = -(5 / 4) ∧
      spacetimeSquare w = -21 ∧ 0 < read 0 / c ∧ read (2 / 5) / c = 0 ∧ read (3 / 5) / c < 0 := by
  intro e w read
  have he : ‖e‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change ((3 : ℝ) / 5) ^ 2 + (4 / 5) ^ 2 = 1 ^ 2
    norm_num
  have hew : inner ℝ e w.2 = 5 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    change inner ℝ ((3 : ℝ) / 5) 3 + inner ℝ ((4 : ℝ) / 5) 4 = 5
    have hScalar (a b : ℝ) : inner ℝ a b = a * b := by
      calc
        _ = inner ℝ (a • (1 : ℝ)) (b • (1 : ℝ)) := by simp [smul_eq_mul]
        _ = _ := by
          rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
          norm_num [Real.norm_eq_abs]
    rw [hScalar, hScalar]
    norm_num
  have hTime (b : ℝ) : read b = velocityFactor b * (2 - 5 * b) := by
    change (pureSpatialBoost (b • e) w).1 = _
    rw [pureSpatialBoost_time_readout, norm_smul, he, mul_one, Real.norm_eq_abs,
      real_inner_smul_left, hew]
    have hγ : velocityFactor |b| = velocityFactor b := by simp only [velocityFactor, sq_abs]
    rw [hγ]
    change velocityFactor b * (2 - b * 5) = _
    ring
  have h0 : read 0 = 2 := by rw [hTime, velocityFactor]; norm_num
  have h1 : read (2 / 5) = 0 := by
    rw [hTime, show 2 - 5 * (2 / 5 : ℝ) = 0 from by norm_num, mul_zero]
  have h2 : read (3 / 5) = -(5 / 4) := by rw [hTime, speed_factor_three_fifths]; norm_num
  have hq : spacetimeSquare w = -21 := by
    rw [spacetimeSquare_eq, planar_spacelike_spatial_norm]
    change (2 : ℝ) ^ 2 - 5 ^ 2 = -21
    norm_num
  refine ⟨he, hew, hTime, h0, h1, h2, hq, ?_, ?_, ?_⟩
  · rw [h0]
    exact div_pos (by norm_num) hc
  · rw [h1, zero_div]
  · rw [h2]
    exact div_neg_of_neg_of_pos (by norm_num) hc

/-- Any two events with the specified displacement are incomparable in either direction,
and no piecewise future causal path connects them in either direction.
Math Workspace anchor: h-0320a7f00f18c3b6 -/
theorem planar_spacelike_incomparability {A B : ℝ × Plane} (hAB : B - A = planarEvent 2 3 4) :
    (¬CausalPrecedes A B) ∧ (¬CausalPrecedes B A) ∧
    ¬∃ γ : ℝ → ℝ × Plane, IsPiecewiseFutureCausal γ 0 1 ∧
      ((γ 0 = A ∧ γ 1 = B) ∨ (γ 0 = B ∧ γ 1 = A)) := by
  have hNoAB : ¬CausalPrecedes A B := by
    intro h
    change B - A ∈ futureCausalCone Plane at h
    rw [hAB] at h
    change ‖(planarEvent 2 3 4).2‖ ≤ 2 at h
    rw [planar_spacelike_spatial_norm] at h
    norm_num at h
  have hNoBA : ¬CausalPrecedes B A := by
    intro h
    change A - B ∈ futureCausalCone Plane at h
    rw [← neg_sub B A, hAB] at h
    change ‖-(planarEvent 2 3 4).2‖ ≤ -2 at h
    rw [norm_neg, planar_spacelike_spatial_norm] at h
    norm_num at h
  refine ⟨hNoAB, hNoBA, ?_⟩
  rintro ⟨γ, hγ, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩
  · exact hNoAB ((causalPrecedes_iff_path A B).2 ⟨γ, hγ, h0, h1⟩)
  · exact hNoBA ((causalPrecedes_iff_path B A).2 ⟨γ, hγ, h0, h1⟩)

end

end MathLibrary.MathematicalRelativity
