import MathLibrary.GeometricMeasureTheory.Crofton.CroftonGeometry
import MathLibrary.GeometricMeasureTheory.CurveImageLengthEquality.ClosedFullCircleLengthEquality
import MathLibrary.GeometricMeasureTheory.ThreeHalfCircle.ThreeHalfCircleFibers
import Mathlib.Analysis.Normed.Module.RCLike.Real

open Function MathLibrary.Analysis Metric Set WithLp
open scoped Matrix NNReal Real RealInnerProductSpace

namespace MathLibrary.GeometricMeasureTheory

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private noncomputable def crofton_ellipse_scale (a b : ℝ) : Plane →L[ℝ] Plane :=
  (Matrix.diagonal ![a, b]).toEuclideanLin.toContinuousLinearMap

private theorem crofton_ellipse_scale_apply (a b : ℝ) (x : Plane) :
    crofton_ellipse_scale a b x = toLp 2 ![a * x 0, b * x 1] := by
  apply PiLp.ext
  intro i
  change (Matrix.diagonal ![a, b] *ᵥ ofLp x) i = ![a * x 0, b * x 1] i
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> rfl

private theorem crofton_ellipse_scale_injective {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Injective (crofton_ellipse_scale a b) := by
  intro x y h
  rw [crofton_ellipse_scale_apply, crofton_ellipse_scale_apply] at h
  apply PiLp.ext
  intro i
  fin_cases i
  · apply mul_left_cancel₀ ha
    exact congrArg (fun z : Plane => z 0) h
  · apply mul_left_cancel₀ hb
    exact congrArg (fun z : Plane => z 1) h

private noncomputable def crofton_ellipse_scale_equiv {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Plane ≃L[ℝ] Plane :=
  (LinearEquiv.ofInjectiveEndo (crofton_ellipse_scale a b).toLinearMap
    (crofton_ellipse_scale_injective ha hb)).toContinuousLinearEquiv

/-- The closed filled ellipse with semiaxes along the two physical coordinate axes. -/
noncomputable def crofton_elliptic_disk (a b : ℝ) : Set Plane :=
  crofton_ellipse_scale a b '' closedBall 0 1

/-- The usual angular parametrization of the actual ellipse boundary.

Math Workspace anchor: h-1fdb7599aab5112d
-/
noncomputable def crofton_ellipse_param (a b : ℝ) (s : ℝ) : Plane :=
  crofton_ellipse_scale a b (unit_circle_parametrization s)

theorem crofton_ellipse_param_coordinates (a b s : ℝ) :
    crofton_ellipse_param a b s = toLp 2 ![a * Real.cos s, b * Real.sin s] :=
  crofton_ellipse_scale_apply a b (unit_circle_parametrization s)

theorem crofton_ellipse_param_hasDerivAt (a b t : ℝ) :
    HasDerivAt (crofton_ellipse_param a b)
      (toLp 2 ![-(a * Real.sin t), b * Real.cos t]) t := by
  have hScale : crofton_ellipse_scale a b (toLp 2 ![-Real.sin t, Real.cos t]) =
      (toLp 2 ![-(a * Real.sin t), b * Real.cos t] : Plane) := by
    rw [crofton_ellipse_scale_apply]
    change (toLp 2 ![a * (-Real.sin t), b * Real.cos t] : Plane) = _
    rw [mul_neg]
  rw [← hScale]
  exact (crofton_ellipse_scale a b).hasFDerivAt.comp_hasDerivAt t
    (threeHalfCircle_hasDerivAt t)

theorem crofton_ellipse_param_closed_lipschitz (a b : ℝ) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun t : Icc (0 : ℝ) (2 * π) => crofton_ellipse_param a b t) :=
  ⟨_, (crofton_ellipse_scale a b).lipschitz.comp closedFullCircle_lipschitz⟩

theorem crofton_elliptic_disk_isCompact (a b : ℝ) : IsCompact (crofton_elliptic_disk a b) :=
  (isCompact_closedBall _ _).image (crofton_ellipse_scale a b).continuous

theorem crofton_elliptic_disk_convex (a b : ℝ) : Convex ℝ (crofton_elliptic_disk a b) :=
  (convex_closedBall _ _).linear_image (crofton_ellipse_scale a b).toLinearMap

theorem crofton_elliptic_disk_nonempty_interior {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (interior (crofton_elliptic_disk a b)).Nonempty := by
  let e := (crofton_ellipse_scale_equiv ha.ne' hb.ne').toHomeomorph
  have hInterior : e '' interior (closedBall (0 : Plane) 1) = interior (crofton_elliptic_disk a b) :=
    e.image_interior _
  rw [← hInterior, interior_closedBall _ one_ne_zero]
  exact ⟨e 0, ⟨0, by simp, rfl⟩⟩

/-- The disk is the standard quadratic sublevel set with the given positive semiaxes. -/
theorem crofton_elliptic_disk_eq_quadratic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    crofton_elliptic_disk a b = {p : Plane | (p 0 / a) ^ 2 + (p 1 / b) ^ 2 ≤ 1} := by
  have hNorm (x : Plane) : ‖x‖ ≤ 1 ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
    have hSq := EuclideanSpace.real_norm_sq_eq x
    rw [Fin.sum_univ_two] at hSq
    change ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 at hSq
    rw [← hSq]
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg x) zero_le_one).symm
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
    rw [mem_setOf_eq, crofton_ellipse_scale_apply]
    change (a * x 0 / a) ^ 2 + (b * x 1 / b) ^ 2 ≤ 1
    rw [mul_comm a, mul_div_cancel_right₀ _ ha.ne', mul_comm b, mul_div_cancel_right₀ _ hb.ne']
    exact (hNorm x).mp hx'
  · intro hp
    let x : Plane := toLp 2 ![p 0 / a, p 1 / b]
    have hx : ‖x‖ ≤ 1 := (hNorm x).mpr hp
    refine ⟨x, by simpa [mem_closedBall, dist_zero_right] using hx, ?_⟩
    rw [crofton_ellipse_scale_apply]
    apply PiLp.ext
    intro i
    fin_cases i
    · change a * (p 0 / a) = p 0
      rw [mul_comm, div_mul_cancel₀ _ ha.ne']
    · change b * (p 1 / b) = p 1
      rw [mul_comm, div_mul_cancel₀ _ hb.ne']

theorem crofton_elliptic_frontier_eq_sphere_image {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    frontier (crofton_elliptic_disk a b) = crofton_ellipse_scale a b '' sphere 0 1 := by
  let e := (crofton_ellipse_scale_equiv ha.ne' hb.ne').toHomeomorph
  have hFront : e '' frontier (closedBall (0 : Plane) 1) = frontier (crofton_elliptic_disk a b) :=
    e.image_frontier _
  rw [frontier_closedBall _ one_ne_zero] at hFront
  exact hFront.symm

/-- The actual ellipse boundary is traversed by one half-open turn, with no endpoint duplication.

Math Workspace anchor: h-1fdb7599aab5112d
-/
theorem crofton_elliptic_frontier_parametrized {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    frontier (crofton_elliptic_disk a b) = crofton_ellipse_param a b '' Ico (0 : ℝ) (2 * π) := by
  have hSphere : unit_circle_parametrization '' Icc (0 : ℝ) (2 * π) = sphere (0 : Plane) 1 := by
    rw [unit_circle_one_turn_image]
    ext w
    simp
  have hStart : unit_circle_parametrization (2 * π) = unit_circle_parametrization 0 := by
    simpa only [zero_add] using unitCircle_add_two_pi 0
  have hImage :
      unit_circle_parametrization '' Icc (0 : ℝ) (2 * π) =
        unit_circle_parametrization '' Ico (0 : ℝ) (2 * π) := by
    apply subset_antisymm _ (image_mono Ico_subset_Icc_self)
    rintro _ ⟨s, hs, rfl⟩
    rcases hs.2.lt_or_eq with hs' | hs'
    · exact ⟨s, ⟨hs.1, hs'⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, by positivity⟩, by rw [hs', hStart]⟩
  rw [crofton_elliptic_frontier_eq_sphere_image ha hb, ← hSphere, hImage, image_image]
  rfl

theorem crofton_ellipse_param_injOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    InjOn (crofton_ellipse_param a b) (Ico (0 : ℝ) (2 * π)) := by
  intro s hs t ht h
  exact unit_circle_one_turn_injOn hs ht (crofton_ellipse_scale_injective ha.ne' hb.ne' h)

/-- The amplitude of the actual projection of the ellipse. -/
noncomputable def crofton_elliptic_amplitude (a b θ : ℝ) : ℝ :=
  Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2)

private theorem crofton_elliptic_amplitude_eq_norm (a b θ : ℝ) :
    ‖crofton_ellipse_scale a b (crofton_normal θ)‖ = crofton_elliptic_amplitude a b θ := by
  have hSq := EuclideanSpace.real_norm_sq_eq (crofton_ellipse_scale a b (crofton_normal θ))
  rw [Fin.sum_univ_two, crofton_ellipse_scale_apply, crofton_normal_zero_coordinate,
    crofton_normal_one_coordinate] at hSq
  change ‖(toLp 2 ![a * Real.cos θ, b * Real.sin θ] : Plane)‖ ^ 2 =
    (a * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 at hSq
  rw [crofton_elliptic_amplitude, crofton_ellipse_scale_apply, crofton_normal_zero_coordinate,
    crofton_normal_one_coordinate, ← Real.sqrt_sq (norm_nonneg (toLp 2 ![a * Real.cos θ, b * Real.sin θ] : Plane)), hSq]
  congr 1
  ring

private theorem crofton_elliptic_projection_scale (a b θ : ℝ) (x : Plane) :
    crofton_projection (crofton_normal θ) (crofton_ellipse_scale a b x) =
      crofton_projection (crofton_ellipse_scale a b (crofton_normal θ)) x := by
  simp only [crofton_projection_coordinates, crofton_ellipse_scale_apply,
    crofton_normal_zero_coordinate, crofton_normal_one_coordinate]
  change Real.cos θ * (a * x 0) + Real.sin θ * (b * x 1) =
    (a * Real.cos θ) * x 0 + (b * Real.sin θ) * x 1
  ring

/-- The two signed amplitudes are actual support extrema, achieved on the ellipse boundary.

Math Workspace anchor: h-1fdb7599aab5112d
-/
theorem crofton_elliptic_support_extrema {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    let K := crofton_elliptic_disk a b
    let coord := crofton_projection (crofton_normal θ)
    let A := crofton_elliptic_amplitude a b θ
    IsLeast (coord '' K) (-A) ∧ IsGreatest (coord '' K) A ∧
      -A ∈ coord '' frontier K ∧ A ∈ coord '' frontier K := by
  let w := crofton_ellipse_scale a b (crofton_normal θ)
  have hW : ‖w‖ ≠ 0 := by
    intro h
    have hZero : w = crofton_ellipse_scale a b 0 := by
      rw [map_zero]
      exact norm_eq_zero.mp h
    have hz := crofton_ellipse_scale_injective ha.ne' hb.ne' hZero
    have hNormal : ‖crofton_normal θ‖ = 0 := by simpa only [norm_zero] using congrArg norm hz
    change ‖planeUnitDirection θ‖ = 0 at hNormal
    rw [norm_planeUnitDirection] at hNormal
    exact one_ne_zero hNormal
  let y := ‖w‖⁻¹ • w
  have hy : ‖y‖ = 1 := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)), inv_mul_cancel₀ hW]
  have hYpos : crofton_projection w y = ‖w‖ := by
    dsimp only [y]
    rw [crofton_projection, real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two,
      ← mul_assoc, inv_mul_cancel₀ hW, one_mul]
  have hYneg : crofton_projection w (-y) = -‖w‖ := by
    simp only [crofton_projection, inner_neg_right] at hYpos ⊢
    rw [hYpos]
  have hBound {x : Plane} (hx : x ∈ closedBall 0 1) : |crofton_projection w x| ≤ ‖w‖ := by
    have hNorm : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
    exact (abs_real_inner_le_norm w x).trans (by simpa using mul_le_mul_of_nonneg_left hNorm (norm_nonneg w))
  have hbpos :
      ‖w‖ ∈ crofton_projection (crofton_normal θ) '' frontier (crofton_elliptic_disk a b) := by
    refine ⟨crofton_ellipse_scale a b y, ?_, ?_⟩
    · rw [crofton_elliptic_frontier_eq_sphere_image ha hb]
      exact ⟨y, by simpa [mem_sphere, dist_zero_right] using hy, rfl⟩
    · rw [crofton_elliptic_projection_scale]
      exact hYpos
  have hbneg :
      -‖w‖ ∈ crofton_projection (crofton_normal θ) '' frontier (crofton_elliptic_disk a b) := by
    refine ⟨crofton_ellipse_scale a b (-y), ?_, ?_⟩
    · rw [crofton_elliptic_frontier_eq_sphere_image ha hb]
      exact ⟨-y, by simpa [mem_sphere, dist_zero_right] using hy, rfl⟩
    · rw [crofton_elliptic_projection_scale]
      exact hYneg
  have hSubset : frontier (crofton_elliptic_disk a b) ⊆ crofton_elliptic_disk a b := by
    have h : frontier (crofton_elliptic_disk a b) ⊆ closure (crofton_elliptic_disk a b) :=
      frontier_subset_closure
    rwa [(crofton_elliptic_disk_isCompact a b).isClosed.closure_eq] at h
  have hUpper : IsGreatest (crofton_projection (crofton_normal θ) '' crofton_elliptic_disk a b) ‖w‖ := by
    refine ⟨image_mono hSubset hbpos, ?_⟩
    rintro p ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    rw [crofton_elliptic_projection_scale]
    exact (abs_le.mp (hBound hx)).2
  have hLower : IsLeast (crofton_projection (crofton_normal θ) '' crofton_elliptic_disk a b) (-‖w‖) := by
    refine ⟨image_mono hSubset hbneg, ?_⟩
    rintro p ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    rw [crofton_elliptic_projection_scale]
    exact (abs_le.mp (hBound hx)).1
  have hAmp : ‖w‖ = crofton_elliptic_amplitude a b θ := crofton_elliptic_amplitude_eq_norm a b θ
  dsimp only
  rw [← hAmp]
  exact ⟨hLower, hUpper, hbneg, hbpos⟩

/-- The difference between the largest and smallest actual projected values is twice the amplitude.

Math Workspace anchor: h-1fdb7599aab5112d
-/
theorem crofton_elliptic_support_width {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (θ : ℝ) :
    let S := crofton_projection (crofton_normal θ) '' crofton_elliptic_disk a b
    sSup S - sInf S = 2 * crofton_elliptic_amplitude a b θ := by
  obtain ⟨hLower, hUpper, _, _⟩ := crofton_elliptic_support_extrema ha hb θ
  dsimp only
  rw [hUpper.csSup_eq, hLower.csInf_eq]
  ring

end MathLibrary.GeometricMeasureTheory
