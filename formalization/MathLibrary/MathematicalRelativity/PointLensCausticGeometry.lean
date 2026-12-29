import MathLibrary.MathematicalRelativity.PointLensCausticScaling
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The simple closed caustic of the subcritical sheared point lens. -/

open Filter Set Topology
open scoped Topology

namespace MathLibrary.MathematicalRelativity

/-- The source image of the actual singular-Jacobian locus of the punctured screen.
Math Workspace anchor: h-27e62383e83268ac -/
noncomputable def pointLensCausticSet (γ : ℝ) : Set ThinLensScreen :=
  pointLensShearMap γ '' {x : ThinLensScreen | x ≠ 0 ∧ (pointLensShearJacobian γ x).det = 0}

private noncomputable def circle_caustic_s (γ : ℝ) (z : Circle) : ℝ :=
  γ * ((z : ℂ).re ^ 2 - (z : ℂ).im ^ 2) +
    Real.sqrt (1 - γ ^ 2 * (2 * (z : ℂ).re * (z : ℂ).im) ^ 2)

/-- The actual caustic parameterized by the unit circle rather than by a choice of angle.
Math Workspace anchor: h-27e62383e83268ac -/
noncomputable def pointLensCausticCircle (γ : ℝ) (z : Circle) : ThinLensScreen :=
  let s := circle_caustic_s γ z
  pointLensPlane (-(4 * γ * Real.sqrt s * (z : ℂ).re ^ 3 / (s + (1 + γ))))
    (4 * γ * Real.sqrt s * (z : ℂ).im ^ 3 / (s + (1 - γ)))

private theorem circle_exp_coordinates (φ : ℝ) :
    (Circle.exp φ : ℂ).re = Real.cos φ ∧ (Circle.exp φ : ℂ).im = Real.sin φ := by
  constructor <;> simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private theorem circle_caustic_s_exp (γ φ : ℝ) :
    circle_caustic_s γ (Circle.exp φ) = pointLensCriticalS γ φ := by
  obtain ⟨hC, hS⟩ := circle_exp_coordinates φ
  rw [circle_caustic_s, hC, hS, pointLensCriticalS, Real.sin_two_mul]
  rw [show Real.cos (2 * φ) = Real.cos φ ^ 2 - Real.sin φ ^ 2 by
    rw [show 2 * φ = φ + φ by ring, Real.cos_add]; ring]
  congr 2
  ring

/-- The circle and angular descriptions parameterize the same actual source point.
Math Workspace anchor: h-27e62383e83268ac -/
theorem point_lens_caustic_circle_exp {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (φ : ℝ) :
    pointLensCausticCircle γ (Circle.exp φ) = pointLensCausticPoint γ φ := by
  rw [pointLensCausticCircle, circle_caustic_s_exp, (circle_exp_coordinates φ).1,
    (circle_exp_coordinates φ).2, point_lens_caustic_coordinates hγ hγ₁ φ]

private theorem horizontal_square_strictMono {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    StrictMonoOn (fun u : ℝ => (u - (1 - γ)) ^ 3 * (u + (1 + γ)) / (4 * γ * u ^ 2))
      (Icc (1 - γ) (1 + γ)) := by
  let a := 1 - γ
  let b := 1 + γ
  have ha : 0 < a := sub_pos.mpr hγ₁
  have hb : 0 < b := by dsimp [b]; positivity
  change StrictMonoOn (fun u : ℝ => (u - a) ^ 3 * (u + b) / (4 * γ * u ^ 2)) (Icc a b)
  intro s hs t ht hst
  have hs₀ : 0 < s := ha.trans_le hs.1
  have ht₀ : 0 < t := hs₀.trans hst
  have hRatio := div_le_div_of_nonneg_left ha.le hs₀ hst.le
  have hOne : a / s ≤ 1 := (div_le_one hs₀).mpr hs.1
  have hOne' : a / t < 1 := (div_lt_one ht₀).mpr (hs.1.trans_lt hst)
  have hSq := (sq_le_sq₀ (sub_nonneg.mpr hOne) (sub_pos.mpr hOne').le).mpr (sub_le_sub_left hRatio 1)
  have hSB : s + b ≤ t + b := by linarith
  have hProduct := mul_le_mul hSq hSB (by positivity : 0 ≤ s + b) (sq_nonneg _)
  have hFactor {u : ℝ} (hu : 0 < u) :
      (u - a) ^ 3 * (u + b) / (4 * γ * u ^ 2) = ((u - a) * ((1 - a / u) ^ 2 * (u + b))) / (4 * γ) := by
    field_simp [hγ.ne', hu.ne']
  dsimp only
  rw [hFactor hs₀, hFactor ht₀]
  apply div_lt_div_of_pos_right _ (by positivity)
  have hp : 0 < (1 - a / t) ^ 2 * (t + b) := mul_pos (sq_pos_of_pos (sub_pos.mpr hOne')) (by positivity)
  exact (mul_le_mul_of_nonneg_left hProduct (sub_nonneg.mpr hs.1)).trans_lt
    (mul_lt_mul_of_pos_right (sub_lt_sub_right hst a) hp)

private theorem vertical_square_strictAnti {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    StrictAntiOn (fun u : ℝ => ((1 + γ) - u) ^ 3 * (u + (1 - γ)) / (4 * γ * u ^ 2))
      (Icc (1 - γ) (1 + γ)) := by
  let a := 1 - γ
  let b := 1 + γ
  have ha : 0 < a := sub_pos.mpr hγ₁
  change StrictAntiOn (fun u : ℝ => (b - u) ^ 3 * (u + a) / (4 * γ * u ^ 2)) (Icc a b)
  intro s hs t ht hst
  have hs₀ : 0 < s := ha.trans_le hs.1
  have ht₀ : 0 < t := hs₀.trans hst
  have hInv := inv_anti₀ hs₀ hst.le
  have hInv₂ := (sq_le_sq₀ (inv_nonneg.mpr ht₀.le) (inv_nonneg.mpr hs₀.le)).mpr hInv
  have hRatio := add_le_add hInv (mul_le_mul_of_nonneg_left hInv₂ ha.le)
  have hFactor {u : ℝ} (hu : 0 < u) :
      (b - u) ^ 3 * (u + a) / (4 * γ * u ^ 2) = (b - u) ^ 3 * (u⁻¹ + a * u⁻¹ ^ 2) / (4 * γ) := by
    field_simp [hγ.ne', hu.ne']
  dsimp only
  rw [hFactor ht₀, hFactor hs₀]
  apply div_lt_div_of_pos_right _ (by positivity)
  have hPow : (b - t) ^ 3 < (b - s) ^ 3 :=
    (Odd.strictMono_pow (by decide : Odd 3)) (sub_lt_sub_left hst b)
  exact (mul_le_mul_of_nonneg_left hRatio (pow_nonneg (sub_nonneg.mpr ht.2) _)).trans_lt
    (mul_lt_mul_of_pos_right hPow (by positivity))

/-- Two angular parameters with the same actual caustic point have the same unit direction.
Math Workspace anchor: h-27e62383e83268ac -/
theorem point_lens_caustic_same_direction {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) {φ ψ : ℝ}
    (h : pointLensCausticPoint γ φ = pointLensCausticPoint γ ψ) :
    Real.cos φ = Real.cos ψ ∧ Real.sin φ = Real.sin ψ := by
  have hSq : (pointLensCausticPoint γ φ 0) ^ 2 = (pointLensCausticPoint γ ψ 0) ^ 2 :=
    congrArg (fun v : ThinLensScreen => (v 0) ^ 2) h
  rw [(point_lens_caustic_squared_coordinates hγ hγ₁ φ).1,
    (point_lens_caustic_squared_coordinates hγ hγ₁ ψ).1] at hSq
  have hS := (horizontal_square_strictMono hγ hγ₁).injOn
    (point_lens_caustic_s_bounds hγ hγ₁ φ) (point_lens_caustic_s_bounds hγ hγ₁ ψ) hSq
  let s := pointLensCriticalS γ ψ
  have hs : 0 < s := (point_lens_critical_s_roots hγ hγ₁ ψ).1
  have hA : 0 < s + (1 - γ) := add_pos hs (sub_pos.mpr hγ₁)
  have hB : 0 < s + (1 + γ) := by positivity
  have hCoeff : 4 * γ * Real.sqrt s ≠ 0 := by positivity
  have pow_inj : Function.Injective (fun x : ℝ => x ^ 3) :=
    (Odd.strictMono_pow (by decide : Odd 3)).injective
  rw [point_lens_caustic_coordinates hγ hγ₁ φ, point_lens_caustic_coordinates hγ hγ₁ ψ, hS] at h
  constructor
  · have h₀ := congrArg (fun v : ThinLensScreen => v 0) h
    apply pow_inj (mul_left_cancel₀ hCoeff ((div_left_inj' hB.ne').mp ?_))
    exact neg_injective h₀
  · have h₁ := congrArg (fun v : ThinLensScreen => v 1) h
    exact pow_inj (mul_left_cancel₀ hCoeff ((div_left_inj' hA.ne').mp h₁))

private theorem continuous_plane {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => pointLensPlane (f x) (g x)) := by
  have h : Continuous (fun x => ![f x, g x]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h

/-- The caustic's circle parameter is continuous at every point, including its four axis ends.
Math Workspace anchor: h-27e62383e83268ac -/
theorem point_lens_caustic_circle_continuous {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    Continuous (pointLensCausticCircle γ) := by
  have hRe : Continuous (fun z : Circle => (z : ℂ).re) := Complex.continuous_re.comp continuous_subtype_val
  have hIm : Continuous (fun z : Circle => (z : ℂ).im) := Complex.continuous_im.comp continuous_subtype_val
  have hS : Continuous (circle_caustic_s γ) := by unfold circle_caustic_s; fun_prop
  have hs (z : Circle) : 0 < circle_caustic_s γ z := by
    rw [← Circle.exp_arg z, circle_caustic_s_exp]
    exact (point_lens_critical_s_roots hγ hγ₁ _).1
  have hA (z : Circle) : circle_caustic_s γ z + (1 - γ) ≠ 0 :=
    (add_pos (hs z) (sub_pos.mpr hγ₁)).ne'
  have hB (z : Circle) : circle_caustic_s γ z + (1 + γ) ≠ 0 :=
    (add_pos (hs z) (by positivity)).ne'
  unfold pointLensCausticCircle
  apply continuous_plane
  · exact ((((hS.sqrt.const_mul (4 * γ)).mul (hRe.pow 3)).div (hS.add_const (1 + γ)) hB).neg)
  · exact ((hS.sqrt.const_mul (4 * γ)).mul (hIm.pow 3)).div (hS.add_const (1 - γ)) hA

private theorem circle_caustic_injective {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    Function.Injective (pointLensCausticCircle γ) := by
  intro z w h
  rw [← Circle.exp_arg z, ← Circle.exp_arg w, point_lens_caustic_circle_exp hγ hγ₁,
    point_lens_caustic_circle_exp hγ hγ₁] at h
  obtain ⟨hRe, hIm⟩ := point_lens_caustic_same_direction hγ hγ₁ h
  apply Circle.ext
  apply Complex.ext
  · simpa only [Circle.exp_arg] using ((circle_exp_coordinates (Complex.arg (z : ℂ))).1.trans
      (hRe.trans (circle_exp_coordinates (Complex.arg (w : ℂ))).1.symm))
  · simpa only [Circle.exp_arg] using ((circle_exp_coordinates (Complex.arg (z : ℂ))).2.trans
      (hIm.trans (circle_exp_coordinates (Complex.arg (w : ℂ))).2.symm))

/-- Each nonzero image-screen point has a positive radius and an actual polar direction.
Math Workspace anchor: h-27e62383e83268ac -/
theorem point_lens_screen_polar {x : ThinLensScreen} (hx : x ≠ 0) :
    ∃ φ : ℝ, x = ‖x‖ • pointLensDirection φ := by
  let e : ThinLensScreen := ‖x‖⁻¹ • x
  have he : ‖e‖ = 1 := by
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hComplex : ‖Complex.mk (e 0) (e 1)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change e 0 * e 0 + e 1 * e 1 = _
    have h := point_lens_plane_norm_sq e
    rw [he, one_pow] at h
    simpa only [pow_two, one_mul] using h.symm
  let z : Circle := ⟨Complex.mk (e 0) (e 1), mem_sphere_zero_iff_norm.mpr hComplex⟩
  let φ := Complex.arg (z : ℂ)
  have hExp : Circle.exp φ = z := Circle.exp_arg z
  obtain ⟨hC, hS⟩ := circle_exp_coordinates φ
  rw [hExp] at hC hS
  have heAngle : pointLensDirection φ = e := by
    ext i
    fin_cases i
    · change Real.cos φ = e 0
      exact hC.symm
    · change Real.sin φ = e 1
      exact hS.symm
  refine ⟨φ, ?_⟩
  rw [heAngle]
  change x = ‖x‖ • (‖x‖⁻¹ • x)
  rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]

/-- The continuous circle parameter is an embedding whose image is the actual caustic.
Math Workspace anchor: h-27e62383e83268ac -/
theorem point_lens_caustic_simple_closed {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    IsClosedEmbedding (pointLensCausticCircle γ) ∧ range (pointLensCausticCircle γ) = pointLensCausticSet γ := by
  refine ⟨(point_lens_caustic_circle_continuous hγ hγ₁).isClosedEmbedding (circle_caustic_injective hγ hγ₁), ?_⟩
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    let φ := Complex.arg (z : ℂ)
    have hr := point_lens_critical_radius_pos hγ hγ₁ φ
    have hDet := (point_lens_critical_radius_iff hγ hγ₁ hr φ).mpr rfl
    have hNorm : ‖pointLensCriticalPoint γ φ‖ = pointLensCriticalRadius γ φ := by
      rw [pointLensCriticalPoint, norm_smul, Real.norm_of_nonneg hr.le, point_lens_direction_norm, mul_one]
    have hn : pointLensCriticalPoint γ φ ≠ 0 := norm_ne_zero_iff.mp (hNorm.trans_ne hr.ne')
    refine ⟨pointLensCriticalPoint γ φ, ⟨hn, hDet⟩, ?_⟩
    change pointLensCausticPoint γ φ = _
    rw [← point_lens_caustic_circle_exp hγ hγ₁ φ, Circle.exp_arg]
  · rintro ⟨x, ⟨hx, hDet⟩, rfl⟩
    obtain ⟨φ, hPolar⟩ := point_lens_screen_polar hx
    have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hDet' : (pointLensShearJacobian γ (‖x‖ • pointLensDirection φ)).det = 0 := by
      conv_lhs => rw [← hPolar]
      exact hDet
    have hEq := (point_lens_critical_radius_iff hγ hγ₁ hr φ).mp hDet'
    refine ⟨Circle.exp φ, ?_⟩
    rw [point_lens_caustic_circle_exp hγ hγ₁ φ]
    unfold pointLensCausticPoint pointLensCriticalPoint
    rw [← hEq, ← hPolar]

private theorem critical_s_relation {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (φ : ℝ) :
    let s := pointLensCriticalS γ φ
    s - (1 - γ) * (1 + γ) * s⁻¹ = 2 * γ * Real.cos (2 * φ) := by
  let s := pointLensCriticalS γ φ
  have hs : 0 < s := (point_lens_critical_s_roots hγ hγ₁ φ).1
  obtain ⟨hC, hS⟩ := point_lens_caustic_radius_equations hγ hγ₁ φ
  have hAngle : Real.cos (2 * φ) = (Real.cos φ) ^ 2 - (Real.sin φ) ^ 2 := by
    rw [show 2 * φ = φ + φ by ring, Real.cos_add]; ring
  change s - (1 - γ) * (1 + γ) * s⁻¹ = 2 * γ * Real.cos (2 * φ)
  rw [hAngle]
  field_simp [hs.ne']
  linear_combination hC / 2 - hS / 2

/-- Across the open first-quadrant arc, the source point is in quadrant two and the two
absolute source coordinates change strictly in opposite directions.
Math Workspace anchor: h-27e62383e83268ac -/
theorem point_lens_caustic_open_arc_monotone {γ φ ψ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hφ : φ ∈ Ioo 0 (Real.pi / 2)) (hψ : ψ ∈ Ioo 0 (Real.pi / 2)) (hφψ : φ < ψ) :
    pointLensCausticPoint γ φ 0 < 0 ∧ 0 < pointLensCausticPoint γ φ 1 ∧
      |pointLensCausticPoint γ ψ 0| < |pointLensCausticPoint γ φ 0| ∧
      |pointLensCausticPoint γ φ 1| < |pointLensCausticPoint γ ψ 1| := by
  have hCos : Real.cos (2 * ψ) < Real.cos (2 * φ) := Real.strictAntiOn_cos
    ⟨by linarith only [hφ.1], by linarith only [hφ.2]⟩
    ⟨by linarith only [hψ.1], by linarith only [hψ.2]⟩ (by linarith)
  let s := pointLensCriticalS γ φ
  let t := pointLensCriticalS γ ψ
  have hs : 0 < s := (point_lens_critical_s_roots hγ hγ₁ φ).1
  have ht : 0 < t := (point_lens_critical_s_roots hγ hγ₁ ψ).1
  have hST : t < s := by
    by_contra! hOrder
    have hInv := inv_anti₀ hs hOrder
    have hProd := mul_le_mul_of_nonneg_left hInv ((mul_pos (sub_pos.mpr hγ₁) (by positivity : 0 < 1 + γ)).le)
    have hAngle := mul_pos hγ (sub_pos.mpr hCos)
    have hS := critical_s_relation hγ hγ₁ φ
    have hT := critical_s_relation hγ hγ₁ ψ
    dsimp [s, t] at hProd hOrder
    linarith only [hS, hT, hOrder, hProd, hAngle]
  have hC₀ : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith only [hφ.1, Real.pi_pos], hφ.2⟩
  have hS₀ : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith only [hφ.2, Real.pi_pos])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [point_lens_caustic_coordinates hγ hγ₁, (point_lens_plane_coordinates _ _).1]
    exact neg_lt_zero.mpr (by have := hs; positivity)
  · rw [point_lens_caustic_coordinates hγ hγ₁, (point_lens_plane_coordinates _ _).2]
    exact div_pos (by have := hs; positivity) (add_pos hs (sub_pos.mpr hγ₁))
  · apply (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, sq_abs, (point_lens_caustic_squared_coordinates hγ hγ₁ ψ).1,
      (point_lens_caustic_squared_coordinates hγ hγ₁ φ).1]
    exact horizontal_square_strictMono hγ hγ₁ (point_lens_caustic_s_bounds hγ hγ₁ ψ)
      (point_lens_caustic_s_bounds hγ hγ₁ φ) hST
  · apply (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
    rw [sq_abs, sq_abs, (point_lens_caustic_squared_coordinates hγ hγ₁ ψ).2,
      (point_lens_caustic_squared_coordinates hγ hγ₁ φ).2]
    exact vertical_square_strictAnti hγ hγ₁ (point_lens_caustic_s_bounds hγ hγ₁ ψ)
      (point_lens_caustic_s_bounds hγ hγ₁ φ) hST

private theorem caustic_s_contDiff {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    ContDiff ℝ ⊤ (pointLensCriticalS γ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro φ
  have hDisc : 0 < 1 - γ ^ 2 * Real.sin (2 * φ) ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hγ₁) (show 0 < 1 + γ by positivity),
      mul_nonneg (sq_nonneg γ) (sq_nonneg (Real.cos (2 * φ))),
      congrArg (fun t => γ ^ 2 * t) (Real.sin_sq_add_cos_sq (2 * φ))]
  have hInner : ContDiffAt ℝ ⊤ (fun t : ℝ => 1 - γ ^ 2 * Real.sin (2 * t) ^ 2) φ := by fun_prop
  have hCos : ContDiffAt ℝ ⊤ (fun t : ℝ => γ * Real.cos (2 * t)) φ := by fun_prop
  exact hCos.add ((Real.contDiffAt_sqrt hDisc.ne').comp φ hInner)

/-- Both angular-coordinate functions are smooth, including at the four axis parameters.
Math Workspace anchor: h-27e62383e83268ac -/
theorem point_lens_caustic_coordinate_smooth {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (i : Fin 2) :
    ContDiff ℝ ⊤ (fun φ => pointLensCausticPoint γ φ i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro φ
  have hS : ContDiffAt ℝ ⊤ (pointLensCriticalS γ) φ := (caustic_s_contDiff hγ hγ₁).contDiffAt
  have hp := (point_lens_critical_s_roots hγ hγ₁ φ).1
  have hRoot := (Real.contDiffAt_sqrt hp.ne').comp φ hS
  have hC : ContDiffAt ℝ ⊤ (fun t => (Real.cos t) ^ 3) φ := by fun_prop
  have hSin : ContDiffAt ℝ ⊤ (fun t => (Real.sin t) ^ 3) φ := by fun_prop
  have hDenB : pointLensCriticalS γ φ + (1 + γ) ≠ 0 := (add_pos hp (by positivity)).ne'
  have hDenA : pointLensCriticalS γ φ + (1 - γ) ≠ 0 := (add_pos hp (sub_pos.mpr hγ₁)).ne'
  fin_cases i
  · have hEq : (fun t => pointLensCausticPoint γ t 0) =
        fun t => -(4 * γ * Real.sqrt (pointLensCriticalS γ t) * (Real.cos t) ^ 3 /
          (pointLensCriticalS γ t + (1 + γ))) := by
      funext t
      rw [point_lens_caustic_coordinates hγ hγ₁ t, (point_lens_plane_coordinates _ _).1]
    change ContDiffAt ℝ ⊤ (fun t => pointLensCausticPoint γ t 0) φ
    rw [hEq]
    exact (((contDiffAt_const.mul hRoot).mul hC).div (hS.add contDiffAt_const) hDenB).neg
  · have hEq : (fun t => pointLensCausticPoint γ t 1) =
        fun t => 4 * γ * Real.sqrt (pointLensCriticalS γ t) * (Real.sin t) ^ 3 /
          (pointLensCriticalS γ t + (1 - γ)) := by
      funext t
      rw [point_lens_caustic_coordinates hγ hγ₁ t, (point_lens_plane_coordinates _ _).2]
    change ContDiffAt ℝ ⊤ (fun t => pointLensCausticPoint γ t 1) φ
    rw [hEq]
    exact ((contDiffAt_const.mul hRoot).mul hSin).div (hS.add contDiffAt_const) hDenA

/-- Reflections of the image-angle parameter give the horizontal and vertical source reflections.
Math Workspace anchor: h-27e62383e83268ac -/
theorem point_lens_caustic_axis_reflections {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (φ : ℝ) :
    pointLensCausticPoint γ (-φ) = pointLensPlane (pointLensCausticPoint γ φ 0) (-pointLensCausticPoint γ φ 1) ∧
      pointLensCausticPoint γ (Real.pi - φ) = pointLensPlane (-pointLensCausticPoint γ φ 0) (pointLensCausticPoint γ φ 1) := by
  have hNeg : pointLensCriticalS γ (-φ) = pointLensCriticalS γ φ := by
    rw [pointLensCriticalS, pointLensCriticalS, show 2 * (-φ) = -(2 * φ) by ring,
      Real.cos_neg, Real.sin_neg, neg_sq]
  have hPi : pointLensCriticalS γ (Real.pi - φ) = pointLensCriticalS γ φ := by
    rw [pointLensCriticalS, pointLensCriticalS, show 2 * (Real.pi - φ) = -(2 * φ) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_neg, Real.sin_neg, neg_sq]
  constructor
  · rw [point_lens_caustic_coordinates hγ hγ₁ (-φ), point_lens_caustic_coordinates hγ hγ₁ φ, hNeg,
      Real.cos_neg, Real.sin_neg, (point_lens_plane_coordinates _ _).1, (point_lens_plane_coordinates _ _).2]
    congr 1
    ring
  · rw [point_lens_caustic_coordinates hγ hγ₁ (Real.pi - φ), point_lens_caustic_coordinates hγ hγ₁ φ,
      hPi, Real.cos_pi_sub, Real.sin_pi_sub, (point_lens_plane_coordinates _ _).1,
      (point_lens_plane_coordinates _ _).2]
    congr 1
    ring

/-- The two ends of the first-quarter image parameter have the precise source intercepts in the book.
Math Workspace anchor: h-27e62383e83268ac -/
theorem point_lens_caustic_quarter_endpoints {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    pointLensCausticPoint γ 0 = pointLensPlane (-(2 * γ / Real.sqrt (1 + γ))) 0 ∧
      pointLensCausticPoint γ (Real.pi / 2) = pointLensPlane 0 (2 * γ / Real.sqrt (1 - γ)) := by
  have hZ : pointLensCriticalS γ 0 = 1 + γ := by simp [pointLensCriticalS, add_comm]
  have hPi : pointLensCriticalS γ (Real.pi / 2) = 1 - γ := by
    rw [pointLensCriticalS, show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi, Real.sin_pi]
    simp [sub_eq_add_neg, add_comm]
  constructor
  · rw [point_lens_caustic_coordinates hγ hγ₁, hZ, Real.cos_zero, Real.sin_zero]
    simp only [one_pow, mul_one, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_div]
    congr 1
    have hb : 0 < 1 + γ := by positivity
    field_simp [(Real.sqrt_pos.mpr hb).ne', hb.ne']
    rw [Real.sq_sqrt hb.le]
    ring
  · rw [point_lens_caustic_coordinates hγ hγ₁, hPi, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp only [one_pow, mul_one, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_div, neg_zero]
    congr 1
    have ha := sub_pos.mpr hγ₁
    field_simp [(Real.sqrt_pos.mpr ha).ne', ha.ne']
    rw [Real.sq_sqrt ha.le]
    ring

private theorem critical_s_deriv_ne {γ φ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hCos : Real.cos φ ≠ 0) (hSin : Real.sin φ ≠ 0) : deriv (pointLensCriticalS γ) φ ≠ 0 := by
  have hs := (point_lens_critical_s_roots hγ hγ₁ φ).1
  have hD := ((caustic_s_contDiff hγ hγ₁).differentiable (by simp) φ).hasDerivAt
  have hInv := (hasDerivAt_inv hs.ne').comp φ hD
  have hL := hD.sub (hInv.const_mul ((1 - γ) * (1 + γ)))
  have hR := (((Real.hasDerivAt_cos (2 * φ)).comp φ ((hasDerivAt_id φ).const_mul 2)).const_mul (2 * γ))
  have hEq := hL.unique (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall (critical_s_relation hγ hγ₁)))
  intro hZero
  rw [hZero, mul_zero, mul_zero, sub_zero] at hEq
  have hsin2 : Real.sin (2 * φ) ≠ 0 := by
    rw [Real.sin_two_mul]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hSin) hCos
  change 0 = (2 * γ) * (-Real.sin (2 * φ) * (2 * 1)) at hEq
  exact (mul_ne_zero (mul_ne_zero two_ne_zero hγ.ne')
    (mul_ne_zero (neg_ne_zero.mpr hsin2) (by norm_num))) hEq.symm

private theorem horizontal_square_deriv_pos {γ s : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hLower : 1 - γ < s) : ∃ d : ℝ, 0 < d ∧ HasDerivAt
      (fun u => (u - (1 - γ)) ^ 3 * (u + (1 + γ)) / (4 * γ * u ^ 2)) d s := by
  let a := 1 - γ
  let b := 1 + γ
  have ha : 0 < a := sub_pos.mpr hγ₁
  have hb : 0 < b := by dsimp [b]; positivity
  have hs := ha.trans hLower
  have hOffset := (hasDerivAt_id s).sub_const a
  have hRatio := ((hasDerivAt_inv hs.ne').const_mul a).const_sub 1
  have hOther := (hasDerivAt_id s).add_const b
  have hProd := (hOffset.mul ((hRatio.pow 2).mul hOther)).div_const (4 * γ)
  have hEq : (fun u : ℝ => (u - a) ^ 3 * (u + b) / (4 * γ * u ^ 2)) =ᶠ[𝓝 s]
      fun u => (u - a) * ((1 - a * u⁻¹) ^ 2 * (u + b)) / (4 * γ) := by
    filter_upwards [eventually_gt_nhds hs] with u hu
    field_simp [hγ.ne', hu.ne']
  refine ⟨_, ?_, hProd.congr_of_eventuallyEq hEq⟩
  have hPos : 0 < 1 - a * s⁻¹ := by
    rw [← div_eq_mul_inv]
    exact sub_pos.mpr ((div_lt_one hs).mpr hLower)
  simp only [id_eq, Nat.cast_ofNat, mul_one, one_mul, mul_neg, neg_neg, Nat.reduceSub, pow_one]
  have hSub : 0 < s - a := sub_pos.mpr hLower
  change 0 < (((1 - a * s⁻¹) ^ 2 * (s + b)) +
    (s - a) * (2 * (1 - a * s⁻¹) * (a * (s ^ 2)⁻¹) * (s + b) + (1 - a * s⁻¹) ^ 2)) / (4 * γ)
  positivity

/-- At every nonaxial parameter the first coordinate has nonzero derivative. Thus the
smooth branches have no singular point between consecutive axis intercepts.
Math Workspace anchor: h-27e62383e83268ac -/
theorem point_lens_caustic_arc_regular {γ φ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hCos : Real.cos φ ≠ 0) (hSin : Real.sin φ ≠ 0) :
    deriv (fun t => pointLensCausticPoint γ t 0) φ ≠ 0 := by
  let s := pointLensCriticalS γ φ
  have hs : 0 < s := (point_lens_critical_s_roots hγ hγ₁ φ).1
  have hR := (point_lens_caustic_radius_equations hγ hγ₁ φ).1
  have hb : 0 < s + (1 + γ) := by positivity
  have hp : 0 < (s - (1 - γ)) * (s + (1 + γ)) := by
    rw [hR]
    exact mul_pos (by positivity) (sq_pos_of_ne_zero hCos)
  have hLower : 1 - γ < s := sub_pos.mp ((mul_pos_iff_of_pos_right hb).mp hp)
  obtain ⟨d, hd, hDeriv⟩ := horizontal_square_deriv_pos hγ hγ₁ hLower
  have hS := ((caustic_s_contDiff hγ hγ₁).differentiable (by simp) φ).hasDerivAt
  have hSq := hDeriv.comp φ hS
  have hSq' := hSq.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun t => (point_lens_caustic_squared_coordinates hγ hγ₁ t).1)
  have hY := ((point_lens_caustic_coordinate_smooth hγ hγ₁ 0).differentiable (by simp) φ).hasDerivAt
  have hEq := (hY.pow 2).unique hSq'
  intro hZero
  rw [hZero, mul_zero] at hEq
  exact (mul_ne_zero hd.ne' (critical_s_deriv_ne hγ hγ₁ hCos hSin)) hEq.symm

end MathLibrary.MathematicalRelativity
