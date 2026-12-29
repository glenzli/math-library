import MathLibrary.MathematicalRelativity.PointLensShearAxialCounts
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The real sheared point lens at its positive source-axis cusp. -/

open Asymptotics Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

/-- pointLensCuspAxisSquare.
Math Workspace anchor: h-c9936255dc926fd4 -/
noncomputable def pointLensCuspAxisSquare (γ d : ℝ) : ℝ :=
  (1 + γ)⁻¹ - ((pointLensShearAxisThreshold γ + d) / (2 * γ)) ^ 2

/-- point lens cusp axis square exact.
Math Workspace anchor: h-c9936255dc926fd4 -/
theorem point_lens_cusp_axis_square_exact {γ : ℝ} (hγ : 0 < γ) (d : ℝ) :
    pointLensCuspAxisSquare γ d =
      -d / (γ * Real.sqrt (1 + γ)) - d ^ 2 / (4 * γ ^ 2) := by
  let R := Real.sqrt (1 + γ)
  have hb : 0 < 1 + γ := by positivity
  have hR : 0 < R := Real.sqrt_pos.mpr hb
  have hRsq : R ^ 2 = 1 + γ := Real.sq_sqrt hb.le
  change (1 + γ)⁻¹ - ((2 * γ / R + d) / (2 * γ)) ^ 2 =
      -d / (γ * R) - d ^ 2 / (4 * γ ^ 2)
  rw [← hRsq]
  field_simp [hγ.ne', hR.ne']
  ring

/-- point lens cusp axis offaxis exact.
Math Workspace anchor: h-c9936255dc926fd4 -/
theorem point_lens_cusp_axis_offaxis_exact {γ d : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hu : 0 < pointLensShearAxisThreshold γ + d) (x : ThinLensScreen) :
    let u := pointLensShearAxisThreshold γ + d
    let w := -(u / (2 * γ))
    let q := Real.sqrt (pointLensCuspAxisSquare γ d)
    (x ∈ pointLensShearPreimage γ {pointLensPlane u 0} ∧ x 1 ≠ 0) ↔
      d < 0 ∧ (x = pointLensPlane w q ∨ x = pointLensPlane w (-q)) := by
  let T := pointLensShearAxisThreshold γ
  let u := T + d
  let w := -(u / (2 * γ))
  let q := Real.sqrt (pointLensCuspAxisSquare γ d)
  have hRewrite : u < T ↔ d < 0 := by
    change T + d < T ↔ d < 0
    constructor <;> intro h <;> linarith
  have hPositive (hd : d < 0) : 0 < q := by
    let R := Real.sqrt (1 + γ)
    have hb : 0 < 1 + γ := by positivity
    have hR : 0 < R := Real.sqrt_pos.mpr hb
    have hS : (R⁻¹) ^ 2 = (1 + γ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hb.le]
    have hRes : u / (2 * γ) < R⁻¹ := by
      apply (div_lt_iff₀ (show 0 < 2 * γ by positivity)).mpr
      have hh := hRewrite.mpr hd
      change u < 2 * γ / R at hh
      simpa only [div_eq_mul_inv, mul_comm (R⁻¹)] using hh
    apply Real.sqrt_pos.mpr
    change 0 < (1 + γ)⁻¹ - (u / (2 * γ)) ^ 2
    rw [sub_pos, ← hS]
    exact (sq_lt_sq₀ (div_nonneg hu.le (by positivity)) (inv_nonneg.mpr hR.le)).mpr hRes
  have hi := point_lens_shear_axial_images hγ hγ₁ hu x
  change (x ∈ pointLensShearPreimage γ {pointLensPlane u 0} ∧ x 1 ≠ 0) ↔ _
  have hIm : x ∈ pointLensShearPreimage γ {pointLensPlane u 0} ↔
      x = pointLensPlane (pointLensShearAxisPlus γ u) 0 ∨
      x = pointLensPlane (pointLensShearAxisMinus γ u) 0 ∨
      (d < 0 ∧ (x = pointLensPlane w q ∨ x = pointLensPlane w (-q))) := by
    have hQ : (1 + γ)⁻¹ - w ^ 2 = pointLensCuspAxisSquare γ d := by simp [w, u, T, pointLensCuspAxisSquare]
    dsimp only at hi
    change (x ∈ pointLensShearPreimage γ {pointLensPlane u 0} ↔
      x = pointLensPlane (pointLensShearAxisPlus γ u) 0 ∨
      x = pointLensPlane (pointLensShearAxisMinus γ u) 0 ∨
      (u < T ∧ (x = pointLensPlane w (Real.sqrt ((1 + γ)⁻¹ - w ^ 2)) ∨
        x = pointLensPlane w (-Real.sqrt ((1 + γ)⁻¹ - w ^ 2))))) at hi
    simpa only [hQ, hRewrite] using hi
  rw [hIm]
  constructor
  · rintro ⟨rfl | rfl | h, hne⟩
    · exact (hne rfl).elim
    · exact (hne rfl).elim
    · exact h
  · rintro ⟨hd, rfl | rfl⟩
    · exact ⟨Or.inr (Or.inr ⟨hd, Or.inl rfl⟩), (hPositive hd).ne'⟩
    · exact ⟨Or.inr (Or.inr ⟨hd, Or.inr rfl⟩), neg_ne_zero.mpr (hPositive hd).ne'⟩

/-- point lens cusp axis offaxis exists.
Math Workspace anchor: h-c9936255dc926fd4 -/
theorem point_lens_cusp_axis_offaxis_exists {γ d : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hu : 0 < pointLensShearAxisThreshold γ + d) :
    (∃ x ∈ pointLensShearPreimage γ {pointLensPlane (pointLensShearAxisThreshold γ + d) 0}, x 1 ≠ 0)
      ↔ d < 0 := by
  constructor
  · rintro ⟨x, hx, h1⟩
    exact ((point_lens_cusp_axis_offaxis_exact hγ hγ₁ hu x).mp ⟨hx, h1⟩).1
  · intro hd
    let x := pointLensPlane (-((pointLensShearAxisThreshold γ + d) / (2 * γ)))
      (Real.sqrt (pointLensCuspAxisSquare γ d))
    exact ⟨x, (point_lens_cusp_axis_offaxis_exact hγ hγ₁ hu x).mpr ⟨hd, Or.inl rfl⟩⟩

/-- point lens cusp axis square remainder.
Math Workspace anchor: h-c9936255dc926fd4 -/
theorem point_lens_cusp_axis_square_remainder {γ : ℝ} (hγ : 0 < γ) :
    (fun d => pointLensCuspAxisSquare γ d + d / (γ * Real.sqrt (1 + γ)))
      =O[𝓝 (0 : ℝ)] (fun d => d ^ 2) := by
  have h := (isBigO_refl (fun d : ℝ => d ^ 2) (𝓝 (0 : ℝ))).const_mul_left (-(4 * γ ^ 2)⁻¹)
  refine h.congr_left fun d => ?_
  rw [point_lens_cusp_axis_square_exact hγ]
  ring

/-- point lens cusp axis square leading scale.
Math Workspace anchor: h-c9936255dc926fd4 -/
theorem point_lens_cusp_axis_square_leading_scale {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun d => pointLensCuspAxisSquare γ d / (-d / (γ * Real.sqrt (1 + γ)))) (𝓝[≠] 0) (𝓝 1) := by
  let R := Real.sqrt (1 + γ)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hC : ContinuousAt (fun d : ℝ => 1 + d * R / (4 * γ)) 0 := by fun_prop
  have hT := hC.tendsto.mono_left (show 𝓝[≠] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hT' : Tendsto (fun d : ℝ => 1 + d * R / (4 * γ)) (𝓝[≠] 0) (𝓝 1) := by simpa using hT
  apply hT'.congr'
  filter_upwards [self_mem_nhdsWithin] with d hd
  change d ≠ 0 at hd
  rw [point_lens_cusp_axis_square_exact hγ]
  change 1 + d * R / (4 * γ) = (-d / (γ * R) - d ^ 2 / (4 * γ ^ 2)) / (-d / (γ * R))
  field_simp [hγ.ne', hR.ne', hd]
  ring

/-- point lens zero shear caustic.
Math Workspace anchor: h-c9936255dc926fd4 -/
theorem point_lens_zero_shear_caustic :
    pointLensCausticSet 0 = ({0} : Set ThinLensScreen) := by
  have hOrigin : pointLensPlane 0 0 = (0 : ThinLensScreen) := by
    ext i
    fin_cases i <;> rfl
  ext y
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨hx, hD⟩, rfl⟩
    have hDet := point_lens_shear_det 0 hx
    have hS : 0 < (‖x‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))
    simp [hD] at hDet
    rw [← inv_pow] at hDet
    have he : ((‖x‖ ^ 2)⁻¹ - 1) * ((‖x‖ ^ 2)⁻¹ + 1) = 0 := by nlinarith
    have hInv : (‖x‖ ^ 2)⁻¹ = 1 := by
      have hh := (mul_eq_zero.mp he).resolve_right (by positivity)
      linarith
    rw [point_lens_shear_map_coordinates 0 hx, hInv]
    simpa using hOrigin
  · rintro rfl
    let x := pointLensPlane 1 0
    have hx : x ≠ 0 := fun h => one_ne_zero (congrArg (fun z : ThinLensScreen => z 0) h)
    have hs : ‖x‖ ^ 2 = 1 := by rw [point_lens_plane_norm_sq]; norm_num [x, point_lens_plane_coordinates]
    refine ⟨x, ⟨hx, ?_⟩, ?_⟩
    · change (pointLensShearJacobian 0 (pointLensPlane 1 0)).det = 0
      rw [point_lens_shear_det_horizontal 0 (one_ne_zero : (1 : ℝ) ≠ 0)]
      norm_num
    · rw [point_lens_shear_map_coordinates 0 hx, hs]
      simpa using hOrigin

/-- point lens cusp longitudinal derivative.
Math Workspace anchor: h-43f12af412bff4d5 -/
theorem point_lens_cusp_longitudinal_derivative {γ : ℝ} (hγ : 0 < γ) :
    let b := 1 + γ
    let x := pointLensPlane (-(Real.sqrt b)⁻¹) 0
    pointLensShearJacobian γ x 0 0 = 2 := by
  let b := 1 + γ
  let R := Real.sqrt b
  let x := pointLensPlane (-R⁻¹) 0
  have hb : 0 < b := by dsimp [b]; positivity
  have hR : 0 < R := Real.sqrt_pos.mpr hb
  have hx : x ≠ 0 := fun h => (neg_ne_zero.mpr (inv_ne_zero hR.ne')) (congrArg (fun z : ThinLensScreen => z 0) h)
  have hs : ‖x‖ ^ 2 = b⁻¹ := by
    rw [point_lens_plane_norm_sq]
    change (-R⁻¹) ^ 2 + (0 : ℝ) ^ 2 = b⁻¹
    rw [neg_sq, inv_pow, Real.sq_sqrt hb.le, zero_pow two_ne_zero, add_zero]
  have hE : (((‖x‖)⁻¹ • x) 0) ^ 2 = 1 := by
    change ((‖x‖)⁻¹ * (-R⁻¹)) ^ 2 = 1
    rw [mul_pow, inv_pow, neg_sq, inv_pow, Real.sq_sqrt hb.le, hs, inv_inv, mul_inv_cancel₀ hb.ne']
  change pointLensShearJacobian γ x 0 0 = _
  rw [point_lens_shear_jacobian_entries γ hx 0 0]
  simp only [if_true, hs, inv_inv]
  linear_combination (2 * b) * hE

private noncomputable def cuspBaseImage (γ : ℝ) : ℝ := -(Real.sqrt (1 + γ))⁻¹

/-- cuspLensRadiusReciprocal.
Math Workspace anchor: h-43f12af412bff4d5 -/
noncomputable def cuspLensRadiusReciprocal (γ : ℝ) (z : ℝ × ℝ) : ℝ :=
  ((cuspBaseImage γ + z.1) ^ 2 + z.2)⁻¹

private theorem cusp_fst_bound :
    (Prod.fst : ℝ × ℝ → ℝ) =O[𝓝 (0 : ℝ × ℝ)] (fun z => ‖z‖) :=
  isBigO_of_le _ fun z => by rw [norm_norm]; exact norm_fst_le z

private theorem cusp_snd_bound :
    (Prod.snd : ℝ × ℝ → ℝ) =O[𝓝 (0 : ℝ × ℝ)] (fun z => ‖z‖) :=
  isBigO_of_le _ fun z => by rw [norm_norm]; exact norm_snd_le z

/-- cusp radial inverse remainder.
Math Workspace anchor: h-43f12af412bff4d5 -/
theorem cusp_radial_inverse_remainder {γ : ℝ} (hγ : 0 < γ) :
    let b := 1 + γ
    let R := Real.sqrt b
    (fun z : ℝ × ℝ => cuspLensRadiusReciprocal γ z - (b + 2 * R ^ 3 * z.1 - b ^ 2 * z.2))
      =O[𝓝 (0 : ℝ × ℝ)] (fun z => ‖z‖ ^ 2) := by
  let b := 1 + γ
  let R := Real.sqrt b
  let r := cuspBaseImage γ
  let δ := fun z : ℝ × ℝ => 2 * r * z.1 + z.1 ^ 2 + z.2
  let D := fun z => 1 + b * δ z
  have hb : 0 < b := by dsimp [b]; positivity
  have hR : 0 < R := Real.sqrt_pos.mpr hb
  have hR2 : R ^ 2 = b := Real.sq_sqrt hb.le
  have hr2 : r ^ 2 = b⁻¹ := by
    change (-R⁻¹) ^ 2 = b⁻¹
    rw [neg_sq, inv_pow, hR2]
  have hR3 : 2 * b ^ 2 * r = -(2 * R ^ 3) := by
    change 2 * b ^ 2 * (-R⁻¹) = -(2 * R ^ 3)
    rw [← hR2]
    field_simp [hR.ne']
  have hδDiff : Differentiable ℝ δ := by unfold δ; fun_prop
  have hδO : δ =O[𝓝 (0 : ℝ × ℝ)] (fun z => ‖z‖) := by
    have h := (hδDiff 0).hasFDerivAt.isBigO_sub
    have hh : δ =O[𝓝 (0 : ℝ × ℝ)] id := by simpa [δ] using h
    exact hh.norm_right
  have hDC : ContinuousAt D 0 := by unfold D δ; fun_prop
  have hD0 : D 0 ≠ 0 := by simp [D, δ]
  have hK := (hDC.inv₀ hD0).tendsto.isBigO_one ℝ
  have hQ := ((hδO.pow 2).const_mul_left (b ^ 3)).mul hK
  have hQ' : (fun z => b ^ 3 * δ z ^ 2 * (D z)⁻¹) =O[𝓝 (0 : ℝ × ℝ)] (fun z => ‖z‖ ^ 2) :=
    hQ.congr_right fun z => mul_one _
  have hX := (cusp_fst_bound.pow 2).const_mul_left (b ^ 2)
  refine (hQ'.sub hX).congr' ?_ EventuallyEq.rfl
  filter_upwards [hDC.eventually_ne hD0] with z hz
  change b ^ 3 * δ z ^ 2 * (D z)⁻¹ - b ^ 2 * z.1 ^ 2 =
    cuspLensRadiusReciprocal γ z - (b + 2 * R ^ 3 * z.1 - b ^ 2 * z.2)
  have he : (r + z.1) ^ 2 + z.2 = b⁻¹ + δ z := by dsimp [δ]; linear_combination hr2
  have hDel : b ^ 2 * δ z = -(2 * R ^ 3) * z.1 + b ^ 2 * z.1 ^ 2 + b ^ 2 * z.2 := by
    dsimp only [δ]
    linear_combination z.1 * hR3
  have hraw : b⁻¹ + δ z ≠ 0 := by
    intro h
    apply hz
    unfold D
    rw [show δ z = -b⁻¹ by linarith, mul_neg, mul_inv_cancel₀ hb.ne', add_neg_cancel]
  have hInv : (b⁻¹ + δ z)⁻¹ = b / D z := by
    change 1 + b * δ z ≠ 0 at hz
    change (b⁻¹ + δ z)⁻¹ = b / (1 + b * δ z)
    field_simp [hraw, hz, hb.ne']
  have hResid : b / D z - (b - b ^ 2 * δ z) = b ^ 3 * δ z ^ 2 * (D z)⁻¹ := by
    field_simp [hz]
    unfold D
    ring
  change _ = ((r + z.1) ^ 2 + z.2)⁻¹ - _
  rw [he, hInv]
  linear_combination -hResid + hDel

/-- cuspLensHorizontal.
Math Workspace anchor: h-43f12af412bff4d5 -/
noncomputable def cuspLensHorizontal (γ : ℝ) (z : ℝ × ℝ) : ℝ :=
  (1 - γ - cuspLensRadiusReciprocal γ z) * (cuspBaseImage γ + z.1) -
    pointLensShearAxisThreshold γ

/-- cusp horizontal remainder.
Math Workspace anchor: h-43f12af412bff4d5 -/
theorem cusp_horizontal_remainder {γ : ℝ} (hγ : 0 < γ) :
    let R := Real.sqrt (1 + γ)
    (fun z : ℝ × ℝ => cuspLensHorizontal γ z - (2 * z.1 - R ^ 3 * z.2))
      =O[𝓝 (0 : ℝ × ℝ)] (fun z => ‖z‖ ^ 2) := by
  let b := 1 + γ
  let R := Real.sqrt b
  let r := cuspBaseImage γ
  let E := fun z : ℝ × ℝ => cuspLensRadiusReciprocal γ z - (b + 2 * R ^ 3 * z.1 - b ^ 2 * z.2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by dsimp [b]; positivity)
  have hR2 : R ^ 2 = b := Real.sq_sqrt (by dsimp [b]; positivity)
  have hO : E =O[𝓝 (0 : ℝ × ℝ)] (fun z => ‖z‖ ^ 2) := cusp_radial_inverse_remainder hγ
  have hLinear := (cusp_fst_bound.const_mul_left (-(2 * R ^ 3))).add (cusp_snd_bound.const_mul_left (b ^ 2))
  have hMul := hLinear.mul cusp_fst_bound
  have hC : ContinuousAt (fun z : ℝ × ℝ => r + z.1) 0 := by fun_prop
  have hE := hO.mul (hC.tendsto.isBigO_one ℝ)
  have hMi : (fun z : ℝ × ℝ => (-(2 * R ^ 3) * z.1 + b ^ 2 * z.2) * z.1)
      =O[𝓝 (0 : ℝ × ℝ)] (fun z => ‖z‖ ^ 2) :=
    hMul.congr_right fun z => (pow_two ‖z‖).symm
  have hEi : (fun z => E z * (r + z.1)) =O[𝓝 (0 : ℝ × ℝ)] (fun z => ‖z‖ ^ 2) :=
    hE.congr_right fun z => mul_one _
  refine (hMi.sub hEi).congr_left fun z => ?_
  have hConst : (1 - γ - b) * r = pointLensShearAxisThreshold γ := by
    change (1 - γ - (1 + γ)) * (-R⁻¹) = 2 * γ / R
    ring
  have hCoeff : (1 - γ - b) - 2 * R ^ 3 * r = 2 := by
    change (1 - γ - (1 + γ)) - 2 * R ^ 3 * (-R⁻¹) = 2
    rw [pow_succ R 2, hR2]
    dsimp [b]
    field_simp [hR.ne']
    ring
  have hTran : b ^ 2 * r = -(R ^ 3) := by
    change b ^ 2 * (-R⁻¹) = -(R ^ 3)
    rw [← hR2]
    field_simp [hR.ne']
  unfold cuspLensHorizontal
  dsimp only [E]
  change _ = (1 - γ - cuspLensRadiusReciprocal γ z) * (r + z.1) -
      pointLensShearAxisThreshold γ - (2 * z.1 - R ^ 3 * z.2)
  linear_combination -hConst - z.1 * hCoeff - z.2 * hTran

private noncomputable def cuspScaledHorizontal (γ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((cuspLensHorizontal γ z + (Real.sqrt (1 + γ)) ^ 3 * z.2) / 2, z.2)

private theorem cusp_centre_values {γ : ℝ} (hγ : 0 < γ) :
    cuspLensRadiusReciprocal γ 0 = 1 + γ ∧ cuspLensHorizontal γ 0 = 0 := by
  let R := Real.sqrt (1 + γ)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hSq : R ^ 2 = 1 + γ := Real.sq_sqrt (by positivity)
  have hR0 : cuspLensRadiusReciprocal γ 0 = 1 + γ := by
    change (((-R⁻¹) + 0) ^ 2 + 0)⁻¹ = _
    rw [add_zero, add_zero, neg_sq, inv_pow, inv_inv, hSq]
  refine ⟨hR0, ?_⟩
  unfold cuspLensHorizontal
  rw [hR0]
  change (1 - γ - (1 + γ)) * (-R⁻¹ + 0) - 2 * γ / R = 0
  ring

private theorem cusp_scaled_zero {γ : ℝ} (hγ : 0 < γ) : cuspScaledHorizontal γ 0 = 0 := by
  have h := (cusp_centre_values hγ).2
  apply Prod.ext
  · change (cuspLensHorizontal γ 0 + _ * (0 : ℝ)) / 2 = 0
    rw [h, mul_zero, zero_add, zero_div]
  · rfl

private theorem cusp_scaled_contDiff {γ : ℝ} (hγ : 0 < γ) :
    ContDiffAt ℝ 1 (cuspScaledHorizontal γ) 0 := by
  have hN : ((cuspBaseImage γ + (0 : ℝ)) ^ 2 + 0) ≠ 0 := by
    have hr : cuspBaseImage γ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
    simpa using pow_ne_zero 2 hr
  have hSmooth : ContDiffAt ℝ 1 (cuspLensRadiusReciprocal γ) 0 := by
    unfold cuspLensRadiusReciprocal
    exact (show ContDiffAt ℝ 1 (fun z : ℝ × ℝ => (cuspBaseImage γ + z.1) ^ 2 + z.2) 0 by fun_prop).inv hN
  have hH : ContDiffAt ℝ 1 (cuspLensHorizontal γ) 0 := by
    unfold cuspLensHorizontal
    exact ((contDiffAt_const.sub hSmooth).mul (by fun_prop)).sub contDiffAt_const
  unfold cuspScaledHorizontal
  exact ((hH.add (by fun_prop)).div_const 2).prodMk (by fun_prop)

private theorem cusp_scaled_remainder {γ : ℝ} (hγ : 0 < γ) :
    (fun z : ℝ × ℝ => cuspScaledHorizontal γ z - z) =O[𝓝 0] fun z => ‖z‖ ^ 2 := by
  let R := Real.sqrt (1 + γ)
  have hO := (cusp_horizontal_remainder hγ).const_mul_left (1 / 2 : ℝ)
  apply IsBigO.of_norm_left
  refine hO.norm_left.congr_left fun z => ?_
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  change ‖(1 / 2) * (cuspLensHorizontal γ z - (2 * z.1 - R ^ 3 * z.2))‖ =
    max ‖(cuspLensHorizontal γ z + R ^ 3 * z.2) / 2 - z.1‖ ‖z.2 - z.2‖
  rw [sub_self, norm_zero, max_eq_left (norm_nonneg _)]
  congr 1
  ring

private theorem cusp_scaled_strict {γ : ℝ} (hγ : 0 < γ) :
    HasStrictFDerivAt (cuspScaledHorizontal γ)
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by
  have hL := (cusp_scaled_remainder hγ).trans_isLittleO (isLittleO_norm_pow_id one_lt_two)
  have hFD : HasFDerivAt (cuspScaledHorizontal γ)
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by
    apply HasFDerivAt.of_isLittleO
    simpa [cusp_scaled_zero hγ] using hL
  exact (cusp_scaled_contDiff hγ).hasStrictFDerivAt' hFD (by norm_num)

private noncomputable def cuspLensInverse (γ : ℝ) (hγ : 0 < γ) : (ℝ × ℝ) → ℝ × ℝ :=
  (cusp_scaled_strict hγ).localInverse (cuspScaledHorizontal γ)
    (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)) 0

private noncomputable def cuspLensTarget (γ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1 + (Real.sqrt (1 + γ)) ^ 3 * z.2) / 2, z.2)

/-- cuspLensLocalCoordinates.
Math Workspace anchor: h-43f12af412bff4d5 -/
noncomputable def cuspLensLocalCoordinates (γ : ℝ) (hγ : 0 < γ) (z : ℝ × ℝ) : ℝ × ℝ :=
  cuspLensInverse γ hγ (cuspLensTarget γ z)

private theorem cusp_target_zero (γ : ℝ) : cuspLensTarget γ 0 = 0 := by
  simp [cuspLensTarget]

private theorem cusp_inverse_zero {γ : ℝ} (hγ : 0 < γ) : cuspLensInverse γ hγ 0 = 0 := by
  have h := (cusp_scaled_strict hγ).localInverse_apply_image
  simpa only [cusp_scaled_zero hγ, cuspLensInverse] using h

private theorem cusp_local_zero {γ : ℝ} (hγ : 0 < γ) : cuspLensLocalCoordinates γ hγ 0 = 0 := by
  rw [cuspLensLocalCoordinates, cusp_target_zero, cusp_inverse_zero hγ]

private theorem cusp_local_differentiable {γ : ℝ} (hγ : 0 < γ) :
    DifferentiableAt ℝ (cuspLensLocalCoordinates γ hγ) 0 := by
  have h := (cusp_scaled_strict hγ).to_localInverse.hasFDerivAt.differentiableAt
  rw [cusp_scaled_zero hγ] at h
  change DifferentiableAt ℝ (cuspLensInverse γ hγ) 0 at h
  have hT : DifferentiableAt ℝ (cuspLensTarget γ) 0 := by unfold cuspLensTarget; fun_prop
  have h' : DifferentiableAt ℝ (cuspLensInverse γ hγ) (cuspLensTarget γ 0) := by rwa [cusp_target_zero]
  exact h'.comp 0 hT

private theorem cusp_local_tendsto {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (cuspLensLocalCoordinates γ hγ) (𝓝 0) (𝓝 0) := by
  have h := (cusp_local_differentiable hγ).continuousAt.tendsto
  rwa [cusp_local_zero hγ] at h

private theorem cusp_local_bigO {γ : ℝ} (hγ : 0 < γ) :
    cuspLensLocalCoordinates γ hγ =O[𝓝 0] (fun p : ℝ × ℝ => ‖p‖) := by
  have h := (cusp_local_differentiable hγ).hasFDerivAt.isBigO_sub
  simpa only [cusp_local_zero hγ, sub_zero] using h.norm_right

/-- cusp local elimination.
Math Workspace anchor: h-43f12af412bff4d5 -/
theorem cusp_local_elimination {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, (cuspLensLocalCoordinates γ hγ z).2 = z.2 ∧
      cuspLensHorizontal γ (cuspLensLocalCoordinates γ hγ z) = z.1 := by
  have hT : ContinuousAt (cuspLensTarget γ) 0 := by unfold cuspLensTarget; fun_prop
  have hT' : Tendsto (cuspLensTarget γ) (𝓝 0) (𝓝 0) := by
    simpa only [cusp_target_zero] using hT.tendsto
  have hInv := (cusp_scaled_strict hγ).eventually_right_inverse
  rw [cusp_scaled_zero hγ] at hInv
  filter_upwards [hT'.eventually hInv] with z hz
  change cuspScaledHorizontal γ (cuspLensLocalCoordinates γ hγ z) = cuspLensTarget γ z at hz
  have hY' := congrArg (Prod.snd : ℝ × ℝ → ℝ) hz
  have hY : (cuspLensLocalCoordinates γ hγ z).2 = z.2 := hY'
  have hX := congrArg Prod.fst hz
  change (cuspLensHorizontal γ (cuspLensLocalCoordinates γ hγ z) +
    (Real.sqrt (1 + γ)) ^ 3 * (cuspLensLocalCoordinates γ hγ z).2) / 2 =
    (z.1 + (Real.sqrt (1 + γ)) ^ 3 * z.2) / 2 at hX
  rw [hY] at hX
  exact ⟨hY, by linarith⟩

/-- cusp local displacement remainder.
Math Workspace anchor: h-43f12af412bff4d5 -/
theorem cusp_local_displacement_remainder {γ : ℝ} (hγ : 0 < γ) :
    let R := Real.sqrt (1 + γ)
    (fun z : ℝ × ℝ => (cuspLensLocalCoordinates γ hγ z).1 - (z.1 / 2 + R ^ 3 * z.2 / 2))
      =O[𝓝 (0 : ℝ × ℝ)] (fun z => ‖z‖ ^ 2) := by
  let R := Real.sqrt (1 + γ)
  let W := cuspLensLocalCoordinates γ hγ
  have hO := ((cusp_horizontal_remainder hγ).comp_tendsto (cusp_local_tendsto hγ)).trans
    ((cusp_local_bigO hγ).norm_left.pow 2)
  refine (hO.const_mul_left (-1 / 2 : ℝ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [cusp_local_elimination hγ] with z hz
  change (-1 / 2 : ℝ) * (cuspLensHorizontal γ (W z) - (2 * (W z).1 - R ^ 3 * (W z).2)) =
    (W z).1 - (z.1 / 2 + R ^ 3 * z.2 / 2)
  rw [hz.1, hz.2]
  ring

/-- cusp local radial remainder.
Math Workspace anchor: h-43f12af412bff4d5 -/
theorem cusp_local_radial_remainder {γ : ℝ} (hγ : 0 < γ) :
    let b := 1 + γ
    let R := Real.sqrt b
    (fun z : ℝ × ℝ => cuspLensRadiusReciprocal γ (cuspLensLocalCoordinates γ hγ z) -
        (b + R ^ 3 * z.1 + γ * b ^ 2 * z.2))
      =O[𝓝 (0 : ℝ × ℝ)] (fun z => ‖z‖ ^ 2) := by
  let b := 1 + γ
  let R := Real.sqrt b
  let W := cuspLensLocalCoordinates γ hγ
  have hR2 : R ^ 2 = b := Real.sq_sqrt (by dsimp [b]; positivity)
  have hCoeff : (R ^ 3) ^ 2 - b ^ 2 = γ * b ^ 2 := by
    rw [← pow_mul, show 3 * 2 = 2 * 3 by decide, pow_mul, hR2]
    unfold b
    ring
  have hO := ((cusp_radial_inverse_remainder hγ).comp_tendsto (cusp_local_tendsto hγ)).trans
    ((cusp_local_bigO hγ).norm_left.pow 2)
  have hX := (cusp_local_displacement_remainder hγ).const_mul_left (2 * R ^ 3)
  refine (hO.add hX).congr' ?_ EventuallyEq.rfl
  filter_upwards [cusp_local_elimination hγ] with z hz
  change cuspLensRadiusReciprocal γ (W z) - (b + 2 * R ^ 3 * (W z).1 - b ^ 2 * (W z).2) +
      2 * R ^ 3 * ((W z).1 - (z.1 / 2 + R ^ 3 * z.2 / 2)) =
    cuspLensRadiusReciprocal γ (W z) - (b + R ^ 3 * z.1 + γ * b ^ 2 * z.2)
  rw [hz.1]
  linear_combination -z.2 * hCoeff

/-- cusp local elimination unique.
Math Workspace anchor: h-43f12af412bff4d5 -/
theorem cusp_local_elimination_unique {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, cuspLensLocalCoordinates γ hγ (cuspLensHorizontal γ z, z.2) = z :=
  (cusp_scaled_strict hγ).eventually_left_inverse

private noncomputable def cuspPhysicalInput (z : ℝ × ℝ) : ℝ × ℝ := (z.1, z.2 ^ 2)

private theorem cusp_physical_input_tendsto : Tendsto cuspPhysicalInput (𝓝 0) (𝓝 0) := by
  have hC : ContinuousAt cuspPhysicalInput 0 := by unfold cuspPhysicalInput; fun_prop
  have hz : cuspPhysicalInput 0 = 0 := by simp [cuspPhysicalInput]
  simpa only [hz] using hC.tendsto

/-- pointLensCuspEliminatedImage.
Math Workspace anchor: h-43f12af412bff4d5 -/
noncomputable def pointLensCuspEliminatedImage (γ : ℝ) (hγ : 0 < γ) (z : ℝ × ℝ) : ThinLensScreen :=
  pointLensPlane (cuspBaseImage γ + (cuspLensLocalCoordinates γ hγ (cuspPhysicalInput z)).1) z.2

/-- point lens cusp eliminated exact.
Math Workspace anchor: h-43f12af412bff4d5 -/
theorem point_lens_cusp_eliminated_exact {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 0, let image := pointLensCuspEliminatedImage γ hγ z
      image ≠ 0 ∧ pointLensShearMap γ image =
        pointLensPlane (pointLensShearAxisThreshold γ + z.1)
          ((1 + γ - cuspLensRadiusReciprocal γ (cuspLensLocalCoordinates γ hγ (cuspPhysicalInput z))) * z.2) := by
  let W := cuspLensLocalCoordinates γ hγ
  let r := cuspBaseImage γ
  have hr : r ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
  have hT : Tendsto (fun z => (W (cuspPhysicalInput z)).1) (𝓝 0) (𝓝 (0 : ℝ)) :=
    continuous_fst.continuousAt.tendsto.comp ((cusp_local_tendsto hγ).comp cusp_physical_input_tendsto)
  have hT' : Tendsto (fun z => r + (W (cuspPhysicalInput z)).1) (𝓝 0) (𝓝 r) := by
    simpa only [add_zero] using hT.const_add r
  filter_upwards [cusp_physical_input_tendsto.eventually (cusp_local_elimination hγ),
    hT'.eventually (eventually_ne_nhds hr)] with z hz hne
  let p := W (cuspPhysicalInput z)
  let x := pointLensCuspEliminatedImage γ hγ z
  have hx : x ≠ 0 := fun h => hne (congrArg (fun y : ThinLensScreen => y 0) h)
  have hz2 : p.2 = z.2 ^ 2 := hz.1
  have hSecond : (‖x‖ ^ 2)⁻¹ = cuspLensRadiusReciprocal γ p := by
    rw [point_lens_plane_norm_sq]
    change ((r + p.1) ^ 2 + z.2 ^ 2)⁻¹ = ((r + p.1) ^ 2 + p.2)⁻¹
    rw [hz2]
  have hFirst := hz.2
  change (1 - γ - cuspLensRadiusReciprocal γ p) * (r + p.1) - pointLensShearAxisThreshold γ = z.1 at hFirst
  refine ⟨hx, ?_⟩
  change pointLensShearMap γ x = pointLensPlane (pointLensShearAxisThreshold γ + z.1)
    ((1 + γ - cuspLensRadiusReciprocal γ p) * z.2)
  rw [point_lens_shear_map_coordinates γ hx, hSecond]
  change pointLensPlane ((1 - γ - cuspLensRadiusReciprocal γ p) * (r + p.1))
    ((1 + γ - cuspLensRadiusReciprocal γ p) * z.2) = _
  congr 1
  linarith

private noncomputable def cuspRemainderWeight (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + |z.1| * z.2 ^ 2 + z.2 ^ 4

private theorem cusp_remainder_nonnegative (z : ℝ × ℝ) : 0 ≤ cuspRemainderWeight z := by
  unfold cuspRemainderWeight
  positivity

private theorem cusp_physical_input_sq_bound :
    (fun z : ℝ × ℝ => ‖cuspPhysicalInput z‖ ^ 2) =O[𝓝 0] cuspRemainderWeight := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (cusp_remainder_nonnegative z),
    one_mul, Prod.norm_def]
  change max ‖z.1‖ ‖z.2 ^ 2‖ ^ 2 ≤ cuspRemainderWeight z
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg z.2)]
  unfold cuspRemainderWeight
  rcases le_total |z.1| (z.2 ^ 2) with h | h
  · rw [max_eq_right h]
    nlinarith [mul_nonneg (abs_nonneg z.1) (sq_nonneg z.2), sq_nonneg z.1]
  · rw [max_eq_left h, sq_abs]
    nlinarith [mul_nonneg (abs_nonneg z.1) (sq_nonneg z.2), (show 0 ≤ z.2 ^ 4 by positivity)]

/-- The true horizontal elimination yields both remainders of the sheared
point-lens cusp expansion in the exact variables (d,q).
Math Workspace anchor: h-43f12af412bff4d5 -/
theorem point_lens_shear_cusp_expansion {γ : ℝ} (hγ : 0 < γ) :
    let b := 1 + γ
    let R := Real.sqrt b
    let X := pointLensCuspEliminatedImage γ hγ
    let weight := fun z : ℝ × ℝ => z.1 ^ 2 + |z.1| * z.2 ^ 2 + z.2 ^ 4
    ((fun z => (X z) 0 - (-(R⁻¹)) - (z.1 / 2 + R ^ 3 * z.2 ^ 2 / 2)) =O[𝓝 0] weight) ∧
      ((fun z => (pointLensShearMap γ (X z)) 1 + R ^ 3 * z.1 * z.2 + γ * b ^ 2 * z.2 ^ 3)
        =O[𝓝 0] (fun z => |z.2| * weight z)) := by
  let b := 1 + γ
  let R := Real.sqrt b
  let X := pointLensCuspEliminatedImage γ hγ
  let W := cuspLensLocalCoordinates γ hγ
  have hX := ((cusp_local_displacement_remainder hγ).comp_tendsto cusp_physical_input_tendsto).trans
    cusp_physical_input_sq_bound
  have hRad := ((cusp_local_radial_remainder hγ).comp_tendsto cusp_physical_input_tendsto).trans
    cusp_physical_input_sq_bound
  refine ⟨hX.congr_left (fun z => ?_), ?_⟩
  · change (W (cuspPhysicalInput z)).1 - (z.1 / 2 + R ^ 3 * z.2 ^ 2 / 2) =
      cuspBaseImage γ + (W (cuspPhysicalInput z)).1 - cuspBaseImage γ -
        (z.1 / 2 + R ^ 3 * z.2 ^ 2 / 2)
    abel
  · have hO := (hRad.mul (isBigO_refl (Prod.snd : ℝ × ℝ → ℝ) (𝓝 0))).neg_left
    have hO' : (fun z => -(cuspLensRadiusReciprocal γ (W (cuspPhysicalInput z)) -
        (b + R ^ 3 * z.1 + γ * b ^ 2 * z.2 ^ 2)) * z.2) =O[𝓝 0]
        (fun z => |z.2| * cuspRemainderWeight z) := by
      refine hO.norm_right.congr ?_ ?_
      · intro z
        dsimp only [Function.comp_apply, cuspPhysicalInput]
        ring
      · intro z
        rw [norm_mul, Real.norm_of_nonneg (cusp_remainder_nonnegative z), Real.norm_eq_abs, mul_comm]
    refine hO'.congr' ?_ EventuallyEq.rfl
    filter_upwards [point_lens_cusp_eliminated_exact hγ] with z hz
    have hMap := hz.2
    change pointLensShearMap γ (X z) =
      pointLensPlane (pointLensShearAxisThreshold γ + z.1)
        ((b - cuspLensRadiusReciprocal γ (W (cuspPhysicalInput z))) * z.2) at hMap
    rw [hMap]
    change -(cuspLensRadiusReciprocal γ (W (cuspPhysicalInput z)) -
        (b + R ^ 3 * z.1 + γ * b ^ 2 * z.2 ^ 2)) * z.2 =
      (b - cuspLensRadiusReciprocal γ (W (cuspPhysicalInput z))) * z.2 + R ^ 3 * z.1 * z.2 +
        γ * b ^ 2 * z.2 ^ 3
    ring

/-- point lens cusp normalized main part.
Math Workspace anchor: h-43f12af412bff4d5 -/
theorem point_lens_cusp_normalized_main_part {γ : ℝ} (hγ : 0 < γ) (d q : ℝ) :
    let b := 1 + γ
    let R := Real.sqrt b
    (-R ^ 3 * d * q - γ * b ^ 2 * q ^ 3) / (-γ * b ^ 2) =
      q ^ 3 + (d / (γ * R)) * q ∧ -γ * b ^ 2 < 0 := by
  let b := 1 + γ
  let R := Real.sqrt b
  have hb : 0 < b := by dsimp [b]; positivity
  have hR : 0 < R := Real.sqrt_pos.mpr hb
  have hR2 : R ^ 2 = b := Real.sq_sqrt hb.le
  refine ⟨?_, mul_neg_of_neg_of_pos (neg_lt_zero.mpr hγ) (sq_pos_of_ne_zero hb.ne')⟩
  change (-R ^ 3 * d * q - γ * b ^ 2 * q ^ 3) / (-γ * b ^ 2) = _
  rw [← hR2]
  field_simp [hγ.ne', hR.ne']
  ring

end MathLibrary.MathematicalRelativity
