import MathLibrary.MathematicalRelativity.PointLensCausticGeometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Semicubical germs at the axes of the sheared point-lens caustic. -/

open Asymptotics Filter Set
open scoped Topology

namespace MathLibrary.MathematicalRelativity

private noncomputable def axial_discriminant (k w : ℝ) : ℝ := 1 - 4 * k ^ 2 * w * (1 - w)

private noncomputable def axial_s (k w : ℝ) : ℝ := k * (1 - 2 * w) + Real.sqrt (axial_discriminant k w)

private noncomputable def axial_s_delta (k w : ℝ) : ℝ :=
  -2 * k - 4 * k ^ 2 * (1 - w) / (Real.sqrt (axial_discriminant k w) + 1)

private noncomputable def axial_root_delta (k w : ℝ) : ℝ :=
  axial_s_delta k w / (Real.sqrt (axial_s k w) + Real.sqrt (1 + k))

private noncomputable def axial_quotient_delta (k w : ℝ) : ℝ :=
  -(axial_root_delta k w) ^ 2 / (2 * Real.sqrt (1 + k) * (axial_s k w + (1 + k)))

private noncomputable def axial_cubic_delta (w : ℝ) : ℝ :=
  -((Real.sqrt (1 - w)) ^ 2 + Real.sqrt (1 - w) + 1) / (Real.sqrt (1 - w) + 1)

private noncomputable def axial_cusp_longitudinal (γ k w : ℝ) : ℝ :=
  -4 * γ * (axial_cubic_delta w / (2 * Real.sqrt (1 + k)) +
    w * axial_quotient_delta k w * (Real.sqrt (1 - w)) ^ 3)

private noncomputable def axial_cusp_transverse (γ k w : ℝ) : ℝ :=
  4 * γ * Real.sqrt (axial_s k w) / (axial_s k w + (1 - k))

@[simp] private theorem axial_discriminant_zero (k : ℝ) : axial_discriminant k 0 = 1 := by simp [axial_discriminant]

@[simp] private theorem axial_s_zero (k : ℝ) : axial_s k 0 = 1 + k := by simp [axial_s, add_comm]

private theorem axial_s_delta_zero (k : ℝ) : axial_s_delta k 0 = -2 * k * (1 + k) := by
  simp [axial_s_delta]
  ring

private theorem axial_s_smooth (k : ℝ) : ContDiffAt ℝ ⊤ (axial_s k) 0 := by
  have hD : ContDiffAt ℝ ⊤ (axial_discriminant k) 0 := by unfold axial_discriminant; fun_prop
  have hRoot := (Real.contDiffAt_sqrt (by simp : axial_discriminant k 0 ≠ 0)).comp 0 hD
  have hLinear : ContDiffAt ℝ ⊤ (fun w : ℝ => k * (1 - 2 * w)) 0 := by fun_prop
  exact hLinear.add hRoot

private theorem axial_s_delta_smooth (k : ℝ) : ContDiffAt ℝ ⊤ (axial_s_delta k) 0 := by
  have hD : ContDiffAt ℝ ⊤ (axial_discriminant k) 0 := by unfold axial_discriminant; fun_prop
  have hRoot := (Real.contDiffAt_sqrt (by simp : axial_discriminant k 0 ≠ 0)).comp 0 hD
  have hN : ContDiffAt ℝ ⊤ (fun w : ℝ => 4 * k ^ 2 * (1 - w)) 0 := by fun_prop
  exact contDiffAt_const.sub (hN.div (hRoot.add contDiffAt_const) (by simp))

private theorem axial_coefficients (γ k : ℝ) (hK : -1 < k) :
    ContDiffAt ℝ ⊤ (axial_cusp_longitudinal γ k) 0 ∧ ContDiffAt ℝ ⊤ (axial_cusp_transverse γ k) 0 ∧
      axial_cusp_longitudinal γ k 0 = 3 * γ / Real.sqrt (1 + k) ∧
      axial_cusp_transverse γ k 0 = 2 * γ * Real.sqrt (1 + k) := by
  have hb : 0 < 1 + k := by linarith
  have hB : 0 < Real.sqrt (1 + k) := Real.sqrt_pos.mpr hb
  have hRoot : ContDiffAt ℝ ⊤ (fun w => Real.sqrt (axial_s k w)) 0 :=
    (Real.contDiffAt_sqrt (by simpa only [axial_s_zero] using hb.ne')).comp 0 (axial_s_smooth k)
  have hRd : ContDiffAt ℝ ⊤ (axial_root_delta k) 0 := by
    exact (axial_s_delta_smooth k).div (hRoot.add contDiffAt_const) (by simp [axial_s_zero]; positivity)
  have hSP : ContDiffAt ℝ ⊤ (fun w => axial_s k w + (1 + k)) 0 := (axial_s_smooth k).add contDiffAt_const
  have hQ : ContDiffAt ℝ ⊤ (axial_quotient_delta k) 0 := by
    exact (hRd.pow 2).neg.div (contDiffAt_const.mul hSP) (by
      change 2 * Real.sqrt (1 + k) * (axial_s k 0 + (1 + k)) ≠ 0
      rw [axial_s_zero]
      positivity)
  have hC0 : ContDiffAt ℝ ⊤ (fun w : ℝ => 1 - w) 0 := by fun_prop
  have hC : ContDiffAt ℝ ⊤ (fun w : ℝ => Real.sqrt (1 - w)) 0 :=
    (Real.contDiffAt_sqrt (by norm_num : (1 - 0 : ℝ) ≠ 0)).comp 0 hC0
  have hCd : ContDiffAt ℝ ⊤ axial_cubic_delta 0 := by
    exact (((hC.pow 2).add hC).add contDiffAt_const).neg.div (hC.add contDiffAt_const) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact contDiffAt_const.mul ((hCd.div_const _).add ((contDiffAt_id.mul hQ).mul (hC.pow 3)))
  · exact (contDiffAt_const.mul hRoot).div ((axial_s_smooth k).add contDiffAt_const) (by simp [axial_s_zero])
  · simp [axial_cusp_longitudinal, axial_cubic_delta]
    field_simp [hB.ne']
    ring
  · simp [axial_cusp_transverse]; ring_nf

private theorem axial_s_difference {k w : ℝ} (hD : 0 < axial_discriminant k w) :
    axial_s k w - (1 + k) = w * axial_s_delta k w := by
  have hDen : 0 < Real.sqrt (axial_discriminant k w) + 1 := by positivity
  have hRoot : Real.sqrt (axial_discriminant k w) - 1 = (-4 * k ^ 2 * w * (1 - w)) /
      (Real.sqrt (axial_discriminant k w) + 1) := by
    apply (eq_div_iff hDen.ne').mpr
    calc
      _ = (Real.sqrt (axial_discriminant k w)) ^ 2 - 1 := by ring
      _ = _ := by rw [Real.sq_sqrt hD.le]; unfold axial_discriminant; ring
  unfold axial_s axial_s_delta
  calc
    _ = -2 * k * w + (Real.sqrt (axial_discriminant k w) - 1) := by ring
    _ = _ := by rw [hRoot]; ring

private theorem axial_quotient_eq {k w : ℝ} (hB : 0 < 1 + k) (hD : 0 < axial_discriminant k w)
    (hS : 0 < axial_s k w) :
    Real.sqrt (axial_s k w) / (axial_s k w + (1 + k)) =
      1 / (2 * Real.sqrt (1 + k)) + w ^ 2 * axial_quotient_delta k w := by
  let b := 1 + k
  let s := axial_s k w
  let r := Real.sqrt s
  let R := Real.sqrt b
  have hr : 0 < r := Real.sqrt_pos.mpr hS
  have hR : 0 < R := Real.sqrt_pos.mpr hB
  have hb2 : R ^ 2 = b := Real.sq_sqrt hB.le
  have hs2 : r ^ 2 = s := Real.sq_sqrt hS.le
  change r / (s + b) = 1 / (2 * R) + w ^ 2 * axial_quotient_delta k w
  have hDen : 0 < s + b := add_pos hS hB
  have hG : r / (s + b) = 1 / (2 * R) - (r - R) ^ 2 / (2 * R * (s + b)) := by
    calc
      _ = (2 * R * r) / (2 * R * (s + b)) := by field_simp [hDen.ne', hR.ne']
      _ = (s + b - (r - R) ^ 2) / (2 * R * (s + b)) := by congr 1; nlinarith only [hb2, hs2]
      _ = _ := by rw [sub_div]; congr 1; field_simp [hDen.ne', hR.ne']
  have hDelta : r - R = w * axial_root_delta k w := by
    unfold axial_root_delta
    change r - R = w * (axial_s_delta k w / (r + R))
    rw [← mul_div_assoc]
    apply (eq_div_iff (add_pos hr hR).ne').mpr
    calc
      _ = s - b := by nlinarith only [hb2, hs2]
      _ = _ := axial_s_difference hD
  rw [hG, hDelta, axial_quotient_delta]
  change _ = 1 / (2 * R) + w ^ 2 * (-(axial_root_delta k w) ^ 2 / (2 * R * (s + b)))
  ring

private theorem axial_cosine_cubic_eq {w : ℝ} (hw : 0 < 1 - w) :
    (Real.sqrt (1 - w)) ^ 3 = 1 + w * axial_cubic_delta w := by
  let c := Real.sqrt (1 - w)
  have hc : 0 < c := Real.sqrt_pos.mpr hw
  have hSq : c ^ 2 = 1 - w := Real.sq_sqrt hw.le
  have hDelta : c - 1 = -w / (c + 1) := by
    apply (eq_div_iff (add_pos hc zero_lt_one).ne').mpr
    nlinarith only [hSq]
  change c ^ 3 = _
  rw [axial_cubic_delta]
  change c ^ 3 = 1 + w * (-(c ^ 2 + c + 1) / (c + 1))
  calc
    _ = 1 + (c - 1) * (c ^ 2 + c + 1) := by ring
    _ = _ := by rw [hDelta]; ring

private theorem axial_longitudinal_eq {γ k w : ℝ} (hB : 0 < 1 + k) (hD : 0 < axial_discriminant k w)
    (hS : 0 < axial_s k w) (hW : 0 < 1 - w) :
    -(4 * γ * Real.sqrt (axial_s k w) * (Real.sqrt (1 - w)) ^ 3 / (axial_s k w + (1 + k))) =
      -(2 * γ / Real.sqrt (1 + k)) + w * axial_cusp_longitudinal γ k w := by
  let R := Real.sqrt (1 + k)
  let c := Real.sqrt (1 - w)
  let s := axial_s k w
  calc
    _ = -4 * γ * (Real.sqrt s / (s + (1 + k))) * c ^ 3 := by ring
    _ = -4 * γ * (1 / (2 * R) * c ^ 3 + w ^ 2 * axial_quotient_delta k w * c ^ 3) := by
      rw [axial_quotient_eq hB hD hS]
      ring
    _ = -4 * γ * (1 / (2 * R) * (1 + w * axial_cubic_delta w) + w ^ 2 * axial_quotient_delta k w * c ^ 3) := by
      have h : c ^ 3 = 1 + w * axial_cubic_delta w := axial_cosine_cubic_eq hW
      conv_lhs => rw [h]
      rw [← h]
    _ = _ := by unfold axial_cusp_longitudinal; dsimp [R, c]; ring

private theorem sin_sq_tendsto_zero : Tendsto (fun h => (Real.sin h) ^ 2) (𝓝 0) (𝓝 0) := by
  simpa only [Real.sin_zero, zero_pow two_ne_zero] using (Real.continuous_sin.pow 2).continuousAt.tendsto (x := (0 : ℝ))

private theorem axial_germ_near {k : ℝ} (hK : -1 < k) :
    ∀ᶠ h in 𝓝 (0 : ℝ), 0 < axial_discriminant k ((Real.sin h) ^ 2) ∧
      0 < axial_s k ((Real.sin h) ^ 2) ∧ 0 < 1 - (Real.sin h) ^ 2 ∧ 0 < Real.cos h := by
  have hD : ContinuousAt (axial_discriminant k) 0 := by unfold axial_discriminant; fun_prop
  have hS := (axial_s_smooth k).continuousAt
  have hB : 0 < 1 + k := by linarith
  have hOne : ∀ᶠ w : ℝ in 𝓝 0, w < 1 := eventually_lt_nhds zero_lt_one
  have hCos : ∀ᶠ h : ℝ in 𝓝 0, 0 < Real.cos h := Real.continuous_cos.continuousAt.eventually_mem (Ioi_mem_nhds (by simp))
  filter_upwards [sin_sq_tendsto_zero.eventually (hD.eventually_mem (Ioi_mem_nhds (by simp : (0 : ℝ) < axial_discriminant k 0))),
    sin_sq_tendsto_zero.eventually (hS.eventually_mem (Ioi_mem_nhds (by simpa only [axial_s_zero] using hB))),
    sin_sq_tendsto_zero.eventually hOne, hCos] with _ hD' hS' hW hC
  exact ⟨hD', hS', sub_pos.mpr hW, hC⟩

private theorem double_sin_sq (h : ℝ) : (Real.sin (2 * h)) ^ 2 = 4 * (Real.sin h) ^ 2 * (1 - (Real.sin h) ^ 2) := by
  rw [Real.sin_two_mul]
  linear_combination 4 * (Real.sin h) ^ 2 * Real.sin_sq_add_cos_sq h

private theorem double_cos (h : ℝ) : Real.cos (2 * h) = 1 - 2 * (Real.sin h) ^ 2 := by
  rw [show 2 * h = h + h by ring, Real.cos_add]
  linear_combination Real.sin_sq_add_cos_sq h

private theorem horizontal_axial_s (γ h : ℝ) : pointLensCriticalS γ h = axial_s γ ((Real.sin h) ^ 2) := by
  rw [pointLensCriticalS, double_cos, double_sin_sq, axial_s, axial_discriminant]
  congr 2
  ring

private theorem vertical_axial_s (γ h : ℝ) :
    pointLensCriticalS γ (Real.pi / 2 + h) = axial_s (-γ) ((Real.sin h) ^ 2) := by
  rw [pointLensCriticalS, show 2 * (Real.pi / 2 + h) = 2 * h + Real.pi by ring,
    Real.cos_add_pi, Real.sin_add_pi, neg_sq, double_cos, double_sin_sq, axial_s, axial_discriminant, neg_sq]
  ring

/-- At the horizontal caustic end the actual two coordinates have an exact squared and cubed
normal form in the smooth local parameter `sin h`, with nonzero smooth coefficients.
Math Workspace anchor: h-e6b087ab89c92f09 -/
theorem point_lens_caustic_horizontal_cusp_germ {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ A B : ℝ → ℝ, ContDiffAt ℝ ⊤ A 0 ∧ ContDiffAt ℝ ⊤ B 0 ∧
      A 0 = 3 * γ / Real.sqrt (1 + γ) ∧ B 0 = 2 * γ * Real.sqrt (1 + γ) ∧
      ∀ᶠ h in 𝓝 (0 : ℝ), pointLensCausticPoint γ h = pointLensPlane
        (-(2 * γ / Real.sqrt (1 + γ)) + (Real.sin h) ^ 2 * A ((Real.sin h) ^ 2))
        ((Real.sin h) ^ 3 * B ((Real.sin h) ^ 2)) := by
  have hK : -1 < γ := by linarith
  obtain ⟨hA, hB, hA0, hB0⟩ := axial_coefficients γ γ hK
  refine ⟨axial_cusp_longitudinal γ γ, axial_cusp_transverse γ γ, hA, hB, hA0, hB0, ?_⟩
  filter_upwards [axial_germ_near hK] with h hh
  let w := (Real.sin h) ^ 2
  have hCos : Real.cos h = Real.sqrt (1 - w) := by
    apply (sq_eq_sq₀ hh.2.2.2.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hh.2.2.1.le]
    exact (eq_sub_of_add_eq (Real.cos_sq_add_sin_sq h))
  rw [point_lens_caustic_coordinates hγ hγ₁ h, horizontal_axial_s, hCos,
    axial_longitudinal_eq (by positivity) hh.1 hh.2.1 hh.2.2.1]
  congr 1
  unfold axial_cusp_transverse
  ring

/-- At the vertical end the roles of the two coordinates are interchanged in the semicubical germ.
Math Workspace anchor: h-e6b087ab89c92f09 -/
theorem point_lens_caustic_vertical_cusp_germ {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    ∃ A B : ℝ → ℝ, ContDiffAt ℝ ⊤ A 0 ∧ ContDiffAt ℝ ⊤ B 0 ∧
      A 0 = 3 * γ / Real.sqrt (1 - γ) ∧ B 0 = 2 * γ * Real.sqrt (1 - γ) ∧
      ∀ᶠ h in 𝓝 (0 : ℝ), pointLensCausticPoint γ (Real.pi / 2 + h) = pointLensPlane
        ((Real.sin h) ^ 3 * B ((Real.sin h) ^ 2))
        (2 * γ / Real.sqrt (1 - γ) - (Real.sin h) ^ 2 * A ((Real.sin h) ^ 2)) := by
  have hK : -1 < -γ := by linarith
  obtain ⟨hA, hB, hA0, hB0⟩ := axial_coefficients γ (-γ) hK
  refine ⟨axial_cusp_longitudinal γ (-γ), axial_cusp_transverse γ (-γ), hA, hB, hA0, hB0, ?_⟩
  filter_upwards [axial_germ_near hK] with h hh
  let w := (Real.sin h) ^ 2
  have hCos : Real.cos h = Real.sqrt (1 - w) := by
    apply (sq_eq_sq₀ hh.2.2.2.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hh.2.2.1.le]
    exact (eq_sub_of_add_eq (Real.cos_sq_add_sin_sq h))
  have h₀ : Real.cos (Real.pi / 2 + h) = -Real.sin h := by rw [Real.cos_add]; simp
  have h₁ : Real.sin (Real.pi / 2 + h) = Real.cos h := by rw [Real.sin_add]; simp
  rw [point_lens_caustic_coordinates hγ hγ₁, vertical_axial_s, h₀, h₁, hCos]
  have hBpos : 0 < 1 + -γ := by linarith
  have hAx := axial_longitudinal_eq (γ := γ) hBpos hh.1 hh.2.1 hh.2.2.1
  simp only [← sub_eq_add_neg] at hAx
  congr 1
  · unfold axial_cusp_transverse
    ring
  · rw [show 1 - γ = 1 + -γ by ring]
    have hEq := congrArg Neg.neg hAx
    simpa only [neg_neg, neg_add, sub_eq_add_neg] using hEq

private theorem sin_minus_id_cubic : (fun h : ℝ => Real.sin h - h) =O[𝓝 0] (fun h => h ^ 3) := by
  apply IsBigO.of_bound (1 / 4)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  have hAbs : |t| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  have hPos {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) : |Real.sin u - u| ≤ (1 / 4) * |u ^ 3| := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.sin_lt hu).le), abs_of_nonneg (pow_nonneg hu.le _)]
    linarith only [Real.sin_gt_sub_cube hu hu₁]
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  rcases lt_trichotomy 0 t with hp | h | hn
  · rw [abs_of_pos hp] at hAbs
    exact hPos hp hAbs.le
  · subst t
    norm_num
  · have hneg : -t < 1 := by rwa [abs_of_neg hn] at hAbs
    have h := hPos (neg_pos.mpr hn) hneg.le
    rw [Real.sin_neg, show -Real.sin t - -t = -(Real.sin t - t) by ring,
      show (-t) ^ 3 = -(t ^ 3) by ring, abs_neg, abs_neg] at h
    exact h

private theorem sin_bigO_id : (fun h : ℝ => Real.sin h) =O[𝓝 0] (fun h => h) := by
  apply IsBigO.of_bound'
  filter_upwards with h
  exact Real.abs_sin_le_abs

private theorem sin_sq_minus_sq : (fun h : ℝ => (Real.sin h) ^ 2 - h ^ 2) =O[𝓝 0] (fun h => h ^ 4) := by
  have hId := isBigO_refl (fun h : ℝ => h) (𝓝 0)
  convert sin_minus_id_cubic.mul (sin_bigO_id.add hId) using 1
  all_goals funext h; change _ = _; ring

private theorem sin_cube_minus_cube : (fun h : ℝ => (Real.sin h) ^ 3 - h ^ 3) =O[𝓝 0] (fun h => h ^ 5) := by
  have hId := isBigO_refl (fun h : ℝ => h) (𝓝 0)
  have hTerm : (fun h : ℝ => Real.sin h ^ 2 + Real.sin h * h + h ^ 2) =O[𝓝 0] (fun h => h ^ 2) := by
    have hMixed : (fun h : ℝ => Real.sin h * h) =O[𝓝 0] (fun h => h ^ 2) := by
      simpa only [pow_two] using sin_bigO_id.mul hId
    exact ((sin_bigO_id.pow 2).add hMixed).add (isBigO_refl _ _)
  convert sin_minus_id_cubic.mul hTerm using 1
  all_goals funext h; change _ = _; ring

private theorem coefficient_sin_sq_bigO {A : ℝ → ℝ} (hA : DifferentiableAt ℝ A 0) :
    (fun h : ℝ => A ((Real.sin h) ^ 2) - A 0) =O[𝓝 0] (fun h => h ^ 2) := by
  have h : (fun w : ℝ => A w - A 0) =O[𝓝 0] (fun w => w) := by
    simpa only [sub_zero] using hA.isBigO_sub
  exact (h.comp_tendsto sin_sq_tendsto_zero).trans (sin_bigO_id.pow 2)

private theorem weighted_sin_sq_remainder {A : ℝ → ℝ} (hA : DifferentiableAt ℝ A 0) :
    (fun h : ℝ => (Real.sin h) ^ 2 * A ((Real.sin h) ^ 2) - A 0 * h ^ 2) =O[𝓝 0] (fun h => h ^ 4) := by
  have hProd : (fun h : ℝ => (Real.sin h) ^ 2 * (A ((Real.sin h) ^ 2) - A 0)) =O[𝓝 0] (fun h => h ^ 4) := by
    convert (sin_bigO_id.pow 2).mul (coefficient_sin_sq_bigO hA) using 1
    all_goals funext h; change _ = _; ring
  refine (hProd.add (sin_sq_minus_sq.const_mul_left (A 0))).congr ?_ (fun _ => rfl)
  intro h
  change (Real.sin h) ^ 2 * (A ((Real.sin h) ^ 2) - A 0) + A 0 * ((Real.sin h) ^ 2 - h ^ 2) = _
  ring

private theorem weighted_sin_cube_remainder {B : ℝ → ℝ} (hB : DifferentiableAt ℝ B 0) :
    (fun h : ℝ => (Real.sin h) ^ 3 * B ((Real.sin h) ^ 2) - B 0 * h ^ 3) =O[𝓝 0] (fun h => h ^ 5) := by
  have hProd : (fun h : ℝ => (Real.sin h) ^ 3 * (B ((Real.sin h) ^ 2) - B 0)) =O[𝓝 0] (fun h => h ^ 5) := by
    convert (sin_bigO_id.pow 3).mul (coefficient_sin_sq_bigO hB) using 1
    all_goals funext h; change _ = _; ring
  refine (hProd.add (sin_cube_minus_cube.const_mul_left (B 0))).congr ?_ (fun _ => rfl)
  intro h
  change (Real.sin h) ^ 3 * (B ((Real.sin h) ^ 2) - B 0) + B 0 * ((Real.sin h) ^ 3 - h ^ 3) = _
  ring

/-- The original fourth-order horizontal expansion of the inverse squared critical radius.
Math Workspace anchor: h-e6b087ab89c92f09 -/
theorem point_lens_caustic_horizontal_s_expansion {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    (fun h : ℝ => pointLensCriticalS γ h - (1 + γ - 2 * γ * (1 + γ) * h ^ 2)) =O[𝓝 0] (fun h => h ^ 4) := by
  have hD := (axial_s_delta_smooth γ).differentiableAt (by simp)
  refine (weighted_sin_sq_remainder hD).congr' ?_ EventuallyEq.rfl
  filter_upwards [axial_germ_near (show -1 < γ by linarith)] with h hh
  rw [axial_s_delta_zero, horizontal_axial_s]
  have hh' := axial_s_difference hh.1
  linarith only [hh']

/-- The actual horizontal cusp has the book's quadratic and cubic terms in the angle,
with respectively fourth- and fifth-order error bounds.
Math Workspace anchor: h-e6b087ab89c92f09 -/
theorem point_lens_caustic_horizontal_expansions {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    ((fun h : ℝ => pointLensCausticPoint γ h 0 - (-(2 * γ / Real.sqrt (1 + γ)) +
      (3 * γ / Real.sqrt (1 + γ)) * h ^ 2)) =O[𝓝 0] (fun h => h ^ 4)) ∧
    ((fun h : ℝ => pointLensCausticPoint γ h 1 - (2 * γ * Real.sqrt (1 + γ)) * h ^ 3)
      =O[𝓝 0] (fun h => h ^ 5)) := by
  obtain ⟨A, B, hA, hB, hA0, hB0, hGerm⟩ := point_lens_caustic_horizontal_cusp_germ hγ hγ₁
  constructor
  · refine (weighted_sin_sq_remainder (hA.differentiableAt (by simp))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hGerm] with h hh
    rw [hh, (point_lens_plane_coordinates _ _).1, hA0]
    ring
  · refine (weighted_sin_cube_remainder (hB.differentiableAt (by simp))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hGerm] with h hh
    rw [hh, (point_lens_plane_coordinates _ _).2, hB0]

/-- The actual vertical cusp has the transposed cubic and quadratic angular terms,
with the exact coefficients and error orders of the original text.
Math Workspace anchor: h-e6b087ab89c92f09 -/
theorem point_lens_caustic_vertical_expansions {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    ((fun h : ℝ => pointLensCausticPoint γ (Real.pi / 2 + h) 0 - (2 * γ * Real.sqrt (1 - γ)) * h ^ 3)
      =O[𝓝 0] (fun h => h ^ 5)) ∧
    ((fun h : ℝ => pointLensCausticPoint γ (Real.pi / 2 + h) 1 - (2 * γ / Real.sqrt (1 - γ) -
      (3 * γ / Real.sqrt (1 - γ)) * h ^ 2)) =O[𝓝 0] (fun h => h ^ 4)) := by
  obtain ⟨A, B, hA, hB, hA0, hB0, hGerm⟩ := point_lens_caustic_vertical_cusp_germ hγ hγ₁
  constructor
  · refine (weighted_sin_cube_remainder (hB.differentiableAt (by simp))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hGerm] with h hh
    rw [hh, (point_lens_plane_coordinates _ _).1, hB0]
  · refine (weighted_sin_sq_remainder (hA.differentiableAt (by simp))).neg_left.congr' ?_ EventuallyEq.rfl
    filter_upwards [hGerm] with h hh
    rw [hh, (point_lens_plane_coordinates _ _).2, hA0]
    ring

/-- The two local semicubical germs occur also at the opposite axes, by the actual caustic
reflections, with the sign changes forced by the two coordinate reflections.
Math Workspace anchor: h-e6b087ab89c92f09 -/
theorem point_lens_caustic_opposite_cusp_germs {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    (∃ A B : ℝ → ℝ, ContDiffAt ℝ ⊤ A 0 ∧ ContDiffAt ℝ ⊤ B 0 ∧
      A 0 = 3 * γ / Real.sqrt (1 + γ) ∧ B 0 = 2 * γ * Real.sqrt (1 + γ) ∧
        ∀ᶠ h in 𝓝 (0 : ℝ), pointLensCausticPoint γ (Real.pi - h) = pointLensPlane
          (2 * γ / Real.sqrt (1 + γ) - (Real.sin h) ^ 2 * A ((Real.sin h) ^ 2))
          ((Real.sin h) ^ 3 * B ((Real.sin h) ^ 2))) ∧
    (∃ A B : ℝ → ℝ, ContDiffAt ℝ ⊤ A 0 ∧ ContDiffAt ℝ ⊤ B 0 ∧
      A 0 = 3 * γ / Real.sqrt (1 - γ) ∧ B 0 = 2 * γ * Real.sqrt (1 - γ) ∧
        ∀ᶠ h in 𝓝 (0 : ℝ), pointLensCausticPoint γ (-(Real.pi / 2 + h)) = pointLensPlane
          ((Real.sin h) ^ 3 * B ((Real.sin h) ^ 2))
          (-(2 * γ / Real.sqrt (1 - γ)) + (Real.sin h) ^ 2 * A ((Real.sin h) ^ 2))) := by
  constructor
  · obtain ⟨A, B, hA, hB, hA0, hB0, hGerm⟩ := point_lens_caustic_horizontal_cusp_germ hγ hγ₁
    refine ⟨A, B, hA, hB, hA0, hB0, ?_⟩
    filter_upwards [hGerm] with h hh
    rw [(point_lens_caustic_axis_reflections hγ hγ₁ h).2, hh,
      (point_lens_plane_coordinates _ _).1, (point_lens_plane_coordinates _ _).2]
    congr 1
    ring
  · obtain ⟨A, B, hA, hB, hA0, hB0, hGerm⟩ := point_lens_caustic_vertical_cusp_germ hγ hγ₁
    refine ⟨A, B, hA, hB, hA0, hB0, ?_⟩
    filter_upwards [hGerm] with h hh
    rw [(point_lens_caustic_axis_reflections hγ hγ₁ (Real.pi / 2 + h)).1, hh,
      (point_lens_plane_coordinates _ _).1, (point_lens_plane_coordinates _ _).2]
    congr 1
    ring

/-- Both first-order reductions in the uniform small-shear argument have quadratic errors.
Math Workspace anchor: h-90f77f41258b84bd -/
theorem point_lens_caustic_radial_first_order {γ : ℝ} (hγ : 0 < γ) (hHalf : γ ≤ 1 / 2) (φ : ℝ) :
    |pointLensCriticalS γ φ - (1 + γ * Real.cos (2 * φ))| ≤ γ ^ 2 ∧
      |pointLensCriticalRadius γ φ - (1 - γ * Real.cos (2 * φ) / 2)| ≤ 5 * γ ^ 2 := by
  let s := pointLensCriticalS γ φ
  let d := Real.sqrt s
  let D := 1 - γ ^ 2 * (Real.sin (2 * φ)) ^ 2
  let q := Real.sqrt D
  have hγ₁ : γ < 1 := by linarith
  obtain ⟨hLo, hHi⟩ := point_lens_caustic_s_bounds hγ hγ₁ φ
  have hs : 0 < s := (point_lens_critical_s_roots hγ hγ₁ φ).1
  have hTrig : (Real.sin (2 * φ)) ^ 2 ≤ 1 := by nlinarith only [Real.sin_sq_add_cos_sq (2 * φ), sq_nonneg (Real.cos (2 * φ))]
  have hQBound := mul_le_mul_of_nonneg_left hTrig (sq_nonneg γ)
  have hD : 0 ≤ D := by
    dsimp [D]
    nlinarith only [hQBound, mul_pos (sub_pos.mpr hγ₁) (show 0 < 1 + γ by positivity)]
  have hQS : q ^ 2 = D := Real.sq_sqrt hD
  have hFactor : (q - 1) * (q + 1) = -(γ ^ 2 * (Real.sin (2 * φ)) ^ 2) := by
    dsimp [D] at hQS
    nlinarith only [hQS]
  have hQAbs : |q - 1| * (q + 1) = γ ^ 2 * (Real.sin (2 * φ)) ^ 2 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ q + 1), ← abs_mul, hFactor, abs_neg, abs_of_nonneg (by positivity)]
  have hQ : |q - 1| ≤ γ ^ 2 := by
    nlinarith only [hQAbs, hQBound, mul_nonneg (abs_nonneg (q - 1)) (Real.sqrt_nonneg D)]
  have hSErr : |s - (1 + γ * Real.cos (2 * φ))| ≤ γ ^ 2 := by
    rwa [show s - (1 + γ * Real.cos (2 * φ)) = q - 1 by dsimp [s, q, D, pointLensCriticalS]; ring]
  have hd : 0 < d := Real.sqrt_pos.mpr hs
  have hdSq : d ^ 2 = s := Real.sq_sqrt hs.le
  have hDiff : (d - 1) * (d + 1) = s - 1 := by nlinarith only [hdSq]
  have hDiffAbs : |d - 1| * (d + 1) = |s - 1| := by rw [← abs_of_nonneg (by positivity : 0 ≤ d + 1), ← abs_mul, hDiff]
  have hSAbs : |s - 1| ≤ γ := abs_le.mpr ⟨by linarith only [hLo], by linarith only [hHi]⟩
  have hdAbs : |d - 1| ≤ γ := by nlinarith only [hDiffAbs, hSAbs, mul_nonneg (abs_nonneg (d - 1)) hd.le]
  have hdSmall := (sq_le_sq₀ (abs_nonneg (d - 1)) hγ.le).mpr hdAbs
  rw [sq_abs] at hdSmall
  have hdL : (1 / 2 : ℝ) ≤ d := (sq_le_sq₀ (by norm_num) hd.le).mp (by rw [hdSq]; nlinarith only [hLo, hHalf])
  have hdU : d ≤ 2 := (sq_le_sq₀ hd.le (by norm_num)).mp (by rw [hdSq]; nlinarith only [hHi, hHalf])
  have hRem : pointLensCriticalRadius γ φ - (1 - (s - 1) / 2) = (d - 1) ^ 2 * (d + 2) / (2 * d) := by
    change d⁻¹ - (1 - (s - 1) / 2) = _
    rw [← hdSq]
    field_simp [hd.ne']
    ring
  have hRemBound : |pointLensCriticalRadius γ φ - (1 - (s - 1) / 2)| ≤ 4 * γ ^ 2 := by
    rw [hRem, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    calc
      _ ≤ γ ^ 2 * 4 := mul_le_mul hdSmall (by linarith only [hdU]) (by positivity) (sq_nonneg γ)
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg γ) (show 0 ≤ 2 * d - 1 by linarith only [hdL])]
  refine ⟨hSErr, ?_⟩
  have hSplit : pointLensCriticalRadius γ φ - (1 - γ * Real.cos (2 * φ) / 2) =
      (pointLensCriticalRadius γ φ - (1 - (s - 1) / 2)) - (s - (1 + γ * Real.cos (2 * φ))) / 2 := by ring
  rw [hSplit]
  calc
    _ ≤ |pointLensCriticalRadius γ φ - (1 - (s - 1) / 2)| + |(s - (1 + γ * Real.cos (2 * φ))) / 2| := abs_sub _ _
    _ ≤ 5 * γ ^ 2 := by
      rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith only [hRemBound, hSErr, sq_nonneg γ]

end MathLibrary.MathematicalRelativity
