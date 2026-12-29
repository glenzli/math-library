import MathLibrary.NumericalAnalysis.Quadrature.Stationary.Coordinate.Coordinate
import MathLibrary.NumericalAnalysis.Quadrature.Stationary.Amplitude.Bound
import MathLibrary.NumericalAnalysis.Quadrature.Filon.Phase.Straightening

/-! # The single stationary point of a general real phase -/

open Complex Filter MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Interpolation
open MathLibrary.NumericalAnalysis.Quadrature.Filon
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal
open scoped Topology Interval

namespace MathLibrary.NumericalAnalysis.Quadrature.Stationary

noncomputable section

private theorem wave_quadratic_phase {ω κ y u : ℝ} :
    wave ω (y + κ * u ^ 2 / 2) = wave ω y * quadraticWave κ ω u := by
  rw [wave_eq_exp, wave_eq_exp, quadraticWave_eq_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Math Workspace anchor: h-4b467962e3d99391
The full complex oscillatory integral is transported to the quadratic coordinate. -/
theorem stationaryQuadratic_change_variable {f φ u u₁ u₂ v : ℝ → ℝ} {a b c κ : ℝ}
    (ab : a < b) (usm : C2OnInterval u u₁ u₂ a b)
    (u₁pos : ∀ x ∈ Icc a b, 0 < u₁ x) (inverse : PhaseInverse u u₁ v a b)
    (fc : ContinuousOn f (Icc a b)) (phase : ∀ x ∈ Icc a b, φ x = φ c + κ * u x ^ 2 / 2) (ω : ℝ) :
    (∫ x in a..b, (f x : ℂ) * wave ω (φ x)) =
      wave ω (φ c) * quadraticIntegral (straightenedAmplitude f u₁ v) κ ω (-u a) (u b) := by
  let ψ := straightenedAmplitude f u₁ v
  let g := fun y : ℝ => (ψ y : ℂ) * quadraticWave κ ω y
  have ψc : ContinuousOn ψ (uIcc (u a) (u b)) :=
    (fc.comp inverse.continuous inverse.maps).div
      (usm.continuous_first.comp inverse.continuous inverse.maps)
      (fun _ hy => (u₁pos _ (inverse.maps hy)).ne')
  have gc : ContinuousOn g (u '' uIcc a b) := by
    rw [uIcc_of_le ab.le, inverse.image]
    exact (Complex.continuous_ofReal.continuousOn.comp ψc (mapsTo_univ _ _)).mul
      (quadraticWave_continuous κ ω).continuousOn
  have change_of_var := intervalIntegral.integral_deriv_smul_comp'' (g := g)
    (by simpa only [uIcc_of_le ab.le] using usm.continuous_f)
    (fun x hx => (usm.deriv_f x
      (by simpa only [min_eq_left ab.le, max_eq_right ab.le] using hx)).hasDerivWithinAt)
    (by simpa only [uIcc_of_le ab.le] using usm.continuous_first) gc
  change (∫ x in a..b, (f x : ℂ) * wave ω (φ x)) =
    wave ω (φ c) * ∫ y in -(-u a)..u b, g y
  rw [neg_neg, ← change_of_var]
  refine Eq.trans ?_ (intervalIntegral.integral_const_mul (wave ω (φ c)) _)
  apply integral_congr
  intro x hx
  rw [uIcc_of_le ab.le] at hx
  change (f x : ℂ) * wave ω (φ x) =
    wave ω (φ c) * ((u₁ x : ℂ) *
      (Complex.ofReal (f (v (u x)) / u₁ (v (u x))) * quadraticWave κ ω (u x)))
  rw [phase x hx, wave_quadratic_phase, inverse.backward x hx, ← mul_assoc (u₁ x : ℂ),
    ← Complex.ofReal_mul, mul_comm (u₁ x), div_mul_cancel₀ _ (u₁pos x hx).ne']
  ring

/-- The dimensional leading term in the original variable. -/
def stationaryPhaseMain (f φ : ℝ → ℝ) (κ second c ω : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (ω * φ c + κ * Real.pi / 4) * I) *
    (f c : ℂ) * (Real.sqrt (2 * Real.pi / (ω * |second|)) : ℂ)

private theorem main_of_change {f φ : ℝ → ℝ} {κ second c ω : ℝ} (hω : 0 < ω) :
    stationaryPhaseMain f φ κ second c ω =
      wave ω (φ c) * (fresnelMain κ ω * Complex.ofReal (f c / Real.sqrt |second|)) := by
  have sqrt_eq : Real.sqrt (2 * Real.pi / (ω * |second|)) =
      Real.sqrt (2 * Real.pi / ω) / Real.sqrt |second| := by
    rw [← div_div, Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi / ω)]
  simp only [stationaryPhaseMain, fresnelMain, wave_eq_exp, sqrt_eq]
  have phase_eq :
      Complex.ofReal (ω * φ c + κ * Real.pi / 4) * I =
        (ω : ℂ) * (φ c : ℂ) * I + (κ : ℂ) * ((Real.pi / 4 : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [phase_eq, Complex.exp_add, Complex.ofReal_div (f c), Complex.ofReal_div (Real.sqrt (2 * Real.pi / ω))]
  ring

/-- Math Workspace anchor: h-4b467962e3d99391
The general nondegenerate stationary phase main term with a fixed reciprocal-frequency remainder. -/
theorem stationary_phase_main {f first second φ : ℝ → ℝ} {d : ℕ → ℝ → ℝ} {a b c : ℝ}
    (amp : C2OnInterval f first second a b) (phase : ClosedIntervalDerivatives φ d 5 a b)
    (hc : c ∈ Ioo a b) (singular : ∀ x ∈ Icc a b, d 1 x = 0 ↔ x = c) (curved : d 2 c ≠ 0) :
    ∃ κ C : ℝ, (κ = -1 ∨ κ = 1) ∧ κ * d 2 c = |d 2 c| ∧ 0 ≤ C ∧
      ∀ ω > 0, ‖(∫ x in a..b, (f x : ℂ) * wave ω (φ x)) -
        stationaryPhaseMain f φ κ (d 2 c) c ω‖ ≤ C / ω := by
  obtain ⟨κ, sk, sign⟩ : ∃ κ : ℝ, (κ = -1 ∨ κ = 1) ∧ κ * d 2 c = |d 2 c| := by
    rcases lt_or_gt_of_ne curved with neg | pos
    · exact ⟨-1, Or.inl rfl, by rw [abs_of_neg neg, neg_one_mul]⟩
    · exact ⟨1, Or.inr rfl, by rw [abs_of_pos pos, one_mul]⟩
  let u := stationaryCoordinate (d 2) κ c
  obtain ⟨u₁, u₂, u₃, usm, u₃c, u₃d, u₁pos, u₁center, phase_eq⟩ :=
    stationaryCoordinate_regular phase hc singular sk sign curved
  change C2OnInterval u u₁ u₂ a b at usm
  have ab := hc.1.trans hc.2
  have um : StrictMonoOn u (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) usm.continuous_f
    intro x hx
    rw [interior_Icc] at hx
    rw [(usm.deriv_f x hx).deriv]
    exact u₁pos x (Ioo_subset_Icc_self hx)
  have hcm := Ioo_subset_Icc_self hc
  have ucenter : u c = 0 := by simp [u, stationaryCoordinate]
  have alo : u a < 0 := (um (left_mem_Icc.mpr ab.le) hcm hc.1).trans_eq ucenter
  have bhi : 0 < u b := ucenter.symm.trans_lt (um hcm (right_mem_Icc.mpr ab.le) hc.2)
  have order := alo.trans bhi
  let A := -u a
  let B := u b
  have ha : 0 < A := neg_pos.mpr alo
  have hb : 0 < B := bhi
  have unz (x : ℝ) (hx : x ∈ Icc a b) : u₁ x ≠ 0 := (u₁pos x hx).ne'
  obtain ⟨v, inverse⟩ := phase_inverse_exists ab usm unz
  let ψ := straightenedAmplitude f u₁ v
  obtain ⟨ψ₁, ψ₂, ψ_sm⟩ := straightened_amplitude_smooth amp usm u₃c u₃d unz inverse
  have smooth : C2OnInterval ψ ψ₁ ψ₂ (-A) B := by
    simpa only [A, B, neg_neg, min_eq_left order.le, max_eq_right order.le] using ψ_sm
  have vzero : v 0 = c := by
    simpa only [ucenter] using inverse.backward c hcm
  have ψzero : ψ 0 = f c / Real.sqrt |d 2 c| := by
    simp only [ψ, straightenedAmplitude, vzero, u₁center]
  let M₁ := sSup ((fun t => |ψ₁ t|) '' Icc (-A) B)
  let M₂ := sSup ((fun t => |ψ₂ t|) '' Icc (-A) B)
  let R := 2 * |ψ 0| * (A⁻¹ + B⁻¹) + 2 * M₁ + (A + B) * M₂ / 2
  refine ⟨κ, max 0 R, sk, sign, le_max_left _ _, ?_⟩
  intro ω hω
  rw [stationaryQuadratic_change_variable ab usm u₁pos inverse amp.continuous_f phase_eq ω,
    main_of_change hω, ← ψzero, ← mul_sub, norm_mul, wave_norm, one_mul]
  exact (quadratic_stationary_remainder sk hω ha hb smooth).trans
    (div_le_div_of_nonneg_right (le_max_right 0 R) hω.le)

private def exercisePhase (x : ℝ) : ℝ := 3 - 2 * (x - 1) ^ 2

private def exerciseJet (n : ℕ) (x : ℝ) : ℝ :=
  match n with
  | 0 => exercisePhase x
  | 1 => -4 * (x - 1)
  | 2 => -4
  | _ => 0

private theorem exercise_phase_smooth : ClosedIntervalDerivatives exercisePhase exerciseJet 5 0 4 where
  value := rfl
  continuous := by
    intro k hk
    interval_cases k <;> unfold exerciseJet exercisePhase <;> dsimp <;> fun_prop
  next := by
    intro k hk x _
    interval_cases k
    · change HasDerivAt exercisePhase (-4 * (x - 1)) x
      unfold exercisePhase
      convert ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul 2).const_sub 3 using 1
      simp only [id_eq]
      ring
    · change HasDerivAt (fun x : ℝ => -4 * (x - 1)) (-4) x
      simpa using ((hasDerivAt_id x).sub_const 1).const_mul (-4 : ℝ)
    · exact hasDerivAt_const x (-4)
    · exact hasDerivAt_const x 0
    · exact hasDerivAt_const x 0

/-- Math Workspace anchor: h-07e9fdbc57e2334a
The source's stationary point is unique on the closed interval and bends downward. -/
theorem negative_quadratic_stationary_point :
    (∀ x ∈ Icc (0 : ℝ) 4, -4 * (x - 1) = 0 ↔ x = 1) ∧ (-4 : ℝ) < 0 := by
  refine ⟨fun x _ => ?_, by norm_num⟩
  constructor <;> intro h <;> linarith

/-- Math Workspace anchor: h-f62939cbdfad5e8c
Exercise 16.2 has the prescribed negative curvature and the actual oscillatory leading term. -/
theorem negative_quadratic_exercise :
    (∀ x ∈ Icc (0 : ℝ) 4, -4 * (x - 1) = 0 ↔ x = 1) ∧
    (-4 : ℝ) < 0 ∧ ∃ C ≥ (0 : ℝ), ∀ ω > (0 : ℝ),
      ‖(∫ x in (0 : ℝ)..4, ((1 + x : ℝ) : ℂ) * wave ω (3 - 2 * (x - 1) ^ 2)) -
        Complex.exp (Complex.ofReal (3 * ω - Real.pi / 4) * I) * (Real.sqrt (2 * Real.pi / ω) : ℂ)‖ ≤ C / ω := by
  let f := fun x : ℝ => 1 + x
  have amp : C2OnInterval f (fun _ => 1) (fun _ => 0) 0 4 :=
    ⟨(continuous_const.add continuous_id).continuousOn, continuousOn_const, continuousOn_const,
      fun x _ => (hasDerivAt_id x).const_add 1, fun x _ => hasDerivAt_const x 1⟩
  have hc : (1 : ℝ) ∈ Ioo 0 4 := ⟨by norm_num, by norm_num⟩
  obtain ⟨κ, C, _, sign, hC, bound⟩ := stationary_phase_main amp exercise_phase_smooth hc
    negative_quadratic_stationary_point.1 (by norm_num [exerciseJet])
  have neg_sign : κ = -1 := by
    change κ * (-4) = |(-4 : ℝ)| at sign
    norm_num at sign
    linarith
  refine ⟨negative_quadratic_stationary_point.1, negative_quadratic_stationary_point.2, C, hC, ?_⟩
  intro ω hω
  have actual := bound ω hω
  rw [neg_sign] at actual
  have term :
      stationaryPhaseMain f exercisePhase (-1) (exerciseJet 2 1) 1 ω =
        Complex.exp (Complex.ofReal (3 * ω - Real.pi / 4) * I) * (Real.sqrt (2 * Real.pi / ω) : ℂ) := by
    unfold stationaryPhaseMain exercisePhase exerciseJet f
    norm_num
    have scale : Real.sqrt (2 * Real.pi / (ω * 4)) = Real.sqrt (2 * Real.pi / ω) / 2 := by
      rw [← div_div, Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi / ω), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [scale, Complex.ofReal_div]
    push_cast
    rw [show (ω : ℂ) * 3 + -(Real.pi : ℂ) / 4 = 3 * (ω : ℂ) - (Real.pi : ℂ) / 4 by ring]
    ring
  rw [term] at actual
  exact actual

end
end MathLibrary.NumericalAnalysis.Quadrature.Stationary
