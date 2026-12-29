import MathLibrary.NumericalAnalysis.Quadrature.Stationary.Amplitude.Average
import MathLibrary.NumericalAnalysis.Quadrature.Stationary.Fresnel.Improper

/-! # The center value and tangent approximation in a quadratic phase -/

open Complex MeasureTheory Set intervalIntegral
open MathLibrary.NumericalAnalysis.Quadrature.Trapezoidal
open MathLibrary.NumericalAnalysis.Quadrature.Filon (wave_eq_exp)
open scoped Topology Interval

namespace MathLibrary.NumericalAnalysis.Quadrature.Stationary

noncomputable section

/-- The first derivative averaged along the segment out of the stationary point. -/
def centerSlope (first : ℝ → ℝ) (u : ℝ) : ℝ :=
  segmentAverage first (fun _ => 1) 0 u

/-- The derivative of the center slope, with the additional factor r in the integral. -/
def centerCurvature (second : ℝ → ℝ) (u : ℝ) : ℝ :=
  segmentAverage second id 0 u

private theorem contains_zero {A B : ℝ} (ha : 0 < A) (hb : 0 < B) : (0 : ℝ) ∈ Ioo (-A) B :=
  ⟨neg_lt_zero.mpr ha, hb⟩

private theorem center_slope_cont {ψ first second : ℝ → ℝ} {A B : ℝ}
    (ha : 0 < A) (hb : 0 < B) (sm : C2OnInterval ψ first second (-A) B) :
    ContinuousOn (centerSlope first) (Icc (-A) B) :=
  segmentAverage_continuousOn sm.continuous_first continuous_const
    (Ioo_subset_Icc_self (contains_zero ha hb))

private theorem center_curvature_cont {ψ first second : ℝ → ℝ} {A B : ℝ}
    (ha : 0 < A) (hb : 0 < B) (sm : C2OnInterval ψ first second (-A) B) :
    ContinuousOn (centerCurvature second) (Icc (-A) B) :=
  segmentAverage_continuousOn sm.continuous_second continuous_id (Ioo_subset_Icc_self (contains_zero ha hb))

private theorem center_slope_deriv {ψ first second : ℝ → ℝ} {A B u : ℝ}
    (ha : 0 < A) (hb : 0 < B) (sm : C2OnInterval ψ first second (-A) B) (hu : u ∈ Ioo (-A) B) :
    HasDerivAt (centerSlope first) (centerCurvature second u) u := by
  simpa only [centerSlope, centerCurvature, one_mul] using
    segmentAverage_deriv (w := fun _ : ℝ => 1) sm.continuous_first sm.continuous_second
      sm.deriv_first continuous_const
      (contains_zero ha hb) hu

/-- Math Workspace anchor: h-9793b05984cac56c
The amplitude is its central value plus u times the actual bounded mean slope. -/
theorem quadratic_center_decomposition {ψ first second : ℝ → ℝ} {A B u : ℝ}
    (ha : 0 < A) (hb : 0 < B) (sm : C2OnInterval ψ first second (-A) B) (hu : u ∈ Icc (-A) B) :
    ψ u = ψ 0 + u * centerSlope first u := by
  have split := segment_first_decomposition sm.continuous_f sm.continuous_first sm.deriv_f
    (contains_zero ha hb) hu
  simpa only [centerSlope, sub_zero] using (sub_eq_iff_eq_add.mp split).trans (add_comm _ _)

private theorem segment_first_abs {ψ first second : ℝ → ℝ} {A B M u : ℝ}
    (ha : 0 < A) (hb : 0 < B) (sm : C2OnInterval ψ first second (-A) B) (hu : u ∈ Icc (-A) B)
    (bound : ∀ t ∈ Icc (-A) B, |first t| ≤ M) : |centerSlope first u| ≤ M := by
  have zero := Ioo_subset_Icc_self (contains_zero ha hb)
  have integral_bound := segmentAverage_abs_bound (w := fun _ => 1) (G := fun _ => M)
    sm.continuous_first continuous_const continuous_const zero hu
    (fun r hr => bound _ (segment_closed zero hu hr))
  simpa [centerSlope, intervalIntegral.integral_const] using integral_bound

private theorem integral_linear_weight (M : ℝ) :
    (∫ r in (0 : ℝ)..1, |r| * M) = M / 2 := by
  have point (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) 1) : |r| * M = r * M := by
    rw [uIcc_of_le zero_le_one] at hr
    rw [abs_of_nonneg hr.1]
  calc
    _ = ∫ r in (0 : ℝ)..1, r * M := integral_congr point
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      norm_num
      ring

private theorem segment_second_abs {ψ first second : ℝ → ℝ} {A B M u : ℝ}
    (ha : 0 < A) (hb : 0 < B) (sm : C2OnInterval ψ first second (-A) B) (hu : u ∈ Icc (-A) B)
    (bound : ∀ t ∈ Icc (-A) B, |second t| ≤ M) : |centerCurvature second u| ≤ M / 2 := by
  have zero := Ioo_subset_Icc_self (contains_zero ha hb)
  have integral_bound := segmentAverage_abs_bound (w := id) (G := fun _ => M)
    sm.continuous_second continuous_id continuous_const zero hu
    (fun r hr => bound _ (segment_closed zero hu hr))
  exact integral_bound.trans_eq (integral_linear_weight M)

private theorem ordered_spans {A B : ℝ} (ha : 0 < A) (hb : 0 < B) : -A < B :=
  (neg_lt_zero.mpr ha).trans hb

private theorem amp_integrable {g : ℝ → ℝ} {a b : ℝ} (ab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (κ ω : ℝ) :
    IntervalIntegrable (fun u => (g u : ℂ) * quadraticWave κ ω u) volume a b :=
  ((Complex.continuous_ofReal.continuousOn.comp hg (mapsTo_univ _ _)).mul
    (quadraticWave_continuous κ ω).continuousOn).intervalIntegrable_of_Icc ab

private theorem norm_quadIntegral_le_integral_abs {g : ℝ → ℝ} {A B : ℝ}
    (κ ω : ℝ) (ab : -A ≤ B) : ‖quadraticIntegral g κ ω A B‖ ≤ ∫ u in -A..B, |g u| := by
  simpa only [quadraticIntegral, norm_mul, quadraticWave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
    using (intervalIntegral.norm_integral_le_integral_norm (f := fun t => (g t : ℂ) * quadraticWave κ ω t) ab)

private theorem norm_quadIntegral_le {g : ℝ → ℝ} {A B M : ℝ} (κ ω : ℝ) (ab : -A ≤ B)
    (hg : ContinuousOn g (Icc (-A) B)) (bound : ∀ x ∈ Icc (-A) B, |g x| ≤ M) :
    ‖quadraticIntegral g κ ω A B‖ ≤ M * (A + B) := by
  have scaled := intervalIntegral.integral_mono_on (μ := volume) ab (hg.abs.intervalIntegrable_of_Icc ab)
    (continuous_const.intervalIntegrable (-A) B) bound
  exact (norm_quadIntegral_le_integral_abs κ ω ab).trans (by
    simpa [intervalIntegral.integral_const, sub_neg_eq_add, mul_comm, add_comm] using scaled)

/-- Math Workspace anchor: h-9793b05984cac56c
Integration by parts absorbs the factor u into the derivative of the quadratic phase. -/
theorem quadratic_parts {g dg : ℝ → ℝ} {κ ω A B : ℝ} (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω)
    (ab : -A < B) (hg : ContinuousOn g (Icc (-A) B)) (hdg : ContinuousOn dg (Icc (-A) B))
    (hderiv : ∀ u ∈ Ioo (-A) B, HasDerivAt g (dg u) u) :
    quadraticIntegral (fun u => u * g u) κ ω A B =
      ((g B : ℂ) * quadraticWave κ ω B - (g (-A) : ℂ) * quadraticWave κ ω (-A) -
        quadraticIntegral dg κ ω A B) / quadraticSlope κ ω := by
  let s := quadraticSlope κ ω
  let p := fun u : ℝ => (g u : ℂ)
  let dp := fun u : ℝ => (dg u : ℂ)
  let v := quadraticWave κ ω
  let dv := fun u : ℝ => s * (u : ℂ) * v u
  have pcont : ContinuousOn p (uIcc (-A) B) := by
    rw [uIcc_of_le ab.le]
    exact Complex.continuous_ofReal.continuousOn.comp hg (mapsTo_univ _ _)
  have dpint : IntervalIntegrable dp volume (-A) B := by
    exact (Complex.continuous_ofReal.continuousOn.comp hdg (mapsTo_univ _ _)).intervalIntegrable_of_Icc ab.le
  have dvcont : Continuous dv := (continuous_const.mul Complex.continuous_ofReal).mul (quadraticWave_continuous κ ω)
  have eq := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    pcont (quadraticWave_continuous κ ω).continuousOn
    (fun u hu => (hderiv u (by simpa only [min_eq_left ab.le, max_eq_right ab.le] using hu)).ofReal_comp)
    (fun u _ => quadraticWave_deriv κ ω u) dpint (dvcont.intervalIntegrable (-A) B)
  change (∫ u in -A..B, p u * dv u) =
    p B * v B - p (-A) * v (-A) - quadraticIntegral dg κ ω A B at eq
  have factor : (∫ u in -A..B, p u * dv u) = s * quadraticIntegral (fun u => u * g u) κ ω A B := by
    calc
      _ = ∫ u in -A..B, s * ((Complex.ofReal (u * g u)) * v u) := by
        apply integral_congr
        intro u _
        dsimp [p, dv]
        rw [Complex.ofReal_mul]
        ring
      _ = _ := intervalIntegral.integral_const_mul s (fun u => (Complex.ofReal (u * g u)) * v u)
  apply (eq_div_iff (quadraticSlope_ne_zero hκ hω)).mpr
  rw [mul_comm, ← factor]
  exact eq

private theorem quadratic_parts_bound {g dg : ℝ → ℝ} {κ ω A B M : ℝ}
    (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω) (ab : -A < B)
    (hg : ContinuousOn g (Icc (-A) B)) (hdg : ContinuousOn dg (Icc (-A) B))
    (hderiv : ∀ u ∈ Ioo (-A) B, HasDerivAt g (dg u) u) (bound : ∀ u ∈ Icc (-A) B, |dg u| ≤ M) :
    ‖quadraticIntegral (fun u => u * g u) κ ω A B‖ ≤ (|g (-A)| + |g B| + M * (A + B)) / ω := by
  rw [quadratic_parts hκ hω ab hg hdg hderiv, norm_div, quadraticSlope_norm hκ hω]
  apply div_le_div_of_nonneg_right _ hω.le
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_)
    (norm_quadIntegral_le κ ω ab.le hdg bound))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, quadraticWave_norm, mul_one]
  rw [add_comm]

private theorem quadraticIntegral_sub {f g : ℝ → ℝ} {A B : ℝ} (ab : -A ≤ B)
    (hf : ContinuousOn f (Icc (-A) B)) (hg : ContinuousOn g (Icc (-A) B)) (κ ω : ℝ) :
    quadraticIntegral f κ ω A B - quadraticIntegral g κ ω A B =
      quadraticIntegral (fun u => f u - g u) κ ω A B := by
  unfold quadraticIntegral
  rw [← intervalIntegral.integral_sub (amp_integrable ab hf κ ω) (amp_integrable ab hg κ ω)]
  apply integral_congr
  intro x _
  change (f x : ℂ) * quadraticWave κ ω x - (g x : ℂ) * quadraticWave κ ω x =
    Complex.ofReal (f x - g x) * quadraticWave κ ω x
  rw [Complex.ofReal_sub, sub_mul]

private theorem abs_sup_bound {f : ℝ → ℝ} {a b t : ℝ} (cont : ContinuousOn f (Icc a b))
    (ht : t ∈ Icc a b) : |f t| ≤ sSup ((fun x => |f x|) '' Icc a b) :=
  le_csSup (isCompact_Icc.image_of_continuousOn cont.abs).bddAbove ⟨t, ht, rfl⟩

/-- The explicit stationary-phase remainder for bounded first and second derivatives. -/
theorem quadratic_stationary_bound {ψ first second : ℝ → ℝ} {κ ω A B M₁ M₂ : ℝ}
    (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω) (ha : 0 < A) (hb : 0 < B)
    (sm : C2OnInterval ψ first second (-A) B)
    (bound₁ : ∀ u ∈ Icc (-A) B, |first u| ≤ M₁) (bound₂ : ∀ u ∈ Icc (-A) B, |second u| ≤ M₂) :
    ‖quadraticIntegral ψ κ ω A B - fresnelMain κ ω * (ψ 0 : ℂ)‖ ≤
      (2 * |ψ 0| * (A⁻¹ + B⁻¹) + 2 * M₁ + (A + B) * M₂ / 2) / ω := by
  let g := centerSlope first
  let dg := centerCurvature second
  let ab := ordered_spans ha hb
  have cg := center_slope_cont ha hb sm
  have cdg := center_curvature_cont ha hb sm
  have hderiv (u : ℝ) (hu : u ∈ Ioo (-A) B) : HasDerivAt g (dg u) u :=
    center_slope_deriv ha hb sm hu
  have bound_g : ∀ u ∈ Icc (-A) B, |g u| ≤ M₁ := fun _ hu => segment_first_abs ha hb sm hu bound₁
  have bound_dg : ∀ u ∈ Icc (-A) B, |dg u| ≤ M₂ / 2 := fun _ hu => segment_second_abs ha hb sm hu bound₂
  have remainder := quadratic_parts_bound hκ hω ab cg cdg hderiv bound_dg
  have rem_bound : ‖quadraticIntegral (fun u => u * g u) κ ω A B‖ ≤
      (2 * M₁ + (A + B) * M₂ / 2) / ω := by
    refine remainder.trans (div_le_div_of_nonneg_right ?_ hω.le)
    nlinarith [bound_g (-A) (left_mem_Icc.mpr ab.le), bound_g B (right_mem_Icc.mpr ab.le)]
  have const_eq : quadraticIntegral (fun _ => ψ 0) κ ω A B = (ψ 0 : ℂ) * fresnelMoment κ ω A B :=
    intervalIntegral.integral_const_mul (ψ 0 : ℂ) (quadraticWave κ ω)
  have reduce : quadraticIntegral ψ κ ω A B - (ψ 0 : ℂ) * fresnelMoment κ ω A B =
      quadraticIntegral (fun u => u * g u) κ ω A B := by
    rw [← const_eq, quadraticIntegral_sub ab.le sm.continuous_f continuousOn_const]
    apply integral_congr
    intro u hu
    rw [uIcc_of_le ab.le] at hu
    change (Complex.ofReal (ψ u - ψ 0)) * quadraticWave κ ω u =
      (Complex.ofReal (u * g u)) * quadraticWave κ ω u
    rw [quadratic_center_decomposition ha hb sm hu, add_sub_cancel_left]
  have split : quadraticIntegral ψ κ ω A B - fresnelMain κ ω * (ψ 0 : ℂ) =
      (ψ 0 : ℂ) * (fresnelMoment κ ω A B - fresnelMain κ ω) + quadraticIntegral (fun u => u * g u) κ ω A B := by
    rw [← reduce]
    ring
  rw [split]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (add_le_add (mul_le_mul_of_nonneg_left (fresnel_truncation_bound hκ hω ha hb) (abs_nonneg _))
    rem_bound).trans_eq (by ring)

/-- Math Workspace anchor: h-9793b05984cac56c
The two exact supremum norms in the source give Theorem 16.2. -/
theorem quadratic_stationary_remainder {ψ first second : ℝ → ℝ} {κ ω A B : ℝ}
    (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω) (ha : 0 < A) (hb : 0 < B)
    (sm : C2OnInterval ψ first second (-A) B) :
    let M₁ := sSup ((fun t => |first t|) '' Icc (-A) B)
    let M₂ := sSup ((fun t => |second t|) '' Icc (-A) B)
    ‖quadraticIntegral ψ κ ω A B - fresnelMain κ ω * (ψ 0 : ℂ)‖ ≤
      (2 * |ψ 0| * (A⁻¹ + B⁻¹) + 2 * M₁ + (A + B) * M₂ / 2) / ω :=
  quadratic_stationary_bound hκ hω ha hb sm
    (fun _ hu => abs_sup_bound sm.continuous_first hu)
    (fun _ hu => abs_sup_bound sm.continuous_second hu)


/-- The second derivative controls changes of the extended first derivative on the closed interval. -/
theorem first_derivative_lipschitz {ψ first second : ℝ → ℝ} {a b M : ℝ} (ab : a < b)
    (sm : C2OnInterval ψ first second a b) (bound : ∀ t ∈ Icc a b, |second t| ≤ M)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |first y - first x| ≤ M * |y - x| := by
  have within (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt first (second t) (Icc a b) t :=
    (sm.second_within ab ht).congr_of_mem
      (fun u hu => ((sm.first_within ab hu).derivWithin (uniqueDiffOn_Icc ab u hu)).symm) ht
  simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    within (fun u hu => by rw [Real.norm_eq_abs]; exact bound u hu) hx hy

private theorem centered_slope_bound {ψ first second : ℝ → ℝ} {A B M u : ℝ}
    (ha : 0 < A) (hb : 0 < B) (sm : C2OnInterval ψ first second (-A) B) (hu : u ∈ Icc (-A) B)
    (bound : ∀ t ∈ Icc (-A) B, |second t| ≤ M) :
    |centerSlope first u - first 0| ≤ M * |u| / 2 := by
  have zero := Ioo_subset_Icc_self (contains_zero ha hb)
  have inside (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : r * u ∈ Icc (-A) B := by
    simpa only [sub_zero, zero_add] using segment_closed zero hu hr
  have adj : ContinuousOn (fun r : ℝ => first (r * u)) (Icc (0 : ℝ) 1) :=
    sm.continuous_first.comp (by fun_prop) inside
  have subtract :
      segmentAverage (fun x => first x - first 0) (fun _ => 1) 0 u =
        centerSlope first u - first 0 := by
    simp only [segmentAverage, centerSlope, one_mul, sub_zero, zero_add]
    rw [intervalIntegral.integral_sub (adj.intervalIntegrable_of_Icc zero_le_one)
      (continuous_const.intervalIntegrable 0 1), intervalIntegral.integral_const, sub_zero, one_smul]
  rw [← subtract]
  have estimate := segmentAverage_abs_bound (w := fun _ => 1) (G := fun r => r * (M * |u|))
    (sm.continuous_first.sub continuousOn_const) continuous_const
    (continuous_id.mul continuous_const) zero hu (fun r hr => by
      simp only [sub_zero, zero_add]
      have point := first_derivative_lipschitz (ordered_spans ha hb) sm bound zero (inside r hr)
      rw [sub_zero, abs_mul, abs_of_nonneg hr.1] at point
      exact point.trans_eq (by ring))
  refine estimate.trans_eq ?_
  rw [← integral_linear_weight (M * |u|)]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le zero_le_one] at hr
  simp [abs_of_nonneg hr.1]

/-- The tangent fit has the two stated bounds, for any bound on the second derivative. -/
theorem quadratic_fitted_bound {ψ first second : ℝ → ℝ} {κ ω A B M : ℝ}
    (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω) (ha : 0 < A) (hb : 0 < B)
    (sm : C2OnInterval ψ first second (-A) B) (bound : ∀ t ∈ Icc (-A) B, |second t| ≤ M) :
    ‖quadraticIntegral ψ κ ω A B - fittedRule ψ first κ ω A B‖ ≤
      M * min ((A ^ 3 + B ^ 3) / 6) ((A + B) / ω) := by
  let q := fun u => centerSlope first u - first 0
  let dq := centerCurvature second
  let r := fun u => ψ u - (ψ 0 + first 0 * u)
  have ab := ordered_spans ha hb
  have split (u : ℝ) (hu : u ∈ Icc (-A) B) : r u = u * q u := by
    change ψ u - (ψ 0 + first 0 * u) = u * (centerSlope first u - first 0)
    rw [quadratic_center_decomposition ha hb sm hu]
    ring
  have tangent_cont : Continuous (fun u : ℝ => ψ 0 + first 0 * u) := by fun_prop
  have residual_cont : ContinuousOn r (Icc (-A) B) :=
    sm.continuous_f.sub tangent_cont.continuousOn
  have error : quadraticIntegral ψ κ ω A B - fittedRule ψ first κ ω A B =
      quadraticIntegral r κ ω A B :=
    quadraticIntegral_sub ab.le sm.continuous_f tangent_cont.continuousOn κ ω
  have M0 : 0 ≤ M := (abs_nonneg _).trans (bound 0 (Ioo_subset_Icc_self (contains_zero ha hb)))
  rw [error, mul_min_of_nonneg _ _ M0]
  apply le_min
  · have point (u : ℝ) (hu : u ∈ Icc (-A) B) : |r u| ≤ M / 2 * u ^ 2 := by
      rw [split u hu, abs_mul]
      calc
        _ ≤ |u| * (M * |u| / 2) :=
          mul_le_mul_of_nonneg_left (centered_slope_bound ha hb sm hu bound) (abs_nonneg _)
        _ = _ := by rw [← sq_abs u]; ring
    have qcont : Continuous (fun u : ℝ => M / 2 * u ^ 2) := by fun_prop
    refine (norm_quadIntegral_le_integral_abs κ ω ab.le).trans
      ((intervalIntegral.integral_mono_on ab.le (residual_cont.abs.intervalIntegrable_of_Icc ab.le)
        (qcont.intervalIntegrable _ _) point).trans_eq ?_)
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  · have eq : quadraticIntegral r κ ω A B = quadraticIntegral (fun u => u * q u) κ ω A B := by
      apply integral_congr
      intro u hu
      rw [uIcc_of_le ab.le] at hu
      change Complex.ofReal (r u) * quadraticWave κ ω u =
        Complex.ofReal (u * q u) * quadraticWave κ ω u
      rw [split u hu]
    rw [eq]
    have qc : ContinuousOn q (Icc (-A) B) := (center_slope_cont ha hb sm).sub continuousOn_const
    have qd : ∀ u ∈ Ioo (-A) B, HasDerivAt q (dq u) u :=
      fun u hu => (center_slope_deriv ha hb sm hu).sub_const (first 0)
    have proof_bound := quadratic_parts_bound hκ hω ab qc (center_curvature_cont ha hb sm) qd
      (fun u hu => segment_second_abs ha hb sm hu bound)
    refine proof_bound.trans ?_
    have left := centered_slope_bound ha hb sm (left_mem_Icc.mpr ab.le) bound
    have right := centered_slope_bound ha hb sm (right_mem_Icc.mpr ab.le) bound
    rw [abs_neg, abs_of_pos ha] at left
    rw [abs_of_pos hb] at right
    rw [show M * ((A + B) / ω) = M * (A + B) / ω by ring]
    apply div_le_div_of_nonneg_right _ hω.le
    change |centerSlope first (-A) - first 0| + |centerSlope first B - first 0| + M / 2 * (A + B) ≤ _
    nlinarith

/-- Math Workspace anchor: h-3e320f2392e2914a
Proposition 16.4 with the exact supremum of the absolute second derivative. -/
theorem quadratic_fitted_error {ψ first second : ℝ → ℝ} {κ ω A B : ℝ}
    (hκ : κ = -1 ∨ κ = 1) (hω : 0 < ω) (ha : 0 < A) (hb : 0 < B)
    (sm : C2OnInterval ψ first second (-A) B) :
    let M := sSup ((fun t => |second t|) '' Icc (-A) B)
    ‖quadraticIntegral ψ κ ω A B - fittedRule ψ first κ ω A B‖ ≤
      M * min ((A ^ 3 + B ^ 3) / 6) ((A + B) / ω) :=
  quadratic_fitted_bound hκ hω ha hb sm (fun _ hu => abs_sup_bound sm.continuous_second hu)

private theorem square_smooth {a b : ℝ} :
    C2OnInterval (fun u => u ^ 2) (fun u => 2 * u) (fun _ => 2) a b where
  continuous_f := (continuous_id.pow 2).continuousOn
  continuous_first := (continuous_const.mul continuous_id).continuousOn
  continuous_second := continuousOn_const
  deriv_f := fun u _ => by simpa using (hasDerivAt_id u).pow 2
  deriv_first := fun u _ => by simpa using (hasDerivAt_id u).const_mul (2 : ℝ)

/-- Math Workspace anchor: h-8a4703135bb489d0
The vanishing fitted rule and both exact error constants in Exercise 16.4. -/
theorem square_fitted_exercise {ω : ℝ} (hω : 0 < ω) :
    fittedRule (fun u => u ^ 2) (fun u => 2 * u) 1 ω 1 1 = 0 ∧
      ‖quadraticIntegral (fun u => u ^ 2) 1 ω 1 1‖ ≤ min (2 / 3) (4 / ω) := by
  have zero : fittedRule (fun u => u ^ 2) (fun u => 2 * u) 1 ω 1 1 = 0 := by
    simp [fittedRule, quadraticIntegral]
  have error := quadratic_fitted_bound (A := 1) (B := 1) (M := 2) (Or.inr rfl) hω
    (by norm_num) (by norm_num) square_smooth (fun _ _ => by norm_num)
  rw [zero, sub_zero, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at error
  refine ⟨zero, error.trans_eq ?_⟩
  congr 1 <;> ring

/-- Math Workspace anchor: h-f020f650fc520cde
The exact endpoint formula before extracting the first nonzero asymptotic term. -/
theorem square_integral_exact {ω : ℝ} (hω : 0 < ω) :
    quadraticIntegral (fun u => u ^ 2) 1 ω 1 1 =
      (2 * quadraticWave 1 ω 1 - fresnelMoment 1 ω 1 1) / quadraticSlope 1 ω := by
  have parts := quadratic_parts (g := id) (dg := fun _ => 1) (Or.inr rfl) hω
    (A := 1) (B := 1) (by norm_num) continuous_id.continuousOn continuousOn_const
    (fun u _ => hasDerivAt_id u)
  have even : quadraticWave 1 ω (-1) = quadraticWave 1 ω 1 := quadraticWave_even 1 ω 1
  simp only [id_eq, ← pow_two, Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_one_mul,
    sub_neg_eq_add, even] at parts
  have one_integral : quadraticIntegral (fun _ => 1) 1 ω 1 1 = fresnelMoment 1 ω 1 1 := by
    simp [quadraticIntegral, fresnelMoment]
  rw [one_integral] at parts
  simpa only [two_mul] using parts

/-- Math Workspace anchor: h-f020f650fc520cde
The leading endpoint term is nonzero and the explicit remainder decays as ω⁻³ᐟ². -/
theorem square_endpoint_asymptotic {ω : ℝ} (hω : 1 ≤ ω) :
    let leading := 2 * quadraticWave 1 ω 1 / quadraticSlope 1 ω
    ‖leading‖ = 2 / ω ∧
      ‖quadraticIntegral (fun u => u ^ 2) 1 ω 1 1 - leading‖ ≤
        (Real.sqrt (2 * Real.pi) + 4) / (ω * Real.sqrt ω) := by
  have wp : 0 < ω := zero_lt_one.trans_le hω
  have rpos := Real.sqrt_pos.mpr wp
  have sqrt_le : Real.sqrt ω ≤ ω := by
    have lower := Real.one_le_sqrt.mpr hω
    nlinarith [Real.sq_sqrt wp.le, mul_nonneg (sub_nonneg.mpr lower) rpos.le]
  have tail := fresnel_truncation_bound (A := 1) (B := 1) (Or.inr rfl) wp (by norm_num) (by norm_num)
  have fbound : ‖fresnelMoment 1 ω 1 1‖ ≤ (Real.sqrt (2 * Real.pi) + 4) / Real.sqrt ω := by
    have est := norm_add_le (fresnelMoment 1 ω 1 1 - fresnelMain 1 ω) (fresnelMain 1 ω)
    rw [sub_add_cancel] at est
    refine est.trans ?_
    have tail' : ‖fresnelMoment 1 ω 1 1 - fresnelMain 1 ω‖ ≤ 4 / ω :=
      tail.trans_eq (by norm_num; ring)
    have tail'' := tail'.trans (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) rpos sqrt_le)
    calc
      ‖fresnelMoment 1 ω 1 1 - fresnelMain 1 ω‖ + ‖fresnelMain 1 ω‖ ≤
          4 / Real.sqrt ω + Real.sqrt (2 * Real.pi / ω) := by
        rw [fresnelMain_norm]
        exact add_le_add tail'' le_rfl
      _ = _ := by
        rw [Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi)]
        ring
  dsimp
  constructor
  · rw [norm_div, norm_mul, quadraticWave_norm, mul_one, quadraticSlope_norm (Or.inr rfl) wp]
    norm_num
  · rw [square_integral_exact wp]
    have difference :
        (2 * quadraticWave 1 ω 1 - fresnelMoment 1 ω 1 1) / quadraticSlope 1 ω -
          2 * quadraticWave 1 ω 1 / quadraticSlope 1 ω =
          -fresnelMoment 1 ω 1 1 / quadraticSlope 1 ω := by ring
    rw [difference, norm_div, norm_neg, quadraticSlope_norm (Or.inr rfl) wp]
    exact (div_le_div_of_nonneg_right fbound wp.le).trans_eq (by ring)


end
end MathLibrary.NumericalAnalysis.Quadrature.Stationary
