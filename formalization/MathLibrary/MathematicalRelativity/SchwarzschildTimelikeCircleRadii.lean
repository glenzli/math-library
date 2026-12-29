import MathLibrary.MathematicalRelativity.SchwarzschildTimelikeCircularData

/-! # Two circular radii at fixed timelike angular momentum -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set
open scoped Topology

/-- Realization of a circular radius by a future unit proper-time
geodesic with the exact fixed angular momentum.
Math Workspace anchor: h-d3c5f19cd9eef5fb -/
def IsSchwarzschildTimelikeCircularRadius (M ℓ r : ℝ) : Prop :=
  ∃ X : SchwarzschildEquatorialCurve, (∀ s, X.radius s = r) ∧
    ∀ s, IsSchwarzschildEquatorialAffineAt M X s ∧
      schwarzschildEquatorialMetric M (X.radius s) (X.tangent s) (X.tangent s) = 1 ∧
      0 < schwarzschildEquatorialEnergy M X s ∧
      schwarzschildEquatorialAngularMomentum X s = ℓ

/-- The scalar radius equation characterizes actual circular timelike
geodesics, not merely roots of an effective potential.
Math Workspace anchor: h-d3c5f19cd9eef5fb -/
theorem schwarzschild_timelike_circular_radius_iff {M ℓ r : ℝ} (hM : 0 < M) :
    IsSchwarzschildTimelikeCircularRadius M ℓ r ↔
      3 * M < r ∧ ℓ ^ 2 * (r - 3 * M) = M * r ^ 2 := by
  constructor
  · rintro ⟨X,hR,hX⟩
    have hRad : X.radius = fun _ => r := funext hR
    have hDerivative : deriv X.radius = fun _ => 0 := by rw [hRad,deriv_const']
    have hV : deriv X.radius 0 = 0 := by rw [hDerivative]
    have hA : HasDerivAt (deriv X.radius) 0 0 := by rw [hDerivative]; exact hasDerivAt_const _ _
    have h := schwarzschild_timelike_circle_actual_data hM X (hX 0).1 (hX 0).2.1 hV hA
    dsimp only at h
    rw [hR 0,(hX 0).2.2.2] at h
    exact ⟨h.1,(eq_div_iff (sub_pos.mpr h.1).ne').1 h.2.1⟩
  · rintro ⟨hr,hL⟩
    have hEx : 2 * M < r := (show 2 * M < 3 * M by linarith).trans hr
    have hPos : 0 < r := (show 0 < 2 * M by positivity).trans hEx
    have hD : 0 < r - 3 * M := sub_pos.mpr hr
    have hN : 0 < r - 2 * M := sub_pos.mpr hEx
    let e := Real.sqrt ((r - 2 * M) ^ 2 / (r * (r - 3 * M)))
    have he : 0 < e := Real.sqrt_pos.mpr (by positivity)
    have hE2 : e ^ 2 = (r - 2 * M) ^ 2 / (r * (r - 3 * M)) := Real.sq_sqrt (by positivity)
    have hL2 := (eq_div_iff hD.ne').2 hL
    obtain ⟨hSta,hEnergy⟩ := (schwarzschild_timelike_circular_conditions hM hEx).2 ⟨hr,hL2,hE2⟩
    refine ⟨schwarzschildConstantRadiusCurve M r e ℓ 0 0,fun _ => rfl,fun s => ?_⟩
    obtain ⟨hGeo,hNorm,hE,hAngular⟩ :=
      schwarzschild_constant_radius_geodesic hM hEx hEnergy hSta 0 0 s
    exact ⟨hGeo,hNorm,by rw [hE]; exact he,hAngular⟩

/-- The two explicit quadratic roots are realized by actual circular
geodesics and lie strictly on opposite sides of six masses.
Math Workspace anchor: h-d3c5f19cd9eef5fb -/
theorem schwarzschild_timelike_two_circular_radii {M ℓ : ℝ} (hM : 0 < M)
    (hHigh : 12 * M ^ 2 < ℓ ^ 2) :
    let D := ℓ ^ 4 - 12 * M ^ 2 * ℓ ^ 2
    let inner := (ℓ ^ 2 - Real.sqrt D) / (2 * M)
    let outer := (ℓ ^ 2 + Real.sqrt D) / (2 * M)
    3 * M < inner ∧ inner < 6 * M ∧ 6 * M < outer ∧
      ∀ r, IsSchwarzschildTimelikeCircularRadius M ℓ r ↔ r = inner ∨ r = outer := by
  intro D inner outer
  let A := ℓ ^ 2
  have hTwo : 0 < 2 * M := by positivity
  have hA : 0 < A := (by positivity : 0 < 12 * M ^ 2).trans hHigh
  have hD : 0 < D := by
    have hIdentity : D = A * (A - 12 * M ^ 2) := by dsimp only [D,A]; ring
    rw [hIdentity]
    exact mul_pos hA (sub_pos.mpr hHigh)
  let s := Real.sqrt D
  have hs : 0 < s := Real.sqrt_pos.mpr hD
  have hSq : s ^ 2 = D := Real.sq_sqrt hD.le
  have hAbove : s < A - 6 * M ^ 2 := by
    have hRight : 0 ≤ A - 6 * M ^ 2 := by dsimp [A]; nlinarith only [hHigh,sq_nonneg M]
    apply (sq_lt_sq₀ hs.le hRight).1
    rw [hSq]
    dsimp only [D,A]
    nlinarith only [pow_pos hM 4]
  have hBelow : A - 12 * M ^ 2 < s := by
    apply (sq_lt_sq₀ (sub_nonneg.mpr hHigh.le) hs.le).1
    rw [hSq]
    have hp : 0 < 12 * M ^ 2 * (A - 12 * M ^ 2) :=
      mul_pos (by positivity) (sub_pos.mpr hHigh)
    dsimp only [D,A] at hp ⊢
    nlinarith only [hp]
  have hInner : 3 * M < inner := by
    apply (lt_div_iff₀ hTwo).2
    change 3 * M * (2 * M) < A - s
    nlinarith only [hAbove]
  have hInner6 : inner < 6 * M := by
    apply (div_lt_iff₀ hTwo).2
    change A - s < 6 * M * (2 * M)
    nlinarith only [hBelow]
  have hOuter6 : 6 * M < outer := by
    apply (lt_div_iff₀ hTwo).2
    change 6 * M * (2 * M) < A + s
    nlinarith only [hHigh,hs]
  have hPoly (r : ℝ) : (2 * M * r - A) ^ 2 - D =
      4 * M * (M * r ^ 2 - ℓ ^ 2 * (r - 3 * M)) := by
    dsimp only [A,D]
    ring
  have hRoot1 : 2 * M * inner - A = -s := by
    change 2 * M * ((A - s) / (2 * M)) - A = -s
    field_simp
    ring
  have hRoot2 : 2 * M * outer - A = s := by
    change 2 * M * ((A + s) / (2 * M)) - A = s
    field_simp
    ring
  refine ⟨hInner,hInner6,hOuter6,?_⟩
  intro r
  rw [schwarzschild_timelike_circular_radius_iff hM]
  constructor
  · rintro ⟨_,hCurve⟩
    have hC : (2 * M * r - A) ^ 2 = D := by
      have h := hPoly r
      rw [← hCurve,sub_self,mul_zero] at h
      exact sub_eq_zero.mp h
    have hFactor : (2 * M * r - A - s) * (2 * M * r - A + s) = 0 := by
      nlinarith only [hC,hSq]
    rcases mul_eq_zero.mp hFactor with h | h
    · right
      apply (eq_div_iff hTwo.ne').2
      change r * (2 * M) = A + s
      nlinarith only [h]
    · left
      apply (eq_div_iff hTwo.ne').2
      change r * (2 * M) = A - s
      nlinarith only [h]
  · intro h
    have hReal : 3 * M < r := by
      rcases h with rfl | rfl
      · exact hInner
      · exact (show 3 * M < 6 * M by linarith).trans hOuter6
    have hsquare : (2 * M * r - A) ^ 2 = D := by
      rcases h with rfl | rfl
      · rw [hRoot1,neg_sq,hSq]
      · rw [hRoot2,hSq]
    have hx := hPoly r
    rw [hsquare,sub_self] at hx
    have hZero := (mul_eq_zero.mp hx.symm).resolve_left (mul_ne_zero (by norm_num) hM.ne')
    exact ⟨hReal,(sub_eq_zero.mp hZero).symm⟩

/-- Below the threshold no actual timelike circular radius exists. At
equality the single circular radius is exactly six masses.
Math Workspace anchor: h-d3c5f19cd9eef5fb -/
theorem schwarzschild_timelike_circular_at_and_below_threshold {M ℓ : ℝ} (hM : 0 < M) :
    (ℓ ^ 2 < 12 * M ^ 2 → ∀ r, ¬IsSchwarzschildTimelikeCircularRadius M ℓ r) ∧
    (ℓ ^ 2 = 12 * M ^ 2 → ∀ r, IsSchwarzschildTimelikeCircularRadius M ℓ r ↔ r = 6 * M) := by
  have hIdentity (r : ℝ) (h : ℓ ^ 2 * (r - 3 * M) = M * r ^ 2) :
      (ℓ ^ 2 - 12 * M ^ 2) * (r - 3 * M) = M * (r - 6 * M) ^ 2 := by
    linear_combination h
  constructor
  · intro hLow r hReal
    obtain ⟨hr,hEquation⟩ := (schwarzschild_timelike_circular_radius_iff hM).1 hReal
    have hx : (ℓ ^ 2 - 12 * M ^ 2) * (r - 3 * M) < 0 :=
      mul_neg_of_neg_of_pos (sub_neg.mpr hLow) (sub_pos.mpr hr)
    rw [hIdentity r hEquation] at hx
    exact (mul_nonneg hM.le (sq_nonneg _)).not_gt hx
  · intro hEq r
    rw [schwarzschild_timelike_circular_radius_iff hM]
    constructor
    · rintro ⟨_,hEquation⟩
      have h := hIdentity r hEquation
      rw [hEq,sub_self,zero_mul] at h
      have hz := (mul_eq_zero.mp h.symm).resolve_left hM.ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
    · rintro rfl
      refine ⟨by linarith,?_⟩
      rw [hEq]
      ring

/-- The required squared angular momentum as a function of the circular
radius with positive mass.
Math Workspace anchor: h-d3c5f19cd9eef5fb -/
def schwarzschildTimelikeCircularMomentSq (M r : ℝ) : ℝ := M * r ^ 2 / (r - 3 * M)

/-- Comparison to the critical absolute angular momentum is exactly
comparison of the squares used by the radial equation.
Math Workspace anchor: h-d3c5f19cd9eef5fb -/
theorem schwarzschild_timelike_circular_moment_threshold {M ℓ : ℝ} (hM : 0 < M) :
    (Real.sqrt 12 * M < |ℓ| ↔ 12 * M ^ 2 < ℓ ^ 2) ∧
      (|ℓ| = Real.sqrt 12 * M ↔ ℓ ^ 2 = 12 * M ^ 2) ∧
      (|ℓ| < Real.sqrt 12 * M ↔ ℓ ^ 2 < 12 * M ^ 2) := by
  have hp : 0 ≤ Real.sqrt 12 * M := by positivity
  have hS : (Real.sqrt 12 * M) ^ 2 = 12 * M ^ 2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
  constructor
  · rw [← sq_lt_sq₀ hp (abs_nonneg _),hS,sq_abs]
  constructor
  · rw [← sq_eq_sq₀ (abs_nonneg _) hp,hS,sq_abs]
  · rw [← sq_lt_sq₀ (abs_nonneg _) hp,hS,sq_abs]

/-- The exact slope of the circular angular momentum profile on the
admissible radius interval.
Math Workspace anchor: h-d3c5f19cd9eef5fb -/
theorem schwarzschild_timelike_circular_moment_hasDerivAt (M : ℝ) {r : ℝ} (hr : r ≠ 3 * M) :
    HasDerivAt (schwarzschildTimelikeCircularMomentSq M) (M * r * (r - 6 * M) / (r - 3 * M) ^ 2) r := by
  have h := ((hasDerivAt_pow 2 r).const_mul M).div ((hasDerivAt_id r).sub_const (3 * M)) (sub_ne_zero.mpr hr)
  convert h using 1
  simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp
  ring

/-- The squared-momentum profile decreases to the marginal orbit and
increases thereafter.
Math Workspace anchor: h-d3c5f19cd9eef5fb -/
theorem schwarzschild_timelike_circular_moment_monotonicity {M : ℝ} (hM : 0 < M) :
    StrictAntiOn (schwarzschildTimelikeCircularMomentSq M) (Ioc (3 * M) (6 * M)) ∧
      StrictMonoOn (schwarzschildTimelikeCircularMomentSq M) (Ici (6 * M)) ∧
      schwarzschildTimelikeCircularMomentSq M (6 * M) = 12 * M ^ 2 := by
  have h3 : 0 < 3 * M := by positivity
  have h36 : 3 * M < 6 * M := by linarith
  refine ⟨?_,?_,?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
      (fun r hr => (schwarzschild_timelike_circular_moment_hasDerivAt M hr.1.ne').continuousAt.continuousWithinAt)
    intro r hr
    rw [interior_Ioc] at hr
    rw [(schwarzschild_timelike_circular_moment_hasDerivAt M hr.1.ne').deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hM (h3.trans hr.1)) (sub_neg.mpr hr.2))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hr.1.ne'))
  · apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun r hr => (schwarzschild_timelike_circular_moment_hasDerivAt M (h36.trans_le hr).ne').continuousAt.continuousWithinAt)
    intro r hr
    rw [interior_Ici] at hr
    have hR := h36.trans hr
    rw [(schwarzschild_timelike_circular_moment_hasDerivAt M hR.ne').deriv]
    exact div_pos (mul_pos (mul_pos hM (h3.trans hR)) (sub_pos.mpr hr))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr hR.ne'))
  · unfold schwarzschildTimelikeCircularMomentSq
    field_simp
    ring

/-- The squared-momentum profile diverges at both ends of the admissible
radius interval.
Math Workspace anchor: h-d3c5f19cd9eef5fb -/
theorem schwarzschild_timelike_circular_moment_endpoints {M : ℝ} (hM : 0 < M) :
    Tendsto (schwarzschildTimelikeCircularMomentSq M) (𝓝[>] (3 * M)) atTop ∧
      Tendsto (schwarzschildTimelikeCircularMomentSq M) atTop atTop := by
  have h3 : 0 < 3 * M := by positivity
  constructor
  · refine tendsto_atTop.2 (fun bound => ?_)
    let A := |bound| + 1
    let δ := (9 * M ^ 3) / A
    have hA : 0 < A := by dsimp [A]; positivity
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hAbove : ∀ᶠ r in 𝓝[>] (3 * M), 3 * M < r := self_mem_nhdsWithin
    have hBefore : ∀ᶠ r in 𝓝 (3 * M), r < 3 * M + δ :=
      Iio_mem_nhds (by linarith)
    filter_upwards [hAbove,hBefore.filter_mono nhdsWithin_le_nhds] with r hr hBefore
    have hDist : r - 3 * M < 9 * M ^ 3 / A := by dsimp [δ] at hBefore; linarith
    have hLT := (lt_div_iff₀ hA).1 hDist
    have hPower := (sq_le_sq₀ h3.le (h3.trans hr).le).2 hr.le
    have hNum : 9 * M ^ 3 ≤ M * r ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hPower hM.le]
    have hValue : A < schwarzschildTimelikeCircularMomentSq M r := by
      apply (lt_div_iff₀ (sub_pos.mpr hr)).2
      calc
        _ = (r - 3 * M) * A := mul_comm _ _
        _ < 9 * M ^ 3 := hLT
        _ ≤ _ := hNum
    exact ((le_abs_self bound).trans (by dsimp [A]; linarith)).trans hValue.le
  · have h : Tendsto (fun r : ℝ => M * r) atTop atTop := tendsto_id.const_mul_atTop hM
    refine tendsto_atTop_mono' _ ?_ h
    filter_upwards [eventually_gt_atTop (3 * M)] with r hr
    apply (le_div_iff₀ (sub_pos.mpr hr)).2
    have hR := h3.trans hr
    have ha : r - 3 * M ≤ r := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left ha (mul_nonneg hM.le hR.le)]

end

end MathLibrary.MathematicalRelativity
