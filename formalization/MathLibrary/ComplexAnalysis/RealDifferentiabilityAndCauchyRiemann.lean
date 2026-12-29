import MathLibrary.Analysis.PartialDerivativeCriterion
import MathLibrary.ComplexAnalysis.ComplexDerivativeBasics

/-! # Real differentiability and the sufficient Cauchy–Riemann criterion -/

namespace MathLibrary.ComplexAnalysis

open Complex Filter Set Asymptotics
open scoped BigOperators Topology

private theorem hasDerivAt_iff_increment_quotient {f : ℂ → ℂ} {z L : ℂ} :
    HasDerivAt f L z ↔ Tendsto (fun h : ℂ => (f (z + h) - f z) / h) (𝓝[≠] 0) (𝓝 L) := by
  simp only [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, ← div_eq_inv_mul]

/-- The same radius keeps the increment in the open domain and controls its whole complex quotient. -/
theorem hasDerivWithinAt_open_iff_increment_epsilon_delta {f : ℂ → ℂ} {s : Set ℂ} {z L : ℂ}
    (hs : IsOpen s) (hz : z ∈ s) :
    HasDerivWithinAt f L s z ↔ ∀ ε > 0, ∃ δ > 0, ∀ h : ℂ, 0 < ‖h‖ → ‖h‖ < δ →
      z + h ∈ s ∧ ‖(f (z + h) - f z) / h - L‖ < ε := by
  have hnhds : s ∈ 𝓝 z := hs.mem_nhds hz
  have hwithin : HasDerivWithinAt f L s z ↔ HasDerivAt f L z :=
    ⟨fun h => h.hasDerivAt hnhds, HasDerivAt.hasDerivWithinAt⟩
  rw [hwithin, hasDerivAt_iff_increment_quotient, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro hlim ε hε
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨d, hd, hdist⟩ := hlim ε hε
    refine ⟨min r d, lt_min hr hd, fun h hpos hlt => ?_⟩
    have hmem : z + h ∈ Metric.ball z r := by
      simpa only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left] using hlt.trans_le (min_le_left r d)
    have hsmall : dist h 0 < d := by simpa only [dist_zero_right] using hlt.trans_le (min_le_right r d)
    refine ⟨hball hmem, ?_⟩
    simpa only [dist_eq_norm] using hdist (show h ∈ ({0}ᶜ : Set ℂ) from norm_pos_iff.mp hpos) hsmall
  · intro hlim ε hε
    obtain ⟨d, hd, hdist⟩ := hlim ε hε
    refine ⟨d, hd, fun h hn hlt => ?_⟩
    simpa only [dist_eq_norm] using (hdist h (norm_pos_iff.mpr hn) (by simpa only [dist_zero_right] using hlt)).2

/-- Holomorphicity on an open set is the existence of the punctured difference-quotient limit at each point. -/
theorem differentiableOn_complex_open_iff_increment_limits {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) :
    DifferentiableOn ℂ f s ↔ ∀ z ∈ s, ∃ L : ℂ,
      Tendsto (fun h : ℂ => (f (z + h) - f z) / h) (𝓝[≠] 0) (𝓝 L) := by
  constructor
  · intro hf z hz
    refine ⟨deriv f z, hasDerivAt_iff_increment_quotient.mp ?_⟩
    exact ((hf z hz).differentiableAt (hs.mem_nhds hz)).hasDerivAt
  · intro hf z hz
    obtain ⟨L, hL⟩ := hf z hz
    exact (hasDerivAt_iff_increment_quotient.mpr hL).differentiableAt.differentiableWithinAt

/-- Holomorphicity near a point is holomorphicity on some open disk centered there. -/
theorem differentiableOn_complex_ball_iff_eventually {f : ℂ → ℂ} {z : ℂ} :
    (∃ r > 0, DifferentiableOn ℂ f (Metric.ball z r)) ↔ ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w := by
  constructor
  · rintro ⟨r, hr, hf⟩
    filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    exact (hf w hw).differentiableAt (Metric.isOpen_ball.mem_nhds hw)
  · intro hf
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hf
    exact ⟨r, hr, fun w hw => (hball hw).differentiableWithinAt⟩

/-- The real-linear map with the two coordinate coefficients in Definition 1.4. -/
noncomputable def realCoordinateLinear (a b : ℝ) : ℂ →L[ℝ] ℝ := a • reCLM + b • imCLM

@[simp] theorem realCoordinateLinear_apply (a b : ℝ) (h : ℂ) :
    realCoordinateLinear a b h = a * h.re + b * h.im := by
  simp [realCoordinateLinear, smul_eq_mul]

private theorem realCoordinateLinear_eq (A : ℂ →L[ℝ] ℝ) : realCoordinateLinear (A 1) (A I) = A := by
  apply ContinuousLinearMap.ext
  intro h
  have hcoords : h.re • (1 : ℂ) + h.im • I = h := by
    simpa only [Complex.real_smul, mul_one] using Complex.re_add_im h
  calc
    realCoordinateLinear (A 1) (A I) h = A (h.re • (1 : ℂ) + h.im • I) := by
      rw [realCoordinateLinear_apply, map_add, map_smul, map_smul]
      simp only [smul_eq_mul]
      ring
    _ = A h := congrArg A hcoords

/-- The real derivative with coefficients `a,b` is equivalent to the normalized remainder limit. -/
theorem hasFDerivAt_realCoordinateLinear_iff_remainder {g : ℂ → ℝ} {z : ℂ} {a b : ℝ} :
    HasFDerivAt g (realCoordinateLinear a b) z ↔
      Tendsto (fun h : ℂ => |g (z + h) - g z - (a * h.re + b * h.im)| / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  let R (h : ℂ) := g (z + h) - g z - (a * h.re + b * h.im)
  let q (h : ℂ) := |R h| / ‖h‖
  have hq : q 0 = 0 := by simp [q]
  have hzero (h : ℂ) (hh : ‖h‖ = 0) : ‖R h‖ = 0 := by
    rw [norm_eq_zero.mp hh]
    simp [R]
  change HasFDerivAt g (realCoordinateLinear a b) z ↔ Tendsto q (𝓝[≠] 0) (𝓝 0)
  calc
    HasFDerivAt g (realCoordinateLinear a b) z ↔ R =o[𝓝 0] fun h => h := by
      simpa only [R, realCoordinateLinear_apply] using
        (hasFDerivAt_iff_isLittleO_nhds_zero (f := g) (x := z) (f' := realCoordinateLinear a b))
    _ ↔ (fun h : ℂ => ‖R h‖) =o[𝓝 0] fun h : ℂ => ‖h‖ := isLittleO_norm_norm.symm
    _ ↔ Tendsto q (𝓝 0) (𝓝 0) := by
      simpa only [q, Real.norm_eq_abs] using (isLittleO_iff_tendsto (l := 𝓝 (0 : ℂ)) hzero)
    _ ↔ Tendsto q (𝓝[≠] 0) (𝓝 0) := by
      simpa only [ContinuousAt, hq] using (continuousAt_iff_punctured_nhds (f := q) (a := (0 : ℂ)))

/-- Real differentiability on the plane is existence of the two coefficients of the remainder formula. -/
theorem differentiableAt_real_iff_coordinate_remainder {g : ℂ → ℝ} {z : ℂ} :
    DifferentiableAt ℝ g z ↔ ∃ a b : ℝ,
      Tendsto (fun h : ℂ => |g (z + h) - g z - (a * h.re + b * h.im)| / ‖h‖) (𝓝[≠] 0) (𝓝 0) := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A 1, A I, hasFDerivAt_realCoordinateLinear_iff_remainder.mp ?_⟩
    rwa [realCoordinateLinear_eq]
  · rintro ⟨a, b, hab⟩
    exact (hasFDerivAt_realCoordinateLinear_iff_remainder.mpr hab).differentiableAt

private theorem mk_eq_real_add_imaginary (a b : ℝ) : (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * I :=
  (Complex.re_add_im ⟨a, b⟩).symm

/-- The coefficients of the real derivative give the two ordinary real partial derivatives. -/
theorem realCoordinateLinear_hasDerivAt_partials {g : ℂ → ℝ} {z : ℂ} {a b : ℝ}
    (hg : HasFDerivAt g (realCoordinateLinear a b) z) :
    HasDerivAt (fun x : ℝ => g ⟨x, z.im⟩) a z.re ∧ HasDerivAt (fun y : ℝ => g ⟨z.re, y⟩) b z.im := by
  have hbase : HasFDerivAt g (realCoordinateLinear a b) ((z.re : ℂ) + (z.im : ℂ) * I) := by
    simpa only [Complex.re_add_im] using hg
  have hembed (t : ℝ) : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using (Complex.ofRealCLM.hasDerivAt (x := t))
  have hx : HasDerivAt (fun t : ℝ => (t : ℂ) + (z.im : ℂ) * I) 1 z.re :=
    (hembed z.re).add_const _
  have hy : HasDerivAt (fun t : ℝ => (z.re : ℂ) + (t : ℂ) * I) I z.im := by
    simpa only [one_mul] using ((hembed z.im).mul_const I).const_add (z.re : ℂ)
  exact ⟨by simpa [Function.comp_def, mk_eq_real_add_imaginary] using hbase.comp_hasDerivAt z.re hx,
    by simpa [Function.comp_def, mk_eq_real_add_imaginary] using hbase.comp_hasDerivAt z.im hy⟩

/-- A complex-valued function is real differentiable exactly when both real components are. -/
theorem differentiableAt_real_iff_components {f : ℂ → ℂ} {z : ℂ} :
    DifferentiableAt ℝ f z ↔ DifferentiableAt ℝ (fun w => (f w).re) z ∧
      DifferentiableAt ℝ (fun w => (f w).im) z := by
  constructor
  · intro hf
    exact ⟨reCLM.differentiableAt.comp z hf, imCLM.differentiableAt.comp z hf⟩
  · rintro ⟨hu, hv⟩
    have hu' := ofRealCLM.differentiableAt.comp z hu
    have hv' := ofRealCLM.differentiableAt.comp z hv
    have heq : (fun w : ℂ => ((f w).re : ℂ) + ((f w).im : ℂ) * I) = f :=
      funext fun w => Complex.re_add_im (f w)
    rw [← heq]
    exact hu'.add (hv'.mul_const I)

/-- Math Workspace anchor: h-dc8552f538a45b0d
The Cauchy–Riemann equations combine the two real remainders into a complex derivative. -/
theorem hasDerivAt_of_coordinateCauchyRiemann {f : ℂ → ℂ} {z : ℂ} {ux uy vx vy : ℝ}
    (hu : HasFDerivAt (fun w => (f w).re) (realCoordinateLinear ux uy) z)
    (hv : HasFDerivAt (fun w => (f w).im) (realCoordinateLinear vx vy) z)
    (hux : ux = vy) (huy : uy = -vx) : HasDerivAt f ((ux : ℂ) + (vx : ℂ) * I) z := by
  let A : ℂ := (ux : ℂ) + (vx : ℂ) * I
  have hre (h : ℂ) : (f (z + h) - f z - h * A).re =
      (f (z + h)).re - (f z).re - (ux * h.re + uy * h.im) := by
    simp [A, Complex.mul_re, Complex.mul_im, huy]
    ring
  have him (h : ℂ) : (f (z + h) - f z - h * A).im =
      (f (z + h)).im - (f z).im - (vx * h.re + vy * h.im) := by
    simp [A, Complex.mul_re, Complex.mul_im, ← hux]
    ring
  have hu' := hasFDerivAt_iff_isLittleO_nhds_zero.mp hu
  have hv' := hasFDerivAt_iff_isLittleO_nhds_zero.mp hv
  rw [hasDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  filter_upwards [isLittleO_iff.mp hu' (half_pos hε), isLittleO_iff.mp hv' (half_pos hε)] with h hru hrv
  change ‖f (z + h) - f z - h * A‖ ≤ ε * ‖h‖
  calc
    _ ≤ |(f (z + h) - f z - h * A).re| + |(f (z + h) - f z - h * A).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ ε / 2 * ‖h‖ + ε / 2 * ‖h‖ := by
      rw [hre, him]
      exact add_le_add (by simpa only [Real.norm_eq_abs, realCoordinateLinear_apply] using hru)
        (by simpa only [Real.norm_eq_abs, realCoordinateLinear_apply] using hrv)
    _ = ε * ‖h‖ := by ring

/-- Math Workspace anchor: h-dc8552f538a45b0d
Given both real component derivatives, complex differentiability is equivalent to both equations. -/
theorem differentiableAt_complex_iff_coordinateCauchyRiemann {f : ℂ → ℂ} {z : ℂ} {ux uy vx vy : ℝ}
    (hu : HasFDerivAt (fun w => (f w).re) (realCoordinateLinear ux uy) z)
    (hv : HasFDerivAt (fun w => (f w).im) (realCoordinateLinear vx vy) z) :
    DifferentiableAt ℂ f z ↔ ux = vy ∧ uy = -vx := by
  constructor
  · intro hf
    obtain ⟨cx, cy, dx, dy⟩ := complexDerivative_coordinatePartials hf.hasDerivAt
    obtain ⟨hux, huy⟩ := realCoordinateLinear_hasDerivAt_partials hu
    obtain ⟨hvx, hvy⟩ := realCoordinateLinear_hasDerivAt_partials hv
    exact ⟨(hux.unique cx).trans (dy.unique hvy), (huy.unique cy).trans (congrArg Neg.neg (dx.unique hvx))⟩
  · rintro ⟨hux, huy⟩
    exact (hasDerivAt_of_coordinateCauchyRiemann hu hv hux huy).differentiableAt

/-- The real partial of a real-valued function in the horizontal coordinate. -/
noncomputable def realPartialX (g : ℂ → ℝ) (z : ℂ) : ℝ := deriv (fun x : ℝ => g ⟨x, z.im⟩) z.re

/-- The real partial of a real-valued function in the vertical coordinate. -/
noncomputable def realPartialY (g : ℂ → ℝ) (z : ℂ) : ℝ := deriv (fun y : ℝ => g ⟨z.re, y⟩) z.im

private noncomputable def complexCoordinates : ℂ ≃L[ℝ] (Fin 2 → ℝ) :=
  Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

/-- Math Workspace anchor: h-dc8552f538a45b0d
The real derivative follows from coordinate partials that exist nearby and are continuous at the point. -/
theorem hasFDerivAt_of_continuous_real_partials {g : ℂ → ℝ} {z : ℂ}
    (hx : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (fun t : ℝ => g ⟨t, w.im⟩) w.re)
    (hy : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ (fun t : ℝ => g ⟨w.re, t⟩) w.im)
    (hcx : ContinuousAt (realPartialX g) z) (hcy : ContinuousAt (realPartialY g) z) :
    HasFDerivAt g (realCoordinateLinear (realPartialX g z) (realPartialY g z)) z := by
  let e := complexCoordinates
  let G (w : Fin 2 → ℝ) := g (e.symm w)
  let p (i : Fin 2) (w : Fin 2 → ℝ) := if i = 0 then realPartialX g (e.symm w) else realPartialY g (e.symm w)
  have he (w : Fin 2 → ℝ) : e.symm w = ⟨w 0, w 1⟩ := rfl
  have he₀ (w : ℂ) : e w 0 = w.re := rfl
  have he₁ (w : ℂ) : e w 1 = w.im := rfl
  have hcont : ContinuousAt e.symm (e z) := e.symm.continuous.continuousAt
  have hto : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by simpa only [e.symm_apply_apply] using hcont.tendsto
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hpartial : ∀ᶠ w in 𝓝 (e z), ∀ i,
      HasDerivAt (fun t : ℝ => G (Function.update w i t)) (p i w) (w i) := by
    filter_upwards [hto.eventually hx, hto.eventually hy] with w hwx hwy
    intro i
    fin_cases i
    · simpa [G, p, he, hne.symm, realPartialX] using hwx.hasDerivAt
    · simpa [G, p, he, hne, realPartialY] using hwy.hasDerivAt
  have hcx' : ContinuousAt (realPartialX g) (e.symm (e z)) := by simpa only [e.symm_apply_apply] using hcx
  have hcy' : ContinuousAt (realPartialY g) (e.symm (e z)) := by simpa only [e.symm_apply_apply] using hcy
  have hpcont (i : Fin 2) : ContinuousAt (p i) (e z) := by
    fin_cases i
    · simpa [p, Function.comp_def] using hcx'.comp hcont
    · simpa [p, Function.comp_def] using hcy'.comp hcont
  have hG := MathLibrary.Analysis.hasFDerivAt_of_continuousAt_coordinate_partials hpartial hpcont
  have h := hG.comp z e.hasFDerivAt
  have heq : G ∘ e = g := by
    funext w
    simp [G]
  rw [heq] at h
  convert h using 1
  apply ContinuousLinearMap.ext
  intro w
  simp [p, Fin.sum_univ_two, he₀, he₁, smul_eq_mul]

/-- Both real coordinate partials exist on the set and are continuous there. -/
structure HasContinuousRealPartialsOn (g : ℂ → ℝ) (s : Set ℂ) : Prop where
  differentiableX : ∀ z ∈ s, DifferentiableAt ℝ (fun t : ℝ => g ⟨t, z.im⟩) z.re
  differentiableY : ∀ z ∈ s, DifferentiableAt ℝ (fun t : ℝ => g ⟨z.re, t⟩) z.im
  continuousX : ContinuousOn (realPartialX g) s
  continuousY : ContinuousOn (realPartialY g) s

theorem HasContinuousRealPartialsOn.hasFDerivAt {g : ℂ → ℝ} {s : Set ℂ} {z : ℂ}
    (hg : HasContinuousRealPartialsOn g s) (hs : IsOpen s) (hz : z ∈ s) :
    HasFDerivAt g (realCoordinateLinear (realPartialX g z) (realPartialY g z)) z := by
  have hnhds := hs.mem_nhds hz
  refine hasFDerivAt_of_continuous_real_partials ?_ ?_
    ((hg.continuousX z hz).continuousAt hnhds) ((hg.continuousY z hz).continuousAt hnhds)
  · filter_upwards [hnhds] with w hw
    exact hg.differentiableX w hw
  · filter_upwards [hnhds] with w hw
    exact hg.differentiableY w hw

/-- Math Workspace anchor: h-dc8552f538a45b0d
Continuous coordinate partials and the Cauchy–Riemann equations give holomorphicity on an open set. -/
theorem differentiableOn_complex_of_continuous_CauchyRiemann {s : Set ℂ} {f : ℂ → ℂ}
    (hs : IsOpen s) (hu : HasContinuousRealPartialsOn (fun w => (f w).re) s)
    (hv : HasContinuousRealPartialsOn (fun w => (f w).im) s)
    (hcr : ∀ z ∈ s, realPartialX (fun w => (f w).re) z = realPartialY (fun w => (f w).im) z ∧
      realPartialY (fun w => (f w).re) z = -realPartialX (fun w => (f w).im) z) : DifferentiableOn ℂ f s := by
  intro z hz
  exact (hasDerivAt_of_coordinateCauchyRiemann (hu.hasFDerivAt hs hz) (hv.hasFDerivAt hs hz)
    (hcr z hz).1 (hcr z hz).2).differentiableAt.differentiableWithinAt

/-- The real-valued counterexample in Example 3, viewed as a complex-valued function. -/
noncomputable def vanishingPartialsExample (z : ℂ) : ℂ := (↑(z.re * z.im / ‖z‖) : ℂ)

@[simp] theorem vanishingPartialsExample_zero : vanishingPartialsExample 0 = 0 := by
  simp [vanishingPartialsExample]

/-- Math Workspace anchor: h-63b8b851f3807db0
The four real partial derivatives exist and equal zero at the origin. -/
theorem vanishingPartialsExample_partials_at_zero :
    HasDerivAt (fun x : ℝ => (vanishingPartialsExample ⟨x, 0⟩).re) 0 0 ∧
      HasDerivAt (fun y : ℝ => (vanishingPartialsExample ⟨0, y⟩).re) 0 0 ∧
      HasDerivAt (fun x : ℝ => (vanishingPartialsExample ⟨x, 0⟩).im) 0 0 ∧
      HasDerivAt (fun y : ℝ => (vanishingPartialsExample ⟨0, y⟩).im) 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa [vanishingPartialsExample] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- Math Workspace anchor: h-63b8b851f3807db0
The counterexample satisfies the norm bound in the source. -/
theorem norm_vanishingPartialsExample_le (z : ℂ) : ‖vanishingPartialsExample z‖ ≤ ‖z‖ / 2 := by
  by_cases hz : z = 0
  · simp [hz]
  have habs : 2 * |z.re * z.im| ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, abs_mul]
    nlinarith [sq_nonneg (|z.re| - |z.im|), sq_abs z.re, sq_abs z.im]
  rw [vanishingPartialsExample, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (norm_nonneg z), div_le_iff₀ (norm_pos_iff.mpr hz)]
  nlinarith

/-- Math Workspace anchor: h-63b8b851f3807db0
The counterexample is continuous at the origin. -/
theorem continuousAt_vanishingPartialsExample : ContinuousAt vanishingPartialsExample 0 := by
  rw [ContinuousAt, vanishingPartialsExample_zero]
  apply squeeze_zero_norm norm_vanishingPartialsExample_le
  simpa only [norm_zero, zero_div] using
    ((continuous_norm.div_const 2).continuousAt (x := (0 : ℂ))).tendsto

/-- Math Workspace anchor: h-63b8b851f3807db0
On the real axis the difference quotient is zero. -/
theorem vanishingPartialsExample_real_quotient (t : ℝ) : vanishingPartialsExample (t : ℂ) / (t : ℂ) = 0 := by
  simp [vanishingPartialsExample]

/-- The diagonal increment used in the proof in Example 3. -/
noncomputable def partialsExampleDiagonal (t : ℝ) : ℂ := (t : ℂ) * (1 + I)

private theorem norm_one_add_I : ‖(1 + I : ℂ)‖ = Real.sqrt 2 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num

private theorem one_add_I_ne_zero : (1 + I : ℂ) ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [norm_one_add_I]
  exact (Real.sqrt_pos.2 two_pos).ne'

private theorem norm_partialsExampleDiagonal {t : ℝ} (ht : 0 ≤ t) :
    ‖partialsExampleDiagonal t‖ = t * Real.sqrt 2 := by
  rw [partialsExampleDiagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, norm_one_add_I]

/-- Math Workspace anchor: h-63b8b851f3807db0
The exact value on the positive diagonal is `t / √2`. -/
theorem vanishingPartialsExample_positive_diagonal {t : ℝ} (ht : 0 < t) :
    vanishingPartialsExample (partialsExampleDiagonal t) = (↑(t / Real.sqrt 2) : ℂ) := by
  have hre : (partialsExampleDiagonal t).re = t := by simp [partialsExampleDiagonal, Complex.mul_re]
  have him : (partialsExampleDiagonal t).im = t := by simp [partialsExampleDiagonal, Complex.mul_im]
  rw [vanishingPartialsExample, hre, him, norm_partialsExampleDiagonal ht.le]
  exact congrArg (fun x : ℝ => (x : ℂ)) (mul_div_mul_left t (Real.sqrt 2) ht.ne')

/-- Math Workspace anchor: h-63b8b851f3807db0
The difference quotient on the positive diagonal is the source's nonzero constant. -/
theorem vanishingPartialsExample_diagonal_quotient {t : ℝ} (ht : 0 < t) :
    vanishingPartialsExample (partialsExampleDiagonal t) / partialsExampleDiagonal t =
      1 / ((Real.sqrt 2 : ℂ) * (1 + I)) := by
  rw [vanishingPartialsExample_positive_diagonal ht, Complex.ofReal_div, partialsExampleDiagonal,
    div_div, mul_left_comm (Real.sqrt 2 : ℂ) (t : ℂ)]
  simpa only [mul_one] using
    mul_div_mul_left (1 : ℂ) ((Real.sqrt 2 : ℂ) * (1 + I)) (Complex.ofReal_ne_zero.mpr ht.ne')

/-- Math Workspace anchor: h-63b8b851f3807db0
Along the positive diagonal the real error cannot be small relative to the increment norm. -/
theorem vanishingPartialsExample_diagonal_norm_ratio {t : ℝ} (ht : 0 < t) :
    ‖vanishingPartialsExample (partialsExampleDiagonal t)‖ / ‖partialsExampleDiagonal t‖ = 1 / 2 := by
  rw [vanishingPartialsExample_positive_diagonal ht, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos ht (Real.sqrt_pos.2 two_pos)), norm_partialsExampleDiagonal ht.le,
    div_div, mul_left_comm (Real.sqrt 2) t, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simpa only [mul_one] using mul_div_mul_left (1 : ℝ) 2 ht.ne'

private theorem tendsto_positive_increment (u : ℂ) (hu : u ≠ 0) :
    Tendsto (fun t : ℝ => (t : ℂ) * u) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
  have hc : Continuous (fun t : ℝ => (t : ℂ) * u) := Complex.continuous_ofReal.mul continuous_const
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne') hu

/-- Math Workspace anchor: h-63b8b851f3807db0
The real part lacks a real derivative at zero, despite having zero first partial derivatives. -/
theorem not_differentiableAt_real_vanishingPartialsExample :
    ¬ DifferentiableAt ℝ (fun w => (vanishingPartialsExample w).re) 0 := by
  let g (w : ℂ) : ℝ := (vanishingPartialsExample w).re
  change ¬ DifferentiableAt ℝ g 0
  intro hd
  obtain ⟨a, b, hlim⟩ := (differentiableAt_real_iff_coordinate_remainder (g := g) (z := 0)).mp hd
  have hD : HasFDerivAt g (realCoordinateLinear a b) 0 :=
    (hasFDerivAt_realCoordinateLinear_iff_remainder (g := g) (z := 0) (a := a) (b := b)).mpr hlim
  obtain ⟨ha, hb⟩ := realCoordinateLinear_hasDerivAt_partials hD
  have ha₀ : a = 0 := ha.unique vanishingPartialsExample_partials_at_zero.1
  have hb₀ : b = 0 := hb.unique vanishingPartialsExample_partials_at_zero.2.1
  have habs (h : ℂ) : |(vanishingPartialsExample h).re| = ‖vanishingPartialsExample h‖ := by
    rw [vanishingPartialsExample, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
  have hzero : Tendsto (fun h : ℂ => ‖vanishingPartialsExample h‖ / ‖h‖) (𝓝[≠] 0) (𝓝 0) :=
    hlim.congr fun h => by
      simp only [g, ha₀, hb₀, zero_add, vanishingPartialsExample_zero, Complex.zero_re,
        zero_mul, sub_zero, habs]
  have hhalf : Tendsto (fun t : ℝ => ‖vanishingPartialsExample (partialsExampleDiagonal t)‖ /
      ‖partialsExampleDiagonal t‖) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 2)) := by
    refine (tendsto_const_nhds (x := (1 / 2 : ℝ))).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (vanishingPartialsExample_diagonal_norm_ratio ht).symm
  have hzero_diagonal : Tendsto (fun t : ℝ => ‖vanishingPartialsExample (partialsExampleDiagonal t)‖ /
      ‖partialsExampleDiagonal t‖) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    hzero.comp (tendsto_positive_increment (1 + I) one_add_I_ne_zero)
  have heq := tendsto_nhds_unique hzero_diagonal hhalf
  norm_num at heq

/-- Math Workspace anchor: h-63b8b851f3807db0
The real-axis and diagonal quotient limits rule out a complex derivative at zero. -/
theorem not_differentiableAt_complex_vanishingPartialsExample :
    ¬ DifferentiableAt ℂ vanishingPartialsExample 0 := by
  intro hd
  let L := deriv vanishingPartialsExample 0
  have hquot : Tendsto (fun h : ℂ => vanishingPartialsExample h / h) (𝓝[≠] 0) (𝓝 L) := by
    simpa only [zero_add, vanishingPartialsExample_zero, sub_zero] using
      hasDerivAt_iff_increment_quotient.mp hd.hasDerivAt
  have hzero : Tendsto (fun t : ℝ => vanishingPartialsExample ((t : ℂ) * 1) / ((t : ℂ) * 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_one, vanishingPartialsExample_real_quotient] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] 0) (𝓝 0))
  have hLzero : L = 0 := tendsto_nhds_unique (hquot.comp (tendsto_positive_increment 1 one_ne_zero)) hzero
  let C : ℂ := 1 / ((Real.sqrt 2 : ℂ) * (1 + I))
  have hconst : Tendsto (fun t : ℝ => vanishingPartialsExample (partialsExampleDiagonal t) /
      partialsExampleDiagonal t) (𝓝[>] (0 : ℝ)) (𝓝 C) := by
    refine (tendsto_const_nhds (x := C)).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact (vanishingPartialsExample_diagonal_quotient ht).symm
  have hLC : L = C := tendsto_nhds_unique (hquot.comp (tendsto_positive_increment (1 + I) one_add_I_ne_zero)) hconst
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 two_pos).ne'
  exact (one_div_ne_zero (mul_ne_zero hsqrt one_add_I_ne_zero)) (hLC.symm.trans hLzero)

end MathLibrary.ComplexAnalysis
