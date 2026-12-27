import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar reparametrization of a geodesic

On an open interval, solve the speed equation `r' = g * r` with an integrating factor.
Integrating the speed gives the parameter with its prescribed initial value. The coefficient
`g` stands for twice the evaluation of the projective one-form on the original velocity.
-/

namespace MathLibrary.Geometry.GeodesicParameters

open MeasureTheory Set

variable {I : Set ℝ} {g : ℝ → ℝ} {t₀ t : ℝ}

private theorem hasDerivAt_integral_from (hI : IsOpen I) (hconv : Convex ℝ I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    HasDerivAt (fun x => ∫ u in t₀..x, f u) (f t) t := by
  have hintegrable : IntervalIntegrable f volume t₀ t :=
    (hf.mono (hconv.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hintegrable
    (hf.stronglyMeasurableAtFilter hI t ht) (hI.continuousOn_iff.mp hf ht)

/-- The speed with prescribed value `r₀` at `t₀`. -/
noncomputable def rate (g : ℝ → ℝ) (t₀ r₀ t : ℝ) : ℝ :=
  r₀ * Real.exp (∫ u in t₀..t, g u)

@[simp]
theorem rate_at_initial (g : ℝ → ℝ) (t₀ r₀ : ℝ) : rate g t₀ r₀ t₀ = r₀ := by
  simp [rate]

theorem rate_pos {r₀ : ℝ} (hr₀ : 0 < r₀) : 0 < rate g t₀ r₀ t :=
  mul_pos hr₀ (Real.exp_pos _)

/-- The explicit speed satisfies the scalar speed equation on the interval.

Math Workspace anchor: #h-4cc41a6271c04f8a
-/
theorem hasDerivAt_rate (hI : IsOpen I) (hconv : Convex ℝ I) (hg : ContinuousOn g I)
    (ht₀ : t₀ ∈ I) (ht : t ∈ I) (r₀ : ℝ) :
    HasDerivAt (rate g t₀ r₀) (g t * rate g t₀ r₀ t) t := by
  have h := (hasDerivAt_integral_from hI hconv hg ht₀ ht).exp.const_mul r₀
  convert h using 1
  simp only [rate]
  ring

/-- Every solution of the scalar speed equation has the exponential formula on the interval.

Math Workspace anchor: #h-4cc41a6271c04f8a
-/
theorem eqOn_rate_of_hasDerivAt (hI : IsOpen I) (hconv : Convex ℝ I)
    (hg : ContinuousOn g I) (ht₀ : t₀ ∈ I) {r : ℝ → ℝ}
    (hr : ∀ x ∈ I, HasDerivAt r (g x * r x) x) :
    EqOn r (rate g t₀ (r t₀)) I := by
  let A : ℝ → ℝ := fun x => ∫ u in t₀..x, g u
  let F : ℝ → ℝ := fun x => r x * Real.exp (-A x)
  have hF (x : ℝ) (hx : x ∈ I) : HasDerivAt F 0 x := by
    have hA : HasDerivAt A (g x) x := hasDerivAt_integral_from hI hconv hg ht₀ hx
    convert (hr x hx).mul hA.neg.exp using 1
    ring
  intro x hx
  have hconstant : F x = F t₀ := hI.is_const_of_deriv_eq_zero hconv.isPreconnected
    (fun _ hx => (hF _ hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (hF _ hx).deriv) hx ht₀
  have hF₀ : F t₀ = r t₀ := by simp [F, A]
  calc
    r x = F x * Real.exp (A x) := by
      simp [F, mul_assoc, ← Real.exp_add]
    _ = rate g t₀ (r t₀) x := by
      rw [hconstant, hF₀]
      rfl

/-- Positivity of the initial rate propagates to every solution on the interval. -/
theorem rate_solution_pos (hI : IsOpen I) (hconv : Convex ℝ I)
    (hg : ContinuousOn g I) (ht₀ : t₀ ∈ I) (ht : t ∈ I) {r : ℝ → ℝ}
    (hr : ∀ x ∈ I, HasDerivAt r (g x * r x) x) (hr₀ : 0 < r t₀) :
    0 < r t := by
  rw [eqOn_rate_of_hasDerivAt hI hconv hg ht₀ hr ht]
  exact rate_pos hr₀

/-- The parameter is obtained by integrating the speed from its prescribed initial reading. -/
noncomputable def parameter (g : ℝ → ℝ) (t₀ s₀ r₀ t : ℝ) : ℝ :=
  s₀ + ∫ u in t₀..t, rate g t₀ r₀ u

@[simp]
theorem parameter_at_initial (g : ℝ → ℝ) (t₀ s₀ r₀ : ℝ) :
    parameter g t₀ s₀ r₀ t₀ = s₀ := by
  simp [parameter]

theorem hasDerivAt_parameter (hI : IsOpen I) (hconv : Convex ℝ I)
    (hg : ContinuousOn g I) (ht₀ : t₀ ∈ I) (ht : t ∈ I) (s₀ r₀ : ℝ) :
    HasDerivAt (parameter g t₀ s₀ r₀) (rate g t₀ r₀ t) t := by
  have hr : ContinuousOn (rate g t₀ r₀) I := fun _ hx =>
    (hasDerivAt_rate hI hconv hg ht₀ hx r₀).continuousAt.continuousWithinAt
  exact (hasDerivAt_integral_from hI hconv hr ht₀ ht).const_add s₀

/-- A positive initial speed gives a strictly increasing parameter on the interval. -/
theorem strictMonoOn_parameter (hI : IsOpen I) (hconv : Convex ℝ I)
    (hg : ContinuousOn g I) (ht₀ : t₀ ∈ I) {s₀ r₀ : ℝ} (hr₀ : 0 < r₀) :
    StrictMonoOn (parameter g t₀ s₀ r₀) I := by
  apply strictMonoOn_of_deriv_pos hconv
  · intro x hx
    exact (hasDerivAt_parameter hI hconv hg ht₀ hx s₀ r₀).continuousAt.continuousWithinAt
  · intro x hx
    rw [(hasDerivAt_parameter hI hconv hg ht₀ (interior_subset hx) s₀ r₀).deriv]
    exact rate_pos hr₀

/-- The initial values of the speed and parameter determine both functions on the interval.

Math Workspace anchor: #h-4cc41a6271c04f8a
-/
theorem eqOn_parameter_of_hasDerivAt (hI : IsOpen I) (hconv : Convex ℝ I)
    (hg : ContinuousOn g I) (ht₀ : t₀ ∈ I) {s r : ℝ → ℝ}
    (hs : ∀ x ∈ I, HasDerivAt s (r x) x)
    (hr : ∀ x ∈ I, HasDerivAt r (g x * r x) x) :
    EqOn s (parameter g t₀ (s t₀) (r t₀)) I := by
  have hrate := eqOn_rate_of_hasDerivAt hI hconv hg ht₀ hr
  have hp := fun x hx => hasDerivAt_parameter hI hconv hg ht₀ (t := x) hx (s t₀) (r t₀)
  refine hI.eqOn_of_deriv_eq hconv.isPreconnected
    (fun _ hx => (hs _ hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (hp _ hx).differentiableAt.differentiableWithinAt) ?_ ht₀ (by simp)
  intro x hx
  rw [(hs x hx).deriv, (hp x hx).deriv]
  exact hrate hx

/-- Solutions with positive initial speeds have the stated positive affine relation.

Math Workspace anchor: #h-53f8d0ce490ee31c
-/
theorem positive_affine_relation (hI : IsOpen I) (hconv : Convex ℝ I)
    (hg : ContinuousOn g I) (ht₀ : t₀ ∈ I) {s₁ s₂ r₁ r₂ : ℝ → ℝ}
    (hs₁ : ∀ x ∈ I, HasDerivAt s₁ (r₁ x) x)
    (hs₂ : ∀ x ∈ I, HasDerivAt s₂ (r₂ x) x)
    (hr₁ : ∀ x ∈ I, HasDerivAt r₁ (g x * r₁ x) x)
    (hr₂ : ∀ x ∈ I, HasDerivAt r₂ (g x * r₂ x) x)
    (hr₁₀ : 0 < r₁ t₀) (hr₂₀ : 0 < r₂ t₀) :
    0 < r₂ t₀ / r₁ t₀ ∧
      EqOn s₂ (fun x => s₂ t₀ + (r₂ t₀ / r₁ t₀) * (s₁ x - s₁ t₀)) I := by
  have hparameter₁ := eqOn_parameter_of_hasDerivAt hI hconv hg ht₀ hs₁ hr₁
  have hparameter₂ := eqOn_parameter_of_hasDerivAt hI hconv hg ht₀ hs₂ hr₂
  have hscale (u : ℝ) :
      rate g t₀ (r₂ t₀) u = (r₂ t₀ / r₁ t₀) * rate g t₀ (r₁ t₀) u := by
    simp only [rate, ← mul_assoc, div_mul_cancel₀ _ hr₁₀.ne']
  refine ⟨div_pos hr₂₀ hr₁₀, ?_⟩
  intro x hx
  change s₂ x = s₂ t₀ + (r₂ t₀ / r₁ t₀) * (s₁ x - s₁ t₀)
  rw [hparameter₁ hx, hparameter₂ hx]
  simp only [parameter, add_sub_cancel_left]
  simp_rw [hscale]
  rw [intervalIntegral.integral_const_mul]

end MathLibrary.Geometry.GeodesicParameters
