import MathLibrary.Geometry.GeodesicParameters.Chart.ChainRule
import MathLibrary.Geometry.GeodesicParameters.ScalarReparametrization
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Projective sufficiency in a real coordinate chart

An existing regular affine geodesic determines a continuous scalar coefficient.
The normalized positive scalar clock then has a local open inverse, and the
coordinate acceleration chain rule verifies the new affine geodesic equation.
-/

namespace MathLibrary.Geometry.GeodesicParameters.Chart

open Filter Set
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficient of the scalar clock equation along the original curve. -/
noncomputable def projectiveCoefficient (α : E → E →L[ℝ] ℝ) (γ : ℝ → E) (t : ℝ) : ℝ :=
  2 * α (γ t) (deriv γ t)

/-- The connection obtained by adding the prescribed projective difference to the chart. -/
def projectivelyChanged (Γ : Christoffel E) (α : E → E →L[ℝ] ℝ) : Christoffel E :=
  fun x => Γ x + ProjectiveConnections.projectiveForm (α x).toLinearMap

private theorem clock_contDiffOn_two {I : Set ℝ} {g : ℝ → ℝ} {t₀ : ℝ}
    (hI : IsOpen I) (hconv : Convex ℝ I) (hg : ContinuousOn g I) (ht₀ : t₀ ∈ I)
    (s₀ r₀ : ℝ) : ContDiffOn ℝ 2 (parameter g t₀ s₀ r₀) I := by
  let r := rate g t₀ r₀
  have hdr (t : ℝ) (ht : t ∈ I) : HasDerivAt r (g t * r t) t :=
    hasDerivAt_rate hI hconv hg ht₀ ht r₀
  have hds (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (parameter g t₀ s₀ r₀) (r t) t :=
    hasDerivAt_parameter hI hconv hg ht₀ ht s₀ r₀
  have hrcont : ContinuousOn r I :=
    fun t ht => (hdr t ht).continuousAt.continuousWithinAt
  have hdrcont : ContinuousOn (deriv r) I :=
    (hg.mul hrcont).congr fun t ht => (hdr t ht).deriv
  have hr1 : ContDiffOn ℝ 1 r I := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
    exact ⟨fun t ht => (hdr t ht).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 hdrcont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
  exact ⟨fun t ht => (hds t ht).differentiableAt.differentiableWithinAt, by simp,
    hr1.congr fun t ht => (hds t ht).deriv⟩

/-- Math Workspace anchor: #h-9ee9802ef8d48968

For a given regular `C²` affine geodesic, adding a smooth projective covector field to the
connection admits the normalized scalar clock as a positive local change of parameter.
The inverse clock is `C²` on its open target and carries the same regular coordinate arc
to an affine geodesic for the changed connection. -/
theorem projective_sufficient_in_chart (Γ : Christoffel E) (α : E → E →L[ℝ] ℝ)
    {U : Set E} {I : Set ℝ} {γ : ℝ → E} {t₀ s₀ r₀ : ℝ}
    (hI : IsOpen I) (hconv : Convex ℝ I) (ht₀ : t₀ ∈ I)
    (hα : ContDiffOn ℝ ∞ α U) (hγ : ContDiffOn ℝ 2 γ I) (hchart : MapsTo γ I U)
    (hreg : ∀ t ∈ I, deriv γ t ≠ 0) (hgeo : ∀ t ∈ I, covariantAcceleration Γ γ t = 0)
    (hr₀ : 0 < r₀) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ,
      (e : ℝ → ℝ) = parameter (projectiveCoefficient α γ) t₀ s₀ r₀ ∧
      t₀ ∈ e.source ∧ e.source ⊆ I ∧ e t₀ = s₀ ∧ HasDerivAt (e : ℝ → ℝ) r₀ t₀ ∧
      ContDiffOn ℝ 2 (e : ℝ → ℝ) e.source ∧
      (∀ t ∈ e.source, 0 < deriv (e : ℝ → ℝ) t) ∧
      ContDiffOn ℝ 2 (e.symm : ℝ → ℝ) e.target ∧
      ContDiffOn ℝ 2 (γ ∘ e.symm) e.target ∧
      MapsTo (γ ∘ e.symm) e.target U ∧
      (∀ s ∈ e.target, 0 < deriv (e.symm : ℝ → ℝ) s ∧ deriv (γ ∘ e.symm) s ≠ 0 ∧
        covariantAcceleration (projectivelyChanged Γ α) (γ ∘ e.symm) s = 0) := by
  let g := projectiveCoefficient α γ
  let r := rate g t₀ r₀
  let σ := parameter g t₀ s₀ r₀
  have hg : ContinuousOn g I :=
    continuousOn_const.mul <| (hα.continuousOn.comp hγ.continuousOn hchart).clm_apply
      (hγ.continuousOn_deriv_of_isOpen hI (by norm_num))
  have hσ2 : ContDiffOn ℝ 2 σ I := clock_contDiffOn_two hI hconv hg ht₀ s₀ r₀
  have hσd (t : ℝ) (ht : t ∈ I) : HasDerivAt σ (r t) t :=
    hasDerivAt_parameter hI hconv hg ht₀ ht s₀ r₀
  have hrd (t : ℝ) (ht : t ∈ I) : HasDerivAt r (g t * r t) t :=
    hasDerivAt_rate hI hconv hg ht₀ ht r₀
  have hσ0 : ContDiffAt ℝ 2 σ t₀ := hσ2.contDiffAt (hI.mem_nhds ht₀)
  have hderiv0 : HasDerivAt σ r₀ t₀ := by
    simpa only [r, rate_at_initial] using hσd t₀ ht₀
  have hσF := hderiv0.hasFDerivAt_equiv hr₀.ne'
  let e₀ := hσ0.toOpenPartialHomeomorph σ hσF (by norm_num)
  let e := e₀.restrOpen I hI
  have he : (e : ℝ → ℝ) = σ := rfl
  have hesource : e.source = e₀.source ∩ I := e₀.restrOpen_source I hI
  have he₀mem : t₀ ∈ e₀.source := hσ0.mem_toOpenPartialHomeomorph_source hσF (by norm_num)
  have he₀ : t₀ ∈ e.source := by rw [hesource]; exact ⟨he₀mem, ht₀⟩
  have hsub : e.source ⊆ I := by rw [hesource]; exact inter_subset_right
  have his : MapsTo e.symm e.target I := fun _ hs => hsub (e.map_target hs)
  have heinit : e t₀ = s₀ := parameter_at_initial g t₀ s₀ r₀
  have he2 : ContDiffOn ℝ 2 (e : ℝ → ℝ) e.source := hσ2.mono hsub
  have hpositive (t : ℝ) (ht : t ∈ e.source) : 0 < deriv (e : ℝ → ℝ) t := by
    rw [he, (hσd t (hsub ht)).deriv]
    exact rate_pos hr₀
  have hinverse_at (s : ℝ) (hs : s ∈ e.target) : ContDiffAt ℝ 2 (e.symm : ℝ → ℝ) s :=
    e.contDiffAt_symm_deriv (rate_pos hr₀ : 0 < r (e.symm s)).ne' hs (hσd _ (his hs))
      (hσ2.contDiffAt (hI.mem_nhds (his hs)))
  have hinverse : ContDiffOn ℝ 2 (e.symm : ℝ → ℝ) e.target :=
    fun s hs => (hinverse_at s hs).contDiffWithinAt
  refine ⟨e, he, he₀, hsub, heinit, hderiv0, he2, hpositive, hinverse,
    hγ.comp hinverse his, hchart.comp his, ?_⟩
  intro s hs
  have ht := his hs
  have hγat : ContDiffAt ℝ 2 γ (e.symm s) := hγ.contDiffAt (hI.mem_nhds ht)
  have hσat := hσ2.contDiffAt (hI.mem_nhds ht)
  have hτat := hinverse_at s hs
  have hinv : σ ∘ e.symm =ᶠ[𝓝 s] id :=
    Filter.eventually_of_mem (e.open_target.mem_nhds hs) fun _ hy => e.right_inv hy
  have hσderiv : deriv σ (e.symm s) = r (e.symm s) := (hσd _ ht).deriv
  have hσpos : 0 < deriv σ (e.symm s) := by
    rw [hσderiv]
    exact rate_pos hr₀
  have hτpos : 0 < deriv (e.symm : ℝ → ℝ) s := by
    rw [(inverse_clock_derivatives hσat hτat hinv hσpos).1]
    exact one_div_pos.mpr hσpos
  have hγτreg : deriv (γ ∘ e.symm) s ≠ 0 := by
    rw [reparam_velocity (hγat.differentiableAt (by norm_num))
      (hτat.differentiableAt (by norm_num))]
    exact smul_ne_zero hτpos.ne' (hreg _ ht)
  have hderiv_near : deriv σ =ᶠ[𝓝 (e.symm s)] r :=
    Filter.eventually_of_mem (hI.mem_nhds ht) fun t ht => (hσd t ht).deriv
  have hσsecond : deriv (deriv σ) (e.symm s) = g (e.symm s) * r (e.symm s) :=
    hderiv_near.deriv_eq.trans (hrd _ ht).deriv
  have hspeed : deriv (deriv σ) (e.symm s) / deriv σ (e.symm s) = g (e.symm s) := by
    rw [hσsecond, hσderiv, mul_div_cancel_right₀ _ (rate_pos hr₀).ne']
  exact ⟨hτpos, hγτreg, (projective_chart_speed_equation Γ (fun x => (α x).toLinearMap)
    hγat hσat hτat hinv hσpos (hreg _ ht) (hgeo _ ht)).2 hspeed⟩

end MathLibrary.Geometry.GeodesicParameters.Chart
