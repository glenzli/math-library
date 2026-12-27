import MathLibrary.Geometry.ProjectiveConnections.Manifold.Reparametrization
import MathLibrary.Geometry.GeodesicParameters.ScalarReparametrization
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Intrinsic projective sufficiency for real affine geodesics -/

open Bundle FiberBundle NormedSpace Filter Set
open scoped Manifold ContDiff Topology

namespace MathLibrary.Geometry.ProjectiveConnections.Manifold.Sufficiency

open MathLibrary.Geometry.ProjectiveConnections.Manifold.Difference
open MathLibrary.Geometry.ProjectiveConnections.Manifold.CurveDerivative
open MathLibrary.Geometry.ProjectiveConnections.Manifold.Reparametrization
open MathLibrary.Geometry.GeodesicParameters

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The coefficient of the positive clock along a genuine manifold curve. -/
noncomputable def intrinsicCoefficient (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (γ : ℝ → M) (t : ℝ) : ℝ := 2 * α (γ t) (curveVelocity γ t)

private theorem intrinsicCoefficient_continuousOn
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (covectorSection α))
    {γ : ℝ → M} {J : Set ℝ} (hJ : IsOpen J) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ J) :
    ContinuousOn (intrinsicCoefficient α γ) J := by
  apply continuousOn_const.mul
  intro t ht
  let x := γ t
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let a (y : M) : E →L[ℝ] ℝ := ContinuousLinearMap.inCoordinates E
    (TangentSpace I : M → Type _) ℝ (Bundle.Trivial M ℝ) x y x y (α y)
  let b (u : ℝ) : E := (e ⟨γ u, curveVelocity γ u⟩).2
  have hγc := hγ.continuousOn.continuousAt (hJ.mem_nhds ht)
  have ha : ContinuousAt (a ∘ γ) t :=
    ((((contMDiffAt_hom_bundle (covectorSection α)).1 (hα x)).2).continuousAt).comp hγc
  have hV := velocityLift_mdifferentiableAt_on_open γ hJ ht hγ
  have hb : ContinuousAt b t :=
    ((mdifferentiableAt_totalSpace I (fun s => (⟨γ s, curveVelocity γ s⟩ : TangentBundle I M))).1
      hV).2.continuousAt
  apply ContinuousAt.continuousWithinAt
  refine (ha.clm_apply hb).congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ u in 𝓝 t, γ u ∈ e.baseSet :=
    hγc (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt' x))
  filter_upwards [hnear] with u hu
  have ha_apply (z : E) : a (γ u) z = α (γ u) (e.symmL ℝ (γ u) z) := by
    simp only [a, e, ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
      Trivial.fiberBundle_trivializationAt', Trivialization.continuousLinearMapAt_apply,
      Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq]
  have hb_apply : e.continuousLinearMapAt ℝ (γ u) (curveVelocity γ u) = b u := by
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply]
    simp [hu, b]
  change α (γ u) (curveVelocity γ u) = a (γ u) (b u)
  rw [ha_apply, ← hb_apply, e.symmL_continuousLinearMapAt hu]

private theorem clock_contDiffOn_two {J : Set ℝ} {g : ℝ → ℝ} {t₀ : ℝ}
    (hJ : IsOpen J) (hconv : Convex ℝ J) (hg : ContinuousOn g J) (ht₀ : t₀ ∈ J)
    (s₀ r₀ : ℝ) : ContDiffOn ℝ 2 (parameter g t₀ s₀ r₀) J := by
  let r := rate g t₀ r₀
  have hdr (t : ℝ) (ht : t ∈ J) : HasDerivAt r (g t * r t) t :=
    hasDerivAt_rate hJ hconv hg ht₀ ht r₀
  have hds (t : ℝ) (ht : t ∈ J) : HasDerivAt (parameter g t₀ s₀ r₀) (r t) t :=
    hasDerivAt_parameter hJ hconv hg ht₀ ht s₀ r₀
  have hrcont : ContinuousOn r J :=
    fun t ht => (hdr t ht).continuousAt.continuousWithinAt
  have hdrcont : ContinuousOn (deriv r) J :=
    (hg.mul hrcont).congr fun t ht => (hdr t ht).deriv
  have hr1 : ContDiffOn ℝ 1 r J := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ]
    exact ⟨fun t ht => (hdr t ht).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 hdrcont⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ]
  exact ⟨fun t ht => (hds t ht).differentiableAt.differentiableWithinAt, by simp,
    hr1.congr fun t ht => (hds t ht).deriv⟩

variable [FiniteDimensional ℝ E]

/-- The actual difference tensor controls the change in intrinsic acceleration. -/
theorem covariantAcceleration_sub_of_projective_difference
    (base changed : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hΔ : changed.difference base = projectiveCorrection α) (γ : ℝ → M) (t : ℝ) :
    covariantAcceleration changed γ t - covariantAcceleration base γ t =
      intrinsicCoefficient α γ t • curveVelocity γ t := by
  unfold covariantAcceleration covariantDerivativeAlong
  rw [covariantDerivativeIn_sub _ _ _ _ _ _ (mem_baseSet_trivializationAt' (γ t)), hΔ,
    projectiveCorrection_apply, intrinsicCoefficient, two_mul, add_smul]

/--
Math Workspace anchor: #h-8003f527482c3866

The normalized integral clock makes a regular `C²` affine geodesic for `base` into one
for `changed`, with the prescribed initial reading and positive speed. -/
theorem projective_sufficient_for_curve
    (base changed : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ)
    (hΔ : changed.difference base = projectiveCorrection α)
    (hα : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (covectorSection α))
    {γ : ℝ → M} {J : Set ℝ} {t₀ s₀ r₀ : ℝ}
    (hJ : IsOpen J) (hconv : Convex ℝ J) (ht₀ : t₀ ∈ J)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ J)
    (hreg : ∀ t ∈ J, curveVelocity (I := I) γ t ≠ 0)
    (hgeo : ∀ t ∈ J, covariantAcceleration base γ t = 0) (hr₀ : 0 < r₀) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ,
      (e : ℝ → ℝ) = parameter (intrinsicCoefficient α γ) t₀ s₀ r₀ ∧
      t₀ ∈ e.source ∧ e.source ⊆ J ∧ e t₀ = s₀ ∧ HasDerivAt (e : ℝ → ℝ) r₀ t₀ ∧
      (∀ t ∈ e.source, HasDerivAt (e : ℝ → ℝ) (rate (intrinsicCoefficient α γ) t₀ r₀ t) t) ∧
      ContDiffOn ℝ 2 (e : ℝ → ℝ) e.source ∧ (∀ t ∈ e.source, 0 < deriv (e : ℝ → ℝ) t) ∧
      ContDiffOn ℝ 2 (e.symm : ℝ → ℝ) e.target ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 2 (γ ∘ e.symm) e.target ∧
      (∀ s ∈ e.target, 0 < deriv (e.symm : ℝ → ℝ) s ∧
        curveVelocity (I := I) (γ ∘ e.symm) s ≠ 0 ∧ covariantAcceleration changed (γ ∘ e.symm) s = 0) := by
  let g := intrinsicCoefficient α γ
  let r := rate g t₀ r₀
  let σ := parameter g t₀ s₀ r₀
  have hg : ContinuousOn g J := intrinsicCoefficient_continuousOn α hα hJ hγ
  have hσ2 : ContDiffOn ℝ 2 σ J := clock_contDiffOn_two hJ hconv hg ht₀ s₀ r₀
  have hσd (t : ℝ) (ht : t ∈ J) : HasDerivAt σ (r t) t :=
    hasDerivAt_parameter hJ hconv hg ht₀ ht s₀ r₀
  have hrd (t : ℝ) (ht : t ∈ J) : HasDerivAt r (g t * r t) t :=
    hasDerivAt_rate hJ hconv hg ht₀ ht r₀
  have hσ0 : ContDiffAt ℝ 2 σ t₀ := hσ2.contDiffAt (hJ.mem_nhds ht₀)
  have hderiv0 : HasDerivAt σ r₀ t₀ := by simpa only [r, rate_at_initial] using hσd t₀ ht₀
  have hσF := hderiv0.hasFDerivAt_equiv hr₀.ne'
  let e₀ := hσ0.toOpenPartialHomeomorph σ hσF (by norm_num)
  let e := e₀.restrOpen J hJ
  have he : (e : ℝ → ℝ) = σ := rfl
  have hesource : e.source = e₀.source ∩ J := e₀.restrOpen_source J hJ
  have he₀mem : t₀ ∈ e₀.source := hσ0.mem_toOpenPartialHomeomorph_source hσF (by norm_num)
  have he₀ : t₀ ∈ e.source := by rw [hesource]; exact ⟨he₀mem, ht₀⟩
  have hsub : e.source ⊆ J := by rw [hesource]; exact inter_subset_right
  have his : MapsTo e.symm e.target J := fun _ hs => hsub (e.map_target hs)
  have heinit : e t₀ = s₀ := parameter_at_initial g t₀ s₀ r₀
  have he2 : ContDiffOn ℝ 2 (e : ℝ → ℝ) e.source := hσ2.mono hsub
  have hpositive (t : ℝ) (ht : t ∈ e.source) : 0 < deriv (e : ℝ → ℝ) t := by
    rw [he, (hσd t (hsub ht)).deriv]
    exact rate_pos hr₀
  have hinverse_at (s : ℝ) (hs : s ∈ e.target) : ContDiffAt ℝ 2 (e.symm : ℝ → ℝ) s :=
    e.contDiffAt_symm_deriv (rate_pos hr₀ : 0 < r (e.symm s)).ne' hs (hσd _ (his hs))
      (hσ2.contDiffAt (hJ.mem_nhds (his hs)))
  have hinverse : ContDiffOn ℝ 2 (e.symm : ℝ → ℝ) e.target :=
    fun s hs => (hinverse_at s hs).contDiffWithinAt
  have hγe := hγ.mono hsub
  refine ⟨e, he, he₀, hsub, heinit, hderiv0, (fun t ht => hσd t (hsub ht)), he2, hpositive,
    hinverse, hγ.comp hinverse.contMDiffOn his, ?_⟩
  intro s hs
  have ht := his hs
  have ht' := e.map_target hs
  have hσat := hσ2.contDiffAt (hJ.mem_nhds ht)
  have hτat := hinverse_at s hs
  have hinv : σ ∘ e.symm =ᶠ[𝓝 s] id :=
    Filter.eventually_of_mem (e.open_target.mem_nhds hs) fun _ hy => e.right_inv hy
  have hσderiv : deriv σ (e.symm s) = r (e.symm s) := (hσd _ ht).deriv
  have hσpos : 0 < deriv σ (e.symm s) := by rw [hσderiv]; exact rate_pos hr₀
  have hτpos : 0 < deriv (e.symm : ℝ → ℝ) s := by
    rw [(MathLibrary.Geometry.GeodesicParameters.Chart.inverse_clock_derivatives hσat hτat hinv hσpos).1]
    exact one_div_pos.mpr hσpos
  have hγτreg : curveVelocity (I := I) (γ ∘ e.symm) s ≠ 0 := by
    rw [(covariant_reparametrization_by_forward_speed changed γ e hs hγe he2 hinverse
      (hpositive _ ht')).1]
    exact smul_ne_zero (one_div_pos.mpr (hpositive _ ht')).ne' (hreg _ ht)
  have hderiv_near : deriv σ =ᶠ[𝓝 (e.symm s)] r :=
    Filter.eventually_of_mem (hJ.mem_nhds ht) fun t ht => (hσd t ht).deriv
  have hσsecond : deriv (deriv σ) (e.symm s) = g (e.symm s) * r (e.symm s) :=
    hderiv_near.deriv_eq.trans (hrd _ ht).deriv
  have hspeed : deriv (deriv σ) (e.symm s) / deriv σ (e.symm s) = g (e.symm s) := by
    rw [hσsecond, hσderiv, mul_div_cancel_right₀ _ (rate_pos hr₀).ne']
  have htan : covariantAcceleration changed γ (e.symm s) = g (e.symm s) • curveVelocity γ (e.symm s) := by
    simpa only [hgeo _ ht, sub_zero] using
      covariantAcceleration_sub_of_projective_difference base changed α hΔ γ (e.symm s)
  exact ⟨hτpos, hγτreg, (reparametrized_tangent_acceleration_iff changed γ e hs hγe he2 hinverse
    (hpositive _ ht') (hreg _ ht) htan).2 hspeed⟩

end MathLibrary.Geometry.ProjectiveConnections.Manifold.Sufficiency
