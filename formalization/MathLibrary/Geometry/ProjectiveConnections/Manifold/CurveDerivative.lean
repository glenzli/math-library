import MathLibrary.Geometry.ProjectiveConnections.Manifold.Difference
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Covariant derivatives of fields along real curves

A smooth tangent-bundle trivialization identifies a field along a curve with a
curve in the model fiber. Its ordinary derivative is transported back into the
tangent fiber, and the bundled connection contributes the derivative of the
section with constant fiber coordinates and the same value at the point.
-/

open Bundle FiberBundle NormedSpace
open scoped Manifold ContDiff Topology

namespace MathLibrary.Geometry.ProjectiveConnections.Manifold.CurveDerivative

open MathLibrary.Geometry.ProjectiveConnections.Manifold.Difference

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Intrinsic velocity of a real curve. -/
noncomputable def curveVelocity (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  mfderiv (𝓘(ℝ, ℝ)) I γ t (show TangentSpace (𝓘(ℝ, ℝ)) t from (1 : ℝ))

variable (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M))
  [MemTrivializationAtlas e]

/-- The model-fiber coordinate of a tangent vector in a bundle trivialization. -/
noncomputable def fiberCoordinates (x : M) (w : TangentSpace I x) : E :=
  (e ⟨x, w⟩).2

/-- The section with constant coordinates `w` on the base set of `e`. -/
noncomputable def constantSection (w : E) (x : M) : TangentSpace I x :=
  e.symmL ℝ x w

private theorem fiberCoordinates_eq_linear (x : M) (hx : x ∈ e.baseSet) (w : TangentSpace I x) :
    fiberCoordinates e x w = e.continuousLinearMapAt ℝ x w := by
  rw [fiberCoordinates, Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply]
  simp [hx]

private theorem constantSection_coordinates (x : M) (hx : x ∈ e.baseSet) (w : E) :
    fiberCoordinates e x (constantSection e w x) = w := by
  rw [fiberCoordinates_eq_linear e x hx, constantSection, e.continuousLinearMapAt_symmL hx]

private theorem coordinates_constantSection (x : M) (hx : x ∈ e.baseSet) (w : TangentSpace I x) :
    constantSection e (fiberCoordinates e x w) x = w := by
  rw [fiberCoordinates_eq_linear e x hx, constantSection, e.symmL_continuousLinearMapAt hx]

/-- The local covariant derivative of a field along `γ`, computed in `e`. For a derivative at
`t` the base set of `e` must contain `γ t` and the local field coordinates must be differentiable. -/
noncomputable def covariantDerivativeIn
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (W : ∀ t, TangentSpace I (γ t)) (t : ℝ) : TangentSpace I (γ t) :=
  e.symmL ℝ (γ t) (deriv (fun s => fiberCoordinates e (γ s) (W s)) t) +
    cov (constantSection e (fiberCoordinates e (γ t) (W t))) (γ t) (curveVelocity γ t)

/-- The derivative along `γ` selected by the standard trivialization at the evaluation point. -/
noncomputable def covariantDerivativeAlong
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (W : ∀ t, TangentSpace I (γ t)) (t : ℝ) : TangentSpace I (γ t) :=
  covariantDerivativeIn (trivializationAt E (TangentSpace I : M → Type _) (γ t)) cov γ W t

/-- Covariant acceleration uses the actual manifold velocity as its field along the curve. -/
noncomputable def covariantAcceleration
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (t : ℝ) : TangentSpace I (γ t) :=
  covariantDerivativeAlong cov γ (curveVelocity γ) t

private theorem constantSection_mdifferentiableAt (x : M) (hx : x ∈ e.baseSet) (w : E) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, constantSection e w y⟩ : TangentBundle I M)) x := by
  apply ContMDiffAt.mdifferentiableAt (n := 1) ?_ one_ne_zero
  apply (e.contMDiffAt_section_iff hx).2
  apply (contMDiffAt_const (c := w)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  exact constantSection_coordinates e y hy w

variable [FiniteDimensional ℝ E]

/-- In any smooth trivialization the change in the derivative of a field along a curve is
the actual Mathlib difference tensor evaluated on the field and the curve velocity. -/
theorem covariantDerivativeIn_sub
    (cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (W : ∀ t, TangentSpace I (γ t)) (t : ℝ) (ht : γ t ∈ e.baseSet) :
    covariantDerivativeIn e cov γ W t - covariantDerivativeIn e cov' γ W t =
      cov.difference cov' (γ t) (W t) (curveVelocity γ t) := by
  let σ := constantSection e (fiberCoordinates e (γ t) (W t))
  have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, σ y⟩ : TangentBundle I M)) (γ t) :=
    constantSection_mdifferentiableAt e (γ t) ht _
  have hdiff := IsCovariantDerivativeOn.difference_apply cov.isCovariantDerivativeOnUniv
    cov'.isCovariantDerivativeOnUniv (x := γ t) (σ := σ) (by simp) hσ
  change cov.difference cov' (γ t) (σ (γ t)) = cov σ (γ t) - cov' σ (γ t) at hdiff
  rw [show σ (γ t) = W t from coordinates_constantSection e (γ t) ht (W t)] at hdiff
  rw [hdiff, ContinuousLinearMap.sub_apply]
  unfold covariantDerivativeIn
  abel

/--
Math Workspace anchor: #h-f748d0b94d6667e9

The change in covariant acceleration is twice the covector on the actual velocity, times
that velocity. -/
theorem projective_covariantAcceleration_sub
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) (γ : ℝ → M) (t : ℝ) :
    covariantAcceleration (projectivelyChanged cov α) γ t - covariantAcceleration cov γ t =
      (2 * α (γ t) (curveVelocity γ t)) • curveVelocity γ t := by
  unfold covariantAcceleration covariantDerivativeAlong
  rw [covariantDerivativeIn_sub _ _ _ _ _ _ (mem_baseSet_trivializationAt' (γ t))]
  exact projective_difference_on_curve_velocity cov α γ t

omit [FiniteDimensional ℝ E] in
private theorem cov_sum_at {ι : Type*}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (s : Finset ι) (σ : ι → ∀ y : M, TangentSpace I y) (x : M)
    (hσ : ∀ i, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, σ i y⟩ : TangentBundle I M)) x) :
    cov (fun y => ∑ i ∈ s, σ i y) x = ∑ i ∈ s, cov (σ i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact cov.isCovariantDerivativeOnUniv.zero (x := x)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hadd := cov.isCovariantDerivativeOnUniv.add (hσ i)
      (MDifferentiableAt.sum_section (s := s) hσ)
    exact hadd.trans (congrArg (cov (σ i) x + ·) ih)

/-- The local expression of the actual covariant derivative of an ambient differentiable
section. The derivative of its fiber coordinates and the connection term are derived from the
bundled Leibniz rule in a finite basis of the model fiber. -/
theorem connection_in_trivialization
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (σ : ∀ y : M, TangentSpace I y) (x : M) (u : TangentSpace I x) (hx : x ∈ e.baseSet)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, σ y⟩ : TangentBundle I M)) x) :
    cov σ x u =
      e.symmL ℝ x (mfderiv I 𝓘(ℝ, E) (fun y => fiberCoordinates e y (σ y)) x u) +
      cov (constantSection e (fiberCoordinates e x (σ x))) x u := by
  classical
  let b := Module.finBasis ℝ E
  let a (y : M) := fiberCoordinates e y (σ y)
  let eᵢ (i : Fin (Module.finrank ℝ E)) := constantSection e (b i)
  let ℓ (i : Fin (Module.finrank ℝ E)) := (b.coord i).toContinuousLinearMap
  let c (i : Fin (Module.finrank ℝ E)) : M → ℝ := ℓ i ∘ a
  let d := mfderiv I 𝓘(ℝ, E) a x u
  have ha : MDifferentiableAt I 𝓘(ℝ, E) a x := (e.mdifferentiableAt_section_iff I σ hx).1 hσ
  have hℓ (i : Fin (Module.finrank ℝ E)) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (ℓ i) (a x) :=
    (ℓ i).contMDiffAt.mdifferentiableAt (n := 1) one_ne_zero
  have hc (i : Fin (Module.finrank ℝ E)) : MDifferentiableAt I 𝓘(ℝ, ℝ) (c i) x :=
    (hℓ i).comp x ha
  have he (i : Fin (Module.finrank ℝ E)) : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, eᵢ i y⟩ : TangentBundle I M)) x :=
    constantSection_mdifferentiableAt e x hx _
  have hcderiv (i : Fin (Module.finrank ℝ E)) : extDerivFun (I := I) (c i) x u = ℓ i d := by
    change mfderiv I 𝓘(ℝ, ℝ) ((ℓ i) ∘ a) x u = ℓ i d
    rw [mfderiv_comp_apply x (hℓ i) ha, (ℓ i).mfderiv_eq]
    rfl
  have hbasis (w : E) (y : M) :
      e.symmL ℝ y w = ∑ i, ℓ i w • eᵢ i y := by
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, eᵢ, constantSection]
    rfl
  let τ (y : M) : TangentSpace I y := ∑ i, c i y • eᵢ i y
  have hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, τ y⟩ : TangentBundle I M)) x :=
    MDifferentiableAt.sum_section (fun i => (hc i).smul_section (he i))
  have hnear : ∀ᶠ y in 𝓝 x, σ y = τ y := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    change σ y = ∑ i, (ℓ i (a y)) • eᵢ i y
    rw [← hbasis]
    exact (coordinates_constantSection e y hy (σ y)).symm
  have hcov := cov.isCovariantDerivativeOnUniv
  have hmain (i : Fin (Module.finrank ℝ E)) :
      cov (fun y => c i y • eᵢ i y) x u = c i x • cov (eᵢ i) x u + ℓ i d • eᵢ i x := by
    change cov (c i • eᵢ i) x u = _
    rw [hcov.leibniz (he i) (hc i)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, hcderiv]
  have hconstant : cov (constantSection e (a x)) x u = ∑ i, c i x • cov (eᵢ i) x u := by
    have hsection : constantSection e (a x) = fun y => ∑ i, c i x • eᵢ i y := by
      funext y
      exact hbasis (a x) y
    have hsum := cov_sum_at cov Finset.univ (fun i y => c i x • eᵢ i y) x
      (fun i => mdifferentiableAt_const.smul_section (he i))
    rw [hsection, hsum, ContinuousLinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    change cov (c i x • eᵢ i) x u = _
    rw [hcov.smul_const (c i x) (he i), ContinuousLinearMap.smul_apply]
  change cov σ x u = e.symmL ℝ x d + cov (constantSection e (a x)) x u
  rw [hcov.congr_of_eventuallyEq hσ hτ Filter.univ_mem hnear, hconstant, hbasis]
  unfold τ
  rw [cov_sum_at cov Finset.univ (fun i y => c i y • eᵢ i y) x
      (fun i => (hc i).smul_section (he i))]
  simp only [ContinuousLinearMap.sum_apply, hmain, Finset.sum_add_distrib]
  exact add_comm _ _

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
private theorem deriv_comp_curve {a : M → E} {γ : ℝ → M} {t : ℝ}
    (ha : MDifferentiableAt I 𝓘(ℝ, E) a (γ t))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    deriv (a ∘ γ) t = mfderiv I 𝓘(ℝ, E) a (γ t) (curveVelocity γ t) := by
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
  exact mfderiv_comp_apply t ha hγ (show TangentSpace (𝓘(ℝ, ℝ)) t from (1 : ℝ))

/-- On a field obtained by restricting an ambient differentiable section to the curve,
the local derivative agrees with the actual bundled connection in the direction of the
curve velocity. -/
theorem covariantDerivativeIn_ambient
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (σ : ∀ x : M, TangentSpace I x) (t : ℝ) (ht : γ t ∈ e.baseSet)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun x => (⟨x, σ x⟩ : TangentBundle I M)) (γ t)) :
    covariantDerivativeIn e cov γ (fun s => σ (γ s)) t = cov σ (γ t) (curveVelocity γ t) := by
  have ha : MDifferentiableAt I 𝓘(ℝ, E) (fun y => fiberCoordinates e y (σ y)) (γ t) :=
    (e.mdifferentiableAt_section_iff I σ ht).1 hσ
  unfold covariantDerivativeIn
  rw [show (fun s => fiberCoordinates e (γ s) (σ (γ s))) =
    (fun y => fiberCoordinates e y (σ y)) ∘ γ from rfl, deriv_comp_curve ha hγ]
  exact (connection_in_trivialization e cov σ (γ t) (curveVelocity γ t) ht hσ).symm

omit [FiniteDimensional ℝ E] in
private theorem fiberCoordinates_change
    (e' : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e']
    (x : M) (he : x ∈ e.baseSet) (he' : x ∈ e'.baseSet) (v : TangentSpace I x) :
    e.coordChangeL ℝ e' x (fiberCoordinates e x v) = fiberCoordinates e' x v := by
  rw [e.coordChangeL_apply e' ⟨he, he'⟩]
  change fiberCoordinates e' x (constantSection e (fiberCoordinates e x v) x) = _
  rw [coordinates_constantSection e x he]

/-- The local covariant derivative agrees in any two compatible bundle trivializations around
the point. The derivative of the transition map is precisely the contribution of the section
with constant coordinates in the first trivialization when expressed in the second. -/
theorem covariantDerivativeIn_eq_in
    (e' : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e']
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (W : ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (he : γ t ∈ e.baseSet) (he' : γ t ∈ e'.baseSet)
    (hW : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun s => (⟨γ s, W s⟩ : TangentBundle I M)) t) :
    covariantDerivativeIn e cov γ W t = covariantDerivativeIn e' cov γ W t := by
  let a (s : ℝ) := fiberCoordinates e (γ s) (W s)
  let a' (s : ℝ) := fiberCoordinates e' (γ s) (W s)
  let L (s : ℝ) : E →L[ℝ] E := e.coordChangeL ℝ e' (γ s)
  let σ := constantSection e (a t)
  have hWcoords := (e.mdifferentiableAt_totalSpace_iff I
    (fun s => (⟨γ s, W s⟩ : TangentBundle I M)) ((e.mem_source).2 he)).1 hW
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t := hWcoords.1
  have ha : DifferentiableAt ℝ a t := hWcoords.2.differentiableAt
  have hL : DifferentiableAt ℝ L t := (hγ.coordChangeL he he').differentiableAt
  have hbase : ∀ᶠ s in 𝓝 t, γ s ∈ e.baseSet ∩ e'.baseSet :=
    hγ.continuousAt ((e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨he, he'⟩)
  have htransition (Y : ∀ s, TangentSpace I (γ s)) :
      (fun s => fiberCoordinates e' (γ s) (Y s)) =ᶠ[𝓝 t]
        (fun s => L s (fiberCoordinates e (γ s) (Y s))) := by
    filter_upwards [hbase] with s hs
    exact (fiberCoordinates_change e e' (γ s) hs.1 hs.2 (Y s)).symm
  have ha'deriv : deriv a' t = deriv L t (a t) + L t (deriv a t) :=
    (htransition W).deriv_eq.trans (deriv_clm_apply hL ha)
  have hσ_t : σ (γ t) = W t := coordinates_constantSection e (γ t) he (W t)
  have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun x => (⟨x, σ x⟩ : TangentBundle I M)) (γ t) :=
    constantSection_mdifferentiableAt e (γ t) he (a t)
  have hb : (fun s => fiberCoordinates e' (γ s) (σ (γ s))) =ᶠ[𝓝 t]
      (fun s => L s (a t)) := by
    filter_upwards [htransition (fun s => σ (γ s)), hbase] with s h hs
    exact h.trans (congrArg (L s) (constantSection_coordinates e (γ s) hs.1 (a t)))
  have hbderiv : deriv (fun s => fiberCoordinates e' (γ s) (σ (γ s))) t = deriv L t (a t) := by
    rw [hb.deriv_eq, deriv_clm_apply hL (differentiableAt_const (a t))]
    simp
  have hconn : cov σ (γ t) (curveVelocity γ t) =
      e'.symmL ℝ (γ t) (deriv L t (a t)) +
        cov (constantSection e' (a' t)) (γ t) (curveVelocity γ t) := by
    have h := (covariantDerivativeIn_ambient e' cov γ σ t he' hγ hσ).symm
    simpa only [covariantDerivativeIn, hbderiv, hσ_t, a'] using h
  have htransport (w : E) : e'.symmL ℝ (γ t) (L t w) = e.symmL ℝ (γ t) w := by
    have h := fiberCoordinates_change e e' (γ t) he he' (constantSection e w (γ t))
    rw [constantSection_coordinates e (γ t) he] at h
    change constantSection e' (L t w) (γ t) = constantSection e w (γ t)
    exact (congrArg (e'.symmL ℝ (γ t)) h).trans
      (coordinates_constantSection e' (γ t) he' (constantSection e w (γ t)))
  change e.symmL ℝ (γ t) (deriv a t) + cov σ (γ t) (curveVelocity γ t) =
    e'.symmL ℝ (γ t) (deriv a' t) + cov (constantSection e' (a' t)) (γ t) (curveVelocity γ t)
  rw [hconn, ha'deriv, map_add, htransport]
  abel

/-- The selected pointwise derivative can be computed in any compatible trivialization
around the base point of a differentiable field along the curve. -/
theorem covariantDerivativeAlong_eq_in
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (W : ∀ t, TangentSpace I (γ t)) (t : ℝ) (he : γ t ∈ e.baseSet)
    (hW : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun s => (⟨γ s, W s⟩ : TangentBundle I M)) t) :
    covariantDerivativeAlong cov γ W t = covariantDerivativeIn e cov γ W t :=
  covariantDerivativeIn_eq_in _ e cov γ W t (mem_baseSet_trivializationAt' (γ t)) he hW

/-- The intrinsic along-curve derivative agrees with the connection on an ambient
section restricted to the curve. -/
theorem covariantDerivativeAlong_ambient
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) (σ : ∀ x : M, TangentSpace I x) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun x => (⟨x, σ x⟩ : TangentBundle I M)) (γ t)) :
    covariantDerivativeAlong cov γ (fun s => σ (γ s)) t = cov σ (γ t) (curveVelocity γ t) :=
  covariantDerivativeIn_ambient _ cov γ σ t (mem_baseSet_trivializationAt' (γ t)) hγ hσ

omit [FiniteDimensional ℝ E] in
/-- The actual velocity of a curve which is `C²` on an open neighborhood is a
differentiable field along that curve. -/
theorem velocityLift_mdifferentiableAt_on_open
    (γ : ℝ → M) {U : Set ℝ} {t : ℝ} (hU : IsOpen U) (ht : t ∈ U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ U) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, E))
      (fun s => (⟨γ s, curveVelocity γ s⟩ : TangentBundle I M)) t := by
  let T (s : ℝ) : TangentBundle 𝓘(ℝ, ℝ) ℝ := ⟨s, (1 : ℝ)⟩
  have hT : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) T t := by
    apply (mdifferentiableAt_totalSpace 𝓘(ℝ, ℝ) T).2
    refine ⟨mdifferentiableAt_id, ?_⟩
    let et := trivializationAt ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _) t
    apply (mdifferentiableAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [et.open_baseSet.mem_nhds (mem_baseSet_trivializationAt' t)] with s hs
    change fiberCoordinates et s (show TangentSpace 𝓘(ℝ, ℝ) s from (1 : ℝ)) = (1 : ℝ)
    rw [fiberCoordinates_eq_linear et s hs, TangentBundle.continuousLinearMapAt_model_space]
    rfl
  have hUd : UniqueMDiffOn 𝓘(ℝ, ℝ) U := hU.uniqueMDiffOn
  have hMap := hγ.contMDiffOn_tangentMapWithin (m := 1) (by norm_num) hUd
  have hdom : (TotalSpace.proj : TangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ) ⁻¹' U ∈ 𝓝 (T t) :=
    (hU.preimage (FiberBundle.continuous_proj ℝ _)).mem_nhds ht
  have hMapAt := (hMap.contMDiffAt hdom).mdifferentiableAt one_ne_zero
  apply (hMapAt.comp t hT).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds ht] with s hs
  have hγs := ((hγ s hs).contMDiffAt (hU.mem_nhds hs)).mdifferentiableAt two_ne_zero
  change (⟨γ s, curveVelocity γ s⟩ : TangentBundle I M) =
    ⟨γ s, mfderivWithin 𝓘(ℝ, ℝ) I γ U s (show TangentSpace 𝓘(ℝ, ℝ) s from (1 : ℝ))⟩
  rw [mfderivWithin_eq_mfderiv (hUd s hs) hγs]
  rfl

/-- The acceleration of an actual locally `C²` curve can be computed in any compatible
trivialization. -/
theorem covariantAcceleration_eq_in_on_open
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (γ : ℝ → M) {U : Set ℝ} {t : ℝ} (he : γ t ∈ e.baseSet)
    (hU : IsOpen U) (ht : t ∈ U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ U) :
    covariantAcceleration cov γ t = covariantDerivativeIn e cov γ (curveVelocity γ) t :=
  covariantDerivativeAlong_eq_in e cov γ (curveVelocity γ) t he
    (velocityLift_mdifferentiableAt_on_open γ hU ht hγ)

/-- At a point where the original acceleration is zero, the new acceleration is precisely
the projective correction on the actual velocity. -/
theorem projective_covariantAcceleration_of_zero
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : ∀ x : M, TangentSpace I x →L[ℝ] ℝ) (γ : ℝ → M) (t : ℝ)
    (hzero : covariantAcceleration cov γ t = 0) :
    covariantAcceleration (projectivelyChanged cov α) γ t =
      (2 * α (γ t) (curveVelocity γ t)) • curveVelocity γ t := by
  simpa only [hzero, sub_zero] using projective_covariantAcceleration_sub cov α γ t

end MathLibrary.Geometry.ProjectiveConnections.Manifold.CurveDerivative
