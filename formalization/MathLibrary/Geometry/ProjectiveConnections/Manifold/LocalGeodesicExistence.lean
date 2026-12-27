import MathLibrary.Geometry.ProjectiveConnections.Manifold.CurveDerivative
import MathLibrary.Geometry.GeodesicParameters.Chart.LocalProjectiveEquivalence.LocalExistence
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The coordinate initial-value problem for an actual manifold connection

The Christoffel coefficients are obtained from Mathlib's bundled connection by
applying it to sections with constant coordinates in a tangent trivialization.
-/

open Bundle FiberBundle Filter Set NormedSpace
open scoped Manifold ContDiff Topology

namespace MathLibrary.Geometry.ProjectiveConnections.Manifold.LocalGeodesicExistence

open MathLibrary.Geometry.ProjectiveConnections.Manifold.CurveDerivative
open MathLibrary.Geometry.GeodesicParameters
open MathLibrary.Geometry.GeodesicParameters.Chart (ContinuousChristoffel)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private noncomputable abbrev tangentTriv (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (p : M) :=
  trivializationAt E (TangentSpace I : M → Type _) p

private theorem tangentTriv_baseSet (p : M) : (tangentTriv I p).baseSet = (extChartAt I p).source := by
  rw [extChartAt_source]
  rfl

private theorem fiberCoordinates_eq_linear (p x : M) (hx : x ∈ (tangentTriv I p).baseSet)
    (v : TangentSpace I x) :
    fiberCoordinates (tangentTriv I p) x v = (tangentTriv I p).continuousLinearMapAt ℝ x v := by
  exact congrFun ((tangentTriv I p).coe_continuousLinearEquivAt_eq (R := ℝ) hx) v

/-- The actual velocity is the derivative of the coordinate curve in its tangent trivialization. -/
theorem fiberCoordinates_curveVelocity (p : M) (γ : ℝ → M) (t : ℝ)
    (ht : γ t ∈ (extChartAt I p).source) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) :
    fiberCoordinates (tangentTriv I p) (γ t) (curveVelocity γ t) =
      deriv (extChartAt I p ∘ γ) t := by
  have h := ht
  rw [extChartAt_source] at h
  have ht' : γ t ∈ (tangentTriv I p).baseSet := by
    rw [tangentTriv_baseSet (I := I) p]
    exact ht
  rw [fiberCoordinates_eq_linear p (γ t) ht',
    TangentBundle.continuousLinearMapAt_trivializationAt h, ← fderiv_apply_one_eq_deriv,
    ← mfderiv_eq_fderiv]
  exact (mfderiv_comp_apply t (mdifferentiableAt_extChartAt (I := I) h) hγ
    (show TangentSpace (𝓘(ℝ, ℝ)) t from (1 : ℝ))).symm

private theorem constantSection_contMDiffOn (p : M) (w : E) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, constantSection (tangentTriv I p) w x⟩ : TangentBundle I M))
      (tangentTriv I p).baseSet := by
  let e := tangentTriv I p
  apply e.contMDiffOn_section_baseSet_iff.2
  apply (contMDiffOn_const (c := w)).congr
  intro y hy
  change fiberCoordinates e y (constantSection e w y) = w
  rw [fiberCoordinates_eq_linear p y hy, constantSection, e.continuousLinearMapAt_symmL hy]

private theorem constantSection_mdifferentiableAt (p x : M) (hx : x ∈ (tangentTriv I p).baseSet)
    (w : E) : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, constantSection (tangentTriv I p) w y⟩ : TangentBundle I M)) x :=
  (((constantSection_contMDiffOn p w) x hx).contMDiffAt
    ((tangentTriv I p).open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)

variable [FiniteDimensional ℝ E]

private noncomputable def frameChristoffel
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (p x : M)
    (hx : x ∈ (tangentTriv I p).baseSet) : E →L[ℝ] E →L[ℝ] E := by
  let e := tangentTriv I p
  let L : E →ₗ[ℝ] E →L[ℝ] E :=
    { toFun := fun w => (e.continuousLinearMapAt ℝ x).comp
        ((cov (constantSection e w) x).comp (e.symmL ℝ x))
      map_add' := fun w z => by
        have hsec : constantSection e (w + z) = constantSection e w + constantSection e z := by
          funext y
          exact map_add (e.symmL ℝ y) w z
        rw [hsec, cov.isCovariantDerivativeOnUniv.add
          (constantSection_mdifferentiableAt p x hx w) (constantSection_mdifferentiableAt p x hx z)]
        ext v
        simp [e]
      map_smul' := fun r w => by
        have hsec : constantSection e (r • w) = r • constantSection e w := by
          funext y
          exact map_smul (e.symmL ℝ y) r w
        rw [hsec, cov.isCovariantDerivativeOnUniv.smul_const r
          (constantSection_mdifferentiableAt p x hx w)]
        ext v
        simp [e] }
  exact L.toContinuousLinearMap.flip

/-- The Christoffel field of a genuine connection in the chosen extended chart. -/
noncomputable def chartChristoffel
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (p : M) : ContinuousChristoffel E := by
  classical
  exact fun z => if hz : z ∈ (extChartAt I p).target then
    frameChristoffel cov p ((extChartAt I p).symm z) (by
      rw [tangentTriv_baseSet]; exact (extChartAt I p).map_target hz)
    else 0

/-- In the actual chart, the Christoffel term is the bundled connection on a constant section. -/
theorem chartChristoffel_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (p x : M)
    (hx : x ∈ (extChartAt I p).source) (v w : E) :
    chartChristoffel cov p (extChartAt I p x) v w =
      (tangentTriv I p).continuousLinearMapAt ℝ x
        (cov (constantSection (tangentTriv I p) w) x ((tangentTriv I p).symmL ℝ x v)) := by
  rw [chartChristoffel, dif_pos ((extChartAt I p).map_source hx)]
  simp only [(extChartAt I p).left_inv hx]
  rfl

private theorem smooth_connection_on_constant_section_local [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (p x : M)
    (hx : x ∈ (tangentTriv I p).baseSet) (w : E) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y => ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _)
        E (TangentSpace I : M → Type _) p y p y (cov (constantSection (tangentTriv I p) w) y)) x := by
  let e := tangentTriv I p
  have hbase : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds hx
  obtain ⟨ρ, hρ, _⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) (c := x) hbase).mem_iff.1 hbase
  let σ : ∀ y : M, TangentSpace I y := (ρ : M → ℝ) • constantSection e w
  have hσ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun y => (⟨y, σ y⟩ : TangentBundle I M)) :=
    ContMDiffOn.smul_section_of_tsupport ρ.contMDiff.contMDiffOn e.open_baseSet hρ
      (constantSection_contMDiffOn p w)
  have hcovσ := contMDiffOn_univ.mp (hcov.contMDiff.contMDiff hσ.contMDiffOn)
  let eH := trivializationAt (E →L[ℝ] E) (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y) p
  have heH : x ∈ eH.baseSet := by
    change x ∈ (trivializationAt (E →L[ℝ] E)
      (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y) p).baseSet
    rw [hom_trivializationAt_baseSet]
    exact ⟨hx, hx⟩
  have hcomputed := (eH.contMDiffAt_section_iff heH).1 (hcovσ x)
  change ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y => ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _)
        E (TangentSpace I : M → Type _) p y p y (cov σ y)) x at hcomputed
  refine hcomputed.congr_of_eventuallyEq ?_
  have hW : {y : M | y ∈ e.baseSet ∧ ρ y = 1} ∈ 𝓝 x := by
    filter_upwards [hbase, ρ.eventuallyEq_one] with y hy hρy
    exact ⟨hy, hρy⟩
  obtain ⟨U, hU, hopen, hxU⟩ := mem_nhds_iff.mp hW
  filter_upwards [hopen.mem_nhds hxU] with y hy
  have hcov_eq : cov (constantSection e w) y = cov σ y := by
    apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (constantSection_mdifferentiableAt p y (hU hy).1 w) ((hσ y).mdifferentiableAt (by simp))
      Filter.univ_mem
    filter_upwards [hopen.mem_nhds hy] with z hz
    change constantSection e w z = ρ z • constantSection e w z
    rw [(hU hz).2, one_smul]
  rw [hcov_eq]

/-- The Christoffel field of a smooth connection is continuously differentiable on the open
interior of the extended chart target. -/
theorem chartChristoffel_contDiffOn [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (p : M) :
    ContDiffOn ℝ 1 (chartChristoffel cov p) (interior (extChartAt I p).target) := by
  apply contDiffOn_clm_apply.mpr
  intro v
  apply contDiffOn_clm_apply.mpr
  intro w z hz
  let φ := extChartAt I p
  let x := φ.symm z
  have hx : x ∈ (tangentTriv I p).baseSet := by
    rw [tangentTriv_baseSet]
    exact φ.map_target (interior_subset hz)
  have hinv : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm z :=
    (((contMDiffOn_extChartAt_symm p).mono interior_subset) z hz).contMDiffAt
      (isOpen_interior.mem_nhds hz)
  have hmodel := smooth_connection_on_constant_section_local cov hcov p x hx w
  have h := ((hmodel.comp z hinv).clm_apply (contMDiffAt_const (c := v))).contDiffAt.of_le
    (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  refine (h.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [isOpen_interior.mem_nhds hz] with y hy
  have hyT := interior_subset hy
  let a := φ.symm y
  have ha : a ∈ φ.source := φ.map_target hyT
  change chartChristoffel cov p y v w =
    (ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _)
      E (TangentSpace I : M → Type _) p a p a (cov (constantSection (tangentTriv I p) w) a)) v
  conv_lhs => rw [← φ.right_inv hyT]
  rw [chartChristoffel_apply cov p a ha]
  rfl

/--
Math Workspace anchor: #h-b4a030a0a1ec7e95

In the actual extended chart, the intrinsic acceleration of a locally `C²` curve is exactly
its coordinate acceleration with the Christoffel field of the same bundled connection.
-/
theorem chart_covariantAcceleration
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (p : M) (γ : ℝ → M)
    {U : Set ℝ} (hU : IsOpen U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ U)
    (hchart : MapsTo γ U (extChartAt I p).source) {t : ℝ} (ht : t ∈ U) :
    fiberCoordinates (tangentTriv I p) (γ t) (CurveDerivative.covariantAcceleration cov γ t) =
      Chart.covariantAcceleration (chartChristoffel cov p).toChristoffel (extChartAt I p ∘ γ) t := by
  let e := tangentTriv I p
  have htbase : γ t ∈ e.baseSet := by rw [tangentTriv_baseSet]; exact hchart ht
  have hvel : EqOn (fun s => fiberCoordinates e (γ s) (curveVelocity γ s))
      (deriv (extChartAt I p ∘ γ)) U := fun s hs => fiberCoordinates_curveVelocity p γ s (hchart hs)
        (((hγ s hs).contMDiffAt (hU.mem_nhds hs)).mdifferentiableAt two_ne_zero)
  have hvel_t : fiberCoordinates e (γ t) (curveVelocity γ t) = deriv (extChartAt I p ∘ γ) t := hvel ht
  have hvector : e.symmL ℝ (γ t) (deriv (extChartAt I p ∘ γ) t) = curveVelocity γ t := by
    rw [← hvel_t, show fiberCoordinates e (γ t) (curveVelocity γ t) =
      e.continuousLinearMapAt ℝ (γ t) (curveVelocity γ t) from
      fiberCoordinates_eq_linear p (γ t) htbase (curveVelocity γ t), e.symmL_continuousLinearMapAt htbase]
  rw [covariantAcceleration_eq_in_on_open e cov γ htbase hU ht hγ,
    fiberCoordinates_eq_linear p (γ t) htbase, covariantDerivativeIn, map_add,
    e.continuousLinearMapAt_symmL htbase, Chart.covariantAcceleration,
    Chart.continuous_christoffel_to_christoffel_apply, Function.comp_apply,
    chartChristoffel_apply cov p (γ t) (hchart ht), hvel.deriv hU ht, hvel_t, hvector]

/--
Math Workspace anchor: #h-b4a030a0a1ec7e95

Every nonzero tangent vector on a boundaryless Hausdorff smooth finite-dimensional real
manifold is the initial velocity of a regular local affine geodesic of the given smooth
connection. The curve is the inverse extended chart applied to the coordinate initial-value
solution, and its zero acceleration is intrinsic.
-/
theorem exists_local_manifold_geodesic [T2Space M] [BoundarylessManifold I M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (p : M) (v : TangentSpace I p) (hv : v ≠ 0) (t₀ : ℝ) :
    ∃ ε > 0, ∃ γ : ℝ → M,
      let J := Ioo (t₀ - ε) (t₀ + ε)
      γ t₀ = p ∧
        (⟨γ t₀, curveVelocity γ t₀⟩ : TangentBundle I M) = ⟨p, v⟩ ∧
        MapsTo γ J (extChartAt I p).source ∧ ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ J ∧
        ∀ t ∈ J, curveVelocity (I := I) γ t ≠ 0 ∧ CurveDerivative.covariantAcceleration cov γ t = 0 := by
  let e := tangentTriv I p
  let φ := extChartAt I p
  let v₀ := fiberCoordinates e p v
  have hpbase : p ∈ e.baseSet := mem_baseSet_trivializationAt' p
  have hv₀ : v₀ ≠ 0 := by
    intro hzero
    apply hv
    have h := congrArg (e.symmL ℝ p) hzero
    change e.symmL ℝ p (fiberCoordinates e p v) = e.symmL ℝ p 0 at h
    rw [show fiberCoordinates e p v = e.continuousLinearMapAt ℝ p v from
      fiberCoordinates_eq_linear p p hpbase v, e.symmL_continuousLinearMapAt hpbase, map_zero] at h
    exact h
  have hφp : φ p ∈ interior φ.target :=
    (I.isInteriorPoint_iff).1 (BoundarylessManifold.isInteriorPoint (I := I) (x := p))
  obtain ⟨ε, hε, c, hc₀, hc₁, hcRange, hc₂, hcEq⟩ :=
    Chart.exists_local_coordinate_geodesic (chartChristoffel cov p) isOpen_interior
      (chartChristoffel_contDiffOn cov hcov p) hφp hv₀ t₀
  let J := Ioo (t₀ - ε) (t₀ + ε)
  have hJ : IsOpen J := isOpen_Ioo
  have ht₀ : t₀ ∈ J := ⟨by linarith, by linarith⟩
  let γ := φ.symm ∘ c
  have hγ₀ : γ t₀ = p := by
    change φ.symm (c t₀) = p
    rw [hc₀, φ.left_inv (mem_extChartAt_source p)]
  have hcTarget : MapsTo c J φ.target := fun t ht => interior_subset (hcRange ht)
  have hγChart : MapsTo γ J φ.source := fun t ht => φ.map_target (hcTarget ht)
  have hγ₂ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ J :=
    (contMDiffOn_extChartAt_symm p).comp hc₂.contMDiffOn hcTarget
  have hround : EqOn (φ ∘ γ) c J := fun t ht => φ.right_inv (hcTarget ht)
  have hroundDeriv : EqOn (deriv (φ ∘ γ)) (deriv c) J := fun _ ht => hround.deriv hJ ht
  have hvel (t : ℝ) (ht : t ∈ J) :
      fiberCoordinates e (γ t) (curveVelocity γ t) = deriv c t :=
    (fiberCoordinates_curveVelocity p γ t (hγChart ht)
      (((hγ₂ t ht).contMDiffAt (hJ.mem_nhds ht)).mdifferentiableAt two_ne_zero)).trans
        (hroundDeriv ht)
  have hγBase (t : ℝ) (ht : t ∈ J) : γ t ∈ e.baseSet := by
    rw [tangentTriv_baseSet]; exact hγChart ht
  refine ⟨ε, hε, γ, hγ₀, ?_, hγChart, hγ₂, ?_⟩
  · have hstart : (⟨γ t₀, curveVelocity γ t₀⟩ : TangentBundle I M) ∈ e.source :=
      e.mem_source.2 (hγBase t₀ ht₀)
    have htarget : (⟨p, v⟩ : TangentBundle I M) ∈ e.source := e.mem_source.2 hpbase
    apply e.toOpenPartialHomeomorph.injOn hstart htarget
    apply Prod.ext
    · change (e ⟨γ t₀, curveVelocity γ t₀⟩).1 = (e ⟨p, v⟩).1
      rw [e.coe_fst hstart, e.coe_fst htarget]
      exact hγ₀
    · exact (hvel t₀ ht₀).trans hc₁
  · intro t ht
    have he := hγBase t ht
    constructor
    · intro hzero
      apply (hcEq t ht).1
      rw [← hvel t ht, hzero, fiberCoordinates_eq_linear p (γ t) he, map_zero]
    · have hmodel := chart_covariantAcceleration cov p γ hJ hγ₂ hγChart ht
      have hzero : Chart.covariantAcceleration (chartChristoffel cov p).toChristoffel (φ ∘ γ) t = 0 := by
        rw [Chart.covariantAcceleration, hroundDeriv.deriv hJ ht, hround ht, hroundDeriv ht]
        exact (hcEq t ht).2
      rw [hzero, fiberCoordinates_eq_linear p (γ t) he] at hmodel
      have h := congrArg (e.symmL ℝ (γ t)) hmodel
      change e.symmL ℝ (γ t) (e.continuousLinearMapAt ℝ (γ t)
        (CurveDerivative.covariantAcceleration cov γ t)) = e.symmL ℝ (γ t) 0 at h
      simpa only [e.symmL_continuousLinearMapAt he, map_zero] using h

end MathLibrary.Geometry.ProjectiveConnections.Manifold.LocalGeodesicExistence
