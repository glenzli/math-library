import MathLibrary.Geometry.ProjectiveConnections.Manifold.LocalGeodesicExistence
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Smoothness of affine geodesics of a smooth connection

In a genuine extended chart the position and velocity of a `C²` affine geodesic
satisfy the autonomous coordinate geodesic equation. The smooth Christoffel
field and the equation upgrade the phase curve one derivative at a time.
-/

open Bundle FiberBundle Filter Set NormedSpace
open scoped ContDiff Manifold Topology

namespace MathLibrary.Geometry.ProjectiveConnections.Manifold.SmoothGeodesicRegularity

open MathLibrary.Geometry.GeodesicParameters
open MathLibrary.Geometry.ProjectiveConnections.Manifold.CurveDerivative
open MathLibrary.Geometry.ProjectiveConnections.Manifold.LocalGeodesicExistence

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private noncomputable abbrev tangentTriv (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (p : M) :=
  trivializationAt E (TangentSpace I : M → Type _) p

private theorem tangentTriv_baseSet (p : M) : (tangentTriv I p).baseSet = (extChartAt I p).source := by
  rw [extChartAt_source]
  rfl

private theorem constantSection_smoothOn (p : M) (w : E) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, constantSection (tangentTriv I p) w x⟩ : TangentBundle I M))
      (tangentTriv I p).baseSet := by
  let e := tangentTriv I p
  apply e.contMDiffOn_section_baseSet_iff.2
  apply (contMDiffOn_const (c := w)).congr
  intro y hy
  change fiberCoordinates e y (e.symmL ℝ y w) = w
  have hcoords : fiberCoordinates e y (e.symmL ℝ y w) = e.continuousLinearMapAt ℝ y (e.symmL ℝ y w) :=
    congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hy) (e.symmL ℝ y w)
  rw [hcoords, e.continuousLinearMapAt_symmL hy]

variable [FiniteDimensional ℝ E] [T2Space M]

private theorem smooth_local_connection_in_chart
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (p x : M)
    (hx : x ∈ (tangentTriv I p).baseSet) (Y : ∀ y : M, TangentSpace I y)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun y => (⟨y, Y y⟩ : TangentBundle I M))
      (tangentTriv I p).baseSet) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
      (fun y => ContinuousLinearMap.inCoordinates E (TangentSpace I : M → Type _)
        E (TangentSpace I : M → Type _) p y p y (cov Y y)) x := by
  let e := tangentTriv I p
  have hbase : e.baseSet ∈ 𝓝 x := e.open_baseSet.mem_nhds hx
  obtain ⟨ρ, hρ, _⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) (c := x) hbase).mem_iff.1 hbase
  let σ : ∀ y : M, TangentSpace I y := (ρ : M → ℝ) • Y
  have hσ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (fun y => (⟨y, σ y⟩ : TangentBundle I M)) :=
    ContMDiffOn.smul_section_of_tsupport ρ.contMDiff.contMDiffOn e.open_baseSet hρ hY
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
  have hYy := ((hY y (hU hy).1).contMDiffAt (e.open_baseSet.mem_nhds (hU hy).1)).mdifferentiableAt
    (by simp)
  have hcov_eq : cov Y y = cov σ y := by
    apply cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hYy
      ((hσ y).mdifferentiableAt (by simp)) Filter.univ_mem
    filter_upwards [hopen.mem_nhds hy] with z hz
    change Y z = ρ z • Y z
    rw [(hU hz).2, one_smul]
  rw [hcov_eq]

/-- The Christoffel field of the actual smooth connection is smooth in the interior of the
extended chart target. -/
theorem chartChristoffel_contDiffOn_infty
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (p : M) :
    ContDiffOn ℝ ∞ (chartChristoffel cov p) (interior (extChartAt I p).target) := by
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
  have hmodel := smooth_local_connection_in_chart cov hcov p x hx (constantSection (tangentTriv I p) w)
    (constantSection_smoothOn p w)
  have h := ((hmodel.comp z hinv).clm_apply (contMDiffAt_const (c := v))).contDiffAt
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

private theorem contDiffOn_infty_of_autonomous_equation
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set ℝ} {V : Set P} {X : ℝ → P} {F : P → P}
    (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U) (hF : ContDiffOn ℝ ∞ F V)
    (hmap : MapsTo X U V) (hode : EqOn (deriv X) (F ∘ X) U) :
    ContDiffOn ℝ ∞ X U := by
  apply contDiffOn_infty.2
  intro n
  induction n with
  | zero => exact hX.of_le (by simp)
  | succ n ih =>
    suffices ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) X U by simpa using this
    refine (contDiffOn_succ_iff_deriv_of_isOpen hU).2
      ⟨hX.differentiableOn one_ne_zero, by simp, ?_⟩
    exact (((contDiffOn_infty.1 hF) n).comp ih hmap).congr hode

/--
Math Workspace anchor: #h-787510f4a4b9db28

A `C²` affine geodesic of an actual smooth connection is smooth on its open time domain.
The intrinsic acceleration equation gives the autonomous phase equation in each local chart.
-/
theorem affine_geodesic_contMDiff [BoundarylessManifold I M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (γ : ℝ → M) {U : Set ℝ} (hU : IsOpen U) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ U)
    (haffine : ∀ t ∈ U, covariantAcceleration cov γ t = 0) : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ U := by
  intro t ht
  let p := γ t
  let e := tangentTriv I p
  let φ := extChartAt I p
  let D := interior φ.target
  let c := φ ∘ γ
  have hγ_at := (hγ t ht).contMDiffAt (hU.mem_nhds ht)
  have hc_at : ContinuousAt c t := (continuousAt_extChartAt (I := I) p).comp hγ_at.continuousAt
  have hγ_near : ∀ᶠ s in 𝓝 t, γ s ∈ φ.source :=
    hγ_at.continuousAt (extChartAt_source_mem_nhds (I := I) p)
  have htD : c t ∈ D :=
    (I.isInteriorPoint_iff).1 (BoundarylessManifold.isInteriorPoint (I := I) (x := p))
  have hc_near : ∀ᶠ s in 𝓝 t, c s ∈ D := hc_at (isOpen_interior.mem_nhds htD)
  have hnear : ∀ᶠ s in 𝓝 t, s ∈ U ∧ γ s ∈ φ.source ∧ c s ∈ D := by
    filter_upwards [hU.mem_nhds ht, hγ_near, hc_near] with s hs hs_source hs_target
    exact ⟨hs, hs_source, hs_target⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  let J := Metric.ball t δ
  have hJ : IsOpen J := Metric.isOpen_ball
  have htJ : t ∈ J := Metric.mem_ball_self hδ
  have hJU : J ⊆ U := fun _ hs => (hball _ hs).1
  have hchart : MapsTo γ J φ.source := fun s hs => (hball s hs).2.1
  have hcD : MapsTo c J D := fun s hs => (hball s hs).2.2
  have hγ₂ := hγ.mono hJU
  have hc₂ : ContDiffOn ℝ 2 c J := by
    have hφ : ContMDiffOn I 𝓘(ℝ, E) 2 φ φ.source := by
      change ContMDiffOn I 𝓘(ℝ, E) 2 (extChartAt I p) (extChartAt I p).source
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt (I := I) (n := 2) (x := p)
    exact (hφ.comp hγ₂ hchart).contDiffOn
  have hw₁ : ContDiffOn ℝ 1 (deriv c) J := hc₂.deriv_of_isOpen hJ (by norm_num)
  let phase (s : ℝ) := (c s, deriv c s)
  have hphase : ContDiffOn ℝ 1 phase J := (hc₂.of_le (by norm_num)).prodMk hw₁
  let F := Chart.geodesicSystem (chartChristoffel cov p)
  have hF : ContDiffOn ℝ ∞ F ((Prod.fst : E × E → E) ⁻¹' D) := by
    have hcoord : ContDiffOn ℝ ∞ (fun z : E × E => chartChristoffel cov p z.1)
        ((Prod.fst : E × E → E) ⁻¹' D) :=
      (chartChristoffel_contDiffOn_infty cov hcov p).comp contDiff_fst.contDiffOn (fun _ hz => hz)
    have hspeed : ContDiffOn ℝ ∞ (Prod.snd : E × E → E) ((Prod.fst : E × E → E) ⁻¹' D) :=
      contDiff_snd.contDiffOn
    exact hspeed.prodMk (((hcoord.clm_apply hspeed).clm_apply hspeed).neg)
  have hphaseMap : MapsTo phase J ((Prod.fst : E × E → E) ⁻¹' D) := fun s hs => hcD hs
  have hode : EqOn (deriv phase) (F ∘ phase) J := by
    intro s hs
    have hzero := chart_covariantAcceleration cov p γ hJ hγ₂ hchart hs
    rw [haffine s (hJU hs)] at hzero
    have hsBase : γ s ∈ e.baseSet := by rw [tangentTriv_baseSet]; exact hchart hs
    have hcz : fiberCoordinates e (γ s) (0 : TangentSpace I (γ s)) = 0 :=
      (congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hsBase) 0).trans (map_zero _)
    have hacc : deriv (deriv c) s + chartChristoffel cov p (c s) (deriv c s) (deriv c s) = 0 := by
      rw [Chart.covariantAcceleration, Chart.continuous_christoffel_to_christoffel_apply] at hzero
      exact hzero.symm.trans hcz
    have hvel := (((hc₂ s hs).contDiffAt (hJ.mem_nhds hs)).differentiableAt two_ne_zero).hasDerivAt
    have hderiv := (((hw₁ s hs).contDiffAt (hJ.mem_nhds hs)).differentiableAt one_ne_zero).hasDerivAt
    calc
      deriv phase s = (deriv c s, deriv (deriv c) s) := (hvel.prodMk hderiv).deriv
      _ = F (phase s) := congrArg (fun a : E => (deriv c s, a)) (add_eq_zero_iff_eq_neg.1 hacc)
  have hphase_smooth := contDiffOn_infty_of_autonomous_equation hJ hphase hF hphaseMap hode
  have hc_smooth : ContDiffOn ℝ ∞ c J := contDiff_fst.comp_contDiffOn hphase_smooth
  have hc_target : MapsTo c J φ.target := fun s hs => interior_subset (hcD hs)
  have hlift : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (φ.symm ∘ c) J :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).comp hc_smooth.contMDiffOn hc_target
  have hsmooth := (hlift t htJ).contMDiffAt (hJ.mem_nhds htJ)
  apply ContMDiffAt.contMDiffWithinAt
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [hJ.mem_nhds htJ] with s hs
  exact (φ.left_inv (hchart hs)).symm

/--
Math Workspace anchor: #h-787510f4a4b9db28

The local affine initial-value solution with the prescribed nonzero actual initial velocity
is smooth on its time interval.
-/
theorem exists_local_smooth_manifold_geodesic [BoundarylessManifold I M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (p : M) (v : TangentSpace I p) (hv : v ≠ 0) (t₀ : ℝ) :
    ∃ ε > 0, ∃ γ : ℝ → M,
      let J := Ioo (t₀ - ε) (t₀ + ε)
      γ t₀ = p ∧
        (⟨γ t₀, curveVelocity γ t₀⟩ : TangentBundle I M) = ⟨p, v⟩ ∧
        MapsTo γ J (extChartAt I p).source ∧ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J ∧
        ∀ t ∈ J, curveVelocity (I := I) γ t ≠ 0 ∧ covariantAcceleration cov γ t = 0 := by
  obtain ⟨ε, hε, γ, hpoint, hjet, hchart, hγ, hgeo⟩ :=
    exists_local_manifold_geodesic cov hcov p v hv t₀
  exact ⟨ε, hε, γ, hpoint, hjet, hchart,
    affine_geodesic_contMDiff cov hcov γ isOpen_Ioo hγ (fun t ht => (hgeo t ht).2), hgeo⟩

end MathLibrary.Geometry.ProjectiveConnections.Manifold.SmoothGeodesicRegularity
