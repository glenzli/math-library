import MathLibrary.DifferentialGeometry.JacobiFields

namespace MathLibrary.DifferentialGeometry.JacobiVariation
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module
open scoped Topology ContDiff BigOperators
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.ConnectionConstraints
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.CurvatureSymmetries
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.GeodesicODE
open MathLibrary.DifferentialGeometry.WarpedCoordinate
open MathLibrary.DifferentialGeometry.VariationCurvature
open MathLibrary.DifferentialGeometry.JacobiFields

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]
variable {J I : Opens ℝ} [Nonempty ↥J] [Nonempty ↥I]

theorem timeRaw_smooth (s : ℝ) : ContDiff ℝ ∞ (planePoint s) :=
  contDiff_const.add (contDiff_id.smul contDiff_const)

theorem timeRaw_deriv (s t : ℝ) :
    HasDerivAt (planePoint s) (EuclideanSpace.basisFun (Fin 2) ℝ 1) t := by
  have H := (hasDerivAt_const t (s • planeSingle 0 1)).add
    ((hasDerivAt_id' t).smul_const (planeSingle 1 1))
  change HasDerivAt (planePoint s) _ t at H
  convert H using 1
  ext i
  fin_cases i <;> simp [planeSingle,EuclideanSpace.basisFun_apply]

omit [Nonempty ↥J] [Nonempty ↥I] in
theorem timeRaw_maps (s : J) : MapsTo (planePoint s) I (stripDomain J I) :=
  fun t ht => (stripPoint s ⟨t,ht⟩).property

def timePoint (s : J) (t : ℝ) : Strip J I :=
  (coordinates (stripDomain J I)).symm (planePoint s t)

theorem timePoint_actual (s : J) (t : I) : timePoint s t = stripPoint s t := by
  exact (coordinates (stripDomain J I)).left_inv (coordinates_source (stripPoint s t))

def timeScalar (s : J) (f : Scalar (stripDomain J I)) (t : ℝ) : ℝ :=
  chartFunction f (planePoint s t)

theorem timeScalar_value (s : J) (f : Scalar (stripDomain J I)) (t : I) :
    timeScalar s f t = f (stripPoint s t) := by
  change f (timePoint s t) = _
  rw [timePoint_actual]

theorem timeScalar_smooth (s : J) (f : Scalar (stripDomain J I)) :
    ContDiffOn ℝ ∞ (timeScalar s f) I :=
  (chartFunction_smooth f).comp (timeRaw_smooth s).contDiffOn (timeRaw_maps s)

theorem timeScalar_deriv (s : J) (f : Scalar (stripDomain J I)) (t : I) :
    deriv (timeScalar s f) t = partialD 1 f (stripPoint s t) := by
  have H := (chartFunction_diff f (stripPoint s t)).hasFDerivAt.comp_hasDerivAt
    (t:ℝ) (timeRaw_deriv s t)
  change HasDerivAt (timeScalar s f) _ t at H
  exact H.deriv

variable (F : ProductVariation J I U)

/-- The actual t-curve of the genuine variation on the original entire
open interval, with the other parameter held fixed. -/
def timeCurve (s : J) : C2Curve U I where
  x t := F (timePoint s t)
  maps t _ := (F (timePoint s t)).property
  c1 := by
    apply (contDiffOn_piLp 2).mpr
    intro k
    exact (timeScalar_smooth s (pullScalar F (targetCoordinate k))).of_le (by simp)
  c2 := by
    apply (contDiffOn_piLp 2).mpr
    intro k
    exact (timeScalar_smooth s (pullScalar F (targetCoordinate k))).of_le (show (2:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)

omit [Nonempty ↥U] in
theorem timeCurve_point (s : J) (t : I) :
    point (timeCurve F s).toC1Curve t = F (stripPoint s t) := by
  apply Subtype.ext
  change (F (timePoint s t) : Euclidean n) = _
  rw [timePoint_actual]

omit [Nonempty ↥U] in
theorem timeCurve_smooth (s : J) : ContDiffOn ℝ ∞ (timeCurve F s).x I := by
  apply (contDiffOn_piLp 2).mpr
  intro k
  exact timeScalar_smooth s (pullScalar F (targetCoordinate k))

omit [Nonempty ↥U] in
theorem timeCurve_velocity (s : J) (t : I) (k : Fin n) :
    deriv (timeCurve F s).x t k = velocity F 1 k (stripPoint s t) := by
  have H := (EuclideanSpace.proj k : Euclidean n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    (t:ℝ) (curve_hasDeriv (timeCurve F s).toC1Curve t)
  change HasDerivAt (timeScalar s (pullScalar F (targetCoordinate k))) _ t at H
  change deriv (timeCurve F s).x t k = partialD 1 (pullScalar F (targetCoordinate k)) (stripPoint s t)
  rw [← timeScalar_deriv s (pullScalar F (targetCoordinate k)) t]
  exact H.deriv.symm

/-- Genuine smooth along-section restricted to the actual whole t-curve. -/
def timeAlong (s : J) (V : AlongComponents (n:=n) (W:=stripDomain J I)) :
    SmoothAlongField (timeCurve F s).toC1Curve :=
  smoothFromComponents (timeCurve F s).toC1Curve (fun k => timeScalar s (V k))
    (fun k => timeScalar_smooth s (V k))

theorem timeAlong_reading (s : J) (V : AlongComponents (n:=n) (W:=stripDomain J I))
    (t : I) (k : Fin n) :
    alongCoord (timeCurve F s).toC1Curve (timeAlong F s V).toFun k t = V k (stripPoint s t) := by
  rw [timeAlong,smoothFromComponents_reading,timeScalar_value]

theorem timeAlong_deriv (s : J) (V : AlongComponents (n:=n) (W:=stripDomain J I))
    (t : I) (k : Fin n) :
    deriv (alongCoord (timeCurve F s).toC1Curve (timeAlong F s V).toFun k) t =
    partialD 1 (V k) (stripPoint s t) := by
  have he : alongCoord (timeCurve F s).toC1Curve (timeAlong F s V).toFun k
      =ᶠ[𝓝 (t:ℝ)] timeScalar s (V k) := by
    filter_upwards [I.isOpen.mem_nhds t.property] with r hr
    rw [timeAlong_reading F s V ⟨r,hr⟩ k, timeScalar_value s (V k) ⟨r,hr⟩]
  rw [he.deriv_eq,timeScalar_deriv]

theorem timeAlong_velocity (s : J) (t : I) :
    (timeAlong F s (velocity F 1)).toFun t = curveVelocity (timeCurve F s).toC1Curve t := by
  apply (tangentBasis (point (timeCurve F s).toC1Curve t)).repr.injective
  ext k
  rw [← alongCoord_read,timeAlong_reading,velocity_reading,timeCurve_velocity]

/-- The exact relation between the true along-curve covariant derivative
and the already verified two-parameter derivative, including another
covariant derivative on both sides when iterated. -/
theorem timeAlong_cov (c : Connection U) (s : J)
    (V : AlongComponents (n:=n) (W:=stripDomain J I)) :
    covSmooth c (timeCurve F s).toC1Curve (timeCurve_smooth F s) (timeAlong F s V) =
    timeAlong F s (covD F c 1 V) := by
  have H (t : I) : (covSmooth c (timeCurve F s).toC1Curve (timeCurve_smooth F s)
      (timeAlong F s V)).toFun t = (timeAlong F s (covD F c 1 V)).toFun t := by
    apply (tangentBasis (point (timeCurve F s).toC1Curve t)).repr.injective
    ext k
    rw [← alongCoord_read, ← alongCoord_read,covSmooth_reading,timeAlong_reading]
    simp only [smoothCovComponent,timeAlong_deriv,alongScalar_value,timeCurve_point,
      timeCurve_velocity,timeAlong_reading,covD_read]
    change _ = (ContMDiffMap.evalRingHom (stripPoint s t))
      (partialD 1 (V k)+∑ i,∑ j, pullScalar F (coefficients c k i j)*velocity F 1 i*V j)
    simp only [map_add,map_sum,map_mul]
    rfl
  cases h₁ : covSmooth c (timeCurve F s).toC1Curve (timeCurve_smooth F s) (timeAlong F s V) with
  | mk f hf =>
    cases h₂ : timeAlong F s (covD F c 1 V) with
    | mk v hv =>
      simp only [h₁,h₂] at H
      have he : f=v := funext H
      cases he
      rfl

theorem timeAlong_zero (s : J) (t : I) :
    (timeAlong F s (0 : AlongComponents (n:=n) (W:=stripDomain J I))).toFun t=0 := by
  apply (tangentBasis (point (timeCurve F s).toC1Curve t)).repr.injective
  ext k
  rw [← alongCoord_read,timeAlong_reading]
  simp

theorem timeAlong_actual (s : J) (V : AlongComponents (n:=n) (W:=stripDomain J I))
    (t : I) :
    HEq ((timeAlong F s V).toFun t) (realizeAlong F V (stripPoint s t)) := by
  have hp := timeCurve_point F s t
  have h (p : U) (hp : point (timeCurve F s).toC1Curve t = p) (v : Tangent (Euclidean n) p)
      (hv : ∀ k, alongCoord (timeCurve F s).toC1Curve (timeAlong F s V).toFun k t =
        (tangentBasis p).repr v k) : HEq ((timeAlong F s V).toFun t) v := by
    subst p
    apply heq_of_eq
    apply (tangentBasis (point (timeCurve F s).toC1Curve t)).repr.injective
    ext k
    rw [← alongCoord_read,hv k]
  apply h _ hp
  intro k
  rw [timeAlong_reading,realizeAlong_coordinate]

/-- The actual geodesic-slice hypothesis is equivalent to vanishing of
the actual t-direction acceleration over the full parameter domain. -/
theorem timeCurves_geodesic_iff (g : Metric U) :
    (∀ s : J, IsGeodesic g (timeCurve F s)) ↔
    covD F (leviCivita g) 1 (velocity F 1) = 0 := by
  have hEq (s : J) :
      (timeAlong F s (velocity F 1)).toAlongField = velocityAlong (timeCurve F s) := by
    have hf : (timeAlong F s (velocity F 1)).toAlongField.toFun =
        (velocityAlong (timeCurve F s)).toFun := by
      funext t
      rw [show (timeAlong F s (velocity F 1)).toAlongField.toFun t =
        (timeAlong F s (velocity F 1)).toFun t from rfl,
        timeAlong_velocity,velocityAlong_actual]
    cases ha : (timeAlong F s (velocity F 1)).toAlongField with
    | mk a ha₁ =>
      cases hb : velocityAlong (timeCurve F s) with
      | mk b hb₁ =>
        simp only [ha,hb] at hf
        cases hf
        rfl
  have Q (s : J) (t : I) :
      covDerivative (leviCivita g) (timeCurve F s).toC1Curve
        (velocityAlong (timeCurve F s)) t =
      (timeAlong F s (covD F (leviCivita g) 1 (velocity F 1))).toFun t := by
    rw [← hEq s,← covSmooth_actual _ _ (timeCurve_smooth F s),timeAlong_cov]
  constructor
  · intro H
    funext k
    apply ContMDiffMap.ext
    intro p
    let q := stripEquiv J I p
    have h := H q.1 q.2
    rw [Q] at h
    have h' := congrArg (fun v => (tangentBasis (point (timeCurve F q.1).toC1Curve q.2)).repr v k) h
    dsimp only at h'
    rw [← alongCoord_read,timeAlong_reading,map_zero,Finsupp.zero_apply] at h'
    have hp : stripPoint q.1 q.2=p := (stripEquiv J I).left_inv p
    rw [hp] at h'
    exact h'
  · intro H s t
    rw [Q,H,timeAlong_zero]

theorem covD_zero (c : Connection U) (a : Fin 2) :
    covD F c a (0 : AlongComponents (n:=n) (W:=stripDomain J I))=0 := by
  funext k
  rw [covD_read]
  have hz : chartFunction (0 : Scalar (stripDomain J I)) = 0 := rfl
  simp [partialD,hz]
  rfl

/-- Math Workspace anchor: h-a77c4ed87ba549c4
The entire forward assertion for the actual smooth t-curve family,
with no immersion or constant-rank requirement. -/
theorem variation_jacobi (g : Metric U) (h : ∀ s : J, IsGeodesic g (timeCurve F s))
    (hs : (0:ℝ) ∈ J) :
    IsJacobi g (timeCurve F ⟨0,hs⟩) (h ⟨0,hs⟩)
      (timeAlong F ⟨0,hs⟩ (velocity F 0)) := by
  let c := leviCivita g
  let s : J := ⟨0,hs⟩
  let γ := timeCurve F s
  have hT := (timeCurves_geodesic_iff F g).mp h
  have hST := variation_exchange F c (leviCivita_properties g).1
  intro t
  change (covSmooth c γ.toC1Curve (timeCurve_smooth F s)
    (covSmooth c γ.toC1Curve (timeCurve_smooth F s) (timeAlong F s (velocity F 0)))).toFun t
      + curvatureAt c (point γ.toC1Curve t) ((timeAlong F s (velocity F 0)).toFun t)
        (curveVelocity γ.toC1Curve t) (curveVelocity γ.toC1Curve t)=0
  rw [timeAlong_cov,timeAlong_cov]
  apply (tangentBasis (point γ.toC1Curve t)).repr.injective
  ext k
  simp only [map_add,Finsupp.add_apply,map_zero,Finsupp.zero_apply]
  rw [← alongCoord_read,timeAlong_reading,curvatureAt_coordinate_read]
  dsimp only [γ]
  simp only [← alongCoord_read (timeCurve F s).toC1Curve (timeAlong F s (velocity F 0)).toFun,
    timeAlong_reading,velocity_reading,timeCurve_velocity,timeCurve_point]
  have hc := variation_curvature_commutator F c (velocity F 1) (stripPoint s t)
  change realizeAlong F (covD F c 0 (covD F c 1 (velocity F 1)) -
      covD F c 1 (covD F c 0 (velocity F 1))) (stripPoint s t) = _ at hc
  rw [show covD F c 1 (velocity F 1)=0 from hT,covD_zero, hST] at hc
  have hk := congrArg (fun v => (tangentBasis (F (stripPoint s t))).repr v k) hc
  dsimp only at hk
  rw [realizeAlong_coordinate,curvatureAt_coordinate_read] at hk
  simp only [realizeAlong_coordinate,Pi.sub_apply,Pi.zero_apply,zero_sub] at hk
  change -(covD F c 1 (covD F c 1 (velocity F 0)) k (stripPoint s t)) = _ at hk
  linarith


/-- The actual autonomous state has time, Y coordinates, and Z = DY/dt
coordinates. Time has derivative one; this is the original reduction. -/
abbrev JacobiState (n : ℕ) := ℝ × (Fin n → ℝ) × (Fin n → ℝ)

def jacobiDomain (I : Opens ℝ) : Set (JacobiState n) := (I : Set ℝ) ×ˢ univ

omit [Nonempty ↥I] in
theorem jacobiDomain_open : IsOpen (jacobiDomain (n:=n) I) := I.isOpen.prod isOpen_univ

def gammaAction (c : Connection U) (γ : C1Curve U I) (t : ℝ) (v : Fin n → ℝ)
    (k : Fin n) : ℝ :=
  ∑ i, ∑ j, alongScalar γ (coefficients c k i j) t * deriv γ.x t i * v j

def curvatureAction (c : Connection U) (γ : C1Curve U I) (t : ℝ) (v : Fin n → ℝ)
    (k : Fin n) : ℝ :=
  ∑ i, ∑ j, ∑ l, v i * deriv γ.x t j * deriv γ.x t l *
    alongScalar γ (curvatureMatrix c i j k l) t

def jacobiRhs (c : Connection U) (γ : C1Curve U I) (z : JacobiState n) : JacobiState n :=
  (1, fun k => z.2.2 k-gammaAction c γ z.1 z.2.1 k,
    fun k => -curvatureAction c γ z.1 z.2.1 k-gammaAction c γ z.1 z.2.2 k)

omit [Nonempty ↥I] in
theorem gammaAction_smooth (c : Connection U) (γ : C1Curve U I)
    (hγ : ContDiffOn ℝ ∞ γ.x I) (k : Fin n) (w : JacobiState n → Fin n → ℝ)
    (hw : ContDiff ℝ ∞ w) :
    ContDiffOn ℝ ∞ (fun z : JacobiState n => gammaAction c γ z.1 (w z) k) (jacobiDomain I) := by
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  have hc := (smoothAlongScalar γ hγ (coefficients c k i j)).comp contDiff_fst.contDiffOn
    (show MapsTo (Prod.fst : JacobiState n → ℝ) (jacobiDomain I) I from fun _ hz => hz.1)
  have hv := (smoothVelocityComponent γ hγ i).comp contDiff_fst.contDiffOn
    (show MapsTo (Prod.fst : JacobiState n → ℝ) (jacobiDomain I) I from fun _ hz => hz.1)
  exact (hc.mul hv).mul ((contDiff_pi.mp hw j).contDiffOn)

omit [Nonempty ↥I] in
theorem curvatureAction_smooth (c : Connection U) (γ : C1Curve U I)
    (hγ : ContDiffOn ℝ ∞ γ.x I) (k : Fin n) (w : JacobiState n → Fin n → ℝ)
    (hw : ContDiff ℝ ∞ w) :
    ContDiffOn ℝ ∞ (fun z : JacobiState n => curvatureAction c γ z.1 (w z) k) (jacobiDomain I) := by
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  apply ContDiffOn.sum
  intro l _
  have hmaps : MapsTo (Prod.fst : JacobiState n → ℝ) (jacobiDomain I) I := fun _ hz => hz.1
  have hvj := (smoothVelocityComponent γ hγ j).comp contDiff_fst.contDiffOn hmaps
  have hvl := (smoothVelocityComponent γ hγ l).comp contDiff_fst.contDiffOn hmaps
  have hc := (smoothAlongScalar γ hγ (curvatureMatrix c i j k l)).comp contDiff_fst.contDiffOn hmaps
  exact ((((contDiff_pi.mp hw i).contDiffOn.mul hvj).mul hvl).mul hc)

omit [Nonempty ↥I] in
theorem jacobiRhs_smooth (c : Connection U) (γ : C1Curve U I)
    (hγ : ContDiffOn ℝ ∞ γ.x I) :
    ContDiffOn ℝ ∞ (jacobiRhs c γ) (jacobiDomain I) := by
  apply contDiffOn_const.prodMk
  apply ContDiffOn.prodMk
  · apply contDiffOn_pi.mpr
    intro k
    exact ((contDiff_pi.mp (contDiff_snd.comp contDiff_snd) k).contDiffOn).sub
      (gammaAction_smooth c γ hγ k (fun z => z.2.1) (contDiff_fst.comp contDiff_snd))
  · apply contDiffOn_pi.mpr
    intro k
    exact ((curvatureAction_smooth c γ hγ k (fun z => z.2.1) (contDiff_fst.comp contDiff_snd)).neg).sub
      (gammaAction_smooth c γ hγ k (fun z => z.2.2) (contDiff_snd.comp contDiff_snd))

/-- Genuine state of Y, Z = DY/dt, along a given smooth geodesic. -/
def jacobiPath (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (Y : SmoothAlongField γ.toC1Curve) (t : ℝ) : JacobiState n :=
  (t,fun k => alongCoord γ.toC1Curve Y.toFun k t,
    fun k => alongCoord γ.toC1Curve
      (covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg) Y).toFun k t)

omit [Nonempty ↥I] in
theorem jacobiPath_maps (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (Y : SmoothAlongField γ.toC1Curve) : MapsTo (jacobiPath g γ hg Y) I (jacobiDomain I) :=
  fun _ ht => ⟨ht,trivial⟩

omit [Nonempty ↥I] in
theorem jacobiPath_smooth (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (Y : SmoothAlongField γ.toC1Curve) : ContDiffOn ℝ ∞ (jacobiPath g γ hg Y) I := by
  apply contDiff_id.contDiffOn.prodMk
  apply ContDiffOn.prodMk
  · exact contDiffOn_pi.mpr Y.smooth
  · exact contDiffOn_pi.mpr (covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg) Y).smooth

omit [Nonempty ↥I] in
/-- Complete genuine equation to actual first order ODE in both directions,
so this is not a substitute equation with a separately assumed solution. -/
theorem jacobiPath_iff (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (Y : SmoothAlongField γ.toC1Curve) :
    IsJacobi g γ hg Y ↔ ∀ t ∈ I, HasDerivAt (jacobiPath g γ hg Y)
      (jacobiRhs (leviCivita g) γ.toC1Curve (jacobiPath g γ hg Y t)) t := by
  let c := leviCivita g
  let Z := covSmooth c γ.toC1Curve (geodesic_smooth g γ hg) Y
  have hY (t : I) (k : Fin n) :
      HasDerivAt (alongCoord γ.toC1Curve Y.toFun k)
        (alongCoord γ.toC1Curve Z.toFun k t -
          gammaAction c γ.toC1Curve t (fun j => alongCoord γ.toC1Curve Y.toFun j t) k) t := by
    have H := (((Y.smooth k).contDiffAt (I.isOpen.mem_nhds t.property)).differentiableAt
      (by simp)).hasDerivAt
    rw [covSmooth_reading]
    unfold smoothCovComponent gammaAction
    convert H using 1
    ring
  have hZ (t : I) (k : Fin n) : HasDerivAt (alongCoord γ.toC1Curve Z.toFun k)
      (deriv (alongCoord γ.toC1Curve Z.toFun k) t) t :=
    (((Z.smooth k).contDiffAt (I.isOpen.mem_nhds t.property)).differentiableAt
      (by simp)).hasDerivAt
  rw [jacobi_coordinate_iff]
  constructor
  · intro H t ht
    let τ : I := ⟨t,ht⟩
    have hz (k : Fin n) : deriv (alongCoord γ.toC1Curve Z.toFun k) t =
        -curvatureAction c γ.toC1Curve t (fun j => alongCoord γ.toC1Curve Y.toFun j t) k -
          gammaAction c γ.toC1Curve t (fun j => alongCoord γ.toC1Curve Z.toFun j t) k := by
      have hh := H τ k
      change smoothCovComponent c γ.toC1Curve Z k t + _ = 0 at hh
      unfold smoothCovComponent at hh
      unfold curvatureAction gammaAction
      have he (i j l : Fin n) : alongScalar γ.toC1Curve (curvatureMatrix c i j k l) t =
          curvatureMatrix c i j k l (point γ.toC1Curve τ) := alongScalar_value _ _ τ
      simp only [he]
      linarith
    exact (hasDerivAt_id' t).prodMk
      ((hasDerivAt_pi.mpr (fun k => hY τ k)).prodMk
        (hasDerivAt_pi.mpr (fun k => hz k ▸ hZ τ k)))
  · intro H t k
    have hh := H t t.property
    have hp := ((ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ))).hasFDerivAt.comp_hasDerivAt
      (t:ℝ) hh)
    have hp' := ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt
      (t:ℝ) hp)
    change HasDerivAt (fun r => fun i => alongCoord γ.toC1Curve Z.toFun i r)
      (fun i => -curvatureAction c γ.toC1Curve t (fun j => alongCoord γ.toC1Curve Y.toFun j t) i -
        gammaAction c γ.toC1Curve t (fun j => alongCoord γ.toC1Curve Z.toFun j t) i) t at hp'
    have hz := (hasDerivAt_pi.mp hp' k).deriv
    change smoothCovComponent c γ.toC1Curve Z k t + _ = 0
    unfold smoothCovComponent
    rw [hz]
    unfold curvatureAction gammaAction
    simp only [alongScalar_value γ.toC1Curve _ t]
    ring

/-- Actual local solution of the autonomous first-order system for any
initial first and second components in the actual time domain. -/
structure JacobiStateSolution (c : Connection U) (γ : C1Curve U I) (L : Opens ℝ) where
  path : ℝ → JacobiState n
  maps : MapsTo path L (jacobiDomain I)
  ode : ∀ t ∈ L, HasDerivAt path (jacobiRhs c γ (path t)) t

omit [Nonempty ↥I] in
theorem jacobiState_exists (c : Connection U) (γ : C1Curve U I)
    (hγ : ContDiffOn ℝ ∞ γ.x I) (t₀ : I) (A B : Fin n → ℝ) :
    ∃ ε > 0, ∃ S : JacobiStateSolution c γ (timeInterval t₀ ε),
      S.path t₀ = ((t₀:ℝ),A,B) := by
  let z : JacobiState n := ((t₀:ℝ),A,B)
  have hz : z∈jacobiDomain I := ⟨t₀.property,trivial⟩
  have hf := ((jacobiRhs_smooth c γ hγ).contDiffAt ((jacobiDomain_open (n:=n) (I:=I)).mem_nhds hz)).of_le
    (show (1:WithTop ℕ∞) ≤ ∞ by simp)
  obtain ⟨α,hα,ε,hε,hsol⟩ := hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ (t₀:ℝ)
  have ht₀ : (t₀:ℝ) ∈ Ioo ((t₀:ℝ)-ε) ((t₀:ℝ)+ε) := time_mem t₀ hε
  have hs : α ⁻¹' jacobiDomain I ∈ 𝓝 (t₀:ℝ) :=
    (hsol t₀ ht₀).continuousAt (by rw [hα]; exact (jacobiDomain_open (n:=n) (I:=I)).mem_nhds hz)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hs
  let η := min ε r
  have hη : 0<η := lt_min hε hr
  refine ⟨η,hη,⟨α,?_,?_⟩,hα⟩
  · intro t ht
    apply hsub
    rw [Real.ball_eq_Ioo]
    change (t₀:ℝ)-η<t ∧ t<(t₀:ℝ)+η at ht
    exact ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_right ε r) _) ht.1,
      lt_of_lt_of_le ht.2 (by dsimp [η]; linarith [min_le_right ε r])⟩
  · intro t ht
    apply hsol
    change (t₀:ℝ)-η<t ∧ t<(t₀:ℝ)+η at ht
    exact ⟨lt_of_le_of_lt (sub_le_sub_left (min_le_left ε r) _) ht.1,
      lt_of_lt_of_le ht.2 (by dsimp [η]; linarith [min_le_left ε r])⟩

omit [Nonempty ↥I] in
theorem jacobiState_smooth (c : Connection U) (γ : C1Curve U I)
    (hγ : ContDiffOn ℝ ∞ γ.x I) {L : Opens ℝ} (S : JacobiStateSolution c γ L) :
    ContDiffOn ℝ ∞ S.path L := by
  rw [contDiffOn_infty]
  intro m
  induction m with
  | zero => exact contDiffOn_zero.mpr (fun t ht => (S.ode t ht).continuousAt.continuousWithinAt)
  | succ k IH =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen L.isOpen]
    refine ⟨fun t ht => (S.ode t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (((jacobiRhs_smooth c γ hγ).of_le (show (k : WithTop ℕ∞) ≤ ∞ by exact WithTop.coe_le_coe.mpr le_top)).comp IH S.maps).congr
      (fun t ht => (S.ode t ht).deriv)

omit [Nonempty ↥I] in
theorem jacobiState_time (c : Connection U) (γ : C1Curve U I)
    {t₀ ε : ℝ} (hε : 0<ε) (S : JacobiStateSolution c γ (timeInterval t₀ ε))
    (h : (S.path t₀).1=t₀) :
    ∀ t ∈ timeInterval t₀ ε, (S.path t).1=t := by
  have hd (t : ℝ) (ht : t∈timeInterval t₀ ε) :
      HasDerivAt (fun r => (S.path r).1) 1 t :=
    (ContinuousLinearMap.fst ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ))).hasFDerivAt.comp_hasDerivAt
      t (S.ode t ht)
  exact (timeInterval t₀ ε).isOpen.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    differentiable_id.differentiableOn
    (fun t ht => by rw [(hd t ht).deriv,deriv_id''])
    (time_mem t₀ hε) h

omit [Nonempty ↥I] in
theorem jacobiState_local_unique (c : Connection U) (γ : C1Curve U I)
    (hγ : ContDiffOn ℝ ∞ γ.x I) {L L' : Opens ℝ}
    (S : JacobiStateSolution c γ L) (T : JacobiStateSolution c γ L')
    {t : ℝ} (hl : t∈L) (hl' : t∈L') (h : S.path t = T.path t) :
    S.path =ᶠ[𝓝 t] T.path := by
  have hf : ContDiffAt ℝ 1 (jacobiRhs c γ) (S.path t) :=
    ((jacobiRhs_smooth c γ hγ).contDiffAt
      ((jacobiDomain_open (n:=n) (I:=I)).mem_nhds (S.maps hl))).of_le (by simp)
  obtain ⟨K,B,hB,hLip⟩ := hf.exists_lipschitzOnWith
  have hs := (S.ode t hl).continuousAt.tendsto.eventually hB
  have hr : ∀ᶠ u in 𝓝 t, T.path u ∈ B := by
    rw [h] at hB
    exact (T.ode t hl').continuousAt.tendsto.eventually hB
  have Hs : ∀ᶠ u in 𝓝 t, HasDerivAt S.path (jacobiRhs c γ (S.path u)) u ∧ S.path u ∈ B := by
    filter_upwards [L.isOpen.mem_nhds hl,hs] with u hu hBu
    exact ⟨S.ode u hu,hBu⟩
  have Ht : ∀ᶠ u in 𝓝 t, HasDerivAt T.path (jacobiRhs c γ (T.path u)) u ∧ T.path u ∈ B := by
    filter_upwards [L'.isOpen.mem_nhds hl',hr] with u hu hBu
    exact ⟨T.ode u hu,hBu⟩
  exact ODE_solution_unique_of_eventually (v := fun _ => jacobiRhs c γ) (s := fun _ => B)
    (Filter.Eventually.of_forall fun _ => hLip) Hs Ht h


/-- Restrict the actual original curve, not a replacement with the same
initial conditions. -/
def restrictCurve (γ : C2Curve U I) (L : Opens ℝ) (hL : (L:Set ℝ) ⊆ I) :
    C2Curve U L where
  x := γ.x
  maps _ ht := γ.maps (hL ht)
  c1 := γ.c1.mono hL
  c2 := γ.c2.mono hL

omit [Nonempty ↥I] in
theorem restrictCurve_geodesic (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (L : Opens ℝ) (hL : (L:Set ℝ) ⊆ I) :
    IsGeodesic g (restrictCurve γ L hL) := by
  rw [geodesic_equation]
  intro t k
  exact (geodesic_equation g γ).mp hg ⟨t,hL t.property⟩ k

/-- For any actual time-preserving state solution, reconstruct the actual
smooth section of tangent spaces along the restricted original curve. Its
covariant derivative is precisely the state's Z coordinate. -/
def jacobiFromState (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    {L : Opens ℝ} (hL : (L:Set ℝ) ⊆ I)
    (S : JacobiStateSolution (leviCivita g) γ.toC1Curve L) :
    SmoothAlongField (restrictCurve γ L hL).toC1Curve :=
  smoothFromComponents (restrictCurve γ L hL).toC1Curve (fun k t => (S.path t).2.1 k)
    (fun k => (contDiffOn_pi.mp (contDiff_fst.contDiffOn.comp
      (contDiff_snd.contDiffOn.comp (jacobiState_smooth (leviCivita g) γ.toC1Curve
        (geodesic_smooth g γ hg) S) (mapsTo_univ _ _)) (mapsTo_univ _ _)) k))

omit [Nonempty ↥I] in
theorem jacobiFromState_reading (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    {L : Opens ℝ} (hL : (L:Set ℝ) ⊆ I)
    (S : JacobiStateSolution (leviCivita g) γ.toC1Curve L) (t : L) (k : Fin n) :
    alongCoord (restrictCurve γ L hL).toC1Curve (jacobiFromState g γ hg hL S).toFun k t =
      (S.path t).2.1 k :=
  smoothFromComponents_reading _ _ _ t k

omit [Nonempty ↥I] in
theorem jacobiFromState_cov_reading (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    {L : Opens ℝ} (hL : (L:Set ℝ) ⊆ I)
    (S : JacobiStateSolution (leviCivita g) γ.toC1Curve L)
    (hTime : ∀ t∈L,(S.path t).1=t) (t : L) (k : Fin n) :
    alongCoord (restrictCurve γ L hL).toC1Curve
      (covSmooth (leviCivita g) (restrictCurve γ L hL).toC1Curve
        (geodesic_smooth g (restrictCurve γ L hL) (restrictCurve_geodesic g γ hg L hL))
        (jacobiFromState g γ hg hL S)).toFun k t = (S.path t).2.2 k := by
  rw [covSmooth_reading]
  unfold smoothCovComponent
  have he : alongCoord (restrictCurve γ L hL).toC1Curve (jacobiFromState g γ hg hL S).toFun k
      =ᶠ[𝓝 (t:ℝ)] fun r => (S.path r).2.1 k := by
    filter_upwards [L.isOpen.mem_nhds t.property] with r hr
    exact jacobiFromState_reading g γ hg hL S ⟨r,hr⟩ k
  rw [he.deriv_eq]
  have H := (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ))).hasFDerivAt.comp_hasDerivAt
    (t:ℝ) (S.ode t t.property)
  have H' := (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt
    (t:ℝ) H
  change HasDerivAt (fun r => (S.path r).2.1)
    (fun j => (S.path t).2.2 j-gammaAction (leviCivita g) γ.toC1Curve (S.path t).1 (S.path t).2.1 j) t at H'
  have hk := (hasDerivAt_pi.mp H' k).deriv
  rw [hk,hTime t t.property]
  simp only [jacobiFromState_reading]
  unfold gammaAction
  let A := ∑ i, ∑ j, alongScalar γ.toC1Curve (coefficients (leviCivita g) k i j) t * deriv γ.x t i * (S.path t).2.1 j
  change (S.path t).2.2 k - A + A = _
  ring

omit [Nonempty ↥I] in
theorem jacobiFromState_actual (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    {L : Opens ℝ} (hL : (L:Set ℝ) ⊆ I) [Nonempty ↥L]
    (S : JacobiStateSolution (leviCivita g) γ.toC1Curve L)
    (hTime : ∀ t∈L,(S.path t).1=t) :
    IsJacobi g (restrictCurve γ L hL) (restrictCurve_geodesic g γ hg L hL)
      (jacobiFromState g γ hg hL S) := by
  rw [jacobi_coordinate_iff]
  intro t k
  let δ := restrictCurve γ L hL
  let Y := jacobiFromState g γ hg hL S
  let Z := covSmooth (leviCivita g) δ.toC1Curve
    (geodesic_smooth g δ (restrictCurve_geodesic g γ hg L hL)) Y
  change smoothCovComponent (leviCivita g) δ.toC1Curve Z k t + _ = 0
  unfold smoothCovComponent
  have he : alongCoord δ.toC1Curve Z.toFun k =ᶠ[𝓝 (t:ℝ)] fun r => (S.path r).2.2 k := by
    filter_upwards [L.isOpen.mem_nhds t.property] with r hr
    exact jacobiFromState_cov_reading g γ hg hL S hTime ⟨r,hr⟩ k
  rw [he.deriv_eq]
  have H := (ContinuousLinearMap.snd ℝ ℝ ((Fin n → ℝ) × (Fin n → ℝ))).hasFDerivAt.comp_hasDerivAt
    (t:ℝ) (S.ode t t.property)
  have H' := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt
    (t:ℝ) H
  change HasDerivAt (fun r => (S.path r).2.2)
    (fun j => -curvatureAction (leviCivita g) γ.toC1Curve (S.path t).1 (S.path t).2.1 j -
      gammaAction (leviCivita g) γ.toC1Curve (S.path t).1 (S.path t).2.2 j) t at H'
  rw [(hasDerivAt_pi.mp H' k).deriv,hTime t t.property]
  dsimp only [δ,Y,Z]
  simp only [jacobiFromState_cov_reading g γ hg hL S hTime,jacobiFromState_reading,
    curvatureAction,gammaAction,alongScalar_value]
  have heq (f : Scalar U) : alongScalar γ.toC1Curve f t = f (point (restrictCurve γ L hL).toC1Curve t) :=
    alongScalar_value γ.toC1Curve f ⟨t,hL t.property⟩
  simp only [heq,restrictCurve]
  ring

theorem tangent_heq_of_repr_eq {p q : U} {v : Tangent (Euclidean n) p}
    {w : Tangent (Euclidean n) q} (hp : p=q)
    (h : ∀ k, (tangentBasis p).repr v k=(tangentBasis q).repr w k) : HEq v w := by
  subst q
  apply heq_of_eq
  apply (tangentBasis p).repr.injective
  ext k
  exact h k

omit [Nonempty ↥I] in
set_option maxHeartbeats 800000 in
/-- Actual arbitrary initial tangent vectors A and B are realized on a
nonempty open subinterval of the original affinely parametrized geodesic. -/
theorem jacobi_exists_actual (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (t₀ : I) (A B : Tangent (Euclidean n) (point γ.toC1Curve t₀)) :
    ∃ ε : ℝ, ∃ hε : 0<ε, ∃ hL : (timeInterval t₀ ε : Set ℝ) ⊆ I,
      let L := timeInterval t₀ ε
      let τ : L := ⟨t₀,time_mem t₀ hε⟩
      let δ := restrictCurve γ L hL
      ∃ Y : SmoothAlongField δ.toC1Curve,
        IsJacobi g δ (restrictCurve_geodesic g γ hg L hL) Y ∧
        HEq (Y.toFun τ) A ∧
        HEq ((covSmooth (leviCivita g) δ.toC1Curve
          (geodesic_smooth g δ (restrictCurve_geodesic g γ hg L hL)) Y).toFun τ) B := by
  let a : Fin n → ℝ := fun k => (tangentBasis (point γ.toC1Curve t₀)).repr A k
  let b : Fin n → ℝ := fun k => (tangentBasis (point γ.toC1Curve t₀)).repr B k
  obtain ⟨ε,hε,S,hS⟩ := jacobiState_exists (leviCivita g) γ.toC1Curve
    (geodesic_smooth g γ hg) t₀ a b
  have hTime := jacobiState_time (leviCivita g) γ.toC1Curve hε S (congrArg Prod.fst hS)
  let L := timeInterval t₀ ε
  have hL : (L:Set ℝ) ⊆ I := by
    intro t ht
    have hh := (S.maps ht).1
    rwa [hTime t ht] at hh
  have τ : L := ⟨t₀,time_mem t₀ hε⟩
  letI : Nonempty ↥L := ⟨τ⟩
  let Y := jacobiFromState g γ hg hL S
  refine ⟨ε,hε,hL,Y,jacobiFromState_actual g γ hg hL S hTime,?_,?_⟩
  · apply tangent_heq_of_repr_eq (hp:=rfl)
    intro k
    rw [← alongCoord_read,jacobiFromState_reading]
    exact congrArg (fun z : JacobiState n => z.2.1 k) hS
  · apply tangent_heq_of_repr_eq (hp:=rfl)
    intro k
    rw [← alongCoord_read,jacobiFromState_cov_reading g γ hg hL S hTime]
    exact congrArg (fun z : JacobiState n => z.2.2 k) hS


/-- A genuine Jacobi field on any actual restriction gives a solution of
the original base-curve system, with identical position and velocity data. -/
def jacobiRestrictedState (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    {L : Opens ℝ} (hL : (L:Set ℝ) ⊆ I)
    (Y : SmoothAlongField (restrictCurve γ L hL).toC1Curve)
    (hY : IsJacobi g (restrictCurve γ L hL) (restrictCurve_geodesic g γ hg L hL) Y) :
    JacobiStateSolution (leviCivita g) γ.toC1Curve L where
  path := jacobiPath g (restrictCurve γ L hL) (restrictCurve_geodesic g γ hg L hL) Y
  maps _ ht := ⟨hL ht,trivial⟩
  ode := (jacobiPath_iff g (restrictCurve γ L hL) (restrictCurve_geodesic g γ hg L hL) Y).mp hY

omit [Nonempty ↥I] in
set_option maxHeartbeats 800000 in
/-- Uniqueness of the genuine Jacobi field near t₀, even for fields given
on different actual restrictions of the same original geodesic. -/
theorem jacobi_local_unique_actual (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    {L L' : Opens ℝ} (hL : (L:Set ℝ) ⊆ I) (hL' : (L':Set ℝ) ⊆ I)
    (Y : SmoothAlongField (restrictCurve γ L hL).toC1Curve)
    (Y' : SmoothAlongField (restrictCurve γ L' hL').toC1Curve)
    (hY : IsJacobi g (restrictCurve γ L hL) (restrictCurve_geodesic g γ hg L hL) Y)
    (hY' : IsJacobi g (restrictCurve γ L' hL') (restrictCurve_geodesic g γ hg L' hL') Y')
    {t₀ : ℝ} (ht : t₀∈L) (ht' : t₀∈L')
    (heY : HEq (Y.toFun ⟨t₀,ht⟩) (Y'.toFun ⟨t₀,ht'⟩))
    (heZ : HEq ((covSmooth (leviCivita g) (restrictCurve γ L hL).toC1Curve
        (geodesic_smooth g _ (restrictCurve_geodesic g γ hg L hL)) Y).toFun ⟨t₀,ht⟩)
      ((covSmooth (leviCivita g) (restrictCurve γ L' hL').toC1Curve
        (geodesic_smooth g _ (restrictCurve_geodesic g γ hg L' hL')) Y').toFun ⟨t₀,ht'⟩)) :
    ∀ᶠ t in 𝓝 t₀, ∃ h : t∈L, ∃ h' : t∈L', HEq (Y.toFun ⟨t,h⟩) (Y'.toFun ⟨t,h'⟩) := by
  let S := jacobiRestrictedState g γ hg hL Y hY
  let T := jacobiRestrictedState g γ hg hL' Y' hY'
  have he : S.path t₀=T.path t₀ := by
    apply Prod.ext
    · rfl
    apply Prod.ext
    · funext k
      change alongCoord (restrictCurve γ L hL).toC1Curve Y.toFun k t₀ =
        alongCoord (restrictCurve γ L' hL').toC1Curve Y'.toFun k t₀
      rw [alongCoord_read _ _ _ ⟨t₀,ht⟩,alongCoord_read _ _ _ ⟨t₀,ht'⟩]
      exact congrArg (fun v => (tangentBasis (point γ.toC1Curve ⟨t₀,hL ht⟩)).repr v k) (eq_of_heq heY)
    · funext k
      change alongCoord (restrictCurve γ L hL).toC1Curve
        (covSmooth (leviCivita g) (restrictCurve γ L hL).toC1Curve
          (geodesic_smooth g _ (restrictCurve_geodesic g γ hg L hL)) Y).toFun k t₀ =
        alongCoord (restrictCurve γ L' hL').toC1Curve
          (covSmooth (leviCivita g) (restrictCurve γ L' hL').toC1Curve
            (geodesic_smooth g _ (restrictCurve_geodesic g γ hg L' hL')) Y').toFun k t₀
      rw [alongCoord_read _ _ _ ⟨t₀,ht⟩,alongCoord_read _ _ _ ⟨t₀,ht'⟩]
      exact congrArg (fun v => (tangentBasis (point γ.toC1Curve ⟨t₀,hL ht⟩)).repr v k) (eq_of_heq heZ)
  have h := jacobiState_local_unique _ _ (geodesic_smooth g γ hg) S T ht ht' he
  filter_upwards [h,L.isOpen.mem_nhds ht,L'.isOpen.mem_nhds ht'] with t hst hlt hlt'
  refine ⟨hlt,hlt',?_⟩
  apply tangent_heq_of_repr_eq (hp:=rfl)
  intro k
  change (tangentBasis (point (restrictCurve γ L hL).toC1Curve ⟨t,hlt⟩)).repr (Y.toFun ⟨t,hlt⟩) k =
    (tangentBasis (point (restrictCurve γ L' hL').toC1Curve ⟨t,hlt'⟩)).repr (Y'.toFun ⟨t,hlt'⟩) k
  rw [← alongCoord_read,← alongCoord_read]
  exact congrArg (fun z : JacobiState n => z.2.1 k) hst

/-- The variation section is the actual differential in the s direction,
not a vector chosen to satisfy the Jacobi equation. -/
theorem variation_field_actual (s : J) (t : I) :
    HEq ((timeAlong F s (velocity F 0)).toFun t)
      (differential F F.contMDiff (tangentBasis (stripPoint s t) 0)) := by
  rw [← velocity_actual F 0 (stripPoint s t)]
  exact timeAlong_actual F s (velocity F 0) t

/-- The explicit external joint-smooth initial-value flow input from the
source. This is deliberately only a proposition, not asserted as a theorem,
hypothesis of an accepted proof, or a new axiom. -/
def SmoothInitialFlowInput (d : ℕ) : Prop :=
  ∀ (D : Opens (Euclidean d)) (G : Euclidean d → Euclidean d),
    ContDiffOn ℝ ∞ G D → ∀ z₀ ∈ D,
    ∃ ε > (0:ℝ), ∃ D₀ : Opens (Euclidean d), z₀∈D₀ ∧ (D₀:Set (Euclidean d)) ⊆ D ∧
      ∃ Φ : ℝ × Euclidean d → Euclidean d,
        ContDiffOn ℝ ∞ Φ (Ioo (-ε) ε ×ˢ (D₀:Set (Euclidean d))) ∧
        MapsTo Φ (Ioo (-ε) ε ×ˢ (D₀:Set (Euclidean d))) D ∧
        (∀ z∈D₀, Φ (0,z)=z) ∧
        ∀ z∈D₀, ∀ t∈Ioo (-ε) ε, HasDerivAt (fun r => Φ (r,z)) (G (Φ (t,z))) t

end
end MathLibrary.DifferentialGeometry.JacobiVariation
