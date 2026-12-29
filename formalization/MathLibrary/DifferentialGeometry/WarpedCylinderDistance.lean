import MathLibrary.DifferentialGeometry.RiemannianDistance
import MathLibrary.DifferentialGeometry.CircleMetrics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos

namespace MathLibrary.DifferentialGeometry.WarpedCylinderDistance
open Set MeasureTheory Manifold ChartedSpace IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology
open MathLibrary.DifferentialGeometry.CircleMetrics
open MathLibrary.DifferentialGeometry.PolarMetrics
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.RiemannianDistance
noncomputable section

instance radiusOnePos : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
def positiveRay : Opens ℝ := ⟨Ioi 0,isOpen_Ioi⟩
abbrev Cylinder := ↥positiveRay × RadiusCircle 1
abbrev Model := ℝ × Axis
instance cylinderCharted : ChartedSpace Model Cylinder := (inferInstance : ChartedSpace (ModelProd ℝ Axis) Cylinder)
local notation "I" => 𝓘(ℝ,Model)

instance cylinderManifold : IsManifold I ∞ Cylinder := by
  rw [modelWithCornersSelf_prod]
  exact (inferInstance : IsManifold (𝓘(ℝ).prod (𝓘(ℝ,Axis))) ∞ (↥positiveRay × RadiusCircle 1))

/-- The actual point of the open radial coordinate times the circle; r=0
does not occur in the underlying manifold. -/
def radius (p : Cylinder) : ℝ := p.1.val
def anglePoint (p : Cylinder) : Plane := p.2.val

theorem radius_pos (p : Cylinder) : 0 < radius p := p.1.property
theorem radius_smooth : ContMDiff I 𝓘(ℝ) ∞ radius := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_subtype_val.comp contMDiff_fst

theorem anglePoint_smooth : ContMDiff I (𝓘(ℝ,Plane)) ∞ anglePoint := by
  rw [modelWithCornersSelf_prod]
  exact (inclusion_smooth 1).comp contMDiff_snd

/-- A positive smooth function on the actual open radial interval, no regularity
or value at r=0 is required. -/
structure Warp where
  f : ℝ → ℝ
  smooth : ContDiffOn ℝ ∞ f (Ioi 0)
  positive : ∀ r > 0, 0 < f r

def angularChart (p : Cylinder) : OpenPartialHomeomorph Cylinder Model :=
  (chartAt ℝ p.1).prod (angleChart 1 p.2)

theorem angularChart_eq (p : Cylinder) : angularChart p = chartAt Model p := rfl

theorem chart_source (p : Cylinder) : p ∈ (angularChart p).source := by
  rw [angularChart_eq]
  exact mem_chart_source Model p

/-- On every genuine product chart the inverse's radial coordinate is x.1
and its angular ambient coordinate is rotation through x.2 0. -/
theorem chart_inverse_read (p : Cylinder) (x : Model) (hx : x ∈ (angularChart p).target) :
    radius ((angularChart p).symm x) = x.1 ∧
    anglePoint ((angularChart p).symm x) = rotatedPoint 1 p.2 (x.2 0) := by
  constructor
  · have H := (chartAt ℝ p.1).right_inv hx.1
    change radius ((angularChart p).symm x) = _
    exact H
  · rfl

/-- The actual derivative of rotating a point of the unit circle is a unit
quarter-turned vector. -/
theorem quarterTurn_norm (q : RadiusCircle 1) : ‖quarterTurn (q:Plane)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two,quarterTurn,planePoint,planeSingle,Real.norm_eq_abs,sq_abs]
  have H := q.property
  norm_num at H
  rw [add_comm ((q:Plane) 1 ^ 2),H]

/-- In the actual chart centered at each point, the differential of the
radial projection is the radial component. -/
theorem radius_derivative (p : Cylinder) :
    mfderiv I 𝓘(ℝ) radius p = ContinuousLinearMap.fst ℝ ℝ Axis := by
  unfold mfderiv
  rw [if_pos ((radius_smooth p).mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  have he : (radius ∘ (extChartAt I p).symm) =ᶠ[𝓝 (extChartAt I p p)] (fun x : Model => x.1) := by
    filter_upwards [(angularChart p).open_target.mem_nhds
      ((angularChart p).map_source (chart_source p))] with x hx
    exact (chart_inverse_read p x hx).1
  rw [he.fderiv_eq]
  exact (ContinuousLinearMap.fst ℝ ℝ Axis).hasFDerivAt.fderiv

/-- The angular differential is the true unit tangent of the embedded circle,
times angular-coordinate velocity. -/
theorem angle_derivative (p : Cylinder) (v : TangentSpace I p) :
    mfderiv I (𝓘(ℝ,Plane)) anglePoint p v =
      v.2 0 • quarterTurn (p.2 : Plane) := by
  unfold mfderiv
  rw [if_pos ((anglePoint_smooth p).mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  have he : (anglePoint ∘ (extChartAt I p).symm) =ᶠ[𝓝 (extChartAt I p p)]
        (fun x : Model => rotatedPoint 1 p.2 (x.2 0)) := by
    filter_upwards [(angularChart p).open_target.mem_nhds
      ((angularChart p).map_source (chart_source p))] with x hx
    exact (chart_inverse_read p x hx).2
  rw [he.fderiv_eq]
  let pr : Model →L[ℝ] ℝ := (EuclideanSpace.proj (0:Fin 1)).comp (ContinuousLinearMap.snd ℝ ℝ Axis)
  have H := (rotated_hasDeriv 1 p.2 (pr (extChartAt I p p))).hasFDerivAt.comp
    (extChartAt I p p) pr.hasFDerivAt
  change fderiv ℝ (rotatedPoint 1 p.2 ∘ pr) (extChartAt I p p) v = _
  rw [H.fderiv]
  have heq : rotatedPoint 1 p.2 (pr (extChartAt I p p)) = (p.2:Plane) := by
    exact (chart_inverse_read p (angularChart p p) ((angularChart p).map_source (chart_source p))).2.symm.trans
      (congrArg anglePoint ((angularChart p).left_inv (chart_source p)))
  rw [heq]
  rfl

/-- The genuine bilinear form on the actual native tangent fiber. It is the
sum of the radial pullback of the Euclidean metric and f² times the angular
pullback of the Euclidean circle metric. -/
def warpInner (g : Warp) (p : Cylinder) (v w : TangentSpace I p) : ℝ :=
  (fun x y : ℝ => x*y) (mfderiv I 𝓘(ℝ) radius p v) (mfderiv I 𝓘(ℝ) radius p w) +
    g.f (radius p)^2 * @inner ℝ Plane _ (mfderiv I (𝓘(ℝ,Plane)) anglePoint p v)
      (mfderiv I (𝓘(ℝ,Plane)) anglePoint p w)

theorem warpInner_read (g : Warp) (p : Cylinder) (v w : TangentSpace I p) :
    warpInner g p v w = v.1*w.1+g.f (radius p)^2*(v.2 0*w.2 0) := by
  unfold warpInner
  rw [radius_derivative,angle_derivative,angle_derivative]
  simp [real_inner_smul_left,real_inner_smul_right,quarterTurn_norm]
  change v.1*w.1+g.f (radius p)^2*(w.2 0*v.2 0) = _
  ring

/-- Math Workspace anchor: h-41e63e6695b9debf -/
theorem warpInner_pos (g : Warp) (p : Cylinder) (v : TangentSpace I p) (hv : v ≠ 0) :
    0 < warpInner g p v v := by
  rw [warpInner_read]
  by_contra! H
  have h1 : v.1 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg (g.f (radius p) * v.2 0)]
  have h2 : v.2 0 = 0 := by
    have hf := g.positive (radius p) (radius_pos p)
    have hh : (g.f (radius p) * v.2 0)^2 = 0 := by nlinarith [sq_nonneg (g.f (radius p) * v.2 0)]
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hh)).resolve_left hf.ne'
  apply hv
  exact Prod.ext h1 (by ext i; fin_cases i; exact h2)

/-- Actual bilinear form on the native tangent vector space. -/
def warpBilin (g : Warp) (p : Cylinder) : LinearMap.BilinForm ℝ (TangentSpace I p) :=
  LinearMap.mk₂ ℝ (warpInner g p)
    (by intro u v w; simp only [warpInner_read]; change
          (u.1+v.1)*w.1+g.f (radius p)^2*((u.2 0+v.2 0)*w.2 0) = _
        ; ring)
    (by intro c v w; simp only [warpInner_read]; change
          (c*v.1)*w.1+g.f (radius p)^2*((c*v.2 0)*w.2 0) = c*(v.1*w.1+g.f (radius p)^2*(v.2 0*w.2 0))
        ; ring)
    (by intro u v w; simp only [warpInner_read]; change
          u.1*(v.1+w.1)+g.f (radius p)^2*(u.2 0*(v.2 0+w.2 0)) = _
        ; ring)
    (by intro c v w; simp only [warpInner_read]; change
          v.1*(c*w.1)+g.f (radius p)^2*(v.2 0*(c*w.2 0)) = c*(v.1*w.1+g.f (radius p)^2*(v.2 0*w.2 0))
        ; ring)

theorem warpBilin_symm (g : Warp) (p : Cylinder) (v w : TangentSpace I p) :
    warpBilin g p v w = warpBilin g p w v := by
  change warpInner g p v w = warpInner g p w v
  simp only [warpInner_read]
  ring

/-- The true coordinate vector given by the derivative of the actual chart
inverse at a coordinate point. -/
def chartVector (p : Cylinder) (x v : Model) :=
  mfderiv I I (angularChart p).symm x v

theorem chartVector_read (g : Warp) (p : Cylinder) (x : Model)
    (hx : x ∈ (angularChart p).target) (v w : Model) :
    warpInner g ((angularChart p).symm x) (chartVector p x v) (chartVector p x w) =
      v.1*w.1+g.f x.1^2*(v.2 0*w.2 0) := by
  let h := (angularChart p).symm
  have hh : MDifferentiableAt I I h x := by
    have hs := contMDiffAt_symm_of_mem_maximalAtlas
      (show angularChart p ∈ maximalAtlas I ∞ Cylinder by rw [angularChart_eq]; exact chart_mem_maximalAtlas p)
      hx
    exact hs.mdifferentiableAt (by simp)
  have hr := mfderiv_comp x ((radius_smooth (h x)).mdifferentiableAt (by simp)) hh
  have ha := mfderiv_comp x ((anglePoint_smooth (h x)).mdifferentiableAt (by simp)) hh
  have Hr : (radius ∘ h) =ᶠ[𝓝 x] (fun y : Model => y.1) := by
    filter_upwards [(angularChart p).open_target.mem_nhds hx] with y hy
    exact (chart_inverse_read p y hy).1
  have Ha : (anglePoint ∘ h) =ᶠ[𝓝 x] (fun y : Model => rotatedPoint 1 p.2 (y.2 0)) := by
    filter_upwards [(angularChart p).open_target.mem_nhds hx] with y hy
    exact (chart_inverse_read p y hy).2
  rw [mfderiv_eq_fderiv,Hr.fderiv_eq] at hr
  change fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ Axis) x = _ at hr
  rw [(ContinuousLinearMap.fst ℝ ℝ Axis).hasFDerivAt.fderiv] at hr
  rw [mfderiv_eq_fderiv,Ha.fderiv_eq] at ha
  let pr : Model →L[ℝ] ℝ := (EuclideanSpace.proj (0:Fin 1)).comp (ContinuousLinearMap.snd ℝ ℝ Axis)
  have H := (rotated_hasDeriv 1 p.2 (pr x)).hasFDerivAt.comp x pr.hasFDerivAt
  have Hv (u : Model) :
      mfderiv I 𝓘(ℝ) radius (h x) (chartVector p x u) = u.1 :=
    (congrArg (fun A : Model →L[ℝ] ℝ => A u) hr).symm
  have HA (u : Model) :
      mfderiv I (𝓘(ℝ,Plane)) anglePoint (h x) (chartVector p x u) =
        u.2 0 • quarterTurn ((h x).2:Plane) := by
    have Hu := (congrArg (fun A : Model →L[ℝ] Plane => A u) ha).symm
    change _ = fderiv ℝ (rotatedPoint 1 p.2 ∘ pr) x u at Hu
    rw [H.fderiv] at Hu
    change _ = u.2 0 • quarterTurn (rotatedPoint 1 p.2 (x.2 0)) at Hu
    rw [← (chart_inverse_read p x hx).2] at Hu
    exact Hu
  unfold warpInner
  rw [Hv v,Hv w,HA v,HA w,(chart_inverse_read p x hx).1]
  simp [real_inner_smul_left,real_inner_smul_right,quarterTurn_norm,mul_comm]

/-- Math Workspace anchor: h-41e63e6695b9debf
 Smoothness in every actual positive radial/angular product chart; its
bilinear matrix is diagonal with coefficients 1 and f(r)^2. -/
theorem warpBilin_chart_smooth (g : Warp) (p : Cylinder) (v w : Model) :
    ContDiffOn ℝ ∞
      (fun x => warpInner g ((angularChart p).symm x) (chartVector p x v) (chartVector p x w))
      (angularChart p).target := by
  apply ContDiffOn.congr _ (fun x hx => chartVector_read g p x hx v w)
  have Hf : ContDiffOn ℝ ∞ (fun x : Model => g.f x.1) (angularChart p).target := by
    apply g.smooth.comp (contDiff_fst.contDiffOn)
    intro x hx
    rw [← (chart_inverse_read p x hx).1]
    exact radius_pos _
  exact contDiffOn_const.add ((Hf.pow 2).mul contDiffOn_const)


/-- Actual radius and ambient circle components of each finite closed C¹
piece, including its legitimate one-sided derivatives. -/
def rDeriv (γ : ℝ → Cylinder) (a b t : ℝ) : ℝ :=
  derivWithin (radius ∘ γ) (Icc a b) t

def cDeriv (γ : ℝ → Cylinder) (a b t : ℝ) : Plane :=
  derivWithin (anglePoint ∘ γ) (Icc a b) t

def warpSpeed (g : Warp) (γ : ℝ → Cylinder) (a b t : ℝ) : ℝ :=
  Real.sqrt (rDeriv γ a b t ^ 2 + g.f (radius (γ t))^2 * ‖cDeriv γ a b t‖^2)

theorem radial_component_smooth {γ : ℝ → Cylinder} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    ContDiffOn ℝ 1 (radius ∘ γ) (Icc a b) :=
  ((radius_smooth.of_le (by simp)).comp_contMDiffOn hγ).contDiffOn

theorem circle_component_smooth {γ : ℝ → Cylinder} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    ContDiffOn ℝ 1 (anglePoint ∘ γ) (Icc a b) :=
  ((anglePoint_smooth.of_le (by simp)).comp_contMDiffOn hγ).contDiffOn

/-- Math Workspace anchor: h-41e63e6695b9debf
 The actual metric speed, not an abstract model norm: the two projected
derivatives follow from the manifold chain rule even at closed-piece endpoints. -/
theorem warpSpeed_actual (g : Warp) {γ : ℝ → Cylinder} {a b t : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) (ht : t ∈ Icc a b) :
    warpSpeed g γ a b t =
      Real.sqrt (warpInner g (γ t)
        (mfderivWithin 𝓘(ℝ) I γ (Icc a b) t (1 : TangentSpace 𝓘(ℝ) t))
        (mfderivWithin 𝓘(ℝ) I γ (Icc a b) t (1 : TangentSpace 𝓘(ℝ) t))) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc a b) t := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc hab t ht
  have hr := mfderiv_comp_mfderivWithin t ((radius_smooth (γ t)).mdifferentiableAt (by simp))
    ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
  have hc := mfderiv_comp_mfderivWithin t ((anglePoint_smooth (γ t)).mdifferentiableAt (by simp))
    ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
  rw [mfderivWithin_eq_fderivWithin] at hr hc
  have hr' := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) hr
  have hc' := congrArg (fun A : ℝ →L[ℝ] Plane => A 1) hc
  dsimp only at hr' hc'
  rw [fderivWithin_derivWithin] at hr' hc'
  change _ = mfderiv I 𝓘(ℝ) radius (γ t) (mfderivWithin 𝓘(ℝ) I γ (Icc a b) t (1 : TangentSpace 𝓘(ℝ) t)) at hr'
  change _ = mfderiv I (𝓘(ℝ,Plane)) anglePoint (γ t) (mfderivWithin 𝓘(ℝ) I γ (Icc a b) t (1 : TangentSpace 𝓘(ℝ) t)) at hc'
  unfold warpSpeed warpInner rDeriv cDeriv
  rw [← hr',← hc',real_inner_self_eq_norm_sq]
  ring_nf

theorem warpSpeed_continuous (g : Warp) {γ : ℝ → Cylinder} {a b : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    ContinuousOn (warpSpeed g γ a b) (Icc a b) := by
  have hr := (radial_component_smooth hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hc := (circle_component_smooth hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hf : ContinuousOn (fun t => g.f (radius (γ t))) (Icc a b) :=
    g.smooth.continuousOn.comp (radial_component_smooth hγ).continuousOn (fun t _ => radius_pos (γ t))
  exact ((hr.pow 2).add ((hf.pow 2).mul (hc.norm.pow 2))).sqrt

theorem warpSpeed_nonneg (g : Warp) (γ : ℝ → Cylinder) (a b t : ℝ) :
    0 ≤ warpSpeed g γ a b t := Real.sqrt_nonneg _

theorem warpSpeed_sq (g : Warp) (γ : ℝ → Cylinder) (a b t : ℝ) :
    warpSpeed g γ a b t ^2 = rDeriv γ a b t ^2+g.f (radius (γ t))^2*‖cDeriv γ a b t‖^2 := by
  unfold warpSpeed
  exact Real.sq_sqrt (by positivity)

theorem warpSpeed_ge_radial (g : Warp) (γ : ℝ → Cylinder) (a b t : ℝ) :
    rDeriv γ a b t ≤ warpSpeed g γ a b t := by
  have H := warpSpeed_sq g γ a b t
  have hs := warpSpeed_nonneg g γ a b t
  nlinarith [sq_nonneg (g.f (radius (γ t))*‖cDeriv γ a b t‖)]

theorem warpSpeed_eq_radial_iff (g : Warp) (γ : ℝ → Cylinder) (a b t : ℝ) :
    warpSpeed g γ a b t = rDeriv γ a b t ↔
      0 ≤ rDeriv γ a b t ∧ cDeriv γ a b t = 0 := by
  constructor
  · intro H
    have h := warpSpeed_sq g γ a b t
    rw [H] at h
    have hp := g.positive _ (radius_pos (γ t))
    have hz : g.f (radius (γ t))^2 * ‖cDeriv γ a b t‖^2 = 0 := by linarith
    have hn := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hp.ne')
    exact ⟨H ▸ warpSpeed_nonneg g γ a b t, norm_eq_zero.mp (sq_eq_zero_iff.mp hn)⟩
  · rintro ⟨hr,hc⟩
    simp [warpSpeed,hc,Real.sqrt_sq hr]

/-- FTC for a genuine closed C¹ piece, with only one-sided endpoint derivatives. -/
theorem integral_derivWithin_closed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {γ : ℝ → F} {a b : ℝ} (hab : a < b)
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    ∫ t in Icc a b, derivWithin γ (Icc a b) t = γ b - γ a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hγ.continuousOn
  · intro t ht
    exact ((hγ.differentiableOn one_ne_zero t ⟨ht.1.le,ht.2.le⟩).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  · exact (hγ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).intervalIntegrable_of_Icc hab.le

def warpPieceLength (g : Warp) (γ : ℝ → Cylinder) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, warpSpeed g γ a b t

theorem piece_lower (g : Warp) {γ : ℝ → Cylinder} {a b : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    radius (γ b)-radius (γ a) ≤ warpPieceLength g γ a b := by
  change (radius ∘ γ) b - (radius ∘ γ) a ≤ _
  rw [← integral_derivWithin_closed hab (radial_component_smooth hγ)]
  exact setIntegral_mono_on ((radial_component_smooth hγ).continuousOn_derivWithin
    (uniqueDiffOn_Icc hab) le_rfl |>.integrableOn_compact isCompact_Icc)
    ((warpSpeed_continuous g hab hγ).integrableOn_compact isCompact_Icc)
    measurableSet_Icc (fun _ _ => warpSpeed_ge_radial g γ a b _)

/-- Equality for one closed C¹ piece forces zero actual angular velocity and
nonnegative radial derivative everywhere on that piece. -/
theorem piece_equal_derivatives (g : Warp) {γ : ℝ → Cylinder} {a b : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (hL : warpPieceLength g γ a b = radius (γ b)-radius (γ a)) :
    ∀ t ∈ Icc a b, 0 ≤ rDeriv γ a b t ∧ cDeriv γ a b t = 0 := by
  have hr := (radial_component_smooth hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hs := warpSpeed_continuous g hab hγ
  have hrI : IntegrableOn (rDeriv γ a b) (Icc a b) volume := hr.integrableOn_compact isCompact_Icc
  have hsI : IntegrableOn (warpSpeed g γ a b) (Icc a b) volume := hs.integrableOn_compact isCompact_Icc
  have hnonneg : 0 ≤ᵐ[volume.restrict (Icc a b)] (fun t => warpSpeed g γ a b t-rDeriv γ a b t) :=
    Filter.Eventually.of_forall (fun t => sub_nonneg.mpr (warpSpeed_ge_radial g γ a b t))
  have hzero : ∫ t in Icc a b, (warpSpeed g γ a b t-rDeriv γ a b t) = 0 := by
    rw [integral_sub hsI hrI, ← warpPieceLength, hL]
    change _ - (∫ t in Icc a b, derivWithin (radius ∘ γ) (Icc a b) t) = _
    rw [integral_derivWithin_closed hab (radial_component_smooth hγ)]
    exact sub_self _
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg (hsI.sub hrI)).mp hzero
  have heq := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae (hs.sub hr) continuousOn_const
  intro t ht
  exact (warpSpeed_eq_radial_iff g γ a b t).mp (sub_eq_zero.mp (heq ht))


/-- All equality cases on one genuine closed C¹ piece: radial coordinate
nondecreasing, true circular point constant (not a chosen global angle). -/
theorem piece_equal_iff (g : Warp) {γ : ℝ → Cylinder} {a b : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    warpPieceLength g γ a b = radius (γ b)-radius (γ a) ↔
      MonotoneOn (radius ∘ γ) (Icc a b) ∧ ∀ t ∈ Icc a b, (γ t).2 = (γ a).2 := by
  constructor
  · intro h
    have Hd := piece_equal_derivatives g hab hγ h
    have hr := radial_component_smooth hγ
    have hc := circle_component_smooth hγ
    refine ⟨monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hr.continuousOn
      (fun t ht => ((hr.differentiableOn one_ne_zero t (interior_subset ht)).hasDerivWithinAt).mono interior_subset)
      (fun t ht => (Hd t (interior_subset ht)).1), ?_⟩
    intro t ht
    apply Subtype.ext
    exact constant_of_derivWithin_zero (hc.differentiableOn one_ne_zero)
      (fun s hs => (Hd s ⟨hs.1,hs.2.le⟩).2) t ht
  · rintro ⟨hr,hc⟩
    have H (t : ℝ) (ht : t ∈ Icc a b) : warpSpeed g γ a b t = rDeriv γ a b t := by
      apply (warpSpeed_eq_radial_iff g γ a b t).mpr
      refine ⟨hr.derivWithin_nonneg,?_⟩
      have he : EqOn (anglePoint ∘ γ) (fun _ => anglePoint (γ a)) (Icc a b) :=
        fun s hs => congrArg Subtype.val (hc s hs)
      unfold cDeriv
      rw [derivWithin_congr he (he ht)]
      exact congrFun (derivWithin_const (c:=anglePoint (γ a)) (s:=Icc a b)) t
    unfold warpPieceLength
    rw [setIntegral_congr_fun measurableSet_Icc H]
    exact integral_derivWithin_closed hab (radial_component_smooth hγ)

/-- Length sum for every actual finite collection of closed C¹ pieces. -/
def warpedLength (g : Warp) {γ : ℝ → Cylinder} {a b : ℝ} :
    FinitePieces (E:=Model) γ a b → ℝ
  | .nil _ => 0
  | .cons (a:=a) (b:=b) _ _ tail =>
      warpPieceLength g γ a b + warpedLength g tail

theorem warpedLength_lower (g : Warp) {γ : ℝ → Cylinder} {a b : ℝ}
    (P : FinitePieces (E:=Model) γ a b) :
    radius (γ b)-radius (γ a) ≤ warpedLength g P := by
  induction P with
  | nil => simp [warpedLength]
  | @cons a b c hab hγ tail ih =>
      have H := piece_lower g hab hγ
      rw [warpedLength]
      linarith

/-- Equality for all finite C¹ paths, including pauses and arbitrary
one-sided derivatives at joins. -/
theorem warpedLength_equal_iff (g : Warp) {γ : ℝ → Cylinder} {a b : ℝ}
    (P : FinitePieces (E:=Model) γ a b) :
    warpedLength g P = radius (γ b)-radius (γ a) ↔
      MonotoneOn (radius ∘ γ) (Icc a b) ∧ ∀ t ∈ Icc a b, (γ t).2 = (γ a).2 := by
  induction P with
  | nil a =>
      simp [warpedLength,monotoneOn_singleton]
  | @cons a b c hab hγ tail ih =>
      have hbc := finitePieces_order tail
      have h₁ := piece_lower g hab hγ
      have h₂ := warpedLength_lower g tail
      constructor
      · intro H
        rw [warpedLength] at H
        have he₁ : warpPieceLength g γ a b = radius (γ b)-radius (γ a) := by linarith
        have he₂ : warpedLength g tail = radius (γ c)-radius (γ b) := by linarith
        obtain ⟨hm₁,hc₁⟩ := (piece_equal_iff g hab hγ).mp he₁
        obtain ⟨hm₂,hc₂⟩ := ih.mp he₂
        constructor
        · intro x hx y hy hxy
          by_cases hx' : x≤b
          · by_cases hy' : y≤b
            · exact hm₁ ⟨hx.1,hx'⟩ ⟨hy.1,hy'⟩ hxy
            · exact (hm₁ ⟨hx.1,hx'⟩ ⟨hab.le,le_rfl⟩ hx').trans
                (hm₂ ⟨le_rfl,hbc⟩ ⟨le_of_not_ge hy',hy.2⟩ (le_of_not_ge hy'))
          · exact hm₂ ⟨le_of_not_ge hx',hx.2⟩ ⟨(le_of_not_ge hx').trans hxy,hy.2⟩ hxy
        · intro t ht
          by_cases ht' : t≤b
          · exact hc₁ t ⟨ht.1,ht'⟩
          · exact (hc₂ t ⟨le_of_not_ge ht',ht.2⟩).trans (hc₁ b ⟨hab.le,le_rfl⟩)
      · rintro ⟨hm,hc⟩
        have he₁ := (piece_equal_iff g hab hγ).mpr
          ⟨hm.mono (Icc_subset_Icc le_rfl hbc),
            fun t ht => hc t ⟨ht.1,ht.2.trans hbc⟩⟩
        have he₂ := ih.mpr
          ⟨hm.mono (Icc_subset_Icc hab.le le_rfl),fun t ht =>
              (hc t ⟨hab.le.trans ht.1,ht.2⟩).trans (hc b ⟨hab.le,hbc⟩).symm⟩
        rw [warpedLength,he₁,he₂]
        ring

/-- The actual positive-ray segment, with genuine radial line coordinates
on [0,1] and fixed circle point. Its total extension outside the interval
is irrelevant. -/
def radialLine (r₀ r₁ : ↥positiveRay) (q : RadiusCircle 1) (t : ℝ) : Cylinder :=
  ((chartAt ℝ r₀).symm ((r₀:ℝ)+t*((r₁:ℝ)-(r₀:ℝ))),q)

theorem radialLine_target (r₀ r₁ : ↥positiveRay) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (r₀:ℝ)+t*((r₁:ℝ)-(r₀:ℝ)) ∈ (chartAt ℝ r₀).target := by
  rw [TopologicalSpace.Opens.chartAt_eq]
  rw [chartAt_self_eq,OpenPartialHomeomorph.subtypeRestr_def,OpenPartialHomeomorph.trans_refl,TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  change 0 < (r₀:ℝ)+t*((r₁:ℝ)-(r₀:ℝ))
  have h1 : 0 ≤ (1-t)*(r₀:ℝ) := mul_nonneg (sub_nonneg.mpr ht.2) r₀.property.le
  have h2 : 0 ≤ t*(r₁:ℝ) := mul_nonneg ht.1 r₁.property.le
  by_cases h : t=0
  · have hp : 0 < (r₀:ℝ) := r₀.property
    simpa [h] using hp
  · have hp := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm h)) r₁.property
    nlinarith

theorem radialLine_radius (r₀ r₁ : ↥positiveRay) (q : RadiusCircle 1) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) :
    radius (radialLine r₀ r₁ q t) = (r₀:ℝ)+t*((r₁:ℝ)-(r₀:ℝ)) :=
  (chartAt ℝ r₀).right_inv (radialLine_target r₀ r₁ t ht)

theorem radialLine_smooth (r₀ r₁ : ↥positiveRay) (q : RadiusCircle 1) :
    ContMDiffOn 𝓘(ℝ) I 1 (radialLine r₀ r₁ q) (Icc (0:ℝ) 1) := by
  rw [modelWithCornersSelf_prod]
  have ha : ContDiff ℝ ∞ (fun t : ℝ => (r₀:ℝ)+t*((r₁:ℝ)-(r₀:ℝ))) :=
    contDiff_const.add (contDiff_id.mul contDiff_const)
  have hAtlas : chartAt ℝ r₀ ∈ maximalAtlas 𝓘(ℝ) ∞ (↥positiveRay) := chart_mem_maximalAtlas r₀
  have H := (contMDiffOn_symm_of_mem_maximalAtlas hAtlas).comp ha.contMDiff.contMDiffOn
      (fun t ht => radialLine_target r₀ r₁ t ht)
  exact (H.of_le (by simp)).prodMk contMDiffOn_const

theorem radialLine_endpoints (r₀ r₁ : ↥positiveRay) (q : RadiusCircle 1) :
    radialLine r₀ r₁ q 0 = (r₀,q) ∧ radialLine r₀ r₁ q 1 = (r₁,q) := by
  constructor
  · refine Prod.ext ?_ ?_
    swap
    · rfl
    apply Subtype.ext
    exact (radialLine_radius r₀ r₁ q 0 (by simp)).trans (by ring)
  · refine Prod.ext ?_ ?_
    swap
    · rfl
    apply Subtype.ext
    exact (radialLine_radius r₀ r₁ q 1 (by simp)).trans (by ring)

def radialPieces (r₀ r₁ : ↥positiveRay) (q : RadiusCircle 1) :
    FinitePieces (E:=Model) (radialLine r₀ r₁ q) 0 1 :=
  .cons zero_lt_one (radialLine_smooth r₀ r₁ q) (.nil 1)

theorem radialLine_length (g : Warp) (r₀ r₁ : ↥positiveRay) (q : RadiusCircle 1)
    (h : (r₀:ℝ)≤r₁) :
    warpedLength g (radialPieces r₀ r₁ q) = (r₁:ℝ)-(r₀:ℝ) := by
  have H := (warpedLength_equal_iff g (radialPieces r₀ r₁ q)).mpr
    ⟨by intro x hx y hy hxy
        change radius (radialLine r₀ r₁ q x) ≤ radius (radialLine r₀ r₁ q y)
        rw [radialLine_radius _ _ _ _ hx,radialLine_radius _ _ _ _ hy]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hxy (sub_nonneg.mpr h)) _,
      fun _ _ => rfl⟩
  rw [(radialLine_endpoints r₀ r₁ q).1,(radialLine_endpoints r₀ r₁ q).2] at H
  exact H

/-- Actual competing path lengths; no distance formula is inserted into the
definition. -/
def warpedLengthSet (g : Warp) (p q : Cylinder) : Set ℝ :=
  {L | ∃ (γ : ℝ → Cylinder) (a b : ℝ) (P : FinitePieces (E:=Model) γ a b),
    γ a = p ∧ γ b = q ∧ warpedLength g P = L}

def warpedDistance (g : Warp) (p q : Cylinder) : ℝ := sInf (warpedLengthSet g p q)

/-- Math Workspace anchor: h-41e63e6695b9debf
 Exercise 12.2: all genuine finite C¹ paths compete, and an actual radial
line realizes the lower bound. -/
theorem warpedDistance_radial (g : Warp) (r₀ r₁ : ↥positiveRay) (q : RadiusCircle 1)
    (h : (r₀:ℝ)<r₁) :
    warpedDistance g (r₀,q) (r₁,q) = (r₁:ℝ)-(r₀:ℝ) := by
  have hm : (r₁:ℝ)-(r₀:ℝ) ∈ warpedLengthSet g (r₀,q) (r₁,q) :=
    ⟨radialLine r₀ r₁ q,0,1,radialPieces r₀ r₁ q,(radialLine_endpoints r₀ r₁ q).1,
      (radialLine_endpoints r₀ r₁ q).2,radialLine_length g r₀ r₁ q h.le⟩
  have HL : ∀ L ∈ warpedLengthSet g (r₀,q) (r₁,q), (r₁:ℝ)-(r₀:ℝ) ≤ L := by
    rintro L ⟨γ,a,b,P,hp,hq,rfl⟩
    have H := warpedLength_lower g P
    rw [hp,hq] at H
    exact H
  exact le_antisymm (csInf_le ⟨_,HL⟩ hm) (le_csInf ⟨_,hm⟩ HL)

/-- Math Workspace anchor: h-41e63e6695b9debf
 Exactly all minimizing paths between the prescribed radial endpoints:
arbitrary stops allowed, angular point unchanged, radius nondecreasing. -/
theorem warpedMinimizer_iff (g : Warp) (r₀ r₁ : ↥positiveRay) (q : RadiusCircle 1)
    (h : (r₀:ℝ)<r₁) {γ : ℝ → Cylinder} {a b : ℝ}
    (P : FinitePieces (E:=Model) γ a b) (hp : γ a = (r₀,q)) (hq : γ b = (r₁,q)) :
    warpedLength g P = warpedDistance g (r₀,q) (r₁,q) ↔
      MonotoneOn (radius ∘ γ) (Icc a b) ∧ ∀ t ∈ Icc a b, (γ t).2 = q := by
  rw [warpedDistance_radial g r₀ r₁ q h]
  have H := warpedLength_equal_iff g P
  rw [hp,hq] at H
  exact H


/-- The actual periodic angular parametrization identifies exactly the
classes modulo 2π, and covers the entire circle. -/
theorem circleParam_mod_period (u v : ℝ) :
    circleParam 1 u = circleParam 1 v ↔ ∃ k : ℤ, u = v+k*(2*Real.pi) := by
  rw [← (normalized_injective 1).eq_iff,normalized_param,normalized_param]
  exact Circle.exp_eq_exp

theorem circleParam_all : Function.Surjective (circleParam 1) := by
  intro p
  obtain ⟨t,_,ht⟩ := circle_once_surj 1 (show p ∈ (univ : Set (RadiusCircle 1)) by simp)
  exact ⟨t,by simpa [circlePath] using ht⟩

/-- The source's stronger absolute radial speed lower bound. -/
theorem warpSpeed_ge_abs_radial (g : Warp) (γ : ℝ → Cylinder) (a b t : ℝ) :
    |rDeriv γ a b t| ≤ warpSpeed g γ a b t := by
  apply (sq_le_sq₀ (abs_nonneg _) (warpSpeed_nonneg g γ a b t)).mp
  rw [sq_abs,warpSpeed_sq]
  nlinarith [sq_nonneg (g.f (radius (γ t))*‖cDeriv γ a b t‖)]

/-- Length is independent of the subdivision because away from the finitely
many joins the derivatives within each piece are the ordinary derivatives
of the actual projected path. -/
def fullSpeed (g : Warp) (γ : ℝ → Cylinder) (t : ℝ) : ℝ :=
  Real.sqrt (deriv (radius ∘ γ) t ^ 2 + g.f (radius (γ t))^2 * ‖deriv (anglePoint ∘ γ) t‖^2)

theorem piece_fullSpeed_eq (g : Warp) {γ : ℝ → Cylinder} {a b : ℝ} :
    EqOn (warpSpeed g γ a b) (fullSpeed g γ) (Ioo a b) := by
  intro t ht
  unfold warpSpeed fullSpeed rDeriv cDeriv
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

theorem piece_full_integral (g : Warp) {γ : ℝ → Cylinder} {a b : ℝ}
    (hab : a < b) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    IntervalIntegrable (fullSpeed g γ) volume a b ∧
      warpPieceLength g γ a b = ∫ t in a..b, fullSpeed g γ t := by
  have hI : IntegrableOn (warpSpeed g γ a b) (Icc a b) volume :=
    (warpSpeed_continuous g hab hγ).integrableOn_compact isCompact_Icc
  have hI' : IntegrableOn (fullSpeed g γ) (Ioo a b) volume :=
    (hI.mono_set Ioo_subset_Icc_self).congr_fun (piece_fullSpeed_eq g) measurableSet_Ioo
  have hI'' : IntegrableOn (fullSpeed g γ) (Icc a b) volume := by
    unfold IntegrableOn at hI' ⊢
    rwa [← restrict_Ioo_eq_restrict_Icc]
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hI'',?_⟩
  unfold warpPieceLength
  rw [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (piece_fullSpeed_eq g)

theorem warpedLength_full_integral (g : Warp) {γ : ℝ → Cylinder} {a b : ℝ}
    (P : FinitePieces (E:=Model) γ a b) :
    IntervalIntegrable (fullSpeed g γ) volume a b ∧
      warpedLength g P = ∫ t in a..b, fullSpeed g γ t := by
  induction P with
  | nil a => simp [warpedLength]
  | @cons a b c hab hγ tail ih =>
      obtain ⟨hI,hL⟩ := piece_full_integral g hab hγ
      refine ⟨hI.trans ih.1,?_⟩
      rw [warpedLength,hL,ih.2,intervalIntegral.integral_add_adjacent_intervals hI ih.1]

/-- Math Workspace anchor: h-41e63e6695b9debf -/
theorem warpedLength_partition_independent (g : Warp) {γ : ℝ → Cylinder} {a b : ℝ}
    (P Q : FinitePieces (E:=Model) γ a b) :
    warpedLength g P = warpedLength g Q :=
  (warpedLength_full_integral g P).2.trans (warpedLength_full_integral g Q).2.symm


end
end MathLibrary.DifferentialGeometry.WarpedCylinderDistance
