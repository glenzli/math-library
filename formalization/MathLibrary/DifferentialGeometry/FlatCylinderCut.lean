import MathLibrary.DifferentialGeometry.WarpedCylinderDistance
import MathLibrary.DifferentialGeometry.FlatJacobi
import MathLibrary.DifferentialGeometry.SecondVariation
import Mathlib.Topology.Homotopy.Lifting

namespace MathLibrary.DifferentialGeometry.FlatCylinderCut
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace MeasureTheory Bundle
open scoped Topology ContDiff BigOperators InnerProductSpace Real
open MathLibrary.DifferentialGeometry.CircleMetrics
open MathLibrary.DifferentialGeometry.PolarMetrics
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.RiemannianDistance (nativeTangentEquiv)
open MathLibrary.DifferentialGeometry.WarpedCylinderDistance (radiusOnePos quarterTurn_norm integral_derivWithin_closed)

noncomputable section
abbrev FlatCylinder := ℝ × RadiusCircle 1
abbrev Model := ℝ × Axis
local notation "I" => 𝓘(ℝ,Model)

instance flatCylinderCharted : ChartedSpace Model FlatCylinder :=
  (inferInstance : ChartedSpace (ModelProd ℝ Axis) FlatCylinder)

instance flatCylinderManifold : IsManifold I ∞ FlatCylinder := by
  rw [modelWithCornersSelf_prod]
  exact (inferInstance : IsManifold (𝓘(ℝ).prod (𝓘(ℝ,Axis))) ∞ FlatCylinder)

def normalizedCircleInverse (z : Circle) : RadiusCircle 1 :=
  ⟨planePoint (z:ℂ).re (z:ℂ).im,by
    have H : ‖(z:ℂ)‖=1 := mem_sphere_zero_iff_norm.mp z.property
    have H' := Complex.sq_norm (z:ℂ)
    rw [H,Complex.normSq_apply] at H'
    simp [planePoint,planeSingle,pow_two]
    nlinarith⟩

def normalizedHomeo : RadiusCircle 1 ≃ₜ Circle where
  toFun := normalized 1
  invFun := normalizedCircleInverse
  left_inv p := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [normalizedCircleInverse,normalized,planePoint,planeSingle]
  right_inv z := by
    apply Subtype.ext
    apply Complex.ext <;> simp [normalizedCircleInverse,normalized,planePoint,planeSingle]
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun p : RadiusCircle 1 => (((p:Plane) 0/1 : ℝ):ℂ) +
      (((p:Plane) 1/1 : ℝ):ℂ)*Complex.I)
    fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    change Continuous (fun z : Circle => planePoint (z:ℂ).re (z:ℂ).im)
    unfold planePoint
    fun_prop

/-- The genuine source quotient, with the actual circle factor and
unrestricted height; the order of factors exchanges angle and height. -/
def quotientCylinder : AddCircle (2*Real.pi) × ℝ ≃ₜ FlatCylinder :=
  ((AddCircle.homeomorphCircle').trans normalizedHomeo.symm).prodCongr (Homeomorph.refl ℝ)
    |>.trans (Homeomorph.prodComm _ _)

def cylinderCover (q : Model) : FlatCylinder := (q.1,circleParam 1 (q.2 0))

theorem cylinderCover_smooth : ContMDiff I I ∞ cylinderCover := by
  have H1 : ContMDiff I 𝓘(ℝ) ∞ (fun q : Model => q.1) :=
    (ContinuousLinearMap.fst ℝ ℝ Axis).contDiff.contMDiff
  have H2 : ContMDiff I 𝓘(ℝ) ∞ (fun q : Model => q.2 0) :=
    ((EuclideanSpace.proj (0:Fin 1) : Axis →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ Axis)).contDiff.contMDiff
  have H := H1.prodMk ((circleParam_smooth 1).comp H2)
  rw [← modelWithCornersSelf_prod] at H
  exact H

theorem quotientCover (z θ : ℝ) :
    quotientCylinder ((θ:AddCircle (2*Real.pi)),z)=cylinderCover (z,axisPoint θ) := by
  change (z,normalizedHomeo.symm (AddCircle.homeomorphCircle' θ))=
    (z,circleParam 1 (axisPoint θ 0))
  rw [axisPoint_read]
  apply Prod.ext
  · rfl
  apply normalizedHomeo.injective
  rw [normalizedHomeo.apply_symm_apply,AddCircle.homeomorphCircle'_apply_mk]
  exact (normalized_param 1 θ).symm

def height (p : FlatCylinder) : ℝ := p.1
def ambientCircle (p : FlatCylinder) : Plane := p.2.val
def angleCircle (p : FlatCylinder) : Circle := normalized 1 p.2

theorem height_smooth : ContMDiff I 𝓘(ℝ) ∞ height := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_fst

theorem ambientCircle_smooth : ContMDiff I (𝓘(ℝ,Plane)) ∞ ambientCircle := by
  rw [modelWithCornersSelf_prod]
  exact (inclusion_smooth 1).comp contMDiff_snd

theorem angleCircle_continuous : Continuous angleCircle := normalizedHomeo.continuous.comp continuous_snd

def cylinderChart (p : FlatCylinder) : OpenPartialHomeomorph FlatCylinder Model :=
  (chartAt ℝ p.1).prod (angleChart 1 p.2)

theorem cylinderChart_eq (p : FlatCylinder) : cylinderChart p=chartAt Model p := rfl

theorem cylinder_chart_source (p : FlatCylinder) : p∈(cylinderChart p).source :=
  cylinderChart_eq p ▸ mem_chart_source Model p

theorem cylinder_chart_mem (p : FlatCylinder) : cylinderChart p∈maximalAtlas I ∞ FlatCylinder :=
  cylinderChart_eq p ▸ chart_mem_maximalAtlas p

theorem cylinder_chart_inverse (p : FlatCylinder) (x : Model) (hx : x∈(cylinderChart p).target) :
    height ((cylinderChart p).symm x)=x.1 ∧
    ambientCircle ((cylinderChart p).symm x)=rotatedPoint 1 p.2 (x.2 0) := by
  constructor
  · have H := (chartAt ℝ p.1).right_inv hx.1
    exact H
  · rfl

theorem height_derivative (p : FlatCylinder) :
    mfderiv I 𝓘(ℝ) height p=ContinuousLinearMap.fst ℝ ℝ Axis := by
  unfold mfderiv
  rw [if_pos ((height_smooth p).mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    Function.id_comp,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  have he : (height ∘ (extChartAt I p).symm)=ᶠ[𝓝 (extChartAt I p p)] (fun x : Model => x.1) := by
    filter_upwards [(cylinderChart p).open_target.mem_nhds
      ((cylinderChart p).map_source (cylinder_chart_source p))] with x hx
    exact (cylinder_chart_inverse p x hx).1
  rw [he.fderiv_eq]
  exact (ContinuousLinearMap.fst ℝ ℝ Axis).hasFDerivAt.fderiv

theorem circle_derivative (p : FlatCylinder) (v : TangentSpace I p) :
    mfderiv I (𝓘(ℝ,Plane)) ambientCircle p v=v.2 0 • quarterTurn (p.2:Plane) := by
  unfold mfderiv
  rw [if_pos ((ambientCircle_smooth p).mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    Function.id_comp,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  have he : (ambientCircle ∘ (extChartAt I p).symm)=ᶠ[𝓝 (extChartAt I p p)]
      (fun x : Model => rotatedPoint 1 p.2 (x.2 0)) := by
    filter_upwards [(cylinderChart p).open_target.mem_nhds
      ((cylinderChart p).map_source (cylinder_chart_source p))] with x hx
    exact (cylinder_chart_inverse p x hx).2
  rw [he.fderiv_eq]
  let pr : Model →L[ℝ] ℝ := (EuclideanSpace.proj (0:Fin 1)).comp (ContinuousLinearMap.snd ℝ ℝ Axis)
  have H := (rotated_hasDeriv 1 p.2 (pr (extChartAt I p p))).hasFDerivAt.comp
      (extChartAt I p p) pr.hasFDerivAt
  change fderiv ℝ (rotatedPoint 1 p.2 ∘ pr) (extChartAt I p p) v=_
  rw [H.fderiv]
  have heq : rotatedPoint 1 p.2 (pr (extChartAt I p p))=(p.2:Plane) :=
    (cylinder_chart_inverse p (cylinderChart p p) ((cylinderChart p).map_source (cylinder_chart_source p))).2.symm.trans
      (congrArg ambientCircle ((cylinderChart p).left_inv (cylinder_chart_source p)))
  rw [heq]
  rfl

/-- The actual quotient product inner product, from actual manifold
differentials of the height and embedded unit-circle factor. -/
def productInner (p : FlatCylinder) (v w : TangentSpace I p) : ℝ :=
  (fun x y : ℝ => x*y) (mfderiv I 𝓘(ℝ) height p v) (mfderiv I 𝓘(ℝ) height p w) +
    @inner ℝ Plane _ (mfderiv I (𝓘(ℝ,Plane)) ambientCircle p v) (mfderiv I (𝓘(ℝ,Plane)) ambientCircle p w)

theorem productInner_read (p : FlatCylinder) (v w : TangentSpace I p) :
    productInner p v w=v.1*w.1+v.2 0*w.2 0 := by
  unfold productInner
  rw [height_derivative,circle_derivative,circle_derivative]
  simp [real_inner_smul_left,real_inner_smul_right,quarterTurn_norm]
  change v.1*w.1+w.2 0*v.2 0=_
  ring

def cylinderInner (p : FlatCylinder) (v w : Tangent Model p) : ℝ :=
  productInner p (nativeTangentEquiv p v) (nativeTangentEquiv p w)

theorem cylinderInner_positive (p : FlatCylinder) (v : Tangent Model p) (h : v≠0) :
    0<cylinderInner p v v := by
  let V := nativeTangentEquiv p v
  have hv : V≠0 := by
    intro H
    apply h
    exact (nativeTangentEquiv p).injective (by simpa [V] using H)
  rw [cylinderInner,productInner_read]
  change 0<V.1*V.1+V.2 0*V.2 0
  by_contra! hn
  have h1 : V.1=0 := by nlinarith [sq_nonneg (V.1),sq_nonneg (V.2 0)]
  have h2 : V.2 0=0 := by nlinarith [sq_nonneg (V.1),sq_nonneg (V.2 0)]
  apply hv
  change (V:Model)=0
  apply Prod.ext h1
  change V.2=0
  rw [← axisPoint_eta V.2,h2]
  simp [axisPoint]

def flatSpeed (γ : ℝ→FlatCylinder) (a b t : ℝ) : ℝ :=
  Real.sqrt (derivWithin (height ∘ γ) (Icc a b) t ^ 2 +
    ‖derivWithin (ambientCircle ∘ γ) (Icc a b) t‖^2)

theorem flatSpeed_actual {γ : ℝ→FlatCylinder} {a b t : ℝ}
    (hab : a<b) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) (ht : t∈Icc a b) :
    flatSpeed γ a b t = Real.sqrt (productInner (γ t)
      (mfderivWithin 𝓘(ℝ) I γ (Icc a b) t 1) (mfderivWithin 𝓘(ℝ) I γ (Icc a b) t 1)) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc a b) t := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc hab t ht
  have hr := mfderiv_comp_mfderivWithin t ((height_smooth (γ t)).mdifferentiableAt (by simp))
    ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
  have hc := mfderiv_comp_mfderivWithin t ((ambientCircle_smooth (γ t)).mdifferentiableAt (by simp))
    ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
  rw [mfderivWithin_eq_fderivWithin] at hr hc
  have hr' := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) hr
  have hc' := congrArg (fun A : ℝ →L[ℝ] Plane => A 1) hc
  dsimp only at hr' hc'
  rw [fderivWithin_derivWithin] at hr' hc'
  change _ = mfderiv I 𝓘(ℝ) height (γ t) (mfderivWithin 𝓘(ℝ) I γ (Icc a b) t 1) at hr'
  change _ = mfderiv I (𝓘(ℝ,Plane)) ambientCircle (γ t) (mfderivWithin 𝓘(ℝ) I γ (Icc a b) t 1) at hc'
  unfold flatSpeed productInner
  rw [← hr',← hc',real_inner_self_eq_norm_sq]
  ring_nf

theorem height_curve_c1 {γ : ℝ→FlatCylinder} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    ContDiffOn ℝ 1 (height ∘ γ) (Icc a b) :=
  contMDiffOn_iff_contDiffOn.mp ((height_smooth.of_le (by simp)).comp_contMDiffOn hγ)

theorem circle_curve_c1 {γ : ℝ→FlatCylinder} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    ContDiffOn ℝ 1 (ambientCircle ∘ γ) (Icc a b) :=
  contMDiffOn_iff_contDiffOn.mp ((ambientCircle_smooth.of_le (by simp)).comp_contMDiffOn hγ)

theorem flatSpeed_continuous {γ : ℝ→FlatCylinder} {a b : ℝ} (hab : a<b)
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) : ContinuousOn (flatSpeed γ a b) (Icc a b) :=
  ((((height_curve_c1 hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).pow 2).add
    (((circle_curve_c1 hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm.pow 2)).sqrt

def flatPieceLength (γ : ℝ→FlatCylinder) (a b : ℝ) : ℝ := ∫ t in Icc a b, flatSpeed γ a b t

inductive FlatPieces (γ : ℝ→FlatCylinder) : ℝ→ℝ→Type
  | nil (a : ℝ) : FlatPieces γ a a
  | cons {a b c : ℝ} (hab : a<b) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
      (tail : FlatPieces γ b c) : FlatPieces γ a c

def flatLength {γ : ℝ→FlatCylinder} {a b : ℝ} : FlatPieces γ a b→ℝ
  | .nil _ => 0
  | .cons (a:=a) (b:=b) _ _ tail => flatPieceLength γ a b+flatLength tail

theorem flatPieces_order {γ : ℝ→FlatCylinder} {a b : ℝ} (P : FlatPieces γ a b) : a≤b := by
  induction P with
  | nil => exact le_rfl
  | cons hab _ _ ih => exact hab.le.trans ih

theorem flatPieces_continuous {γ : ℝ→FlatCylinder} {a b : ℝ} (P : FlatPieces γ a b) :
    ContinuousOn γ (Icc a b) := by
  induction P with
  | nil a => simp [Icc_self,continuousOn_singleton]
  | @cons a b c hab hγ tail ih =>
    rw [← Icc_union_Icc_eq_Icc hab.le (flatPieces_order tail)]
    exact hγ.continuousOn.union_of_isClosed ih isClosed_Icc isClosed_Icc

def stretch (a b : ℝ) (hab : a≤b) (t : unitInterval) : Icc a b :=
  ⟨a+(b-a)*(t:ℝ),⟨by nlinarith [t.property.1],by nlinarith [t.property.2]⟩⟩

def squash (a b : ℝ) (hab : a<b) (t : Icc a b) : unitInterval :=
  ⟨((t:ℝ)-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr t.property.1) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).mpr (by linarith [t.property.2])⟩⟩

theorem stretch_squash (a b : ℝ) (hab : a<b) (t : Icc a b) :
    stretch a b hab.le (squash a b hab t)=t := by
  apply Subtype.ext
  change a+(b-a)*((t-a)/(b-a))=(t:ℝ)
  field_simp [sub_ne_zero.mpr hab.ne']
  ring

theorem stretch_continuous (a b : ℝ) (hab : a≤b) : Continuous (stretch a b hab) := by
  apply Continuous.subtype_mk
  change Continuous (fun t : unitInterval => a+(b-a)*(t:ℝ))
  fun_prop

theorem squash_continuous (a b : ℝ) (hab : a<b) : Continuous (squash a b hab) := by
  apply Continuous.subtype_mk
  change Continuous (fun t : Icc a b => ((t:ℝ)-a)/(b-a))
  fun_prop

/-- Actual continuous angular lift on the closed parameter interval; outside
that interval the total representative has no mathematical significance. -/
def IsAngleLift (γ : ℝ→FlatCylinder) (a b : ℝ) (θ : ℝ→ℝ) : Prop :=
  ContinuousOn θ (Icc a b) ∧ ∀ t∈Icc a b, Circle.exp (θ t)=angleCircle (γ t)

theorem angleLift_exists {γ : ℝ→FlatCylinder} {a b x : ℝ} (hab : a<b)
    (hγ : ContinuousOn γ (Icc a b)) (hx : angleCircle (γ a)=Circle.exp x) :
    ∃ θ : ℝ→ℝ, IsAngleLift γ a b θ ∧ θ a=x := by
  let G : C(unitInterval,Circle) :=
    ⟨fun t => angleCircle (γ (stretch a b hab.le t)),
      angleCircle_continuous.comp (hγ.restrict.comp (stretch_continuous a b hab.le))⟩
  have h0 : G 0=Circle.exp x := by
    change angleCircle (γ (a+(b-a)*0))=Circle.exp x
    simpa using hx
  obtain ⟨l,hl,hz⟩ := Circle.isCoveringMap_exp.exists_path_lifts G x h0
  let H : Icc a b→ℝ := l ∘ squash a b hab
  have HH : Continuous H := l.continuous.comp (squash_continuous a b hab)
  let θ : ℝ→ℝ := fun t => if ht:t∈Icc a b then H ⟨t,ht⟩ else 0
  have hθ (t : ℝ) (ht : t∈Icc a b) : θ t=H ⟨t,ht⟩ := by
    change (if h:t∈Icc a b then H ⟨t,h⟩ else 0)=H ⟨t,ht⟩
    rw [dif_pos ht]
  refine ⟨θ,⟨?_,?_⟩,?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    exact HH.congr (fun t => (hθ t t.property).symm)
  · intro t ht
    rw [hθ t ht]
    change Circle.exp (l (squash a b hab ⟨t,ht⟩))=_
    have he := congrFun hl (squash a b hab ⟨t,ht⟩)
    change Circle.exp (l (squash a b hab ⟨t,ht⟩))=angleCircle (γ (stretch a b hab.le (squash a b hab ⟨t,ht⟩))) at he
    rw [stretch_squash] at he
    exact he
  · rw [hθ a ⟨le_rfl,hab.le⟩]
    change l (squash a b hab ⟨a,⟨le_rfl,hab.le⟩⟩)=x
    have he : squash a b hab ⟨a,⟨le_rfl,hab.le⟩⟩=0 := by
      apply Subtype.ext
      change (a-a)/(b-a)=0
      simp
    rw [he,hz]

theorem IsAngleLift.restrict {γ : ℝ→FlatCylinder} {a b c d : ℝ} {θ : ℝ→ℝ}
    (h : IsAngleLift γ a b θ) (hs : Icc c d⊆Icc a b) : IsAngleLift γ c d θ :=
  ⟨h.1.mono hs,fun t ht => h.2 t (hs ht)⟩

def localAngle (p q : FlatCylinder) : ℝ := absoluteAngle 1 p.2 q.2

theorem localAngle_smooth (p : FlatCylinder) : ContMDiffOn I 𝓘(ℝ) ∞ (localAngle p) (cylinderChart p).source := by
  let pr : Model →L[ℝ] ℝ := (EuclideanSpace.proj (0:Fin 1)).comp (ContinuousLinearMap.snd ℝ ℝ Axis)
  let f : Model→ℝ := fun x => Complex.arg (normalized 1 p.2 : ℂ)+pr x
  have H : ContDiff ℝ ∞ f := contDiff_const.add pr.contDiff
  exact H.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas (cylinder_chart_mem p))

theorem localAngle_exp (p q : FlatCylinder) (hq : q∈(cylinderChart p).source) :
    Circle.exp (localAngle p q)=angleCircle q :=
  absoluteAngle_exp 1 hq.2

theorem lift_branch_locally {γ : ℝ→FlatCylinder} {a b t : ℝ} {θ : ℝ→ℝ}
    (hθ : IsAngleLift γ a b θ) (hγ : ContinuousOn γ (Icc a b)) (ht : t∈Icc a b) :
    ∃ k : ℤ, θ =ᶠ[𝓝[Icc a b] t] (fun u => localAngle (γ t) (γ u)+k*(2*Real.pi)) := by
  let p := γ t
  have hp := cylinder_chart_source p
  have hx := hθ.2 t ht
  obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp (hx.trans (localAngle_exp p p hp).symm)
  let D := fun u => θ u-localAngle p (γ u)
  have HD : ContinuousWithinAt D (Icc a b) t :=
    (hθ.1 t ht).sub (((localAngle_smooth p p hp).continuousWithinAt.continuousAt
      ((cylinderChart p).open_source.mem_nhds hp)).comp_continuousWithinAt (hγ t ht))
  have hclose : ∀ᶠ u in 𝓝[Icc a b] t, |D u-D t|<Real.pi := by
    simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp HD Real.pi Real.pi_pos)
  have hchart : ∀ᶠ u in 𝓝[Icc a b] t, γ u∈(cylinderChart p).source :=
    (hγ t ht).eventually ((cylinderChart p).open_source.mem_nhds hp)
  refine ⟨k,?_⟩
  filter_upwards [hclose,hchart,eventually_mem_nhdsWithin] with u hu hpu hus
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp ((hθ.2 u hus).trans (localAngle_exp p (γ u) hpu).symm)
  have he : D u-D t=((m:ℝ)-(k:ℝ))*(2*Real.pi) := by
    change θ u-localAngle p (γ u)-(θ t-localAngle p (γ t))=_
    change θ t=localAngle p (γ t)+k*(2*Real.pi) at hk
    rw [hm,hk]
    ring
  have hmk : m=k := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have Hm : (m:ℝ)+1≤k := by exact_mod_cast (show m+1≤k by omega)
      have Hbound : D u-D t≤-(2*Real.pi) := by
        rw [he]
        nlinarith [mul_nonneg (show 0≤(k:ℝ)-(m:ℝ)-1 by linarith) Real.pi_pos.le]
      linarith [(abs_lt.mp hu).1,Real.pi_pos]
    · have Hm : (k:ℝ)+1≤m := by exact_mod_cast (show k+1≤m by omega)
      have Hbound : 2*Real.pi≤D u-D t := by
        rw [he]
        nlinarith [mul_nonneg (show 0≤(m:ℝ)-(k:ℝ)-1 by linarith) Real.pi_pos.le]
      linarith [(abs_lt.mp hu).2,Real.pi_pos]
  rwa [hmk] at hm

theorem lift_closed_c1 {γ : ℝ→FlatCylinder} {a b : ℝ} {θ : ℝ→ℝ}
    (hθ : IsAngleLift γ a b θ) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    ContDiffOn ℝ 1 θ (Icc a b) := by
  intro t ht
  obtain ⟨k,hk⟩ := lift_branch_locally hθ hγ.continuousOn ht
  let p := γ t
  have hp : p∈(cylinderChart p).source := cylinder_chart_source p
  have H := ((localAngle_smooth p).contMDiffAt ((cylinderChart p).open_source.mem_nhds hp)).of_le
    (show (1:WithTop ℕ∞)≤∞ by simp)
  have H' : ContDiffWithinAt ℝ 1 (localAngle p ∘ γ) (Icc a b) t :=
    (H.comp_contMDiffWithinAt t (hγ t ht)).contDiffWithinAt
  exact (H'.add contDiffWithinAt_const).congr_of_eventuallyEq_of_mem hk ht

/-- Every actual angle lift represents the original circle point, not only
its abstract coordinate difference. -/
theorem lift_point {γ : ℝ→FlatCylinder} {a b t : ℝ} {θ : ℝ→ℝ}
    (hθ : IsAngleLift γ a b θ) (ht : t∈Icc a b) :
    circleParam 1 (θ t)=(γ t).2 :=
  normalized_injective 1 ((normalized_param 1 (θ t)).trans (hθ.2 t ht))

theorem circleParam_deriv (t : ℝ) :
    HasDerivAt (fun u => (circleParam 1 u : Plane)) (quarterTurn (circleParam 1 t:Plane)) t := by
  have He : (fun u => (circleParam 1 u : Plane))=rotatedPoint 1 (basePoint 1) := by
    funext u
    simp [circleParam,angleInverse]
  rw [He,show (circleParam 1 t:Plane)=rotatedPoint 1 (basePoint 1) t from congrFun He t]
  exact rotated_hasDeriv 1 (basePoint 1) t

theorem flatSpeed_lift {γ : ℝ→FlatCylinder} {a b t : ℝ} {θ : ℝ→ℝ}
    (hab : a<b) (hθ : IsAngleLift γ a b θ) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (ht : t∈Icc a b) :
    flatSpeed γ a b t=Real.sqrt (derivWithin (height ∘ γ) (Icc a b) t^2 +
      derivWithin θ (Icc a b) t^2) := by
  have Hθ : HasDerivWithinAt θ (derivWithin θ (Icc a b) t) (Icc a b) t :=
    ((lift_closed_c1 hθ hγ).differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have H := (circleParam_deriv (θ t)).scomp_hasDerivWithinAt t Hθ
  have H' : HasDerivWithinAt (ambientCircle ∘ γ)
      (derivWithin θ (Icc a b) t • quarterTurn (circleParam 1 (θ t):Plane)) (Icc a b) t :=
    H.congr_of_mem (fun u hu => congrArg Subtype.val (lift_point hθ hu).symm)
      ht
  rw [flatSpeed,H'.derivWithin (uniqueDiffOn_Icc hab t ht),norm_smul,quarterTurn_norm,Real.norm_eq_abs,mul_one,sq_abs]

theorem flatSpeed_ge_lift {γ : ℝ→FlatCylinder} {a b t : ℝ} {θ : ℝ→ℝ}
    (hab : a<b) (hθ : IsAngleLift γ a b θ) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) (ht : t∈Icc a b) :
    |derivWithin θ (Icc a b) t|≤flatSpeed γ a b t := by
  rw [flatSpeed_lift hab hθ hγ ht,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (derivWithin (height ∘ γ) (Icc a b) t)])

theorem pieceLift_abs_lower {γ : ℝ→FlatCylinder} {a b : ℝ} {θ : ℝ→ℝ}
    (hab : a<b) (hθ : IsAngleLift γ a b θ) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    |θ b-θ a|≤flatPieceLength γ a b := by
  rw [← integral_derivWithin_closed hab (lift_closed_c1 hθ hγ)]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm (derivWithin θ (Icc a b))).trans ?_
  unfold flatPieceLength
  apply setIntegral_mono_on
    (((lift_closed_c1 hθ hγ).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).norm.integrableOn_compact isCompact_Icc)
    ((flatSpeed_continuous hab hγ).integrableOn_compact isCompact_Icc) measurableSet_Icc
  intro t ht
  simpa only [Real.norm_eq_abs] using flatSpeed_ge_lift hab hθ hγ ht

theorem finiteLift_abs_lower {γ : ℝ→FlatCylinder} {a b : ℝ} (P : FlatPieces γ a b) {θ : ℝ→ℝ}
    (hθ : IsAngleLift γ a b θ) : |θ b-θ a|≤flatLength P := by
  induction P with
  | nil => simp [flatLength]
  | @cons a b c hab hγ tail ih =>
    have hb := flatPieces_order tail
    have hx := pieceLift_abs_lower hab (hθ.restrict (Icc_subset_Icc_right hb)) hγ
    have hy := ih (hθ.restrict (Icc_subset_Icc_left hab.le))
    change _≤flatPieceLength γ a b+flatLength tail
    calc
      _ = |(θ b-θ a)+(θ c-θ b)| := by ring_nf
      _ ≤ |θ b-θ a|+|θ c-θ b| := abs_add_le _ _
      _ ≤ _ := add_le_add hx hy

def liftedPlanePath (γ : ℝ→FlatCylinder) (θ : ℝ→ℝ) (t : ℝ) : Plane :=
  planePoint (height (γ t)) (θ t)

theorem liftedPlane_derivative {γ : ℝ→FlatCylinder} {a b t : ℝ} {θ : ℝ→ℝ}
    (hab : a<b) (hθ : IsAngleLift γ a b θ) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b))
    (ht : t∈Icc a b) :
    derivWithin (liftedPlanePath γ θ) (Icc a b) t =
      planePoint (derivWithin (height ∘ γ) (Icc a b) t) (derivWithin θ (Icc a b) t) := by
  have Hh : HasDerivWithinAt (height ∘ γ) _ (Icc a b) t :=
    ((height_curve_c1 hγ).differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have Hθ : HasDerivWithinAt θ _ (Icc a b) t :=
    ((lift_closed_c1 hθ hγ).differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have H := (Hh.smul_const (planeSingle 0 1)).add (Hθ.smul_const (planeSingle 1 1))
  exact H.derivWithin (uniqueDiffOn_Icc hab t ht)

theorem flatSpeed_lift_norm {γ : ℝ→FlatCylinder} {a b t : ℝ} {θ : ℝ→ℝ}
    (hab : a<b) (hθ : IsAngleLift γ a b θ) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) (ht : t∈Icc a b) :
    flatSpeed γ a b t=‖derivWithin (liftedPlanePath γ θ) (Icc a b) t‖ := by
  rw [flatSpeed_lift hab hθ hγ ht,liftedPlane_derivative hab hθ hγ ht,EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two,planePoint,planeSingle,Real.norm_eq_abs,sq_abs]

def liftedLength {γ : ℝ→FlatCylinder} {a b : ℝ} (θ : ℝ→ℝ) : FlatPieces γ a b→ℝ
  | .nil _ => 0
  | .cons (a:=a) (b:=b) _ _ tail =>
    (∫ t in Icc a b, ‖derivWithin (liftedPlanePath γ θ) (Icc a b) t‖) + liftedLength θ tail

/-- Exact equality of actual lengths with the genuine lifted Euclidean
plane path, on the entire original partition, including endpoints. -/
theorem liftedLength_eq {γ : ℝ→FlatCylinder} {a b : ℝ} (P : FlatPieces γ a b) {θ : ℝ→ℝ}
    (hθ : IsAngleLift γ a b θ) : flatLength P=liftedLength θ P := by
  induction P with
  | nil => rfl
  | @cons a b c hab hγ tail ih =>
    have hb := flatPieces_order tail
    change flatPieceLength γ a b+flatLength tail=
      (∫ t in Icc a b, ‖derivWithin (liftedPlanePath γ θ) (Icc a b) t‖)+liftedLength θ tail
    rw [ih (hθ.restrict (Icc_subset_Icc_left hab.le)),flatPieceLength]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact flatSpeed_lift_norm hab (hθ.restrict (Icc_subset_Icc_right hb)) hγ ht

def cylinderPoint (h θ : ℝ) : FlatCylinder := (h,circleParam 1 θ)

theorem cylinderPoint_angle (h θ : ℝ) : angleCircle (cylinderPoint h θ)=Circle.exp θ :=
  normalized_param 1 θ

theorem cylinderPoint_eq (h : ℝ) {θ φ : ℝ} :
    cylinderPoint h θ=cylinderPoint h φ ↔ ∃ k : ℤ, θ=φ+k*(2*Real.pi) := by
  rw [← Circle.exp_eq_exp]
  constructor
  · intro H
    simpa only [cylinderPoint_angle] using congrArg angleCircle H
  · intro H
    apply Prod.ext
    · rfl
    · exact normalized_injective 1 ((normalized_param 1 θ).trans (H.trans (normalized_param 1 φ).symm))

theorem cylinderPoint_nontrivial (h : ℝ) {L : ℝ} (hL : Real.pi<L) (hL' : L<2*Real.pi) :
    cylinderPoint h 0≠cylinderPoint h L := by
  intro H
  obtain ⟨k,hk⟩ := cylinderPoint_eq h |>.mp H.symm
  rw [zero_add] at hk
  by_cases hk₀ : k≤0
  · have Hk : (k:ℝ)≤0 := by exact_mod_cast hk₀
    nlinarith [mul_nonpos_of_nonpos_of_nonneg Hk Real.pi_pos.le,Real.pi_pos]
  · have Hk : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr Hk) Real.pi_pos.le]

theorem lift_endpoint {γ : ℝ→FlatCylinder} {a b h L : ℝ} {θ : ℝ→ℝ}
    (hθ : IsAngleLift γ a b θ) (hab : a≤b) (hb : γ b=cylinderPoint h L) :
    ∃ k : ℤ, θ b=L+k*(2*Real.pi) := by
  apply Circle.exp_eq_exp.mp
  rw [hθ.2 b ⟨hab,le_rfl⟩,hb,cylinderPoint_angle]

theorem wrap_abs_min {L : ℝ} (hL : Real.pi<L) (k : ℤ) :
    2*Real.pi-L≤|L+k*(2*Real.pi)| := by
  by_cases hk : 0≤k
  · have Hk : (0:ℝ)≤k := by exact_mod_cast hk
    have hh := mul_nonneg Hk (show 0≤2*Real.pi by positivity)
    linarith [le_abs_self (L+(k:ℝ)*(2*Real.pi))]
  · have Hk : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
    have hh := mul_nonneg (show 0≤ -1-(k:ℝ) by linarith) (show 0≤2*Real.pi by positivity)
    linarith [neg_le_abs (L+(k:ℝ)*(2*Real.pi))]

/-- Every actual competitor has a continuous lift starting at angle 0,
a true terminal integer winding, exact length preservation, and the
genuine lower bound for that winding. -/
theorem cylinder_competitor_lift {γ : ℝ→FlatCylinder} {a b h L : ℝ}
    (P : FlatPieces γ a b) (hL : Real.pi<L) (hL' : L<2*Real.pi)
    (ha : γ a=cylinderPoint h 0) (hb : γ b=cylinderPoint h L) :
    ∃ (θ : ℝ→ℝ) (k : ℤ), IsAngleLift γ a b θ ∧ θ a=0 ∧ θ b=L+k*(2*Real.pi) ∧
      height (γ a)=h ∧ height (γ b)=h ∧ flatLength P=liftedLength θ P ∧
      |L+k*(2*Real.pi)|≤flatLength P := by
  have hab : a<b := lt_of_le_of_ne (flatPieces_order P) (fun hEq => cylinderPoint_nontrivial h hL hL'
    (ha.symm.trans (hEq ▸ hb)))
  obtain ⟨θ,hθ,hzero⟩ := angleLift_exists hab (flatPieces_continuous P)
    (by rw [ha,cylinderPoint_angle])
  obtain ⟨k,hk⟩ := lift_endpoint hθ hab.le hb
  refine ⟨θ,k,hθ,hzero,hk,?_,?_,liftedLength_eq P hθ,?_⟩
  · rw [ha]; rfl
  · rw [hb]; rfl
  · have H := finiteLift_abs_lower P hθ
    rwa [hzero,sub_zero,hk] at H

theorem cylinder_competitor_lower {γ : ℝ→FlatCylinder} {a b h L : ℝ}
    (P : FlatPieces γ a b) (hL : Real.pi<L) (hL' : L<2*Real.pi)
    (ha : γ a=cylinderPoint h 0) (hb : γ b=cylinderPoint h L) :
    2*Real.pi-L≤flatLength P := by
  obtain ⟨θ,k,_,_,_,_,_,_,H⟩ := cylinder_competitor_lift P hL hL' ha hb
  exact (wrap_abs_min hL k).trans H

def horizontalPath (h β : ℝ) (t : ℝ) : FlatCylinder :=
  cylinderPoint h (β*t)

theorem horizontalPath_smooth (h β : ℝ) : ContMDiff 𝓘(ℝ) I ∞ (horizontalPath h β) := by
  rw [modelWithCornersSelf_prod]
  exact contMDiff_const.prodMk ((circleParam_smooth 1).comp
    (contDiff_const.mul contDiff_id).contMDiff)

theorem horizontalPath_start (h β : ℝ) : horizontalPath h β 0=cylinderPoint h 0 := by
  simp [horizontalPath]

theorem horizontalPath_end (h β : ℝ) : horizontalPath h β 1=cylinderPoint h β := by
  simp [horizontalPath]

theorem horizontalPath_lift (h β a b : ℝ) : IsAngleLift (horizontalPath h β) a b (fun t => β*t) :=
  ⟨(continuous_const.mul continuous_id).continuousOn,fun t _ => (cylinderPoint_angle h (β*t)).symm⟩

theorem horizontalPath_speed (h β : ℝ) {a b t : ℝ} (hab : a<b) (ht : t∈Icc a b) :
    flatSpeed (horizontalPath h β) a b t=|β| := by
  rw [flatSpeed_lift hab (horizontalPath_lift h β a b)
    ((horizontalPath_smooth h β).of_le (by simp)).contMDiffOn ht]
  change Real.sqrt (derivWithin (fun _ : ℝ => h) (Icc a b) t^2 +
    derivWithin (fun u => β*u) (Icc a b) t^2)=_
  rw [(hasDerivWithinAt_const t (Icc a b) h).derivWithin (uniqueDiffOn_Icc hab t ht),((hasDerivAt_id' t).const_mul β).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab t ht)]
  simp [Real.sqrt_sq_eq_abs]

def horizontalPieces (h β : ℝ) : FlatPieces (horizontalPath h β) 0 1 :=
  .cons zero_lt_one ((horizontalPath_smooth h β).of_le (by simp)).contMDiffOn (.nil 1)

theorem horizontal_length (h β : ℝ) : flatLength (horizontalPieces h β)=|β| := by
  change flatPieceLength (horizontalPath h β) 0 1+0=_
  rw [add_zero,flatPieceLength]
  calc
    _ = ∫ t in Icc (0:ℝ) 1, |β| := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact horizontalPath_speed h β zero_lt_one ht
    _ = _ := by simp

theorem horizontal_winding_endpoint (h L : ℝ) (k : ℤ) :
    horizontalPath h (L+k*(2*Real.pi)) 1=cylinderPoint h L := by
  rw [horizontalPath_end]
  exact (cylinderPoint_eq h).mpr ⟨k,rfl⟩

theorem horizontal_winding_attains (h L : ℝ) (k : ℤ) :
    ∃ (γ : ℝ→FlatCylinder) (P : FlatPieces γ 0 1),
      γ 0=cylinderPoint h 0 ∧ γ 1=cylinderPoint h L ∧
      flatLength P=|L+k*(2*Real.pi)| :=
  ⟨horizontalPath h (L+k*(2*Real.pi)),horizontalPieces h (L+k*(2*Real.pi)),
    horizontalPath_start _ _,horizontal_winding_endpoint h L k,horizontal_length _ _⟩

def cylinderLengthSet (p q : FlatCylinder) : Set ℝ :=
  {r | ∃ (γ : ℝ→FlatCylinder) (a b : ℝ) (P : FlatPieces γ a b),
    γ a=p ∧ γ b=q ∧ flatLength P=r}

def cylinderDistance (p q : FlatCylinder) : ℝ := sInf (cylinderLengthSet p q)

theorem cylinderDistance_exact (h : ℝ) {L : ℝ} (hL : Real.pi<L) (hL' : L<2*Real.pi) :
    cylinderDistance (cylinderPoint h 0) (cylinderPoint h L)=2*Real.pi-L := by
  let S := cylinderLengthSet (cylinderPoint h 0) (cylinderPoint h L)
  have hlower : ∀ r∈S, 2*Real.pi-L≤r := by
    rintro r ⟨γ,a,b,P,ha,hb,rfl⟩
    exact cylinder_competitor_lower P hL hL' ha hb
  obtain ⟨γ,P,ha,hb,hLen⟩ := horizontal_winding_attains h L (-1)
  have heq : |L+((-1:ℤ):ℝ)*(2*Real.pi)|=2*Real.pi-L := by
    rw [Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg,abs_of_neg (sub_neg.mpr hL')]
    ring
  have hmem : 2*Real.pi-L∈S := ⟨γ,0,1,P,ha,hb,hLen.trans heq⟩
  change sInf S=_
  exact le_antisymm (csInf_le ⟨2*Real.pi-L,hlower⟩ hmem) (le_csInf ⟨_,hmem⟩ hlower)

theorem original_longer (h : ℝ) {L : ℝ} (hL : Real.pi<L) (hL' : L<2*Real.pi) :
    cylinderDistance (cylinderPoint h 0) (cylinderPoint h L)<flatLength (horizontalPieces h L) := by
  rw [cylinderDistance_exact h hL hL',horizontal_length,abs_of_pos (Real.pi_pos.trans hL)]
  linarith

def horizontalMap (h β : ℝ) : C(unitInterval,FlatCylinder) :=
  ⟨fun t => horizontalPath h β t,(horizontalPath_smooth h β).continuous.comp continuous_subtype_val⟩

def normalizedHorizontal (β : ℝ) : C(unitInterval,Circle) :=
  ⟨fun t => Circle.exp (β*(t:ℝ)),Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)⟩

def straightAngleLift (β : ℝ) : C(unitInterval,ℝ) :=
  ⟨fun t => β*(t:ℝ),continuous_const.mul continuous_subtype_val⟩

theorem normalizedHorizontal_lift (β : ℝ) :
    Circle.isCoveringMap_exp.liftPath (normalizedHorizontal β) 0 (by simp [normalizedHorizontal])=
      straightAngleLift β := by
  symm
  apply (Circle.isCoveringMap_exp.eq_liftPath_iff' (γ_0:=by simp [normalizedHorizontal])).mpr
  constructor
  · rfl
  · simp [straightAngleLift]

/-- The two actual paths cannot be continuously homotopic relative to their
endpoints, not merely inequivalent under smooth variations. -/
theorem distinct_winding_not_homotopic (h L : ℝ) :
    ¬ (horizontalMap h L).HomotopicRel (horizontalMap h (L-2*Real.pi)) {0,1} := by
  intro H
  have K := H.comp_continuousMap ⟨angleCircle,angleCircle_continuous⟩
  have he (β : ℝ) : (⟨angleCircle,angleCircle_continuous⟩ : C(FlatCylinder,Circle)).comp
      (horizontalMap h β)=normalizedHorizontal β := by
    apply DFunLike.ext
    intro t
    exact cylinderPoint_angle h _
  rw [he L,he (L-2*Real.pi)] at K
  have H' := Circle.isCoveringMap_exp.liftPath_apply_one_eq_of_homotopicRel K (0:ℝ)
    (by simp [normalizedHorizontal]) (by simp [normalizedHorizontal])
  rw [normalizedHorizontal_lift,normalizedHorizontal_lift] at H'
  simp [straightAngleLift] at H'
  linarith [Real.pi_pos]

open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.ConnectionCurvature
open MathLibrary.DifferentialGeometry.FlatJacobi
open MathLibrary.DifferentialGeometry.JacobiFields
open MathLibrary.DifferentialGeometry.IndexForm (covComp)

def planeModelEquiv : Plane ≃ₗ[ℝ] Model where
  toFun q := (q 0,axisPoint (q 1))
  invFun q := planePoint q.1 (q.2 0)
  left_inv q := by
    ext i
    fin_cases i <;> simp [planePoint,planeSingle]
  right_inv q := by
    apply Prod.ext
    · simp [planePoint,planeSingle]
    · change axisPoint (planePoint q.1 (q.2 0) 1)=q.2
      rw [show planePoint q.1 (q.2 0) 1=q.2 0 by simp [planePoint,planeSingle],axisPoint_eta]
  map_add' x y := by
    apply Prod.ext
    · rfl
    · change axisPoint (x 1+y 1)=axisPoint (x 1)+axisPoint (y 1)
      rw [axisPoint,axisPoint,axisPoint,add_smul]
  map_smul' r x := by
    apply Prod.ext
    · rfl
    · change axisPoint (r*x 1)=r • axisPoint (x 1)
      simp [axisPoint,mul_smul]

theorem planeModel_contDiff : ContDiff ℝ ∞ planeModelEquiv :=
  planeModelEquiv.toContinuousLinearEquiv.contDiff

def planarCover (q : ↥(flatDomain 2)) : FlatCylinder := cylinderPoint ((q:Plane) 0) ((q:Plane) 1)

theorem planarCover_smooth : ContMDiff (𝓘(ℝ,Plane)) I ∞ planarCover := by
  have H : planarCover=cylinderCover ∘ planeModelEquiv ∘ ((↑) : ↥(flatDomain 2)→Plane) := by
    funext q
    change cylinderPoint ((q:Plane) 0) ((q:Plane) 1)=cylinderPoint ((q:Plane) 0) (axisPoint ((q:Plane) 1) 0)
    rw [axisPoint_read]
  rw [H]
  exact cylinderCover_smooth.comp (planeModel_contDiff.contMDiff.comp contMDiff_subtype_val)

theorem circleParam_local_coordinate (θ φ : ℝ) (h : |φ-θ|<Real.pi/2) :
    angleForward 1 (circleParam 1 θ) (circleParam 1 φ)=axisPoint (φ-θ) := by
  have Hinv : angleInverse 1 (circleParam 1 θ) (axisPoint (φ-θ))=circleParam 1 φ := by
    apply normalized_injective 1
    rw [normalized_rotate,normalized_param,normalized_param,← Circle.exp_add]
    congr 1
    ring
  have HT : axisPoint (φ-θ)∈angularTarget := by
    simpa [angularTarget] using abs_lt.mp h
  have HR := angular_right_inv 1 (circleParam 1 θ) HT
  rwa [Hinv] at HR

theorem planarCover_chart_formula (q : ↥(flatDomain 2)) (x : Plane)
    (h : |x 1-(q:Plane) 1|<Real.pi/2) :
    cylinderChart (planarCover q) (planarCover ⟨x,by simp [flatDomain]⟩)=
      planeModelEquiv x-(0,axisPoint ((q:Plane) 1)) := by
  apply Prod.ext
  · change x 0=x 0-0
    rw [sub_zero]
  · change angleForward 1 (circleParam 1 ((q:Plane) 1)) (circleParam 1 (x 1))=
      axisPoint (x 1)-axisPoint ((q:Plane) 1)
    rw [circleParam_local_coordinate _ _ h]
    simp [axisPoint,sub_smul]

/-- The exact actual tangent differential of the covering on its locally
injective angular windows, in the genuine coordinate-linear equivalences. -/
theorem planarCover_differential (q : ↥(flatDomain 2)) (v : Tangent Plane q) :
    nativeTangentEquiv (planarCover q) (differential planarCover planarCover_smooth v)=
      planeModelEquiv (coordinateLinearEquiv coordinates_mem (coordinates_source q) v) := by
  have H := differential_linear_coordinate_formula planarCover_smooth coordinates_mem
    (coordinates_source q) (cylinder_chart_mem (planarCover q)) (cylinder_chart_source (planarCover q)) v
  change nativeTangentEquiv (planarCover q) (differential planarCover planarCover_smooth v)=_ at H
  rw [H]
  change fderiv ℝ (cylinderChart (planarCover q) ∘ planarCover ∘ (coordinates (flatDomain 2)).symm)
    (q:Plane) (coordinateLinearEquiv coordinates_mem (coordinates_source q) v)=_
  have He : (cylinderChart (planarCover q) ∘ planarCover ∘ (coordinates (flatDomain 2)).symm)=ᶠ[𝓝 (q:Plane)]
      fun x : Plane => planeModelEquiv x-(0,axisPoint ((q:Plane) 1)) := by
    have hc : ContinuousAt (fun x : Plane => |x 1-(q:Plane) 1|) (q:Plane) := by fun_prop
    have hclose : ∀ᶠ x in 𝓝 (q:Plane), |x 1-(q:Plane) 1|<Real.pi/2 := by
      change (fun x : Plane => |x 1-(q:Plane) 1|) ⁻¹' Iio (Real.pi/2)∈𝓝 (q:Plane)
      apply hc.preimage_mem_nhds
      apply isOpen_Iio.mem_nhds
      simp [Real.pi_pos]
    filter_upwards [hclose] with x hx
    have htarget : x∈(coordinates (flatDomain 2)).target := by rw [coordinates_target]; simp [flatDomain]
    have hq : (coordinates (flatDomain 2)).symm x=⟨x,by simp [flatDomain]⟩ := by
      apply Subtype.ext
      exact (coordinates (flatDomain 2)).right_inv htarget
    change cylinderChart (planarCover q) (planarCover ((coordinates (flatDomain 2)).symm x))=_
    rw [hq]
    exact planarCover_chart_formula q x hx
  rw [He.fderiv_eq]
  have HD : HasFDerivAt (fun x : Plane => planeModelEquiv x-(0,axisPoint ((q:Plane) 1)))
      planeModelEquiv.toContinuousLinearEquiv.toContinuousLinearMap (q:Plane) :=
    planeModelEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.sub_const _
  rw [HD.fderiv]
  rfl

/-- Actual local inverse and the real tangent-space lift equivalence. The
right-hand map is not an assumed substitute for a geometric differential:
the previous theorem proves that its forward map is the genuine one. -/
def coverTangentEquiv (q : ↥(flatDomain 2)) : Tangent Plane q ≃ₗ[ℝ] Tangent Model (planarCover q) :=
  (coordinateLinearEquiv coordinates_mem (coordinates_source q)).trans
    (planeModelEquiv.trans (nativeTangentEquiv (planarCover q)).symm)

theorem coverTangentEquiv_actual (q : ↥(flatDomain 2)) (v : Tangent Plane q) :
    coverTangentEquiv q v=differential planarCover planarCover_smooth v := by
  apply (nativeTangentEquiv (planarCover q)).injective
  rw [planarCover_differential]
  change (nativeTangentEquiv (planarCover q)) ((nativeTangentEquiv (planarCover q)).symm
    (planeModelEquiv (coordinateLinearEquiv coordinates_mem (coordinates_source q) v)))=_
  rw [LinearEquiv.apply_symm_apply]

/-- The true transported metric in the actual covering coordinates is
precisely the established actual Euclidean flat metric. -/
theorem planarCover_metric (q : ↥(flatDomain 2)) (v w : Tangent Plane q) :
    cylinderInner (planarCover q) (coverTangentEquiv q v) (coverTangentEquiv q w)=
      (flatMetric 2).bilinear q v w := by
  rw [coverTangentEquiv_actual,coverTangentEquiv_actual,cylinderInner,productInner_read,
    planarCover_differential,planarCover_differential]
  change (coordinateLinearEquiv coordinates_mem (coordinates_source q) v) 0 *
      (coordinateLinearEquiv coordinates_mem (coordinates_source q) w) 0+
      axisPoint ((coordinateLinearEquiv coordinates_mem (coordinates_source q) v) 1) 0 *
      axisPoint ((coordinateLinearEquiv coordinates_mem (coordinates_source q) w) 1) 0 =
      flatTensor q v w
  rw [axisPoint_read,axisPoint_read,flatTensor_reading,Fin.sum_univ_two,
    tangent_reading,tangent_reading,tangent_reading,tangent_reading]

/-- Explicit local smooth inverse of the actual covering, as an actual
chart with angular value translated back to the chosen real lift. -/
def liftedChart (q : ↥(flatDomain 2)) (p : FlatCylinder) : Plane :=
  planeModelEquiv.symm (cylinderChart (planarCover q) p+(0,axisPoint ((q:Plane) 1)))

theorem liftedChart_smooth (q : ↥(flatDomain 2)) :
    ContMDiffOn I (𝓘(ℝ,Plane)) ∞ (liftedChart q) (cylinderChart (planarCover q)).source := by
  let F := fun x : Model => planeModelEquiv.symm (x+(0,axisPoint ((q:Plane) 1)))
  have H : ContDiff ℝ ∞ F := planeModelEquiv.symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_id.add contDiff_const)
  exact H.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas (cylinder_chart_mem (planarCover q)))

theorem liftedChart_right (q : ↥(flatDomain 2)) (x : Plane) (h : |x 1-(q:Plane) 1|<Real.pi/2) :
    liftedChart q (planarCover ⟨x,by simp [flatDomain]⟩)=x := by
  rw [liftedChart,planarCover_chart_formula q x h,sub_add_cancel,LinearEquiv.symm_apply_apply]

theorem liftedChart_left (q : ↥(flatDomain 2)) (p : FlatCylinder)
    (hp : p∈(cylinderChart (planarCover q)).source) :
    planarCover ⟨liftedChart q p,by simp [flatDomain]⟩=p := by
  apply Prod.ext
  · change planePoint ((cylinderChart (planarCover q) p).1+0)
      (((cylinderChart (planarCover q) p).2+axisPoint ((q:Plane) 1)) 0) 0=p.1
    simp [planePoint,planeSingle,cylinderChart,chartAt]
  · apply normalized_injective 1
    rw [show (planarCover ⟨liftedChart q p,by simp [flatDomain]⟩).2 =
      circleParam 1 ((liftedChart q p) 1) from rfl,normalized_param]
    have H : (liftedChart q p) 1=(cylinderChart (planarCover q) p).2 0+(q:Plane) 1 := by
      change planePoint ((cylinderChart (planarCover q) p).1+0)
        (((cylinderChart (planarCover q) p).2+axisPoint ((q:Plane) 1)) 0) 1=_
      simp [planePoint,planeSingle]
    rw [H,add_comm,Circle.exp_add,← normalized_param 1 ((q:Plane) 1)]
    have H' : angleInverse 1 (planarCover q).2 (axisPoint ((cylinderChart (planarCover q) p).2 0))=p.2 := by
      rw [axisPoint_eta]
      exact congrArg Prod.snd ((cylinderChart (planarCover q)).left_inv hp)
    change angleInverse 1 (circleParam 1 ((q:Plane) 1)) (axisPoint ((cylinderChart (planarCover q) p).2 0))=p.2 at H'
    rw [← normalized_rotate,H']

def coverBase (h t : ℝ) : ↥(flatDomain 2) := ⟨planePoint h t,by simp [flatDomain]⟩

theorem coverBase_actual (h t : ℝ) : planarCover (coverBase h t)=cylinderPoint h t := by
  change cylinderPoint (planePoint h t 0) (planePoint h t 1)=_
  simp [planePoint,planeSingle]

def liftLine (h : ℝ) (J : Opens ℝ) : C2Curve (flatDomain 2) J where
  x t := planePoint h t
  maps := fun t _ => by simp [flatDomain]
  c1 := (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  c2 := (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn

theorem liftLine_velocity (h : ℝ) (J : Opens ℝ) (t : ℝ) :
    deriv (liftLine h J).x t=planePoint 0 1 :=
  (MathLibrary.DifferentialGeometry.GeodesicPlaneExamples.plane_hasDeriv
    (hasDerivAt_const t h) (hasDerivAt_id t)).deriv

theorem liftLine_geodesic (h : ℝ) (J : Opens ℝ) : IsGeodesic (flatMetric 2) (liftLine h J) := by
  rw [geodesic_equation]
  intro t k
  simp [liftLine_velocity,flat_christoffel]

/-- Actual dependent tangent section of the true quotient cylinder along
the original real-angle path. Its definition uses the same original
curve-quotient tangent space at each actual cylinder point. -/
abbrev CylinderSection (h : ℝ) := ∀ t : ℝ, Tangent Model (planarCover (coverBase h t))

def pulledVector (h : ℝ) (V : CylinderSection h) (t : ℝ) : Tangent Plane (coverBase h t) :=
  (coverTangentEquiv (coverBase h t)).symm (V t)

def fieldComponent (h : ℝ) (V : CylinderSection h) (i : Fin 2) (t : ℝ) : ℝ :=
  (tangentBasis (coverBase h t)).repr (pulledVector h V t) i

def pulledSection (h : ℝ) (J : Opens ℝ) (V : CylinderSection h) : AlongSection (liftLine h J).toC1Curve :=
  fun t => pulledVector h V t

theorem pulledSection_actual (h : ℝ) (J : Opens ℝ) (V : CylinderSection h) (t : ↥J) :
    coverTangentEquiv (coverBase h t) (pulledSection h J V t)=V t :=
  (coverTangentEquiv (coverBase h t)).apply_symm_apply _

theorem pulledSection_component (h : ℝ) (J : Opens ℝ) (V : CylinderSection h) (t : ↥J) (k : Fin 2) :
    alongCoord (liftLine h J).toC1Curve (pulledSection h J V) k t=fieldComponent h V k t := by
  rw [alongCoord_read]
  rfl

theorem pulledSection_smooth (h : ℝ) (J : Opens ℝ) (V : CylinderSection h)
    (hs : ∀ i, ContDiffOn ℝ ∞ (fieldComponent h V i) J) :
    ∀ i, ContDiffOn ℝ ∞ (alongCoord (liftLine h J).toC1Curve (pulledSection h J V) i) J :=
  fun i => (hs i).congr (fun t ht => pulledSection_component h J V ⟨t,ht⟩ i)

def smoothPulled (h : ℝ) (J : Opens ℝ) (V : CylinderSection h)
    (hs : ∀ i, ContDiffOn ℝ ∞ (fieldComponent h V i) J) : SmoothAlongField (liftLine h J).toC1Curve :=
  ⟨pulledSection h J V,pulledSection_smooth h J V hs⟩

/-- The genuine covariant derivative of any actual smooth field in any
lifted Cartesian chart is its ordinary coordinate derivative. -/
theorem flat_cov_local {J : Opens ℝ} (γ : C1Curve (flatDomain 2) J)
    (hγ : ContDiffOn ℝ ∞ γ.x J) (Y : SmoothAlongField γ) (t : ↥J) (k : Fin 2) :
    alongCoord γ (covSmooth (leviCivita (flatMetric 2)) γ hγ Y).toFun k t =
      deriv (alongCoord γ Y.toFun k) t := by
  rw [covSmooth_reading]
  simp [smoothCovComponent,leviCivita_coefficients,flat_christoffel,alongScalar_value]

/-- All true Jacobi fields in the actual flat chart, on arbitrary real open
parameter sets: the curvature term vanishes and the second covariant
derivative is the actual second ordinary derivative. -/
theorem flat_jacobi_local {J : Opens ℝ} (γ : C2Curve (flatDomain 2) J)
    (hγ : IsGeodesic (flatMetric 2) γ) (Y : SmoothAlongField γ.toC1Curve) :
    IsJacobi (flatMetric 2) γ hγ Y ↔ ∀ t∈J, ∀ k : Fin 2,
      deriv (deriv (alongCoord γ.toC1Curve Y.toFun k)) t=0 := by
  let Z := covSmooth (leviCivita (flatMetric 2)) γ.toC1Curve (geodesic_smooth _ γ hγ) Y
  have he (t : ↥J) (k : Fin 2) : smoothCovComponent (leviCivita (flatMetric 2)) γ.toC1Curve Z k t =
      deriv (deriv (alongCoord γ.toC1Curve Y.toFun k)) t := by
    have hZ : alongCoord γ.toC1Curve Z.toFun k =ᶠ[𝓝 (t:ℝ)] deriv (alongCoord γ.toC1Curve Y.toFun k) := by
      filter_upwards [J.isOpen.mem_nhds t.property] with u hu
      exact flat_cov_local γ.toC1Curve _ Y ⟨u,hu⟩ k
    rw [← covSmooth_reading _ _ (geodesic_smooth _ γ hγ),flat_cov_local,hZ.deriv_eq]
  rw [jacobi_coordinate_iff]
  constructor
  · intro H t ht k
    have hh := H ⟨t,ht⟩ k
    change smoothCovComponent (leviCivita (flatMetric 2)) γ.toC1Curve Z k t+_=0 at hh
    simpa only [flat_curvatureMatrix,Matrix.zero_apply,ContMDiffMap.coe_zero,Pi.zero_apply,
      mul_zero,Finset.sum_const_zero,add_zero,he ⟨t,ht⟩ k] using hh
  · intro H t k
    change smoothCovComponent (leviCivita (flatMetric 2)) γ.toC1Curve Z k t+_=0
    simpa only [flat_curvatureMatrix,Matrix.zero_apply,ContMDiffMap.coe_zero,Pi.zero_apply,
      mul_zero,Finset.sum_const_zero,add_zero,he t k] using H t t.property k

/-- The actual geodesic in the original cylinder is locally represented by
the genuine affine line: this window maps into an actual angular chart
where liftedChart is its smooth local inverse and planarCover_metric
identifies the exact bilinear form. -/
theorem cylinder_original_local (h t : ℝ) :
    IsGeodesic (flatMetric 2) (liftLine h ⟨Ioo (t-Real.pi/2) (t+Real.pi/2),isOpen_Ioo⟩) ∧
      ∀ u∈Ioo (t-Real.pi/2) (t+Real.pi/2),
        liftedChart (coverBase h t) (planarCover (coverBase h u))=planePoint h u := by
  refine ⟨liftLine_geodesic _ _,?_⟩
  intro u hu
  apply liftedChart_right
  change |planePoint h u 1-planePoint h t 1|<Real.pi/2
  simp only [show planePoint h u 1=u by simp [planePoint,planeSingle],
    show planePoint h t 1=t by simp [planePoint,planeSingle]]
  exact abs_lt.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩

/-- The source's Jacobi equation on the actual cylinder via local
isometric covering charts. No assumption about global conjugacy:
the only local equation here is the prior genuine IsJacobi of the
actual lifted metric. The windows are actual local diffeomorphisms
covered by liftedChart_left/right and planarCover_metric. -/
def CylinderJacobiOn (h a b : ℝ) (V : CylinderSection h) : Prop :=
  (∀ k, ContDiffOn ℝ 2 (fieldComponent h V k) (Icc a b)) ∧
  ∀ t∈Ioo a b, ∃ J : Opens ℝ, t∈J ∧
    (J:Set ℝ)⊆Ioo a b ∩ Ioo (t-Real.pi/2) (t+Real.pi/2) ∧
    ∃ hs : ∀ i, ContDiffOn ℝ ∞ (fieldComponent h V i) J,
      IsJacobi (flatMetric 2) (liftLine h J) (liftLine_geodesic h J) (smoothPulled h J V hs)

theorem cylinderJacobi_second {h a b : ℝ} {V : CylinderSection h}
    (hV : CylinderJacobiOn h a b V) (t : ℝ) (ht : t∈Ioo a b) (k : Fin 2) :
    deriv (deriv (fieldComponent h V k)) t=0 := by
  obtain ⟨J,htJ,_,hs,hJ⟩ := hV.2 t ht
  have H := (flat_jacobi_local _ _ _).mp hJ t htJ k
  have he : alongCoord (liftLine h J).toC1Curve (smoothPulled h J V hs).toFun k =ᶠ[𝓝 t] fieldComponent h V k := by
    filter_upwards [J.isOpen.mem_nhds htJ] with u hu
    exact pulledSection_component h J V ⟨u,hu⟩ k
  rwa [he.deriv.deriv_eq] at H

theorem scalar_zero_endpoints_of_second_zero {f : ℝ→ℝ} {a b : ℝ} (hab : a<b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (hD : ∀ t∈Ioo a b, deriv (deriv f) t=0)
    (ha : f a=0) (hb : f b=0) (t : ℝ) (ht : t∈Icc a b) : f t=0 := by
  have hf1 : DifferentiableOn ℝ f (Ioo a b) :=
    (hf.mono Ioo_subset_Icc_self).differentiableOn (by norm_num)
  have hf2 : DifferentiableOn ℝ (deriv f) (Ioo a b) :=
    ((hf.mono Ioo_subset_Icc_self).deriv_of_isOpen isOpen_Ioo (by norm_num : (1:WithTop ℕ∞)+1≤2)).differentiableOn
      (by norm_num)
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo a b).isPreconnected hf2 (fun u hu => hD u hu)
  obtain ⟨u,hu,hdu⟩ := exists_deriv_eq_slope f hab hf.continuousOn hf1
  rw [ha,hb,sub_self,zero_div,hc u hu] at hdu
  have hzero : ∀ u∈Ioo a b, deriv f u=0 := fun u hu => (hc u hu).trans hdu
  rcases eq_or_lt_of_le ht.1 with he|he
  · rwa [← he]
  · have ht' : Icc a t⊆Icc a b := Icc_subset_Icc_right ht.2
    have ht'' : Ioo a t⊆Ioo a b := Ioo_subset_Ioo_right ht.2
    obtain ⟨r,hr,hrD⟩ := exists_deriv_eq_slope f he (hf.continuousOn.mono ht') (hf1.mono ht'')
    rw [hzero r (ht'' hr),ha,sub_zero] at hrD
    exact (div_eq_zero_iff.mp hrD.symm).resolve_right (sub_ne_zero.mpr he.ne')

/-- Every actual Jacobi field on any nondegenerate closed segment of the
original cylinder's geodesic, with both endpoint values zero, vanishes
identically on that segment. This handles the original field only on its
specified finite interval, without requiring global extension first. -/
theorem cylinder_no_conjugacy {h a b : ℝ} (hab : a<b) (V : CylinderSection h)
    (hV : CylinderJacobiOn h a b V) (ha : V a=0) (hb : V b=0) (t : ℝ) (ht : t∈Icc a b) :
    V t=0 := by
  apply (coverTangentEquiv (coverBase h t)).symm.injective
  apply (tangentBasis (coverBase h t)).repr.injective
  ext k
  rw [map_zero,map_zero,Finsupp.zero_apply]
  change fieldComponent h V k t=0
  apply scalar_zero_endpoints_of_second_zero hab (hV.1 k)
    (fun u hu => cylinderJacobi_second hV u hu k) _ _ t ht
  · simp [fieldComponent,pulledVector,ha]
  · simp [fieldComponent,pulledVector,hb]

/-- The actual covering restriction lies in the stated chart source.
This supplies both directions of the genuine smooth local inverse, not
just the coordinate identity on a potentially invalid chart value. -/
theorem planarCover_window_source (q : ↥(flatDomain 2)) (x : Plane)
    (h : |x 1-(q:Plane) 1|<Real.pi/2) :
    planarCover ⟨x,by simp [flatDomain]⟩∈(cylinderChart (planarCover q)).source := by
  have Hinv : angleInverse 1 (circleParam 1 ((q:Plane) 1)) (axisPoint (x 1-(q:Plane) 1))=circleParam 1 (x 1) := by
    apply normalized_injective 1
    rw [normalized_rotate,normalized_param,normalized_param,← Circle.exp_add]
    congr 1
    ring
  have Hy : axisPoint (x 1-(q:Plane) 1)∈angularTarget := by
    simpa [angularTarget] using abs_lt.mp h
  have HH := (angleChart 1 (circleParam 1 ((q:Plane) 1))).map_target Hy
  change angleInverse 1 (circleParam 1 ((q:Plane) 1)) (axisPoint (x 1-(q:Plane) 1)) ∈
    (angleChart 1 (circleParam 1 ((q:Plane) 1))).source at HH
  rw [Hinv] at HH
  change x 0∈(chartAt ℝ ((q:Plane) 0)).source ∧ circleParam 1 (x 1)∈_
  exact ⟨by simp,HH⟩

open MathLibrary.DifferentialGeometry.IndexForm (cov cov_read density density_actual)
open MathLibrary.DifferentialGeometry.CurvatureSymmetries (curvature4)

theorem allTime_component (h : ℝ) (V : CylinderSection h) (k : Fin 2) :
    alongCoord (liftLine h allTime).toC1Curve (pulledSection h allTime V) k=fieldComponent h V k := by
  funext t
  exact pulledSection_component h allTime V ⟨t,by simp [allTime]⟩ k

/-- Genuine closed-piece covariant derivative in the lifted flat covering
coordinates. Formula is valid for any total section, with the intended
within derivatives for the original smooth pieces at their endpoints. -/
theorem liftedCovComponent (h : ℝ) (V : CylinderSection h) (s : Set ℝ) (t : ↥allTime) (k : Fin 2) :
    (tangentBasis (coverBase h t)).repr
      (cov (leviCivita (flatMetric 2)) (liftLine h allTime).toC1Curve s
        (pulledSection h allTime V) t) k=derivWithin (fieldComponent h V k) s t := by
  change (tangentBasis (point (liftLine h allTime).toC1Curve t)).repr
      (cov (leviCivita (flatMetric 2)) (liftLine h allTime).toC1Curve s (pulledSection h allTime V) t) k=_
  rw [← alongCoord_read, cov_read]
  simp [covComp,leviCivita_coefficients,flat_christoffel,alongScalar_value,allTime_component]

def actualCylinderCov (h : ℝ) (V : CylinderSection h) (s : Set ℝ) (t : ℝ) :
    Tangent Model (planarCover (coverBase h t)) :=
  coverTangentEquiv (coverBase h t)
    (cov (leviCivita (flatMetric 2)) (liftLine h allTime).toC1Curve s
      (pulledSection h allTime V) ⟨t,by simp [allTime]⟩)

def actualCylinderIndexDensity (h : ℝ) (V : CylinderSection h) (s : Set ℝ) (t : ℝ) : ℝ :=
  cylinderInner (planarCover (coverBase h t)) (actualCylinderCov h V s t) (actualCylinderCov h V s t)

theorem actualCylinderIndexDensity_is_index (h : ℝ) (V : CylinderSection h) (s : Set ℝ) (t : ℝ) :
    actualCylinderIndexDensity h V s t =
      density (flatMetric 2) (liftLine h allTime).toC1Curve s
        (pulledSection h allTime V) (pulledSection h allTime V) t := by
  let tt : ↥allTime := ⟨t,by simp [allTime]⟩
  change _=density (flatMetric 2) (liftLine h allTime).toC1Curve s
    (pulledSection h allTime V) (pulledSection h allTime V) tt
  rw [density_actual,actualCylinderIndexDensity,actualCylinderCov,planarCover_metric,curvature4,flat_curvature]
  simp
  rfl

def liftedFieldDerivative (h : ℝ) (V : CylinderSection h) (s : Set ℝ) (t : ℝ) : Plane :=
  planePoint (derivWithin (fieldComponent h V 0) s t) (derivWithin (fieldComponent h V 1) s t)

theorem actualCylinderIndexDensity_formula (h : ℝ) (V : CylinderSection h) (s : Set ℝ) (t : ℝ) :
    actualCylinderIndexDensity h V s t=‖liftedFieldDerivative h V s t‖^2 := by
  rw [actualCylinderIndexDensity,actualCylinderCov,planarCover_metric]
  change flatTensor (coverBase h t) _ _=_
  rw [flatTensor_reading,Fin.sum_univ_two]
  rw [liftedCovComponent h V s ⟨t,by simp [allTime]⟩ 0,
    liftedCovComponent h V s ⟨t,by simp [allTime]⟩ 1]
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp [liftedFieldDerivative,planePoint,planeSingle]
  ring

def cylinderPieceIndex (h : ℝ) (V : CylinderSection h) (a b : ℝ) : ℝ :=
  ∫ t in Icc a b, actualCylinderIndexDensity h V (Icc a b) t

theorem cylinderPieceIndex_formula (h : ℝ) (V : CylinderSection h) (a b : ℝ) :
    cylinderPieceIndex h V a b=∫ t in Icc a b, ‖liftedFieldDerivative h V (Icc a b) t‖^2 := by
  unfold cylinderPieceIndex
  exact setIntegral_congr_fun measurableSet_Icc (fun t _ => actualCylinderIndexDensity_formula h V (Icc a b) t)

theorem cylinderPieceIndex_nonneg (h : ℝ) (V : CylinderSection h) (a b : ℝ) :
    0≤cylinderPieceIndex h V a b := by
  rw [cylinderPieceIndex_formula]
  exact integral_nonneg (fun _ => sq_nonneg _)

def originalArcPieces (h L : ℝ) (hL : 0<L) : FlatPieces (horizontalPath h 1) 0 L :=
  .cons hL ((horizontalPath_smooth h 1).of_le (by simp)).contMDiffOn (.nil L)

theorem originalArc_length (h L : ℝ) (hL : 0<L) :
    flatLength (originalArcPieces h L hL)=L := by
  change flatPieceLength (horizontalPath h 1) 0 L+0=_
  rw [add_zero,flatPieceLength]
  calc
    _ = ∫ t in Icc 0 L, (1:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      simpa using horizontalPath_speed h 1 hL ht
    _ = _ := by simp [hL.le]

theorem originalArc_end (h L : ℝ) : horizontalPath h 1 L=cylinderPoint h L := by
  simp [horizontalPath]

theorem liftedPlanePath_c1 {γ : ℝ→FlatCylinder} {a b : ℝ} {θ : ℝ→ℝ}
    (hθ : IsAngleLift γ a b θ) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b)) :
    ContDiffOn ℝ 1 (liftedPlanePath γ θ) (Icc a b) := by
  change ContDiffOn ℝ 1 (fun t => (height ∘ γ) t • planeSingle 0 1+θ t • planeSingle 1 1) _
  exact ((height_curve_c1 hγ).smul contDiffOn_const).add
    ((lift_closed_c1 hθ hγ).smul contDiffOn_const)

theorem liftedPlanePath_projects {γ : ℝ→FlatCylinder} {a b t : ℝ} {θ : ℝ→ℝ}
    (hθ : IsAngleLift γ a b θ) (ht : t∈Icc a b) :
    planarCover ⟨liftedPlanePath γ θ t,by simp [flatDomain]⟩=γ t := by
  change cylinderPoint (planePoint (height (γ t)) (θ t) 0) (planePoint (height (γ t)) (θ t) 1)=γ t
  have h1 : planePoint (height (γ t)) (θ t) 0=height (γ t) := by simp [planePoint,planeSingle]
  have h2 : planePoint (height (γ t)) (θ t) 1=θ t := by simp [planePoint,planeSingle]
  rw [h1,h2]
  exact Prod.ext rfl (lift_point hθ ht)

theorem liftedPlanePath_endpoints {γ : ℝ→FlatCylinder} {a b h L : ℝ}
    (P : FlatPieces γ a b) (hL : Real.pi<L) (hL' : L<2*Real.pi)
    (ha : γ a=cylinderPoint h 0) (hb : γ b=cylinderPoint h L) :
    ∃ (θ : ℝ→ℝ) (k : ℤ), IsAngleLift γ a b θ ∧
      liftedPlanePath γ θ a=planePoint h 0 ∧
      liftedPlanePath γ θ b=planePoint h (L+k*(2*Real.pi)) ∧
      flatLength P=liftedLength θ P := by
  obtain ⟨θ,k,hθ,hzero,hk,h₁,h₂,hLen,_⟩ := cylinder_competitor_lift P hL hL' ha hb
  exact ⟨θ,k,hθ,by rw [liftedPlanePath,h₁,hzero],by rw [liftedPlanePath,h₂,hk],hLen⟩

/-- Math Workspace anchor: h-5c394786682fc22d
Exercise 14.4 on the actual quotient product cylinder. The length
comparison applies to every finite genuine C¹ path (thus every original
piecewise smooth path), no conjugacy is the genuine local Jacobi equation
of the actual pulled-back flat metric, and the shorter path is not in
the original fixed-endpoint homotopy class. -/
theorem flat_cylinder_cut_example (h L : ℝ) (hL : Real.pi<L) (hL' : L<2*Real.pi) :
    cylinderDistance (cylinderPoint h 0) (cylinderPoint h L)=2*Real.pi-L ∧
    flatLength (originalArcPieces h L (Real.pi_pos.trans hL))=L ∧
    cylinderDistance (cylinderPoint h 0) (cylinderPoint h L)<
      flatLength (originalArcPieces h L (Real.pi_pos.trans hL)) ∧
    (∀ a b : ℝ, a<b → ∀ V : CylinderSection h, CylinderJacobiOn h a b V →
      V a=0 → V b=0 → ∀ t∈Icc a b, V t=0) ∧
    (∀ (V : CylinderSection h) (a b : ℝ), cylinderPieceIndex h V a b=
      ∫ t in Icc a b, ‖liftedFieldDerivative h V (Icc a b) t‖^2) ∧
    ¬ (horizontalMap h L).HomotopicRel (horizontalMap h (L-2*Real.pi)) {0,1} := by
  refine ⟨cylinderDistance_exact h hL hL',originalArc_length h L _,?_,
    fun a b hab V hV ha hb t ht => cylinder_no_conjugacy hab V hV ha hb t ht,
    fun V a b => cylinderPieceIndex_formula h V a b,distinct_winding_not_homotopic h L⟩
  rw [cylinderDistance_exact h hL hL',originalArc_length]
  linarith

end
end MathLibrary.DifferentialGeometry.FlatCylinderCut
