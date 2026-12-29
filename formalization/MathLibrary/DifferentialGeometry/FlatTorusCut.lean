import MathLibrary.DifferentialGeometry.FlatCylinderCut

namespace MathLibrary.DifferentialGeometry.FlatTorusCut
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace MeasureTheory Bundle
open scoped Topology ContDiff BigOperators InnerProductSpace Real
open MathLibrary.DifferentialGeometry.CircleMetrics
open MathLibrary.DifferentialGeometry.PolarMetrics
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms (planeSingle)
open MathLibrary.DifferentialGeometry.OneFormPullback (planePoint)
open MathLibrary.DifferentialGeometry.RiemannianDistance (nativeTangentEquiv)
open MathLibrary.DifferentialGeometry.WarpedCylinderDistance (radiusOnePos quarterTurn_norm integral_derivWithin_closed)
open MathLibrary.DifferentialGeometry.FlatCylinderCut

noncomputable section
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The product of two actual covering maps, explicitly using the
product of their genuine evenly covered neighborhoods. -/
theorem product_cover {E F X Y : Type*} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace X] [TopologicalSpace Y] {f : E→X} {g : F→Y}
    (hf : IsCoveringMap f) (hg : IsCoveringMap g) : IsCoveringMap (Prod.map f g) := by
  intro p
  obtain ⟨hd₁,U,hu,hU,hfU,Hf,hef⟩ := hf p.1
  obtain ⟨hd₂,V,hv,hV,hgV,Hg,heg⟩ := hg p.2
  let A := f ⁻¹' {p.1}
  let B := g ⁻¹' {p.2}
  letI : DiscreteTopology A := hd₁
  letI : DiscreteTopology B := hd₂
  have eq₁ : Prod.map f g ⁻¹' (U ×ˢ V)=(f ⁻¹' U) ×ˢ (g ⁻¹' V) := rfl
  let H := (Homeomorph.setCongr eq₁).trans
    ((Homeomorph.Set.prod (f ⁻¹' U) (g ⁻¹' V)).trans
      ((Hf.prodCongr Hg).trans
        ((Homeomorph.prodProdProdComm U A V B).trans
          ((Homeomorph.Set.prod U V).symm.prodCongr (Homeomorph.refl (A×B))))))
  have HH : IsEvenlyCovered (Prod.map f g) p (A×B) := by
    refine ⟨inferInstance,U ×ˢ V,⟨hu,hv⟩,hU.prod hV,eq₁ ▸ hfU.prod hgV,H,?_⟩
    intro e
    apply Prod.ext
    · exact hef ⟨e.val.1,e.property.1⟩
    · exact heg ⟨e.val.2,e.property.2⟩
  exact HH.to_isEvenlyCovered_preimage

abbrev Torus := RadiusCircle 1 × RadiusCircle 1
abbrev TorusModel := Axis × Axis
local notation "I" => 𝓘(ℝ,TorusModel)

instance torusCharted : ChartedSpace TorusModel Torus :=
  (inferInstance : ChartedSpace (ModelProd Axis Axis) Torus)

instance torusManifold : IsManifold I ∞ Torus := by
  rw [modelWithCornersSelf_prod]
  exact (inferInstance : IsManifold ((𝓘(ℝ,Axis)).prod (𝓘(ℝ,Axis))) ∞ Torus)

def radiusScale (a : ℝ) : ℝ := a/Real.pi

def torusPoint (a b : ℝ) (v : Plane) : Torus :=
  (circleParam 1 (Real.pi/a*v 0),circleParam 1 (Real.pi/b*v 1))

def quotientTorus (a b : ℝ) (ha : 0<a) (hb : 0<b) : AddCircle (2*a) × AddCircle (2*b) ≃ₜ Torus :=
  ((AddCircle.homeomorphCircle (show 2*a≠0 by positivity)).trans normalizedHomeo.symm).prodCongr
    ((AddCircle.homeomorphCircle (show 2*b≠0 by positivity)).trans normalizedHomeo.symm)

theorem quotientTorus_apply (a b : ℝ) (ha : 0<a) (hb : 0<b) (v : Plane) :
    quotientTorus a b ha hb ((v 0:AddCircle (2*a)),(v 1:AddCircle (2*b)))=torusPoint a b v := by
  apply Prod.ext
  · apply normalizedHomeo.injective
    change normalizedHomeo (normalizedHomeo.symm (AddCircle.homeomorphCircle _ (v 0)))=
      normalizedHomeo (circleParam 1 (Real.pi/a*v 0))
    rw [normalizedHomeo.apply_symm_apply,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
    change Circle.exp (2*Real.pi/(2*a)*v 0)=normalized 1 (circleParam 1 (Real.pi/a*v 0))
    rw [normalized_param]
    congr 1
    field_simp
  · apply normalizedHomeo.injective
    change normalizedHomeo (normalizedHomeo.symm (AddCircle.homeomorphCircle _ (v 1)))=
      normalizedHomeo (circleParam 1 (Real.pi/b*v 1))
    rw [normalizedHomeo.apply_symm_apply,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
    change Circle.exp (2*Real.pi/(2*b)*v 1)=normalized 1 (circleParam 1 (Real.pi/b*v 1))
    rw [normalized_param]
    congr 1
    field_simp

def planePairEquiv : Plane ≃ₗ[ℝ] (ℝ×ℝ) where
  toFun v := (v 0,v 1)
  invFun p := planePoint p.1 p.2
  left_inv v := by ext i; fin_cases i <;> simp [planePoint,planeSingle]
  right_inv p := by apply Prod.ext <;> simp [planePoint,planeSingle]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem torusPoint_cover (a b : ℝ) (ha : 0<a) (hb : 0<b) : IsCoveringMap (torusPoint a b) := by
  have Hf := (AddCircle.isCoveringMap_coe (2*a:ℝ))
  have Hg := (AddCircle.isCoveringMap_coe (2*b:ℝ))
  have H := ((product_cover Hf Hg).comp_homeomorph planePairEquiv.toContinuousLinearEquiv.toHomeomorph).homeomorph_comp
    (quotientTorus a b ha hb)
  convert H using 1
  funext v
  exact (quotientTorus_apply a b ha hb v).symm

theorem torusPoint_smooth (a b : ℝ) : ContMDiff (𝓘(ℝ,Plane)) I ∞ (torusPoint a b) := by
  have H1 : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Axis)) ∞ (fun v : Plane => circleParam 1 (Real.pi/a*v 0)) :=
    (circleParam_smooth 1).comp ((contDiff_const.mul (EuclideanSpace.proj 0 : Plane→L[ℝ] ℝ).contDiff).contMDiff)
  have H2 : ContMDiff (𝓘(ℝ,Plane)) (𝓘(ℝ,Axis)) ∞ (fun v : Plane => circleParam 1 (Real.pi/b*v 1)) :=
    (circleParam_smooth 1).comp ((contDiff_const.mul (EuclideanSpace.proj 1 : Plane→L[ℝ] ℝ).contDiff).contMDiff)
  rw [modelWithCornersSelf_prod]
  exact H1.prodMk H2

def torusChart (p : Torus) : OpenPartialHomeomorph Torus TorusModel :=
  (angleChart 1 p.1).prod (angleChart 1 p.2)

theorem torusChart_eq (p : Torus) : torusChart p=chartAt TorusModel p := rfl
theorem torusChart_source (p : Torus) : p∈(torusChart p).source := by rw [torusChart_eq]; exact mem_chart_source TorusModel p
theorem torusChart_mem (p : Torus) : torusChart p∈maximalAtlas I ∞ Torus := by rw [torusChart_eq]; exact chart_mem_maximalAtlas p

def ambient1 (p : Torus) : Plane := p.1.val
def ambient2 (p : Torus) : Plane := p.2.val

theorem ambient1_smooth : ContMDiff I (𝓘(ℝ,Plane)) ∞ ambient1 := by
  rw [modelWithCornersSelf_prod]
  exact (inclusion_smooth 1).comp contMDiff_fst

theorem ambient2_smooth : ContMDiff I (𝓘(ℝ,Plane)) ∞ ambient2 := by
  rw [modelWithCornersSelf_prod]
  exact (inclusion_smooth 1).comp contMDiff_snd

theorem ambient1_derivative (p : Torus) (v : TangentSpace I p) :
    mfderiv I (𝓘(ℝ,Plane)) ambient1 p v=v.1 0 • quarterTurn (p.1:Plane) := by
  unfold mfderiv
  rw [if_pos ((ambient1_smooth p).mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    Function.id_comp,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  have he : (ambient1 ∘ (extChartAt I p).symm) =ᶠ[𝓝 (extChartAt I p p)]
      (fun x : TorusModel => rotatedPoint 1 p.1 (x.1 0)) := Filter.Eventually.of_forall (fun _ => rfl)
  rw [he.fderiv_eq]
  let pr : TorusModel →L[ℝ] ℝ := (EuclideanSpace.proj (0:Fin 1)).comp (ContinuousLinearMap.fst ℝ Axis Axis)
  have H := (rotated_hasDeriv 1 p.1 (pr (extChartAt I p p))).hasFDerivAt.comp
      (extChartAt I p p) pr.hasFDerivAt
  change fderiv ℝ (rotatedPoint 1 p.1 ∘ pr) (extChartAt I p p) v=_
  rw [H.fderiv]
  have heq : rotatedPoint 1 p.1 (pr (extChartAt I p p))=(p.1:Plane) :=
    congrArg ambient1 ((torusChart p).left_inv (torusChart_source p))
  rw [heq]
  rfl

theorem ambient2_derivative (p : Torus) (v : TangentSpace I p) :
    mfderiv I (𝓘(ℝ,Plane)) ambient2 p v=v.2 0 • quarterTurn (p.2:Plane) := by
  unfold mfderiv
  rw [if_pos ((ambient2_smooth p).mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    Function.id_comp,modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  have he : (ambient2 ∘ (extChartAt I p).symm) =ᶠ[𝓝 (extChartAt I p p)]
      (fun x : TorusModel => rotatedPoint 1 p.2 (x.2 0)) := Filter.Eventually.of_forall (fun _ => rfl)
  rw [he.fderiv_eq]
  let pr : TorusModel →L[ℝ] ℝ := (EuclideanSpace.proj (0:Fin 1)).comp (ContinuousLinearMap.snd ℝ Axis Axis)
  have H := (rotated_hasDeriv 1 p.2 (pr (extChartAt I p p))).hasFDerivAt.comp
      (extChartAt I p p) pr.hasFDerivAt
  change fderiv ℝ (rotatedPoint 1 p.2 ∘ pr) (extChartAt I p p) v=_
  rw [H.fderiv]
  have heq : rotatedPoint 1 p.2 (pr (extChartAt I p p))=(p.2:Plane) :=
    congrArg ambient2 ((torusChart p).left_inv (torusChart_source p))
  rw [heq]
  rfl

/-- True rectangular-torus product metric, the actual two embedded
circle pullbacks scaled to periods 2a and 2b. -/
def torusInnerNative (a b : ℝ) (p : Torus) (u v : TangentSpace I p) : ℝ :=
  radiusScale a^2 * @inner ℝ Plane _ (mfderiv I (𝓘(ℝ,Plane)) ambient1 p u) (mfderiv I (𝓘(ℝ,Plane)) ambient1 p v) +
  radiusScale b^2 * @inner ℝ Plane _ (mfderiv I (𝓘(ℝ,Plane)) ambient2 p u) (mfderiv I (𝓘(ℝ,Plane)) ambient2 p v)

theorem torusInner_read (a b : ℝ) (p : Torus) (u v : TangentSpace I p) :
    torusInnerNative a b p u v=radiusScale a^2*(u.1 0*v.1 0)+radiusScale b^2*(u.2 0*v.2 0) := by
  rw [torusInnerNative,ambient1_derivative,ambient1_derivative,ambient2_derivative,ambient2_derivative]
  simp [real_inner_smul_left,real_inner_smul_right,quarterTurn_norm]
  ring

def torusInner (a b : ℝ) (p : Torus) (u v : Tangent TorusModel p) : ℝ :=
  torusInnerNative a b p (nativeTangentEquiv p u) (nativeTangentEquiv p v)

def torusSpeed (a b : ℝ) (γ : ℝ→Torus) (l r t : ℝ) : ℝ :=
  Real.sqrt (radiusScale a^2*‖derivWithin (ambient1 ∘ γ) (Icc l r) t‖^2+
    radiusScale b^2*‖derivWithin (ambient2 ∘ γ) (Icc l r) t‖^2)

theorem torusSpeed_actual (a b : ℝ) {γ : ℝ→Torus} {l r t : ℝ}
    (hlr : l<r) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc l r)) (ht : t∈Icc l r) :
    torusSpeed a b γ l r t = Real.sqrt (torusInnerNative a b (γ t)
      (mfderivWithin 𝓘(ℝ) I γ (Icc l r) t 1) (mfderivWithin 𝓘(ℝ) I γ (Icc l r) t 1)) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc l r) t := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc hlr t ht
  have h1 := mfderiv_comp_mfderivWithin t ((ambient1_smooth (γ t)).mdifferentiableAt (by simp))
    ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
  have h2 := mfderiv_comp_mfderivWithin t ((ambient2_smooth (γ t)).mdifferentiableAt (by simp))
    ((hγ t ht).mdifferentiableWithinAt one_ne_zero) hu
  rw [mfderivWithin_eq_fderivWithin] at h1 h2
  have H1 := congrArg (fun A : ℝ→L[ℝ] Plane => A 1) h1
  have H2 := congrArg (fun A : ℝ→L[ℝ] Plane => A 1) h2
  dsimp only at H1 H2
  rw [fderivWithin_derivWithin] at H1 H2
  change _=mfderiv I (𝓘(ℝ,Plane)) ambient1 (γ t) (mfderivWithin 𝓘(ℝ) I γ (Icc l r) t 1) at H1
  change _=mfderiv I (𝓘(ℝ,Plane)) ambient2 (γ t) (mfderivWithin 𝓘(ℝ) I γ (Icc l r) t 1) at H2
  rw [torusInnerNative,← H1,← H2,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rfl

def factor1 (p : Torus) : FlatCylinder := (0,p.1)
def factor2 (p : Torus) : FlatCylinder := (0,p.2)

theorem factor1_smooth : ContMDiff I (𝓘(ℝ,FlatCylinderCut.Model)) ∞ factor1 := by
  rw [modelWithCornersSelf_prod,modelWithCornersSelf_prod]
  exact contMDiff_const.prodMk contMDiff_fst

theorem factor2_smooth : ContMDiff I (𝓘(ℝ,FlatCylinderCut.Model)) ∞ factor2 := by
  rw [modelWithCornersSelf_prod,modelWithCornersSelf_prod]
  exact contMDiff_const.prodMk contMDiff_snd

theorem factor1_curve_c1 {γ : ℝ→Torus} {l r : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc l r)) :
    ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,FlatCylinderCut.Model)) 1 (factor1 ∘ γ) (Icc l r) :=
  (factor1_smooth.of_le (by simp)).comp_contMDiffOn hγ

theorem factor2_curve_c1 {γ : ℝ→Torus} {l r : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc l r)) :
    ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,FlatCylinderCut.Model)) 1 (factor2 ∘ γ) (Icc l r) :=
  (factor2_smooth.of_le (by simp)).comp_contMDiffOn hγ

def torusOrigin : Torus := (circleParam 1 0,circleParam 1 0)

theorem torusPoint_zero (a b : ℝ) : torusPoint a b 0=torusOrigin := by
  change (circleParam 1 (Real.pi/a*0),circleParam 1 (Real.pi/b*0))=_
  simp [torusOrigin]

def torusLift (γ : ℝ→Torus) (l r : ℝ) (θ φ : ℝ→ℝ) : Prop :=
  IsAngleLift (factor1 ∘ γ) l r θ ∧ IsAngleLift (factor2 ∘ γ) l r φ

theorem torusLift_exists {γ : ℝ→Torus} {l r : ℝ} (hlr : l<r)
    (hγ : ContinuousOn γ (Icc l r)) (h0 : γ l=torusOrigin) :
    ∃ θ φ : ℝ→ℝ, torusLift γ l r θ φ ∧ θ l=0 ∧ φ l=0 := by
  obtain ⟨θ,hθ,hθ0⟩ := angleLift_exists hlr (factor1_smooth.continuous.comp_continuousOn hγ)
    (x:=0) (by change normalized 1 (γ l).1=Circle.exp 0; rw [h0]; exact normalized_param 1 0)
  obtain ⟨φ,hφ,hφ0⟩ := angleLift_exists hlr (factor2_smooth.continuous.comp_continuousOn hγ)
    (x:=0) (by change normalized 1 (γ l).2=Circle.exp 0; rw [h0]; exact normalized_param 1 0)
  exact ⟨θ,φ,⟨hθ,hφ⟩,hθ0,hφ0⟩

theorem torusLift_restrict {γ : ℝ→Torus} {l r l' r' : ℝ} {θ φ : ℝ→ℝ}
    (H : torusLift γ l r θ φ) (hs : Icc l' r'⊆Icc l r) : torusLift γ l' r' θ φ :=
  ⟨H.1.restrict hs,H.2.restrict hs⟩

def physicalLift (a b : ℝ) (θ φ : ℝ→ℝ) (t : ℝ) : Plane :=
  planePoint (radiusScale a*θ t) (radiusScale b*φ t)

theorem physicalLift_c1 (a b : ℝ) {γ : ℝ→Torus} {l r : ℝ} {θ φ : ℝ→ℝ}
    (H : torusLift γ l r θ φ) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc l r)) :
    ContDiffOn ℝ 1 (physicalLift a b θ φ) (Icc l r) := by
  change ContDiffOn ℝ 1 (fun t => (radiusScale a*θ t) • planeSingle 0 1+
    (radiusScale b*φ t) • planeSingle 1 1) _
  exact ((contDiffOn_const.mul (lift_closed_c1 H.1 (factor1_curve_c1 hγ))).smul contDiffOn_const).add
    ((contDiffOn_const.mul (lift_closed_c1 H.2 (factor2_curve_c1 hγ))).smul contDiffOn_const)

theorem scaling_cancel (a : ℝ) (ha : 0<a) (x : ℝ) : Real.pi/a*(radiusScale a*x)=x := by
  unfold radiusScale
  field_simp [ha.ne',Real.pi_ne_zero]

set_option maxHeartbeats 600000 in
theorem physicalLift_projects (a b : ℝ) (ha : 0<a) (hb : 0<b) {γ : ℝ→Torus}
    {l r t : ℝ} {θ φ : ℝ→ℝ} (H : torusLift γ l r θ φ) (ht : t∈Icc l r) :
    torusPoint a b (physicalLift a b θ φ t)=γ t := by
  change (circleParam 1 (Real.pi/a * (planePoint (radiusScale a*θ t) (radiusScale b*φ t)) 0),
    circleParam 1 (Real.pi/b * (planePoint (radiusScale a*θ t) (radiusScale b*φ t)) 1))=_
  simp only [show planePoint (radiusScale a*θ t) (radiusScale b*φ t) 0=radiusScale a*θ t by simp [planePoint,planeSingle],
    show planePoint (radiusScale a*θ t) (radiusScale b*φ t) 1=radiusScale b*φ t by simp [planePoint,planeSingle],
    scaling_cancel a ha,scaling_cancel b hb]
  exact Prod.ext (lift_point H.1 ht) (lift_point H.2 ht)

theorem physicalLift_derivative (a b : ℝ) {γ : ℝ→Torus} {l r t : ℝ} {θ φ : ℝ→ℝ}
    (hlr : l<r) (H : torusLift γ l r θ φ) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc l r))
    (ht : t∈Icc l r) :
    derivWithin (physicalLift a b θ φ) (Icc l r) t=
      planePoint (radiusScale a*derivWithin θ (Icc l r) t) (radiusScale b*derivWithin φ (Icc l r) t) := by
  have Hθ : HasDerivWithinAt θ (derivWithin θ (Icc l r) t) (Icc l r) t :=
    ((lift_closed_c1 H.1 (factor1_curve_c1 hγ)).differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have Hφ : HasDerivWithinAt φ (derivWithin φ (Icc l r) t) (Icc l r) t :=
    ((lift_closed_c1 H.2 (factor2_curve_c1 hγ)).differentiableOn (by norm_num) t ht).hasDerivWithinAt
  exact (((Hθ.const_mul (radiusScale a)).smul_const (planeSingle 0 1)).add
    ((Hφ.const_mul (radiusScale b)).smul_const (planeSingle 1 1))).derivWithin (uniqueDiffOn_Icc hlr t ht)

theorem flatFactor_norm {δ : ℝ→FlatCylinder} {l r t : ℝ} {θ : ℝ→ℝ}
    (hlr : l<r) (hθ : IsAngleLift δ l r θ)
    (hδ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,FlatCylinderCut.Model)) 1 δ (Icc l r)) (ht : t∈Icc l r) :
    ‖derivWithin (ambientCircle ∘ δ) (Icc l r) t‖=|derivWithin θ (Icc l r) t| := by
  have Hθ : HasDerivWithinAt θ (derivWithin θ (Icc l r) t) (Icc l r) t :=
    ((lift_closed_c1 hθ hδ).differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have H := (circleParam_deriv (θ t)).scomp_hasDerivWithinAt t Hθ
  have H' : HasDerivWithinAt (ambientCircle ∘ δ)
      (derivWithin θ (Icc l r) t • quarterTurn (circleParam 1 (θ t):Plane)) (Icc l r) t :=
    H.congr_of_mem (fun u hu => congrArg Subtype.val (lift_point hθ hu).symm) ht
  rw [H'.derivWithin (uniqueDiffOn_Icc hlr t ht),norm_smul,quarterTurn_norm,Real.norm_eq_abs,mul_one]

/-- Actual speed equality with the physical Euclidean lift. -/
theorem torusSpeed_lift (a b : ℝ) {γ : ℝ→Torus} {l r t : ℝ} {θ φ : ℝ→ℝ}
    (hlr : l<r) (H : torusLift γ l r θ φ) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc l r))
    (ht : t∈Icc l r) :
    torusSpeed a b γ l r t=‖derivWithin (physicalLift a b θ φ) (Icc l r) t‖ := by
  have H1 := flatFactor_norm hlr H.1 (factor1_curve_c1 hγ) ht
  have H2 := flatFactor_norm hlr H.2 (factor2_curve_c1 hγ) ht
  change ‖derivWithin (ambient1 ∘ γ) (Icc l r) t‖=|derivWithin θ (Icc l r) t| at H1
  change ‖derivWithin (ambient2 ∘ γ) (Icc l r) t‖=|derivWithin φ (Icc l r) t| at H2
  rw [torusSpeed,H1,H2,sq_abs,sq_abs,physicalLift_derivative a b hlr H hγ ht,EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, planePoint,planeSingle,Real.norm_eq_abs,sq_abs,mul_pow]

inductive TorusPieces (γ : ℝ→Torus) : ℝ→ℝ→Type
  | nil (l : ℝ) : TorusPieces γ l l
  | cons {l m r : ℝ} (hlm : l<m) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc l m))
      (tail : TorusPieces γ m r) : TorusPieces γ l r

def torusPieceLength (a b : ℝ) (γ : ℝ→Torus) (l r : ℝ) :=
  ∫ t in Icc l r, torusSpeed a b γ l r t

def torusLength (a b : ℝ) {γ : ℝ→Torus} {l r : ℝ} : TorusPieces γ l r→ℝ
  | .nil _ => 0
  | .cons (l:=l) (m:=m) _ _ tail => torusPieceLength a b γ l m+torusLength a b tail

theorem torusPieces_order {γ : ℝ→Torus} {l r : ℝ} (P : TorusPieces γ l r) : l≤r := by
  induction P with
  | nil => exact le_rfl
  | cons hlm _ _ ih => exact hlm.le.trans ih

theorem torusPieces_continuous {γ : ℝ→Torus} {l r : ℝ} (P : TorusPieces γ l r) :
    ContinuousOn γ (Icc l r) := by
  induction P with
  | nil l => simp [Icc_self,continuousOn_singleton]
  | @cons l m r hlm hγ tail ih =>
    rw [← Icc_union_Icc_eq_Icc hlm.le (torusPieces_order tail)]
    exact hγ.continuousOn.union_of_isClosed ih isClosed_Icc isClosed_Icc

def physicalLiftLength (a b : ℝ) (θ φ : ℝ→ℝ) {γ : ℝ→Torus} {l r : ℝ} : TorusPieces γ l r→ℝ
  | .nil _ => 0
  | .cons (l:=l) (m:=m) _ _ tail =>
      (∫ t in Icc l m, ‖derivWithin (physicalLift a b θ φ) (Icc l m) t‖)+physicalLiftLength a b θ φ tail

theorem lift_length_eq (a b : ℝ) {γ : ℝ→Torus} {l r : ℝ} (P : TorusPieces γ l r) {θ φ : ℝ→ℝ}
    (H : torusLift γ l r θ φ) : torusLength a b P=physicalLiftLength a b θ φ P := by
  induction P with
  | nil => rfl
  | @cons l m r hlm hγ tail ih =>
    rw [torusLength,physicalLiftLength,ih (torusLift_restrict H (Icc_subset_Icc_left hlm.le)),torusPieceLength]
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    exact torusSpeed_lift a b hlm
      (torusLift_restrict H (Icc_subset_Icc_right (torusPieces_order tail))) hγ ht

theorem lift_piece_lower (a b : ℝ) {γ : ℝ→Torus} {l r : ℝ} {θ φ : ℝ→ℝ}
    (hlr : l<r) (H : torusLift γ l r θ φ) (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ (Icc l r)) :
    ‖physicalLift a b θ φ r-physicalLift a b θ φ l‖≤torusPieceLength a b γ l r := by
  rw [← integral_derivWithin_closed hlr (physicalLift_c1 a b H hγ)]
  refine (norm_integral_le_integral_norm _).trans ?_
  unfold torusPieceLength
  exact le_of_eq (setIntegral_congr_fun measurableSet_Icc
    (fun t ht => (torusSpeed_lift a b hlr H hγ ht).symm))

theorem lift_finite_lower (a b : ℝ) {γ : ℝ→Torus} {l r : ℝ} (P : TorusPieces γ l r)
    {θ φ : ℝ→ℝ} (H : torusLift γ l r θ φ) :
    ‖physicalLift a b θ φ r-physicalLift a b θ φ l‖≤torusLength a b P := by
  induction P with
  | nil => simp [torusLength]
  | @cons l m r hlm hγ tail ih =>
    have hx := lift_piece_lower a b hlm
      (torusLift_restrict H (Icc_subset_Icc_right (torusPieces_order tail))) hγ
    have hy := ih (torusLift_restrict H (Icc_subset_Icc_left hlm.le))
    let F := physicalLift a b θ φ
    change ‖F r-F l‖≤torusPieceLength a b γ l m+torusLength a b tail
    calc
      _ = ‖(F m-F l)+(F r-F m)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add hx hy

theorem period_equiv (a : ℝ) (ha : 0<a) (x y : ℝ) :
    Circle.exp (Real.pi/a*x)=Circle.exp (Real.pi/a*y) ↔
      ∃ k : ℤ, x=y+k*(2*a) := by
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    have H := congrArg (fun z : ℝ => a/Real.pi*z) hk
    field_simp [ha.ne',Real.pi_ne_zero] at H
    nlinarith [H]
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    rw [hk]
    field_simp [ha.ne']

theorem torusPoint_eq (a b : ℝ) (ha : 0<a) (hb : 0<b) (v w : Plane) :
    torusPoint a b v=torusPoint a b w ↔
      ∃ k j : ℤ, v 0=w 0+k*(2*a) ∧ v 1=w 1+j*(2*b) := by
  constructor
  · intro H
    have H1 := congrArg (fun p : Torus => normalized 1 p.1) H
    have H2 := congrArg (fun p : Torus => normalized 1 p.2) H
    change normalized 1 (circleParam 1 (Real.pi/a*v 0))=
      normalized 1 (circleParam 1 (Real.pi/a*w 0)) at H1
    change normalized 1 (circleParam 1 (Real.pi/b*v 1))=
      normalized 1 (circleParam 1 (Real.pi/b*w 1)) at H2
    rw [normalized_param,normalized_param,period_equiv a ha] at H1
    rw [normalized_param,normalized_param,period_equiv b hb] at H2
    rcases H1 with ⟨k,hk⟩
    rcases H2 with ⟨j,hj⟩
    exact ⟨k,j,hk,hj⟩
  · rintro ⟨k,j,hk,hj⟩
    apply Prod.ext
    · apply normalized_injective 1
      change normalized 1 (circleParam 1 (Real.pi/a*v 0))=
        normalized 1 (circleParam 1 (Real.pi/a*w 0))
      rw [normalized_param,normalized_param,period_equiv a ha]
      exact ⟨k,hk⟩
    · apply normalized_injective 1
      change normalized 1 (circleParam 1 (Real.pi/b*v 1))=
        normalized 1 (circleParam 1 (Real.pi/b*w 1))
      rw [normalized_param,normalized_param,period_equiv b hb]
      exact ⟨j,hj⟩

theorem torusPoint_not_injective (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    ¬ Function.Injective (torusPoint a b) := by
  intro H
  have He : torusPoint a b (planePoint (2*a) 0)=torusPoint a b 0 := by
    apply (torusPoint_eq a b ha hb _ _).mpr
    refine ⟨1,0,?_,?_⟩ <;> simp [planePoint,planeSingle]
  have Hz := congrArg (fun v : Plane => v 0) (H He)
  simp [planePoint,planeSingle] at Hz
  linarith

def corner (a b : ℝ) : Torus := torusPoint a b (planePoint a b)

theorem corner_ne_origin (a b : ℝ) (ha : 0<a) (hb : 0<b) : corner a b≠torusOrigin := by
  rw [← torusPoint_zero a b]
  intro H
  obtain ⟨k,_,hk,_⟩ := (torusPoint_eq a b ha hb _ _).mp H
  simp [planePoint,planeSingle] at hk
  by_cases hk₀ : k≤0
  · have Hk : (k:ℝ)≤0 := by exact_mod_cast hk₀
    nlinarith [mul_nonpos_of_nonpos_of_nonneg Hk ha.le]
  · have Hk : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
    nlinarith [mul_nonneg (sub_nonneg.mpr Hk) ha.le]

theorem physicalLift_start (a b : ℝ) {θ φ : ℝ→ℝ} {t : ℝ} (hθ : θ t=0) (hφ : φ t=0) :
    physicalLift a b θ φ t=0 := by
  rw [physicalLift,hθ,hφ,mul_zero,mul_zero]
  simp [planePoint]

theorem physicalLift_corner (a b : ℝ) (ha : 0<a) (hb : 0<b) {γ : ℝ→Torus}
    {l r : ℝ} {θ φ : ℝ→ℝ} (H : torusLift γ l r θ φ) (hlr : l≤r) (hr : γ r=corner a b) :
    ∃ k j : ℤ, physicalLift a b θ φ r=planePoint (a+k*(2*a)) (b+j*(2*b)) := by
  have He := physicalLift_projects a b ha hb H ⟨hlr,le_rfl⟩
  rw [hr,corner,torusPoint_eq a b ha hb] at He
  obtain ⟨k,j,h₁,h₂⟩ := He
  have h₁' : physicalLift a b θ φ r 0=a+k*(2*a) := by simpa [planePoint,planeSingle] using h₁
  have h₂' : physicalLift a b θ φ r 1=b+j*(2*b) := by simpa [planePoint,planeSingle] using h₂
  refine ⟨k,j,?_⟩
  ext i
  fin_cases i
  · change physicalLift a b θ φ r 0=planePoint _ _ 0
    simpa [planePoint,planeSingle] using h₁'
  · change physicalLift a b θ φ r 1=planePoint _ _ 1
    simpa [planePoint,planeSingle] using h₂'

theorem odd_abs_lower (a : ℝ) (ha : 0<a) (k : ℤ) : a≤|a+k*(2*a)| := by
  by_cases h : 0≤k
  · have hk : (0:ℝ)≤k := by exact_mod_cast h
    linarith [le_abs_self (a+(k:ℝ)*(2*a)),mul_nonneg hk ha.le]
  · have hk : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
    linarith [neg_le_abs (a+(k:ℝ)*(2*a)),mul_nonneg (show 0≤ -1-(k:ℝ) by linarith) ha.le]

theorem planePoint_norm_sq (x y : ℝ) : ‖planePoint x y‖^2=x^2+y^2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  simp [planePoint,planeSingle]

theorem planePoint_norm (x y : ℝ) : ‖planePoint x y‖=Real.sqrt (x^2+y^2) := by
  rw [← planePoint_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem corner_lift_lower (a b : ℝ) (ha : 0<a) (hb : 0<b) (k j : ℤ) :
    Real.sqrt (a^2+b^2)≤‖planePoint (a+k*(2*a)) (b+j*(2*b))‖ := by
  rw [planePoint_norm]
  apply Real.sqrt_le_sqrt
  have h₁ := odd_abs_lower a ha k
  have h₂ := odd_abs_lower b hb j
  have H₁ : a^2≤(a+k*(2*a))^2 := by
    have H := mul_nonneg (sub_nonneg.mpr h₁) (add_nonneg (abs_nonneg (a+k*(2*a))) ha.le)
    rw [← sq_abs (a+k*(2*a))]
    nlinarith
  have H₂ : b^2≤(b+j*(2*b))^2 := by
    have H := mul_nonneg (sub_nonneg.mpr h₂) (add_nonneg (abs_nonneg (b+j*(2*b))) hb.le)
    rw [← sq_abs (b+j*(2*b))]
    nlinarith
  linarith

theorem torus_competitor_lift (a b : ℝ) (ha : 0<a) (hb : 0<b)
    {γ : ℝ→Torus} {l r : ℝ} (P : TorusPieces γ l r) (h₀ : γ l=torusOrigin) (h₁ : γ r=corner a b) :
    ∃ (θ φ : ℝ→ℝ) (k j : ℤ), torusLift γ l r θ φ ∧ physicalLift a b θ φ l=0 ∧
      physicalLift a b θ φ r=planePoint (a+k*(2*a)) (b+j*(2*b)) ∧
      torusLength a b P=physicalLiftLength a b θ φ P ∧
      ‖planePoint (a+k*(2*a)) (b+j*(2*b))‖≤torusLength a b P := by
  have hlr : l<r := lt_of_le_of_ne (torusPieces_order P) (fun e => corner_ne_origin a b ha hb
    (h₁.symm.trans (e ▸ h₀)))
  obtain ⟨θ,φ,H,Hθ,Hφ⟩ := torusLift_exists hlr (torusPieces_continuous P) h₀
  have Hz := physicalLift_start a b Hθ Hφ
  obtain ⟨k,j,He⟩ := physicalLift_corner a b ha hb H hlr.le h₁
  refine ⟨θ,φ,k,j,H,Hz,He,lift_length_eq a b P H,?_⟩
  have Hlow := lift_finite_lower a b P H
  rwa [Hz,He,sub_zero] at Hlow

theorem torus_competitor_lower (a b : ℝ) (ha : 0<a) (hb : 0<b)
    {γ : ℝ→Torus} {l r : ℝ} (P : TorusPieces γ l r) (h₀ : γ l=torusOrigin) (h₁ : γ r=corner a b) :
    Real.sqrt (a^2+b^2)≤torusLength a b P := by
  obtain ⟨_,_,k,j,_,_,_,_,H⟩ := torus_competitor_lift a b ha hb P h₀ h₁
  exact (corner_lift_lower a b ha hb k j).trans H

def straightPath (a b : ℝ) (v : Plane) (t : ℝ) : Torus := torusPoint a b (t • v)

theorem straight_smooth (a b : ℝ) (v : Plane) : ContMDiff 𝓘(ℝ) I ∞ (straightPath a b v) :=
  (torusPoint_smooth a b).comp (contDiff_id.smul contDiff_const).contMDiff

theorem straight_start (a b : ℝ) (v : Plane) : straightPath a b v 0=torusOrigin := by rw [straightPath,zero_smul,torusPoint_zero]

theorem straight_end (a b : ℝ) (v : Plane) : straightPath a b v 1=torusPoint a b v := by rw [straightPath,one_smul]

theorem straight_lift (a b : ℝ) (v : Plane) (l r : ℝ) :
    torusLift (straightPath a b v) l r (fun t => Real.pi/a*(t*v 0)) (fun t => Real.pi/b*(t*v 1)) := by
  constructor
  · refine ⟨(continuous_const.mul (continuous_id.mul continuous_const)).continuousOn,?_⟩
    intro t _
    exact (normalized_param 1 _).symm
  · refine ⟨(continuous_const.mul (continuous_id.mul continuous_const)).continuousOn,?_⟩
    intro t _
    exact (normalized_param 1 _).symm

theorem straight_physicalLift (a b : ℝ) (ha : 0<a) (hb : 0<b) (v : Plane) :
    physicalLift a b (fun t => Real.pi/a*(t*v 0)) (fun t => Real.pi/b*(t*v 1))=(fun t => t • v) := by
  funext t
  have H₁ : radiusScale a*(Real.pi/a*(t*v 0))=t*v 0 := by unfold radiusScale; field_simp [ha.ne',Real.pi_ne_zero]
  have H₂ : radiusScale b*(Real.pi/b*(t*v 1))=t*v 1 := by unfold radiusScale; field_simp [hb.ne',Real.pi_ne_zero]
  rw [physicalLift,H₁,H₂]
  ext i
  fin_cases i
  · change planePoint (t*v 0) (t*v 1) 0=t*v 0
    simp [planePoint,planeSingle]
  · change planePoint (t*v 0) (t*v 1) 1=t*v 1
    simp [planePoint,planeSingle]

theorem straight_speed (a b : ℝ) (ha : 0<a) (hb : 0<b) (v : Plane) {l r t : ℝ}
    (hlr : l<r) (ht : t∈Icc l r) :
    torusSpeed a b (straightPath a b v) l r t=‖v‖ := by
  rw [torusSpeed_lift a b hlr (straight_lift a b v l r)
    ((straight_smooth a b v).of_le (by simp)).contMDiffOn ht,straight_physicalLift a b ha hb v]
  rw [((hasDerivAt_id' t).smul_const v).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hlr t ht)]
  simp

def straightPieces (a b : ℝ) (v : Plane) : TorusPieces (straightPath a b v) 0 1 :=
  .cons zero_lt_one ((straight_smooth a b v).of_le (by simp)).contMDiffOn (.nil 1)

theorem straight_length (a b : ℝ) (ha : 0<a) (hb : 0<b) (v : Plane) :
    torusLength a b (straightPieces a b v)=‖v‖ := by
  change torusPieceLength a b (straightPath a b v) 0 1+0=_
  rw [add_zero,torusPieceLength]
  calc
    _ = ∫ t in Icc (0:ℝ) 1, ‖v‖ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact straight_speed a b ha hb v zero_lt_one ht
    _ = _ := by simp

def torusLengthSet (a b : ℝ) (p q : Torus) : Set ℝ :=
  {x | ∃ (γ : ℝ→Torus) (l r : ℝ) (P : TorusPieces γ l r),
    γ l=p ∧ γ r=q ∧ torusLength a b P=x}

def torusDistance (a b : ℝ) (p q : Torus) := sInf (torusLengthSet a b p q)

theorem torus_corner_distance (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    torusDistance a b torusOrigin (corner a b)=Real.sqrt (a^2+b^2) := by
  let S := torusLengthSet a b torusOrigin (corner a b)
  have hlower : ∀ x∈S, Real.sqrt (a^2+b^2)≤x := by
    rintro x ⟨γ,l,r,P,h₀,h₁,rfl⟩
    exact torus_competitor_lower a b ha hb P h₀ h₁
  have hmem : Real.sqrt (a^2+b^2)∈S :=
    ⟨straightPath a b (planePoint a b),0,1,straightPieces a b (planePoint a b),
      straight_start _ _ _,straight_end _ _ _,(straight_length a b ha hb _).trans (planePoint_norm a b)⟩
  change sInf S=_
  exact le_antisymm (csInf_le ⟨_,hlower⟩ hmem) (le_csInf ⟨_,hmem⟩ hlower)

theorem scale_cancel_right (a : ℝ) (ha : 0<a) (x : ℝ) : radiusScale a*(Real.pi/a*x)=x := by
  unfold radiusScale
  field_simp [ha.ne',Real.pi_ne_zero]

def scaledEquiv (a b : ℝ) (ha : 0<a) (hb : 0<b) : Plane ≃ₗ[ℝ] TorusModel where
  toFun v := (axisPoint (Real.pi/a*v 0),axisPoint (Real.pi/b*v 1))
  invFun u := planePoint (radiusScale a*(u.1 0)) (radiusScale b*(u.2 0))
  left_inv v := by
    change planePoint (radiusScale a*(axisPoint (Real.pi/a*v 0) 0))
      (radiusScale b*(axisPoint (Real.pi/b*v 1) 0))=v
    rw [axisPoint_read,axisPoint_read,scale_cancel_right a ha,scale_cancel_right b hb]
    exact planePairEquiv.left_inv v
  right_inv u := by
    apply Prod.ext
    · change axisPoint (Real.pi/a*planePoint (radiusScale a*(u.1 0)) (radiusScale b*(u.2 0)) 0)=u.1
      rw [show planePoint (radiusScale a*(u.1 0)) (radiusScale b*(u.2 0)) 0=radiusScale a*(u.1 0) by simp [planePoint,planeSingle]]
      rw [scaling_cancel a ha,axisPoint_eta]
    · change axisPoint (Real.pi/b*planePoint (radiusScale a*(u.1 0)) (radiusScale b*(u.2 0)) 1)=u.2
      rw [show planePoint (radiusScale a*(u.1 0)) (radiusScale b*(u.2 0)) 1=radiusScale b*(u.2 0) by simp [planePoint,planeSingle]]
      rw [scaling_cancel b hb,axisPoint_eta]
  map_add' v w := by
    apply Prod.ext
    · change axisPoint (Real.pi/a*(v 0+w 0))=axisPoint (Real.pi/a*v 0)+axisPoint (Real.pi/a*w 0)
      rw [mul_add,axisPoint,axisPoint,axisPoint,add_smul]
    · change axisPoint (Real.pi/b*(v 1+w 1))=axisPoint (Real.pi/b*v 1)+axisPoint (Real.pi/b*w 1)
      rw [mul_add,axisPoint,axisPoint,axisPoint,add_smul]
  map_smul' c v := by
    apply Prod.ext
    · change axisPoint (Real.pi/a*(c*v 0))=c • axisPoint (Real.pi/a*v 0)
      simp [axisPoint,mul_smul,mul_left_comm]
    · change axisPoint (Real.pi/b*(c*v 1))=c • axisPoint (Real.pi/b*v 1)
      simp [axisPoint,mul_smul,mul_left_comm]

theorem torusPoint_chart_formula (a b : ℝ) (ha : 0<a) (hb : 0<b) (v x : Plane)
    (h₁ : |Real.pi/a*x 0-Real.pi/a*v 0|<Real.pi/2)
    (h₂ : |Real.pi/b*x 1-Real.pi/b*v 1|<Real.pi/2) :
    torusChart (torusPoint a b v) (torusPoint a b x)=scaledEquiv a b ha hb (x-v) := by
  apply Prod.ext
  · change angleForward 1 (circleParam 1 (Real.pi/a*v 0)) (circleParam 1 (Real.pi/a*x 0))=
      axisPoint (Real.pi/a*(x 0-v 0))
    rw [circleParam_local_coordinate _ _ h₁,mul_sub]
  · change angleForward 1 (circleParam 1 (Real.pi/b*v 1)) (circleParam 1 (Real.pi/b*x 1))=
      axisPoint (Real.pi/b*(x 1-v 1))
    rw [circleParam_local_coordinate _ _ h₂,mul_sub]

theorem torusPoint_chart_eventual (a b : ℝ) (ha : 0<a) (hb : 0<b) (v : Plane) :
    (torusChart (torusPoint a b v) ∘ torusPoint a b)=ᶠ[𝓝 v] fun x => scaledEquiv a b ha hb (x-v) := by
  have H₁ : ContinuousAt (fun x : Plane => |Real.pi/a*x 0-Real.pi/a*v 0|) v := by fun_prop
  have H₂ : ContinuousAt (fun x : Plane => |Real.pi/b*x 1-Real.pi/b*v 1|) v := by fun_prop
  have he₁ : ∀ᶠ x in 𝓝 v, |Real.pi/a*x 0-Real.pi/a*v 0|<Real.pi/2 := by
    change (fun x : Plane => |Real.pi/a*x 0-Real.pi/a*v 0|) ⁻¹' Iio (Real.pi/2)∈𝓝 v
    exact H₁.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simp [Real.pi_pos]))
  have he₂ : ∀ᶠ x in 𝓝 v, |Real.pi/b*x 1-Real.pi/b*v 1|<Real.pi/2 := by
    change (fun x : Plane => |Real.pi/b*x 1-Real.pi/b*v 1|) ⁻¹' Iio (Real.pi/2)∈𝓝 v
    exact H₂.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [he₁,he₂] with x h₁ h₂
  exact torusPoint_chart_formula a b ha hb v x h₁ h₂

/-- Exact differential of the actual covering, at every genuine point. -/
theorem torusPoint_derivative (a b : ℝ) (ha : 0<a) (hb : 0<b) (v : Plane) :
    mfderiv (𝓘(ℝ,Plane)) I (torusPoint a b) v=
      (scaledEquiv a b ha hb).toContinuousLinearEquiv.toContinuousLinearMap := by
  unfold mfderiv
  rw [if_pos ((torusPoint_smooth a b v).mdifferentiableAt (by simp))]
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,PartialEquiv.refl_coe,
    modelWithCornersSelf_coe,Set.range_id,fderivWithin_univ]
  change fderiv ℝ (torusChart (torusPoint a b v) ∘ torusPoint a b) v=_
  rw [(torusPoint_chart_eventual a b ha hb v).fderiv_eq]
  have HD : HasFDerivAt (fun x : Plane => scaledEquiv a b ha hb (x-v))
      (scaledEquiv a b ha hb).toContinuousLinearEquiv.toContinuousLinearMap v :=
    (scaledEquiv a b ha hb).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp v
      ((ContinuousLinearMap.id ℝ Plane).hasFDerivAt.sub_const v)
  exact HD.fderiv

theorem torusPoint_metric (a b : ℝ) (ha : 0<a) (hb : 0<b) (p u v : Plane) :
    torusInnerNative a b (torusPoint a b p)
      (mfderiv (𝓘(ℝ,Plane)) I (torusPoint a b) p u)
      (mfderiv (𝓘(ℝ,Plane)) I (torusPoint a b) p v)=inner ℝ u v := by
  rw [torusInner_read,torusPoint_derivative a b ha hb]
  change radiusScale a^2 * (axisPoint (Real.pi/a*u 0) 0 * axisPoint (Real.pi/a*v 0) 0) +
    radiusScale b^2 * (axisPoint (Real.pi/b*u 1) 0 * axisPoint (Real.pi/b*v 1) 0)=_
  rw [axisPoint_read,axisPoint_read,axisPoint_read,axisPoint_read,PiLp.inner_apply,Fin.sum_univ_two]
  change _=v 0*u 0+v 1*u 1
  unfold radiusScale
  field_simp [ha.ne',hb.ne',Real.pi_ne_zero]

def physicalChart (a b : ℝ) (p q : Torus) : Plane :=
  planePoint (radiusScale a*((torusChart p q).1 0)) (radiusScale b*((torusChart p q).2 0))

theorem physicalChart_smooth (a b : ℝ) (ha : 0<a) (hb : 0<b) (p : Torus) :
    ContMDiffOn I (𝓘(ℝ,Plane)) ∞ (physicalChart a b p) (torusChart p).source :=
  (scaledEquiv a b ha hb).symm.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
    (contMDiffOn_of_mem_maximalAtlas (torusChart_mem p))

theorem physicalChart_formula (a b : ℝ) (ha : 0<a) (hb : 0<b) (v x : Plane)
    (h₁ : |Real.pi/a*x 0-Real.pi/a*v 0|<Real.pi/2)
    (h₂ : |Real.pi/b*x 1-Real.pi/b*v 1|<Real.pi/2) :
    physicalChart a b (torusPoint a b v) (torusPoint a b x)=x-v := by
  change (scaledEquiv a b ha hb).symm (torusChart (torusPoint a b v) (torusPoint a b x))=_
  rw [torusPoint_chart_formula a b ha hb v x h₁ h₂,LinearEquiv.symm_apply_apply]

theorem physicalChart_eventual (a b : ℝ) (ha : 0<a) (hb : 0<b) (v : Plane) :
    (physicalChart a b (torusPoint a b v) ∘ torusPoint a b)=ᶠ[𝓝 v] fun x => x-v := by
  filter_upwards [torusPoint_chart_eventual a b ha hb v] with x hx
  change (scaledEquiv a b ha hb).symm ((torusChart (torusPoint a b v) ∘ torusPoint a b) x)=_
  rw [hx,LinearEquiv.symm_apply_apply]

theorem torusPoint_chart_source (a b : ℝ) {v x : Plane}
    (h₁ : |Real.pi/a*x 0-Real.pi/a*v 0|<Real.pi/2)
    (h₂ : |Real.pi/b*x 1-Real.pi/b*v 1|<Real.pi/2) :
    torusPoint a b x∈(torusChart (torusPoint a b v)).source := by
  have H (α β : ℝ) (h : |β-α|<Real.pi/2) :
      circleParam 1 β∈(angleChart 1 (circleParam 1 α)).source := by
    have Hinv : angleInverse 1 (circleParam 1 α) (axisPoint (β-α))=circleParam 1 β := by
      apply normalized_injective 1
      rw [normalized_rotate,normalized_param,normalized_param,← Circle.exp_add]
      congr 1
      ring
    have ht : axisPoint (β-α)∈angularTarget := by simpa [angularTarget] using abs_lt.mp h
    have he := (angleChart 1 (circleParam 1 α)).map_target ht
    change angleInverse 1 (circleParam 1 α) (axisPoint (β-α))∈_ at he
    rwa [Hinv] at he
  exact ⟨H _ _ h₁,H _ _ h₂⟩

theorem torusPoint_chart_inverse (a b : ℝ) (ha : 0<a) (hb : 0<b) (v : Plane) (p : Torus)
    (hp : p∈(torusChart (torusPoint a b v)).source) :
    torusPoint a b (v+physicalChart a b (torusPoint a b v) p)=p := by
  apply Prod.ext
  · apply normalized_injective 1
    change normalized 1 (circleParam 1 (Real.pi/a*(v 0+physicalChart a b (torusPoint a b v) p 0)))=_
    rw [normalized_param,mul_add]
    have he : physicalChart a b (torusPoint a b v) p 0 =
        radiusScale a*((torusChart (torusPoint a b v) p).1 0) := by simp [physicalChart,planePoint,planeSingle]
    rw [he,scaling_cancel a ha,Circle.exp_add,← normalized_param 1 (Real.pi/a*v 0),← normalized_rotate]
    have H := (torusChart (torusPoint a b v)).left_inv hp
    change (angleInverse 1 (circleParam 1 (Real.pi/a*v 0)) (angleForward 1 (circleParam 1 (Real.pi/a*v 0)) p.1),
      angleInverse 1 (circleParam 1 (Real.pi/b*v 1)) (angleForward 1 (circleParam 1 (Real.pi/b*v 1)) p.2))=p at H
    change normalized 1 (angleInverse 1 (circleParam 1 (Real.pi/a*v 0))
      (axisPoint ((torusChart (torusPoint a b v) p).1 0)))=_
    rw [axisPoint_eta]
    exact congrArg (fun q : Torus => normalized 1 q.1) H
  · apply normalized_injective 1
    change normalized 1 (circleParam 1 (Real.pi/b*(v 1+physicalChart a b (torusPoint a b v) p 1)))=_
    rw [normalized_param,mul_add]
    have he : physicalChart a b (torusPoint a b v) p 1 =
        radiusScale b*((torusChart (torusPoint a b v) p).2 0) := by simp [physicalChart,planePoint,planeSingle]
    rw [he,scaling_cancel b hb,Circle.exp_add,← normalized_param 1 (Real.pi/b*v 1),← normalized_rotate]
    have H := (torusChart (torusPoint a b v)).left_inv hp
    change normalized 1 (angleInverse 1 (circleParam 1 (Real.pi/b*v 1))
      (axisPoint ((torusChart (torusPoint a b v) p).2 0)))=_
    rw [axisPoint_eta]
    exact congrArg (fun q : Torus => normalized 1 q.2) H

theorem torusPoint_surjective (a b : ℝ) (ha : 0<a) (hb : 0<b) : Function.Surjective (torusPoint a b) := by
  intro q
  refine ⟨planePoint (radiusScale a*(Complex.arg (normalized 1 q.1 : ℂ)))
    (radiusScale b*(Complex.arg (normalized 1 q.2 : ℂ))),?_⟩
  apply Prod.ext
  · apply normalized_injective 1
    change normalized 1 (circleParam 1 (Real.pi/a*planePoint _ _ 0))=_
    rw [normalized_param,show planePoint (radiusScale a*(Complex.arg (normalized 1 q.1 : ℂ)))
      (radiusScale b*(Complex.arg (normalized 1 q.2 : ℂ))) 0=radiusScale a*(Complex.arg (normalized 1 q.1 : ℂ)) by simp [planePoint,planeSingle],
      scaling_cancel a ha,Circle.exp_arg]
  · apply normalized_injective 1
    change normalized 1 (circleParam 1 (Real.pi/b*planePoint _ _ 1))=_
    rw [normalized_param,show planePoint (radiusScale a*(Complex.arg (normalized 1 q.1 : ℂ)))
      (radiusScale b*(Complex.arg (normalized 1 q.2 : ℂ))) 1=radiusScale b*(Complex.arg (normalized 1 q.2 : ℂ)) by simp [planePoint,planeSingle],
      scaling_cancel b hb,Circle.exp_arg]

open MathLibrary.DifferentialGeometry.FlatJacobi
open MathLibrary.DifferentialGeometry.GeodesicCoordinate
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.CoordinateConnection

/-- The Cartesian lifted coordinates are actual charts with the actual
Euclidean metric by torusPoint_metric and the two inverse identities.
Their true Levi-Civita coefficients are the zero flat coefficients.
This lemma verifies the source geodesic equation in those coordinates. -/
theorem flat_geodesic_cartesian_iff {J : Opens ℝ} (γ : C2Curve (flatDomain 2) J) :
    IsGeodesic (flatMetric 2) γ ↔ ∀ t∈J, ∀ k : Fin 2,
      deriv (deriv (fun s => γ.x s k)) t=0 := by
  have he (t : ℝ) (ht : t∈J) (k : Fin 2) :
      (fun u => deriv γ.x u k)=ᶠ[𝓝 t] deriv (fun s => γ.x s k) := by
    filter_upwards [J.isOpen.mem_nhds ht] with u hu
    have H := (EuclideanSpace.proj k : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u
      (curve_hasDeriv γ.toC1Curve ⟨u,hu⟩)
    exact H.deriv.symm
  rw [geodesic_equation]
  constructor
  · intro H t ht k
    have hh := H ⟨t,ht⟩ k
    simpa [flat_christoffel,(he t ht k).deriv_eq] using hh
  · intro H t k
    simpa [flat_christoffel,(he t t.property k).deriv_eq] using H t t.property k

/-- Actual local flat geodesic equation, not a condition on an assumed
global lift. Each centered physicalChart is a genuine coordinate chart
with the pulled-back metric Euclidean, proved above. The scalar equation
is precisely flat_geodesic_cartesian_iff. -/
def TorusGeodesicOn (a b : ℝ) (γ : ℝ→Torus) (l r : ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ) I 2 γ (Icc l r) ∧
    ∀ t∈Ioo l r, ∀ k : Fin 2, deriv (deriv (fun u => physicalChart a b (γ t) (γ u) k)) t=0

theorem lift_closed_c2 {δ : ℝ→FlatCylinder} {l r : ℝ} {θ : ℝ→ℝ}
    (hθ : IsAngleLift δ l r θ)
    (hδ : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,FlatCylinderCut.Model)) 2 δ (Icc l r)) :
    ContDiffOn ℝ 2 θ (Icc l r) := by
  intro t ht
  obtain ⟨k,hk⟩ := lift_branch_locally hθ hδ.continuousOn ht
  let p := δ t
  have hp := cylinder_chart_source p
  have H := ((localAngle_smooth p).contMDiffAt ((cylinderChart p).open_source.mem_nhds hp)).of_le
    (show (2:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)
  have H' : ContDiffWithinAt ℝ 2 (localAngle p ∘ δ) (Icc l r) t :=
    (H.comp_contMDiffWithinAt t (hδ t ht)).contDiffWithinAt
  exact (H'.add contDiffWithinAt_const).congr_of_eventuallyEq_of_mem hk ht

theorem physicalLift_c2 (a b : ℝ) {γ : ℝ→Torus} {l r : ℝ} {θ φ : ℝ→ℝ}
    (H : torusLift γ l r θ φ) (hγ : ContMDiffOn 𝓘(ℝ) I 2 γ (Icc l r)) :
    ContDiffOn ℝ 2 (physicalLift a b θ φ) (Icc l r) := by
  have F1 := (factor1_smooth.of_le (show (2:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)).comp_contMDiffOn hγ
  have F2 := (factor2_smooth.of_le (show (2:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)).comp_contMDiffOn hγ
  change ContDiffOn ℝ 2 (fun t => (radiusScale a*θ t) • planeSingle 0 1+
    (radiusScale b*φ t) • planeSingle 1 1) _
  exact ((contDiffOn_const.mul (lift_closed_c2 H.1 F1)).smul contDiffOn_const).add
    ((contDiffOn_const.mul (lift_closed_c2 H.2 F2)).smul contDiffOn_const)

/-- A true lifted physical coordinate and the true local chart coordinate
differ near each interior time by a real constant, since the real angle
branches differ by a locally fixed winding number. -/
theorem physicalLift_coord_local (a b : ℝ) {γ : ℝ→Torus} {l r t : ℝ} {θ φ : ℝ→ℝ}
    (H : torusLift γ l r θ φ) (hγ : ContinuousOn γ (Icc l r)) (ht : t∈Ioo l r) (i : Fin 2) :
    ∃ c : ℝ, (fun u => physicalLift a b θ φ u i)=ᶠ[𝓝 t]
      (fun u => physicalChart a b (γ t) (γ u) i+c) := by
  have hs : Icc l r∈𝓝 t := Icc_mem_nhds ht.1 ht.2
  have h₁ := lift_branch_locally H.1 (factor1_smooth.continuous.comp_continuousOn hγ) (Ioo_subset_Icc_self ht)
  have h₂ := lift_branch_locally H.2 (factor2_smooth.continuous.comp_continuousOn hγ) (Ioo_subset_Icc_self ht)
  obtain ⟨m,hm⟩ := h₁
  obtain ⟨n,hn⟩ := h₂
  rw [nhdsWithin_eq_nhds.mpr hs] at hm hn
  fin_cases i
  · refine ⟨radiusScale a*(Complex.arg (normalized 1 (γ t).1 : ℂ)+m*(2*Real.pi)),?_⟩
    filter_upwards [hm] with u hu
    change θ u=Complex.arg (normalized 1 (γ t).1 : ℂ)+angleForward 1 (γ t).1 (γ u).1 0+m*(2*Real.pi) at hu
    change planePoint (radiusScale a*θ u) (radiusScale b*φ u) 0=
      planePoint (radiusScale a*(angleForward 1 (γ t).1 (γ u).1 0))
        (radiusScale b*(angleForward 1 (γ t).2 (γ u).2 0)) 0+_
    rw [show planePoint (radiusScale a*θ u) (radiusScale b*φ u) 0=radiusScale a*θ u by simp [planePoint,planeSingle]]
    rw [show planePoint (radiusScale a*(angleForward 1 (γ t).1 (γ u).1 0))
        (radiusScale b*(angleForward 1 (γ t).2 (γ u).2 0)) 0=radiusScale a*(angleForward 1 (γ t).1 (γ u).1 0) by simp [planePoint,planeSingle]]
    rw [hu]
    ring
  · refine ⟨radiusScale b*(Complex.arg (normalized 1 (γ t).2 : ℂ)+n*(2*Real.pi)),?_⟩
    filter_upwards [hn] with u hu
    change φ u=Complex.arg (normalized 1 (γ t).2 : ℂ)+angleForward 1 (γ t).2 (γ u).2 0+n*(2*Real.pi) at hu
    change planePoint (radiusScale a*θ u) (radiusScale b*φ u) 1=
      planePoint (radiusScale a*(angleForward 1 (γ t).1 (γ u).1 0))
        (radiusScale b*(angleForward 1 (γ t).2 (γ u).2 0)) 1+_
    rw [show planePoint (radiusScale a*θ u) (radiusScale b*φ u) 1=radiusScale b*φ u by simp [planePoint,planeSingle]]
    rw [show planePoint (radiusScale a*(angleForward 1 (γ t).1 (γ u).1 0))
        (radiusScale b*(angleForward 1 (γ t).2 (γ u).2 0)) 1=radiusScale b*(angleForward 1 (γ t).2 (γ u).2 0) by simp [planePoint,planeSingle]]
    rw [hu]
    ring

theorem physicalLift_geodesic_second (a b : ℝ) {γ : ℝ→Torus} {l r t : ℝ} {θ φ : ℝ→ℝ}
    (H : torusLift γ l r θ φ) (hγ : TorusGeodesicOn a b γ l r) (ht : t∈Ioo l r) (k : Fin 2) :
    deriv (deriv (fun u => physicalLift a b θ φ u k)) t=0 := by
  obtain ⟨c,hc⟩ := physicalLift_coord_local a b H hγ.1.continuousOn ht k
  rw [hc.deriv.deriv_eq,deriv_add_const']
  exact hγ.2 t ht k

theorem scalar_affine_on_unit {f : ℝ→ℝ} (hf : ContDiffOn ℝ 2 f (Icc 0 1))
    (hD : ∀ t∈Ioo (0:ℝ) 1, deriv (deriv f) t=0)
    (t : ℝ) (ht : t∈Icc 0 1) :
    f t=f 0+t*(f 1-f 0) := by
  let g := fun u => f u-(f 0+u*(f 1-f 0))
  have hg : ContDiffOn ℝ 2 g (Icc 0 1) := hf.sub
    ((contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn)
  have hDg : ∀ u∈Ioo (0:ℝ) 1, deriv (deriv g) u=0 := by
    intro u hu
    have H (x : ℝ) : HasDerivAt (fun w => f 0+w*(f 1-f 0)) (f 1-f 0) x := by
      convert (hasDerivAt_const x (f 0)).add ((hasDerivAt_id' x).mul_const (f 1-f 0)) using 1
      ring
    have he : deriv g=ᶠ[𝓝 u] fun x => deriv f x-(f 1-f 0) := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
      have hd : DifferentiableAt ℝ f x :=
        ((hf.mono Ioo_subset_Icc_self).contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by simp)
      exact (hd.hasDerivAt.sub (H x)).deriv
    rw [he.deriv_eq,show (fun x => deriv f x-(f 1-f 0))=(fun x => deriv f x+(-(f 1-f 0))) from funext (fun x=>sub_eq_add_neg _ _),deriv_add_const,hD u hu]
  have hz := scalar_zero_endpoints_of_second_zero zero_lt_one hg hDg
    (by simp [g]) (by simp [g]) t ht
  exact sub_eq_zero.mp hz

/-- The actual lift of every true geodesic on [0,1] starting at source
origin is a Euclidean straight line. No global exponential bijection is
assumed. -/
theorem geodesic_lift_affine (a b : ℝ) {γ : ℝ→Torus} {θ φ : ℝ→ℝ}
    (H : torusLift γ 0 1 θ φ) (hγ : TorusGeodesicOn a b γ 0 1)
    (Hθ : θ 0=0) (Hφ : φ 0=0) :
    EqOn (physicalLift a b θ φ) (fun t => t • physicalLift a b θ φ 1) (Icc 0 1) := by
  intro t ht
  have HC := physicalLift_c2 a b H hγ.1
  have hz := physicalLift_start a b Hθ Hφ
  ext i
  have hi : ContDiffOn ℝ 2 (fun u => physicalLift a b θ φ u i) (Icc 0 1) :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp_contDiffOn HC
  have hh := scalar_affine_on_unit hi (fun u hu => physicalLift_geodesic_second a b H hγ hu i) t ht
  rw [hz] at hh
  change physicalLift a b θ φ t i=t*physicalLift a b θ φ 1 i
  simpa using hh

theorem straight_geodesic (a b : ℝ) (ha : 0<a) (hb : 0<b) (v : Plane) :
    TorusGeodesicOn a b (straightPath a b v) 0 1 := by
  refine ⟨((straight_smooth a b v).of_le (show (2:WithTop ℕ∞)≤∞ from WithTop.coe_le_coe.mpr le_top)).contMDiffOn,?_⟩
  intro t _ k
  have He : (fun u : ℝ => physicalChart a b (straightPath a b v t) (straightPath a b v u) k)=ᶠ[𝓝 t]
      (fun u => (u-t)*v k) := by
    have hcv : ContinuousAt (fun u : ℝ => u • v) t := (continuous_id.smul continuous_const).continuousAt
    have He := hcv.eventually (physicalChart_eventual a b ha hb (t • v))
    filter_upwards [He] with u hu
    have hh := congrArg (fun p : Plane => p k) hu
    change physicalChart a b (straightPath a b v t) (straightPath a b v u) k=(u-t)*v k
    change physicalChart a b (straightPath a b v t) (straightPath a b v u) k=(u • v-t • v) k at hh
    rw [hh]
    change u*v k-t*v k=_
    ring
  rw [He.deriv.deriv_eq]
  have Hd : deriv (fun u : ℝ => (u-t)*v k)=(fun _ => v k) := by
    funext u
    have H := ((hasDerivAt_id' u).sub_const t).mul_const (v k)
    simp [H.deriv]
  rw [Hd]
  simp

theorem geodesic_is_straight (a b : ℝ) (ha : 0<a) (hb : 0<b) {γ : ℝ→Torus}
    (hγ : TorusGeodesicOn a b γ 0 1) (h₀ : γ 0=torusOrigin) :
    ∃ v : Plane, EqOn γ (straightPath a b v) (Icc 0 1) ∧
      torusLength a b (.cons zero_lt_one (hγ.1.of_le (by norm_num)) (.nil 1))=‖v‖ := by
  obtain ⟨θ,φ,H,Hθ,Hφ⟩ := torusLift_exists zero_lt_one hγ.1.continuousOn h₀
  let v := physicalLift a b θ φ 1
  have He := geodesic_lift_affine a b H hγ Hθ Hφ
  refine ⟨v,?_,?_⟩
  · intro t ht
    rw [← physicalLift_projects a b ha hb H ht,He ht]
    rfl
  · change torusPieceLength a b γ 0 1+0=_
    rw [add_zero,torusPieceLength]
    calc
      _ = ∫ t in Icc (0:ℝ) 1, ‖v‖ := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro t ht
        rw [torusSpeed_lift a b zero_lt_one H (hγ.1.of_le (by norm_num)) ht,
          derivWithin_congr He (He ht),((hasDerivAt_id' t).smul_const v).hasDerivWithinAt.derivWithin
            (uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num) t ht)]
        simp
      _ = _ := by simp

theorem origin_initial_derivative (a b : ℝ) (ha : 0<a) (hb : 0<b) (v : Plane) :
    mfderivWithin 𝓘(ℝ) I (straightPath a b v) (Icc 0 1) 0 1=scaledEquiv a b ha hb v := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0:ℝ) 1) 0 := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact uniqueDiffOn_Icc (show (0:ℝ)<1 by norm_num) 0 ⟨le_rfl,zero_le_one⟩
  rw [mfderivWithin_eq_mfderiv hu ((straight_smooth a b v 0).mdifferentiableAt (by simp))]
  change mfderiv 𝓘(ℝ) I (torusPoint a b ∘ fun t : ℝ => t • v) 0 1=_
  have hD : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  have H := mfderiv_comp (x:=(0:ℝ))
    ((torusPoint_smooth a b ((0:ℝ) • v)).mdifferentiableAt (by simp))
    hD.differentiableAt.mdifferentiableAt
  rw [H,torusPoint_derivative a b ha hb,mfderiv_eq_fderiv]
  have he : fderiv ℝ (fun t : ℝ => t • v) 0 1=v :=
    (congrArg (fun A : ℝ →L[ℝ] Plane => A 1) hD.hasFDerivAt.fderiv).trans (by simp)
  change scaledEquiv a b ha hb (fderiv ℝ (fun t : ℝ => t • v) 0 1)=_
  rw [he]

/-- Physical Cartesian coordinates identify the genuine initial tangent
space at the source base point, via the actual differentiated cover. -/
def originVelocityEquiv (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Plane ≃ₗ[ℝ] Tangent TorusModel torusOrigin :=
  (scaledEquiv a b ha hb).trans (nativeTangentEquiv torusOrigin).symm

def initialTangent (γ : ℝ→Torus) : Tangent TorusModel torusOrigin :=
  (nativeTangentEquiv torusOrigin).symm
    (mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) 0 1)

theorem originVelocity_actual (a b : ℝ) (ha : 0<a) (hb : 0<b) (v : Plane) :
    initialTangent (straightPath a b v)=originVelocityEquiv a b ha hb v := by
  unfold initialTangent originVelocityEquiv
  rw [origin_initial_derivative a b ha hb v]
  rfl

theorem actual_geodesic_unique_initial (a b : ℝ) (ha : 0<a) (hb : 0<b) {γ : ℝ→Torus} {v : Plane}
    (H : TorusGeodesicOn a b γ 0 1) (h₀ : γ 0=torusOrigin)
    (hinit : initialTangent γ=originVelocityEquiv a b ha hb v) :
    EqOn γ (straightPath a b v) (Icc 0 1) := by
  obtain ⟨w,hw,_⟩ := geodesic_is_straight a b ha hb H h₀
  have H' : mfderivWithin 𝓘(ℝ) I γ (Icc 0 1) 0 =
      mfderivWithin 𝓘(ℝ) I (straightPath a b w) (Icc 0 1) 0 :=
    mfderivWithin_congr_of_mem hw (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  have he : initialTangent γ=initialTangent (straightPath a b w) := by
    unfold initialTangent
    rw [H']
    rfl
  rw [originVelocity_actual a b ha hb w] at he
  have h := (originVelocityEquiv a b ha hb).injective (he.symm.trans hinit)
  rwa [h] at hw

/-- The exponential at the actual origin, expressed in its actual
physical initial tangent coordinates, is the quotient projection,
because the unique genuine geodesic with that initial velocity is the
projected real affine line. -/
def actualExpOrigin (a b : ℝ) (ha : 0<a) (hb : 0<b) (V : Tangent TorusModel torusOrigin) : Torus :=
  straightPath a b ((originVelocityEquiv a b ha hb).symm V) 1

theorem actualExpOrigin_direct (a b : ℝ) (ha : 0<a) (hb : 0<b) (v : Plane) :
    actualExpOrigin a b ha hb (originVelocityEquiv a b ha hb v)=torusPoint a b v := by
  rw [actualExpOrigin,LinearEquiv.symm_apply_apply,straight_end]

theorem actualExpOrigin_geodesic_characterization (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (V : Tangent TorusModel torusOrigin) :
    (∃ γ : ℝ→Torus, TorusGeodesicOn a b γ 0 1 ∧ γ 0=torusOrigin ∧ initialTangent γ=V ∧
      γ 1=actualExpOrigin a b ha hb V) ∧
    ∀ γ : ℝ→Torus, TorusGeodesicOn a b γ 0 1 → γ 0=torusOrigin → initialTangent γ=V →
      γ 1=actualExpOrigin a b ha hb V := by
  let v := (originVelocityEquiv a b ha hb).symm V
  have hv : originVelocityEquiv a b ha hb v=V := (originVelocityEquiv a b ha hb).apply_symm_apply V
  refine ⟨⟨straightPath a b v,straight_geodesic a b ha hb v,straight_start a b v,
    (originVelocity_actual a b ha hb v).trans hv,rfl⟩,?_⟩
  intro γ hγ h₀ hV
  exact actual_geodesic_unique_initial a b ha hb hγ h₀ (hV.trans hv.symm) ⟨zero_le_one,le_rfl⟩

theorem exp_coordinates_cover (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    IsCoveringMap (actualExpOrigin a b ha hb ∘ originVelocityEquiv a b ha hb) := by
  have h : actualExpOrigin a b ha hb ∘ originVelocityEquiv a b ha hb=torusPoint a b :=
    funext (actualExpOrigin_direct a b ha hb)
  rw [h]
  exact torusPoint_cover a b ha hb

theorem exp_not_injective (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    ¬ Function.Injective (actualExpOrigin a b ha hb) := by
  intro H
  apply torusPoint_not_injective a b ha hb
  have he : actualExpOrigin a b ha hb ∘ originVelocityEquiv a b ha hb=torusPoint a b :=
    funext (actualExpOrigin_direct a b ha hb)
  rw [← he]
  exact H.comp (originVelocityEquiv a b ha hb).injective

def signCoord (a : ℝ) (s : Bool) : ℝ := if s then a else -a

def signVector (a b : ℝ) (s : Bool×Bool) : Plane :=
  planePoint (signCoord a s.1) (signCoord b s.2)

theorem signVector_corner (a b : ℝ) (ha : 0<a) (hb : 0<b) (s : Bool×Bool) :
    torusPoint a b (signVector a b s)=corner a b := by
  rcases s with ⟨s,t⟩
  apply (torusPoint_eq a b ha hb _ _).mpr
  refine ⟨if s then 0 else -1,if t then 0 else -1,?_,?_⟩
  all_goals cases s <;> cases t <;> simp [signVector,signCoord,planePoint,planeSingle] <;> ring

theorem signVector_length (a b : ℝ) (s : Bool×Bool) :
    ‖signVector a b s‖=Real.sqrt (a^2+b^2) := by
  rcases s with ⟨s,t⟩
  rw [signVector,planePoint_norm]
  cases s <;> cases t <;> simp [signCoord]

theorem odd_sq_lower (a : ℝ) (ha : 0<a) (k : ℤ) : a^2≤(a+k*(2*a))^2 := by
  have H := mul_nonneg (sub_nonneg.mpr (odd_abs_lower a ha k))
    (add_nonneg (abs_nonneg (a+k*(2*a))) ha.le)
  rw [← sq_abs (a+k*(2*a))]
  nlinarith

theorem minimal_corner_vector (a b : ℝ) (ha : 0<a) (hb : 0<b) (v : Plane)
    (hv : torusPoint a b v=corner a b) (hlen : ‖v‖=Real.sqrt (a^2+b^2)) :
    ∃ s : Bool×Bool, v=signVector a b s := by
  obtain ⟨k,j,h₁,h₂⟩ := (torusPoint_eq a b ha hb _ _).mp hv
  simp [planePoint,planeSingle] at h₁ h₂
  have H₁ := odd_sq_lower a ha k
  have H₂ := odd_sq_lower b hb j
  rw [← h₁] at H₁
  rw [← h₂] at H₂
  have hs : ‖v‖^2=(Real.sqrt (a^2+b^2))^2 := congrArg (fun x : ℝ => x^2) hlen
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,Real.sq_sqrt (by positivity)] at hs
  have haeq : (v 0)^2=a^2 := by linarith
  have hbeq : (v 1)^2=b^2 := by linarith
  have hA : v 0=a ∨ v 0= -a := by
    have H : (v 0-a)*(v 0+a)=0 := by nlinarith
    rcases mul_eq_zero.mp H with H|H
    · exact Or.inl (sub_eq_zero.mp H)
    · exact Or.inr (by linarith)
  have hB : v 1=b ∨ v 1= -b := by
    have H : (v 1-b)*(v 1+b)=0 := by nlinarith
    rcases mul_eq_zero.mp H with H|H
    · exact Or.inl (sub_eq_zero.mp H)
    · exact Or.inr (by linarith)
  obtain ⟨s,hs⟩ : ∃ s : Bool, v 0=signCoord a s := by
    rcases hA with A|A
    · exact ⟨true,A⟩
    · exact ⟨false,A⟩
  obtain ⟨t,ht⟩ : ∃ t : Bool, v 1=signCoord b t := by
    rcases hB with B|B
    · exact ⟨true,B⟩
    · exact ⟨false,B⟩
  refine ⟨(s,t),?_⟩
  apply planePairEquiv.injective
  apply Prod.ext
  · change v 0=planePoint (signCoord a s) (signCoord b t) 0
    rw [hs]
    simp [planePoint,planeSingle]
  · change v 1=planePoint (signCoord a s) (signCoord b t) 1
    rw [ht]
    simp [planePoint,planeSingle]

def shortestGeodesics (a b : ℝ) : Set (unitInterval→Torus) :=
  {f | ∃ (γ : ℝ→Torus) (H : TorusGeodesicOn a b γ 0 1),
    γ 0=torusOrigin ∧ γ 1=corner a b ∧
    torusLength a b (.cons zero_lt_one (H.1.of_le (by norm_num)) (.nil 1))=torusDistance a b torusOrigin (corner a b) ∧
    ∀ t : unitInterval, f t=γ t}

def fourPaths (a b : ℝ) (s : Bool×Bool) (t : unitInterval) : Torus :=
  straightPath a b (signVector a b s) t

theorem shortestGeodesics_exact (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    shortestGeodesics a b=range (fourPaths a b) := by
  ext f
  constructor
  · rintro ⟨γ,H,h₀,h₁,hlen,he⟩
    obtain ⟨v,hv,hl⟩ := geodesic_is_straight a b ha hb H h₀
    have hv₁ : torusPoint a b v=corner a b := (straight_end a b v).symm.trans
      ((hv (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).symm.trans h₁)
    have hn := hl.symm.trans (hlen.trans (torus_corner_distance a b ha hb))
    obtain ⟨s,hs⟩ := minimal_corner_vector a b ha hb v hv₁ hn
    refine ⟨s,?_⟩
    funext t
    exact (he t).trans ((hv t.property).trans (by rw [hs]; rfl)) |>.symm
  · rintro ⟨s,rfl⟩
    let γ := straightPath a b (signVector a b s)
    refine ⟨γ,straight_geodesic a b ha hb _,straight_start _ _ _,?_ ,?_,fun _=>rfl⟩
    · exact (straight_end a b _).trans (signVector_corner a b ha hb s)
    · change torusLength a b (straightPieces a b (signVector a b s))=_
      rw [straight_length a b ha hb,signVector_length,torus_corner_distance a b ha hb]

theorem midpoint_sign_inj (a : ℝ) (ha : 0<a) (s t : Bool) (k : ℤ)
    (h : (1/2:ℝ)*signCoord a s=(1/2:ℝ)*signCoord a t+k*(2*a)) : s=t := by
  cases s <;> cases t
  · rfl
  · simp [signCoord] at h
    by_cases hk : k≥0
    · have hk' : (k:ℝ)≥0 := by exact_mod_cast hk
      nlinarith [mul_nonneg hk' ha.le]
    · have hk' : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
      nlinarith [mul_nonneg (show 0≤ -1-(k:ℝ) by linarith) ha.le]
  · simp [signCoord] at h
    by_cases hk : k≤0
    · have hk' : (k:ℝ)≤0 := by exact_mod_cast hk
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hk' ha.le]
    · have hk' : (k:ℝ)≥1 := by exact_mod_cast (show 1≤k by omega)
      nlinarith [mul_nonneg (show 0≤ (k:ℝ)-1 by linarith) ha.le]
  · rfl

theorem fourPaths_injective (a b : ℝ) (ha : 0<a) (hb : 0<b) : Function.Injective (fourPaths a b) := by
  intro s t H
  have h := congrFun H (⟨1/2,by norm_num⟩ : unitInterval)
  change torusPoint a b ((1/2:ℝ) • signVector a b s)=torusPoint a b ((1/2:ℝ) • signVector a b t) at h
  obtain ⟨k,j,h₁,h₂⟩ := (torusPoint_eq a b ha hb _ _).mp h
  have H₁ : (1/2:ℝ)*signCoord a s.1=(1/2:ℝ)*signCoord a t.1+k*(2*a) := by
    simpa [signVector,planePoint,planeSingle,PiLp.smul_apply,smul_eq_mul] using h₁
  have H₂ : (1/2:ℝ)*signCoord b s.2=(1/2:ℝ)*signCoord b t.2+j*(2*b) := by
    simpa [signVector,planePoint,planeSingle,PiLp.smul_apply,smul_eq_mul] using h₂
  exact Prod.ext (midpoint_sign_inj a ha s.1 t.1 k H₁) (midpoint_sign_inj b hb s.2 t.2 j H₂)

theorem exactly_four_shortest (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (shortestGeodesics a b).ncard=4 := by
  rw [shortestGeodesics_exact a b ha hb,ncard_range_of_injective (fourPaths_injective a b ha hb)]
  simp [Nat.card_eq_fintype_card]

/-- Constant speed on every genuine smooth piece, not just at chosen
sample points. Used to verify the source's equality case even for
an arbitrary constant-speed piecewise smooth minimizer. -/
def constantSpeedPieces (a b c : ℝ) {γ : ℝ→Torus} {l r : ℝ} : TorusPieces γ l r→Prop
  | .nil _ => True
  | .cons (l:=l) (m:=m) _ _ tail =>
    (∀ t∈Icc l m, torusSpeed a b γ l m t=c) ∧ constantSpeedPieces a b c tail

theorem constantSpeed_length (a b c : ℝ) {γ : ℝ→Torus} {l r : ℝ} (P : TorusPieces γ l r)
    (hc : constantSpeedPieces a b c P) : torusLength a b P=c*(r-l) := by
  induction P with
  | nil => simp [torusLength]
  | @cons l m r hlm hγ tail ih =>
    change (∀ t∈Icc l m, torusSpeed a b γ l m t=c) ∧ _ at hc
    rw [torusLength,ih hc.2,torusPieceLength]
    have he : (∫ t in Icc l m,torusSpeed a b γ l m t)=∫ _ in Icc l m,c :=
      setIntegral_congr_fun measurableSet_Icc hc.1
    rw [he]
    simp [hlm.le]
    ring

theorem constantSpeed_lift_lipschitz (a b c : ℝ) {γ : ℝ→Torus} {l r : ℝ} (P : TorusPieces γ l r)
    {θ φ : ℝ→ℝ} (H : torusLift γ l r θ φ) (hc : constantSpeedPieces a b c P) :
    ∀ x y : ℝ, y∈Icc l r → x∈Icc l r → x≤y →
      ‖physicalLift a b θ φ y-physicalLift a b θ φ x‖≤c*(y-x) := by
  induction P with
  | nil l =>
    intro x y hy hx _
    rw [Icc_self,mem_singleton_iff] at hx hy
    simp [hx,hy]
  | @cons l m r hlm hγ tail ih =>
    change (∀ t∈Icc l m, torusSpeed a b γ l m t=c) ∧ _ at hc
    have Hleft := torusLift_restrict H (Icc_subset_Icc_right (torusPieces_order tail))
    have Hright := torusLift_restrict H (Icc_subset_Icc_left hlm.le)
    have Hc := physicalLift_c1 a b Hleft hγ
    have Hbound (t : ℝ) (ht : t∈Icc l m) :
        ‖derivWithin (physicalLift a b θ φ) (Icc l m) t‖≤c := by
      rw [← torusSpeed_lift a b hlm Hleft hγ ht,hc.1 t ht]
    have left (x y : ℝ) (hx : x∈Icc l m) (hy : y∈Icc l m) (hxy : x≤y) :
        ‖physicalLift a b θ φ y-physicalLift a b θ φ x‖≤c*(y-x) := by
      have E := Convex.norm_image_sub_le_of_norm_derivWithin_le (Hc.differentiableOn (by norm_num)) Hbound
        (convex_Icc l m) hx hy
      rwa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hxy)] at E
    intro x y hy hx hxy
    by_cases hym : y≤m
    · exact left x y ⟨hx.1,hxy.trans hym⟩ ⟨hy.1,hym⟩ hxy
    · by_cases hxm : m≤x
      · exact ih Hright hc.2 x y ⟨hxm.trans hxy,hy.2⟩ ⟨hxm,hx.2⟩ hxy
      · have hm : x≤m := le_of_not_ge hxm
        have hn : m≤y := le_of_not_ge hym
        let F := physicalLift a b θ φ
        have hL := left x m ⟨hx.1,hm⟩ ⟨hlm.le,le_rfl⟩ hm
        have hR := ih Hright hc.2 m y ⟨hn,hy.2⟩ ⟨le_rfl,torusPieces_order tail⟩ hn
        change ‖F y-F x‖≤c*(y-x)
        calc
          _ = ‖(F m-F x)+(F y-F m)‖ := by congr 1; abel
          _ ≤ ‖F m-F x‖+‖F y-F m‖ := norm_add_le _ _
          _ ≤ c*(m-x)+c*(y-m) := add_le_add hL hR
          _ = _ := by ring

theorem euclidean_equality_line (x v : Plane) {t c : ℝ} (ht : t∈Icc 0 1)
    (hv : ‖v‖=c) (hx : ‖x‖≤c*t) (hxv : ‖x-v‖≤c*(1-t)) : x=t • v := by
  have H₁ : ‖x‖^2≤(c*t)^2 := by nlinarith [norm_nonneg x,mul_nonneg (hv ▸ norm_nonneg v) ht.1]
  have H₂ : ‖x-v‖^2≤(c*(1-t))^2 := by nlinarith [norm_nonneg (x-v),mul_nonneg (hv ▸ norm_nonneg v) (sub_nonneg.mpr ht.2)]
  have E := norm_sub_sq_real x (t • v)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,hv,real_inner_smul_right] at E
  have E₂ := norm_sub_sq_real x v
  rw [hv] at E₂
  have C₁ := mul_nonneg (sub_nonneg.mpr H₁) (sub_nonneg.mpr ht.2)
  have C₂ := mul_nonneg (sub_nonneg.mpr H₂) ht.1
  have Hsq : ‖x-t • v‖^2≤0 := by
    have He : ‖x-t • v‖^2=(1-t)*‖x‖^2+t*‖x-v‖^2-t*(1-t)*c^2 := by rw [E,E₂]; ring
    rw [He]
    nlinarith [C₁,C₂]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-t • v)]))

theorem arbitrary_shortest_constant_speed_line (a b c : ℝ) (ha : 0<a) (hb : 0<b)
    {γ : ℝ→Torus} (P : TorusPieces γ 0 1) (h₀ : γ 0=torusOrigin) (h₁ : γ 1=corner a b)
    (hc : constantSpeedPieces a b c P) (hlen : torusLength a b P=torusDistance a b torusOrigin (corner a b)) :
    ∃ (θ φ : ℝ→ℝ) (s : Bool×Bool), torusLift γ 0 1 θ φ ∧
      EqOn (physicalLift a b θ φ) (fun t => t • signVector a b s) (Icc 0 1) := by
  obtain ⟨θ,φ,k,j,H,Hz,He,_,Hlow⟩ := torus_competitor_lift a b ha hb P h₀ h₁
  let v := physicalLift a b θ φ 1
  have hd := torus_corner_distance a b ha hb
  have Hc := constantSpeed_length a b c P hc
  simp only [sub_zero,mul_one] at Hc
  have hcval : c=Real.sqrt (a^2+b^2) := Hc.symm.trans (hlen.trans hd)
  have hvl : ‖v‖=c := by
    dsimp [v]
    rw [He,hcval]
    exact le_antisymm (Hlow.trans_eq (hlen.trans hd)) (corner_lift_lower a b ha hb k j)
  have hvCorner : torusPoint a b v=corner a b :=
    (physicalLift_projects a b ha hb H ⟨zero_le_one,le_rfl⟩).trans h₁
  obtain ⟨s,hvs⟩ := minimal_corner_vector a b ha hb v hvCorner (hvl.trans hcval)
  refine ⟨θ,φ,s,H,?_⟩
  intro t ht
  have Hlip := constantSpeed_lift_lipschitz a b c P H hc
  have hx := Hlip 0 t ht ⟨le_rfl,zero_le_one⟩ ht.1
  have hy := Hlip t 1 ⟨zero_le_one,le_rfl⟩ ht ht.2
  simp only [Hz,sub_zero] at hx
  have hy' : ‖physicalLift a b θ φ t-v‖≤c*(1-t) := by rw [norm_sub_rev]; exact hy
  exact (euclidean_equality_line _ v ht hvl hx hy').trans (congrArg (fun w : Plane => t • w) hvs)

/-- Math Workspace anchor: h-f8560d2676fa0d2d
Exercise 15.1: the actual rectangular flat torus, its true origin
exponential, actual global distance, and exactly four genuine shortest
geodesics on the normalized constant-speed parameter interval. -/
theorem rectangular_torus_example (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (∀ v : Plane, actualExpOrigin a b ha hb (originVelocityEquiv a b ha hb v)=torusPoint a b v) ∧
    IsCoveringMap (actualExpOrigin a b ha hb ∘ originVelocityEquiv a b ha hb) ∧
    ¬ Function.Injective (actualExpOrigin a b ha hb) ∧
    torusDistance a b torusOrigin (corner a b)=Real.sqrt (a^2+b^2) ∧
    (shortestGeodesics a b).ncard=4 :=
  ⟨actualExpOrigin_direct a b ha hb,exp_coordinates_cover a b ha hb,exp_not_injective a b ha hb,
    torus_corner_distance a b ha hb,exactly_four_shortest a b ha hb⟩

end
end MathLibrary.DifferentialGeometry.FlatTorusCut
