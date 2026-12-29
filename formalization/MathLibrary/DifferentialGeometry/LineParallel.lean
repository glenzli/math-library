import MathLibrary.DifferentialGeometry.ConnectionExamples
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.LocallyConstant.Basic

namespace MathLibrary.DifferentialGeometry.LineParallel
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

noncomputable section
abbrev Line := Euclidean 1

/-- The true real one-dimensional Euclidean model, with coordinate and inverse. -/
def lineHomeomorph : Line ≃ₜ ℝ where
  toFun x := x 0
  invFun t := EuclideanSpace.single 0 t
  left_inv x := by
    ext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    simp
  right_inv t := by simp
  continuous_toFun := (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).continuous
  continuous_invFun := by
    change Continuous ((WithLp.toLp 2 : (Fin 1 → ℝ) → Line) ∘
      (fun t : ℝ => Pi.single (0 : Fin 1) t))
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simpa only [Pi.single_eq_same] using continuous_id

/-- Any real open set is represented by this actual open Euclidean model set. -/
def realDomain (I : Opens ℝ) : Opens Line :=
  ⟨lineHomeomorph ⁻¹' I,I.isOpen.preimage lineHomeomorph.continuous⟩

def realDomainEquiv (I : Opens ℝ) : ↥(realDomain I) ≃ ↥I where
  toFun p := ⟨lineHomeomorph p,p.property⟩
  invFun x := ⟨lineHomeomorph.symm x,by change lineHomeomorph (lineHomeomorph.symm x) ∈ (I : Set ℝ); simp⟩
  left_inv p := Subtype.ext (lineHomeomorph.symm_apply_apply p)
  right_inv x := Subtype.ext (lineHomeomorph.apply_symm_apply x)

variable {U : Opens Line} [Nonempty ↥U]

/-- The actual smooth scalar coordinate x of the full domain, not an
extension of an arbitrary source function beyond U. -/
def xCoord (U : Opens Line) : Scalar U :=
  ⟨fun p => (p : Line) 0,
    (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).contDiff.contMDiff.comp contMDiff_subtype_val⟩

theorem xCoord_partial : partialD 0 (xCoord U) = 1 := by
  apply ContMDiffMap.ext
  intro p
  have h : chartFunction (xCoord U) =ᶠ[𝓝 (p : Line)] (fun x : Line => x 0) := by
    filter_upwards [U.isOpen.mem_nhds p.property] with x hx
    have ht : x ∈ (coordinates U).target := by rwa [coordinates_target]
    change ((coordinates U).symm x : Line) 0 = x 0
    rw [← coordinates_apply ((coordinates U).symm x),(coordinates U).right_inv ht]
  change fderiv ℝ (chartFunction (xCoord U)) (p : Line) _ = _
  rw [h.fderiv_eq]
  change fderiv ℝ (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ) (p : Line)
    (EuclideanSpace.basisFun (Fin 1) ℝ 0) = _
  rw [ContinuousLinearMap.fderiv]
  simp

def lineDx (p : U) : Tangent Line p →ₗ[ℝ] ℝ := dFunction (xCoord U) (xCoord U).contMDiff p

theorem lineDx_basis (p : U) : lineDx p (tangentBasis p 0) = 1 := by
  rw [lineDx,← partial_actual,xCoord_partial]
  rfl

theorem lineDx_coord (p : U) : lineDx p = dx coordinates_mem (coordinates_source p) 0 := by
  apply (tangentBasis p).ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rw [lineDx_basis]
  simp [tangentBasis,dx_on_basis]

theorem lineDx_ne_zero (p : U) (v : Tangent Line p) (hv : v ≠ 0) :
    lineDx p v ≠ 0 := by
  intro h
  apply hv
  apply (coordinateLinearEquiv coordinates_mem (coordinates_source p)).injective
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simpa only [map_zero,PiLp.zero_apply,lineDx_coord,dx_component] using h

/-- Genuine metric a²dx⊗dx for arbitrary real smooth a on U. -/
def lineTensor (a : Scalar U) (p : U) : TangentBilin (ι := Fin 1) p :=
  (a p)^2 • (lineDx p).smulRight (lineDx p)

omit [Nonempty ↥U] in
theorem lineTensor_reading (a : Scalar U) (p : U) (v w : Tangent Line p) :
    lineTensor a p v w = a p ^ 2 * (lineDx p v * lineDx p w) := by
  simp [lineTensor,LinearMap.smulRight_apply,smul_eq_mul]

omit [Nonempty ↥U] in
theorem lineTensor_smooth (a : Scalar U) : SmoothBilinField (lineTensor a) := by
  rw [smooth_field_iff]
  intro e he i j
  have ha : ContDiffOn ℝ ∞ (a ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.mp (a.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))
  have hi := dFunction_smooth (xCoord U).contMDiff e he i
  have hj := dFunction_smooth (xCoord U).contMDiff e he j
  apply ((ha.pow 2).mul (hi.mul hj)).congr
  intro x hx
  rw [chartCoeff,dif_pos hx,matrix_apply,lineTensor_reading]
  simp only [lineDx,coordinateCoeff,dif_pos hx,Function.comp_apply]

/-- Math Workspace anchor: h-5db342ff757be183
The source's actual positive metric on every, possibly disconnected, open U. -/
def lineMetric (a : Scalar U) (ha : ∀ p, 0 < a p) : Metric U where
  bilinear := lineTensor a
  symmetric p v w := by simp only [lineTensor_reading]; ring
  positive p v hv := by
    rw [lineTensor_reading]
    exact mul_pos (sq_pos_of_pos (ha p)) (mul_self_pos.mpr (lineDx_ne_zero p v hv))
  smooth := lineTensor_smooth a

theorem line_metricCoeff (a : Scalar U) (ha : ∀ p, 0<a p) (i j : Fin 1) :
    metricCoeff (metricTensor (lineMetric a ha)) i j = a*a := by
  apply ContMDiffMap.ext
  intro p
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst i
  subst j
  change lineTensor a p (tangentBasis p 0) (tangentBasis p 0) = a p*a p
  rw [lineTensor_reading,lineDx_basis]
  ring

def reciprocal (a : Scalar U) (ha : ∀ p, 0<a p) : Scalar U :=
  ⟨fun p => (a p)⁻¹, a.contMDiff.inv₀ (fun p => (ha p).ne')⟩

omit [Nonempty ↥U] in
@[simp] theorem reciprocal_mul (a : Scalar U) (ha : ∀ p, 0<a p) :
    reciprocal a ha * a = 1 := by
  apply ContMDiffMap.ext
  intro p
  change (a p)⁻¹ * a p = 1
  exact inv_mul_cancel₀ (ha p).ne'

omit [Nonempty ↥U] in
@[simp] theorem mul_reciprocal (a : Scalar U) (ha : ∀ p, 0<a p) :
    a * reciprocal a ha = 1 := by rw [mul_comm,reciprocal_mul]

def lineNabla (a : Scalar U) (ha : ∀ p, 0<a p) : Connection U :=
  leviCivita (lineMetric a ha)

/-- Math Workspace anchor: h-5db342ff757be183
The sole coefficient of the actual Levi-Civita connection is a'/a. -/
theorem line_christoffel (a : Scalar U) (ha : ∀ p, 0<a p) :
    coefficients (lineNabla a ha) 0 0 0 = partialD 0 a * reciprocal a ha := by
  have H := (compatibility_iff _ _).mp (leviCivita_properties (lineMetric a ha)).2 0 0 0
  change partialD 0 (metricCoeff (metricTensor (lineMetric a ha)) 0 0) =
    lowered (lineNabla a ha) (metricTensor (lineMetric a ha)) 0 0 0 +
      lowered (lineNabla a ha) (metricTensor (lineMetric a ha)) 0 0 0 at H
  rw [line_metricCoeff,partial_mul,lowered_formula,Fin.sum_univ_one,line_metricCoeff] at H
  apply ContMDiffMap.ext
  intro p
  have h := congrArg (fun f : Scalar U => f p) H
  change partialD 0 a p * a p + a p * partialD 0 a p =
    coefficients (lineNabla a ha) 0 0 0 p * (a p*a p) +
      coefficients (lineNabla a ha) 0 0 0 p * (a p*a p) at h
  change coefficients (lineNabla a ha) 0 0 0 p = partialD 0 a p * (a p)⁻¹
  field_simp [(ha p).ne']
  apply mul_left_cancel₀ (ha p).ne'
  linear_combination -h/2

theorem line_parallel_equation (a : Scalar U) (ha : ∀ p, 0<a p) (Y : VField U) :
    (lineNabla a ha).nabla (unit 0) Y 0 =
      reciprocal a ha * partialD 0 (a*Y 0) := by
  rw [nabla_formula]
  simp [connectionFormula,direction_unit,unit_apply,
    line_christoffel,partial_mul,mul_add]
  rw [show reciprocal a ha * (a * partialD 0 (Y 0)) = partialD 0 (Y 0) by rw [← mul_assoc,reciprocal_mul,one_mul]]
  ring

def Parallel (a : Scalar U) (ha : ∀ p, 0<a p) (Y : VField U) : Prop :=
  (lineNabla a ha).nabla (unit 0) Y = 0

theorem parallel_iff_partial_zero (a : Scalar U) (ha : ∀ p, 0<a p) (Y : VField U) :
    Parallel a ha Y ↔ partialD 0 (a*Y 0) = 0 := by
  constructor
  · intro h
    have H := congrFun h 0
    rw [line_parallel_equation] at H
    change reciprocal a ha * partialD 0 (a*Y 0) = 0 at H
    have h' := congrArg (fun t => a*t) H
    change a * (reciprocal a ha * partialD 0 (a*Y 0)) = a*0 at h'
    rw [← mul_assoc,mul_reciprocal,one_mul,mul_zero] at h'
    exact h'
  · intro h
    funext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    rw [line_parallel_equation,h,mul_zero]
    rfl

private theorem chart_inverse (p : U) : (coordinates U).symm (p : Line) = p := by
  simpa only [coordinates_apply] using (coordinates U).left_inv (coordinates_source p)

private theorem chart_value (f : Scalar U) (p : U) : chartFunction f p = f p := by
  unfold chartFunction
  rw [Function.comp_apply,chart_inverse]

/-- The one-dimensional partial is exactly the ordinary real derivative
in the genuine real chart. -/
theorem ordinary_derivative (f : Scalar U) (p : U) :
    deriv (chartFunction f ∘ lineHomeomorph.symm) (lineHomeomorph (p : Line)) =
      partialD 0 f p := by
  have hf := (chartFunction_diff f p).hasFDerivAt
  have he : (lineHomeomorph.symm : ℝ → Line) =
      fun t => t • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
    funext t
    ext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    simp [lineHomeomorph,EuclideanSpace.basisFun_apply]
  have hs : HasDerivAt (lineHomeomorph.symm : ℝ → Line)
      (EuclideanSpace.basisFun (Fin 1) ℝ 0) (lineHomeomorph (p : Line)) := by
    rw [he]
    simpa only [one_smul] using
      (hasDerivAt_id' (lineHomeomorph (p : Line))).smul_const (EuclideanSpace.basisFun (Fin 1) ℝ 0)
  exact (hf.comp_hasDerivAt_of_eq _ hs (lineHomeomorph.symm_apply_apply p).symm).deriv

omit [Nonempty ↥U] in
/-- Each genuine connected component is an actual real open interval:
open and order-connected after the real coordinate identification. -/
theorem component_real_interval (p : U) :
    IsOpen (lineHomeomorph '' ((Subtype.val : U → Line) '' connectedComponent p)) ∧
      OrdConnected (lineHomeomorph '' ((Subtype.val : U → Line) '' connectedComponent p)) := by
  letI : LocallyConnectedSpace ↥U := U.isOpen.locallyConnectedSpace
  constructor
  · exact lineHomeomorph.isOpenMap _ (U.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ isOpen_connectedComponent)
  · exact ((isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn).image _
      lineHomeomorph.continuous.continuousOn).ordConnected

private theorem fderiv_zero_of_partial_zero (f : Scalar U) (h : partialD 0 f = 0)
    (p : U) : fderiv ℝ (chartFunction f) (p : Line) = 0 := by
  have H := congrArg (fun g : Scalar U => g p) h
  change fderiv ℝ (chartFunction f) (p : Line) (EuclideanSpace.basisFun (Fin 1) ℝ 0) = 0 at H
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = v 0 • EuclideanSpace.basisFun (Fin 1) ℝ 0 := by
    ext i
    have hi : i=0 := Subsingleton.elim _ _
    subst i
    simp [EuclideanSpace.basisFun_apply]
  rw [hv,map_smul,H,smul_zero,ContinuousLinearMap.zero_apply]

/-- True open-domain zero partial is equivalent to being locally constant
on the actual subspace, not merely constant on the ambient line. -/
theorem partial_zero_iff_locallyConstant (f : Scalar U) :
    partialD 0 f = 0 ↔ IsLocallyConstant f := by
  constructor
  · intro h s
    have h0 : (U : Set Line).EqOn (fderiv ℝ (chartFunction f)) 0 :=
      fun x hx => fderiv_zero_of_partial_zero f h ⟨x,hx⟩
    have hs := U.isOpen.isOpen_inter_preimage_of_fderiv_eq_zero
      ((chartFunction_smooth f).differentiableOn (by simp)) h0 s
    have H := hs.preimage (continuous_subtype_val (p := (· ∈ (U : Set Line))))
    convert H using 1
    ext p
    simp only [mem_preimage,mem_inter_iff,chart_value]
    exact ⟨fun hp => ⟨p.property,hp⟩,And.right⟩
  · intro h
    apply ContMDiffMap.ext
    intro p
    have hx : (p : Line) ∈ (coordinates U).target := by rw [coordinates_target]; exact p.property
    have hc := (coordinates U).continuousOn_symm.continuousAt
      ((coordinates U).open_target.mem_nhds hx)
    have ht := hc.tendsto
    rw [chart_inverse] at ht
    have he : chartFunction f =ᶠ[𝓝 (p : Line)] fun _ => f p :=
      ht.eventually (h.eventually_eq p)
    change fderiv ℝ (chartFunction f) (p : Line) _ = 0
    rw [he.fderiv_eq]
    simp

/-- Arbitrary constants, independently on every actual connected component. -/
def componentFunction (c : ConnectedComponents ↥U → ℝ) : ↥U → ℝ :=
  fun p => c (ConnectedComponents.mk p)

omit [Nonempty ↥U] in
theorem componentFunction_locallyConstant (c : ConnectedComponents ↥U → ℝ) :
    IsLocallyConstant (componentFunction c) := by
  letI : LocallyConnectedSpace ↥U := U.isOpen.locallyConnectedSpace
  apply IsLocallyConstant.of_constant_on_connected_components
  intro x y hy
  exact congrArg c ((ConnectedComponents.coe_eq_coe').2 hy)

def componentScalar (c : ConnectedComponents ↥U → ℝ) : Scalar U :=
  ⟨componentFunction c,by
    intro p
    exact contMDiffAt_const.congr_of_eventuallyEq ((componentFunction_locallyConstant c).eventually_eq p)⟩

omit [Nonempty ↥U] in
/-- The true locally constant scalars are exactly those obtained from arbitrary
choices on genuine connected components of U. -/
theorem locallyConstant_component (f : Scalar U) :
    IsLocallyConstant f ↔ ∃! c : ConnectedComponents ↥U → ℝ, f = componentScalar c := by
  constructor
  · intro h
    let c : ConnectedComponents ↥U → ℝ := fun q => f (Classical.choose (ConnectedComponents.surjective_coe q))
    have hc : f = componentScalar c := by
      apply ContMDiffMap.ext
      intro p
      change f p = f (Classical.choose (ConnectedComponents.surjective_coe (ConnectedComponents.mk p)))
      apply h.apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent
      exact (ConnectedComponents.coe_eq_coe').1 (Classical.choose_spec (ConnectedComponents.surjective_coe (ConnectedComponents.mk p)))
    refine ⟨c,hc,?_⟩
    intro d hd
    funext q
    obtain ⟨p,rfl⟩ := ConnectedComponents.surjective_coe q
    have H := congrArg (fun k : Scalar U => k p) (hd.symm.trans hc)
    exact H
  · rintro ⟨c,rfl,_⟩
    exact componentFunction_locallyConstant c

/-- The actual parallel field associated to an arbitrary component choice. -/
def parallelField (a : Scalar U) (ha : ∀ p, 0<a p) (c : ConnectedComponents ↥U → ℝ) : VField U :=
  scale (componentScalar c * reciprocal a ha) (unit 0)

omit [Nonempty ↥U] in
theorem parallelField_component (a : Scalar U) (ha : ∀ p, 0<a p)
    (c : ConnectedComponents ↥U → ℝ) (p : U) :
    parallelField a ha c 0 p = c (ConnectedComponents.mk p) / a p := by
  change (c (ConnectedComponents.mk p) * (a p)⁻¹)*1 = _
  rw [mul_one,div_eq_mul_inv]

omit [Nonempty ↥U] in
private theorem scaled_parallelField (a : Scalar U) (ha : ∀ p, 0<a p)
    (c : ConnectedComponents ↥U → ℝ) :
    a * parallelField a ha c 0 = componentScalar c := by
  simp [parallelField,scale_apply,unit_apply]
  calc
    _ = componentScalar c*(a*reciprocal a ha) := by ring
    _ = _ := by rw [mul_reciprocal,mul_one]

/-- Math Workspace anchor: h-5db342ff757be183
All parallel fields, with no connectedness restriction: exactly one arbitrary
constant per real connected component, and v=c_I/a. -/
theorem parallel_fields_classification (a : Scalar U) (ha : ∀ p, 0<a p) (Y : VField U) :
    Parallel a ha Y ↔ ∃! c : ConnectedComponents ↥U → ℝ, Y = parallelField a ha c := by
  rw [parallel_iff_partial_zero,partial_zero_iff_locallyConstant,locallyConstant_component]
  constructor
  · rintro ⟨c,hc,hu⟩
    have hY : Y = parallelField a ha c := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      have h := congrArg (fun f : Scalar U => reciprocal a ha * f) hc
      change reciprocal a ha * (a*Y 0) = reciprocal a ha * componentScalar c at h
      rw [← mul_assoc,reciprocal_mul,one_mul] at h
      simp [parallelField,scale_apply,unit_apply]
      rwa [mul_comm] at h
    refine ⟨c,hY,?_⟩
    intro d hd
    apply hu
    rw [hd,scaled_parallelField]
  · rintro ⟨c,hc,hu⟩
    refine ⟨c,?_ ,?_⟩
    · rw [hc,scaled_parallelField]
    · intro d hd
      apply hu
      funext i
      have hi : i=0 := Subsingleton.elim _ _
      subst i
      have h := congrArg (fun f : Scalar U => reciprocal a ha * f) hd
      change reciprocal a ha * (a*Y 0) = reciprocal a ha * componentScalar d at h
      rw [← mul_assoc,reciprocal_mul,one_mul] at h
      simp [parallelField,scale_apply,unit_apply]
      rwa [mul_comm] at h

/-- Math Workspace anchor: h-5db342ff757be183
The actual squared length of each constructed parallel field is the squared
component constant at every actual point. -/
theorem parallel_length_squared (a : Scalar U) (ha : ∀ p, 0<a p)
    (c : ConnectedComponents ↥U → ℝ) (p : U) :
    pairing (metricTensor (lineMetric a ha)) (parallelField a ha c) (parallelField a ha c) p =
      c (ConnectedComponents.mk p)^2 := by
  have h := congrArg (fun f : Scalar U => f p) (scaled_parallelField a ha c)
  change a p * parallelField a ha c 0 p = c (ConnectedComponents.mk p) at h
  simp only [pairing,Fin.sum_univ_one,line_metricCoeff]
  change a p * a p * parallelField a ha c 0 p * parallelField a ha c 0 p = _
  calc
    _ = (a p * parallelField a ha c 0 p)^2 := by ring
    _ = _ := by rw [h]

end
end MathLibrary.DifferentialGeometry.LineParallel
