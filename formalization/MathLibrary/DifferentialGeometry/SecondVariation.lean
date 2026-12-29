import MathLibrary.DifferentialGeometry.IndexForm
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Topology.MetricSpace.Thickening

namespace MathLibrary.DifferentialGeometry.SecondVariation
open Set Filter Manifold ChartedSpace IsManifold TopologicalSpace Module MeasureTheory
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
open MathLibrary.DifferentialGeometry.GeodesicSpeed
open MathLibrary.DifferentialGeometry.WarpedCoordinate
open MathLibrary.DifferentialGeometry.VariationCurvature
open MathLibrary.DifferentialGeometry.JacobiFields
open MathLibrary.DifferentialGeometry.JacobiVariation

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]
variable {J I : Opens ℝ} [Nonempty ↥J] [Nonempty ↥I]

/-- Actual smooth scalar on the two-parameter domain that reads the true
target Riemannian pairing of two actual along-variation sections. -/
def varPair (F : ProductVariation J I U) (g : Metric U)
    (V W : AlongComponents (n:=n) (W:=stripDomain J I)) : Scalar (stripDomain J I) :=
  ∑ j, ∑ k, pullScalar F (metricCoeff (metricTensor g) j k) * V j * W k

def freezeSection (V : AlongComponents (n:=n) (W:=stripDomain J I)) (p : Strip J I) :
    CoordinateConnection.Field U := fun k => realScalar (V k p)

omit [Nonempty ↥J] [Nonempty ↥I] in
theorem freeze_section_actual (F : ProductVariation J I U)
    (V : AlongComponents (n:=n) (W:=stripDomain J I)) (p : Strip J I) :
    realize (freezeSection V p) (F p) = realizeAlong F V p := by
  apply (tangentBasis (F p)).repr.injective
  ext k
  rw [realize_coordinate,freezeSection,realScalar_apply,realizeAlong_coordinate]

omit [Nonempty ↥J] [Nonempty ↥I] in
theorem varPair_actual (F : ProductVariation J I U) (g : Metric U)
    (V W : AlongComponents (n:=n) (W:=stripDomain J I)) (p : Strip J I) :
    varPair F g V W p = g.bilinear (F p) (realizeAlong F V p) (realizeAlong F W p) := by
  rw [←freeze_section_actual F V p,←freeze_section_actual F W p]
  change _ = (metricTensor g).bilinear (F p)
    (realize (freezeSection V p) (F p)) (realize (freezeSection W p) (F p))
  rw [←pairing_actual,pairing_components]
  change (ContMDiffMap.evalRingHom p) (∑ j, ∑ k,
    pullScalar F (metricCoeff (metricTensor g) j k)*V j*W k) = _
  simp only [map_sum,map_mul,freezeSection,realScalar_apply]
  rfl

omit [Nonempty ↥J] [Nonempty ↥I] in
theorem varPair_symm (F : ProductVariation J I U) (g : Metric U)
    (V W : AlongComponents (n:=n) (W:=stripDomain J I)) :
    varPair F g V W=varPair F g W V := by
  apply ContMDiffMap.ext
  intro p
  simp only [varPair_actual,g.symmetric]

omit [Nonempty ↥J] [Nonempty ↥I] in
theorem varPair_add_right (F : ProductVariation J I U) (g : Metric U)
    (V W Z : AlongComponents (n:=n) (W:=stripDomain J I)) :
    varPair F g V (W+Z)=varPair F g V W+varPair F g V Z := by
  simp only [varPair,Pi.add_apply,mul_add,Finset.sum_add_distrib]

omit [Nonempty ↥J] [Nonempty ↥I] in
theorem varPair_sub_right (F : ProductVariation J I U) (g : Metric U)
    (V W Z : AlongComponents (n:=n) (W:=stripDomain J I)) :
    varPair F g V (W-Z)=varPair F g V W-varPair F g V Z := by
  simp only [varPair,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

omit [Nonempty ↥J] [Nonempty ↥I] in
theorem freeze_section_direction (V : AlongComponents (n:=n) (W:=stripDomain J I))
    (p : Strip J I) (X : CoordinateConnection.Field U) (k : Fin n) :
    direction X (freezeSection V p k)=0 := by rw [freezeSection,direction_const]

def freezeDerivative (a : Fin 2) (V : AlongComponents (n:=n) (W:=stripDomain J I)) (p : Strip J I) :
    CoordinateConnection.Field U := fun k => realScalar (partialD a (V k) p)

theorem cov_freeze_variation (F : ProductVariation J I U) (c : Connection U) (a : Fin 2)
    (V : AlongComponents (n:=n) (W:=stripDomain J I)) (p : Strip J I) :
    realizeAlong F (covD F c a V) p =
      realize (freezeDerivative a V p+c.nabla (freezeSection (velocity F a) p) (freezeSection V p)) (F p) := by
  apply (tangentBasis (F p)).repr.injective
  ext k
  rw [realizeAlong_coordinate,realize_coordinate,covD_read]
  change (ContMDiffMap.evalRingHom p)
    (partialD a (V k)+∑ i,∑ j,pullScalar F (coefficients c k i j)*velocity F a i*V j) =
    freezeDerivative a V p k (F p) + c.nabla (freezeSection (velocity F a) p) (freezeSection V p) k (F p)
  rw [freezeDerivative,realScalar_apply,nabla_formula]
  change _ = _ + (ContMDiffMap.evalRingHom (F p))
    (direction (freezeSection (velocity F a) p) (freezeSection V p k) +
      ∑ i,∑ j,freezeSection (velocity F a) p i * freezeSection V p j * coefficients c k i j)
  rw [freeze_section_direction]
  simp only [zero_add,map_add,map_sum,map_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change coefficients c k i j (F p)*velocity F a i p*V j p = freezeSection (velocity F a) p i (F p)*freezeSection V p j (F p)*coefficients c k i j (F p)
  rw [freezeSection,freezeSection,realScalar_apply,realScalar_apply]
  ring

theorem frozen_spatial_pair (F : ProductVariation J I U) (g : Metric U) (a : Fin 2)
    (V W : AlongComponents (n:=n) (W:=stripDomain J I)) (p : Strip J I) :
    direction (freezeSection (velocity F a) p)
      (pairing (metricTensor g) (freezeSection V p) (freezeSection W p)) (F p) =
      ∑ j,∑ k,(∑ i,velocity F a i p*partialD i (metricCoeff (metricTensor g) j k) (F p)) *
        V j p * W k p := by
  rw [pairing,direction_sum]
  simp only [direction_sum,direction_mul,freeze_section_direction,mul_zero,add_zero]
  change (ContMDiffMap.evalRingHom (F p)) (∑ j,∑ k,_) = _
  simp only [map_sum,map_mul,direction]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  change (∑ i, freezeSection (velocity F a) p i (F p)*partialD i (metricCoeff (metricTensor g) j k) (F p))*
    freezeSection V p j (F p)*freezeSection W p k (F p) = _
  simp only [freezeSection,realScalar_apply]

theorem pull_chain_value (F : ProductVariation J I U) (a : Fin 2) (f : Scalar U) (p : Strip J I) :
    partialD a (pullScalar F f) p = ∑ i, velocity F a i p*partialD i f (F p) := by
  rw [pull_chain]
  change (ContMDiffMap.evalRingHom p) (∑ i, velocity F a i*pullScalar F (partialD i f)) = _
  simp only [map_sum,map_mul]
  rfl

theorem varPair_frozen_derivative (F : ProductVariation J I U) (g : Metric U) (a : Fin 2)
    (V W : AlongComponents (n:=n) (W:=stripDomain J I)) (p : Strip J I) :
    partialD a (varPair F g V W) p =
      direction (freezeSection (velocity F a) p)
        (pairing (metricTensor g) (freezeSection V p) (freezeSection W p)) (F p) +
      pairing (metricTensor g) (freezeDerivative a V p) (freezeSection W p) (F p) +
      pairing (metricTensor g) (freezeSection V p) (freezeDerivative a W p) (F p) := by
  rw [frozen_spatial_pair,pairing_components,pairing_components]
  simp only [freezeSection,freezeDerivative,realScalar_apply]
  change (ContMDiffMap.evalRingHom p) ((partialLinear a)
    (∑ j,∑ k, pullScalar F (metricCoeff (metricTensor g) j k)*V j*W k)) = _
  simp only [map_sum]
  change (∑ j,∑ k,partialD a (pullScalar F (metricCoeff (metricTensor g) j k)*V j*W k) p)=_
  simp only [partial_mul,ContMDiffMap.coe_add,ContMDiffMap.coe_mul,Pi.add_apply,Pi.mul_apply,pullScalar_apply,pull_chain_value,add_mul,Finset.sum_add_distrib]

/-- Genuine metric compatibility along a two-parameter smooth variation,
proved from the same actual connection rather than introduced as a premise. -/
theorem varPair_derivative (F : ProductVariation J I U) (g : Metric U) (a : Fin 2)
    (V W : AlongComponents (n:=n) (W:=stripDomain J I)) :
    partialD a (varPair F g V W) =
      varPair F g (covD F (leviCivita g) a V) W+varPair F g V (covD F (leviCivita g) a W) := by
  apply ContMDiffMap.ext
  intro p
  let c := leviCivita g
  let q := F p
  let X : CoordinateConnection.Field U := freezeSection (velocity F a) p
  let A : CoordinateConnection.Field U := freezeSection V p
  let B : CoordinateConnection.Field U := freezeSection W p
  let dA : CoordinateConnection.Field U := freezeDerivative a V p
  let dB : CoordinateConnection.Field U := freezeDerivative a W p
  have H := varPair_frozen_derivative F g a V W p
  have hc := (leviCivita_properties g).2 X A B
  change direction X (pairing (metricTensor g) A B) =
    pairing (metricTensor g) (c.nabla X A) B+pairing (metricTensor g) A (c.nabla X B) at hc
  change partialD a (varPair F g V W) p =
    direction X (pairing (metricTensor g) A B) q +
      pairing (metricTensor g) dA B q + pairing (metricTensor g) A dB q at H
  rw [hc] at H
  change _ = varPair F g (covD F c a V) W p+varPair F g V (covD F c a W) p
  rw [varPair_actual,varPair_actual,cov_freeze_variation,cov_freeze_variation,
    ←freeze_section_actual F V p,←freeze_section_actual F W p]
  change _ = (metricTensor g).bilinear q (realize (dA+c.nabla X A) q) (realize B q)+
    (metricTensor g).bilinear q (realize A q) (realize (dB+c.nabla X B) q)
  rw [←pairing_actual,←pairing_actual,pairing_add_left,pairing_add_right]
  convert H using 1
  simp only [ContMDiffMap.coe_add,Pi.add_apply]
  ring

/-- Actual total coordinate read of a smooth scalar of the product domain;
its values outside the domain will never enter any integral used below. -/
def paramScalar (f : Scalar (stripDomain J I)) (s t : ℝ) : ℝ :=
  chartFunction f (planePoint s t)

theorem paramScalar_value (f : Scalar (stripDomain J I)) (s : J) (t : I) :
    paramScalar f s t=f (stripPoint s t) := timeScalar_value s f t

theorem parameterRaw_smooth (t : ℝ) : ContDiff ℝ ∞ (fun s => planePoint s t) :=
  (contDiff_id.smul contDiff_const).add contDiff_const

theorem parameterRaw_deriv (s t : ℝ) :
    HasDerivAt (fun x => planePoint x t) (EuclideanSpace.basisFun (Fin 2) ℝ 0) s := by
  have H := ((hasDerivAt_id' s).smul_const (planeSingle 0 1)).add
    (hasDerivAt_const s (t • planeSingle 1 1))
  change HasDerivAt (fun x => planePoint x t) _ s at H
  convert H using 1
  ext i
  fin_cases i <;> simp [planeSingle,EuclideanSpace.basisFun_apply]

theorem paramScalar_deriv_s (f : Scalar (stripDomain J I)) (s : J) (t : I) :
    HasDerivAt (fun x => paramScalar f x t) (paramScalar (partialD 0 f) s t) s := by
  rw [paramScalar_value]
  have H := (chartFunction_diff f (stripPoint s t)).hasFDerivAt.comp_hasDerivAt
    (s:ℝ) (parameterRaw_deriv s t)
  exact H

theorem paramScalar_deriv_t (f : Scalar (stripDomain J I)) (s : J) (t : I) :
    HasDerivAt (paramScalar f s) (paramScalar (partialD 1 f) s t) t := by
  rw [paramScalar_value]
  exact (chartFunction_diff f (stripPoint s t)).hasFDerivAt.comp_hasDerivAt
    (t:ℝ) (timeRaw_deriv s t)

theorem paramScalar_smooth_t (f : Scalar (stripDomain J I)) (s : J) :
    ContDiffOn ℝ ∞ (paramScalar f s) I := timeScalar_smooth s f

theorem planePoint_prod_continuous :
    Continuous (fun x : ℝ × ℝ => planePoint x.1 x.2) := by
  unfold planePoint
  fun_prop

theorem paramScalar_continuous (f : Scalar (stripDomain J I)) :
    ContinuousOn (fun x : ℝ × ℝ => paramScalar f x.1 x.2) ((J:Set ℝ) ×ˢ (I:Set ℝ)) := by
  apply (chartFunction_smooth f).continuousOn.comp planePoint_prod_continuous.continuousOn
  intro x hx
  exact (stripPoint ⟨x.1,hx.1⟩ ⟨x.2,hx.2⟩).property


def scalarIntegral (f : Scalar (stripDomain J I)) (L s : ℝ) : ℝ :=
  ∫ t in 0..L, paramScalar f s t

theorem scalar_integrable (f : Scalar (stripDomain J I)) {L : ℝ}
    (hL : 0≤L) (hI : Icc 0 L ⊆ I) (s : J) :
    IntervalIntegrable (paramScalar f s) volume 0 L := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hL]
  exact ((paramScalar_smooth_t f s).mono hI).continuousOn

theorem param_measurable (f : Scalar (stripDomain J I)) {L : ℝ}
    (hL : 0≤L) (hI : Icc 0 L ⊆ I) (s : J) :
    AEStronglyMeasurable (paramScalar f s) (volume.restrict (uIoc 0 L)) := by
  rw [uIoc_of_le hL]
  exact AEStronglyMeasurable.mono_set Ioc_subset_Icc_self
    (((paramScalar_smooth_t f s).mono hI).continuousOn.aestronglyMeasurable measurableSet_Icc)

/-- Actual differentiation under the integral, with a uniform bound proved
from the compact product of a parameter neighborhood and the closed time
interval. No derivative-under-integral assumption is added. -/
theorem scalarIntegral_deriv (f : Scalar (stripDomain J I)) {L : ℝ}
    (hL : 0≤L) (hI : Icc 0 L ⊆ I) (s : J) :
    HasDerivAt (scalarIntegral f L) (scalarIntegral (partialD 0 f) L s) s := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp J.isOpen s s.property
  have hhalf : 0<r/2 := by positivity
  have hclosed : Metric.closedBall (s:ℝ) (r/2) ⊆ J :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hcomp : IsCompact (Metric.closedBall (s:ℝ) (r/2) ×ˢ Icc 0 L) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  have hsub : Metric.closedBall (s:ℝ) (r/2) ×ˢ Icc 0 L ⊆ (J : Set ℝ) ×ˢ (I : Set ℝ) :=
    fun p hp => ⟨hclosed hp.1,hI hp.2⟩
  obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuousOn ((paramScalar_continuous (partialD 0 f)).mono hsub)
  have hm : ∀ᶠ x in 𝓝 (s:ℝ), AEStronglyMeasurable (paramScalar f x) (volume.restrict (uIoc 0 L)) := by
    filter_upwards [J.isOpen.mem_nhds s.property] with x hx
    exact param_measurable f hL hI ⟨x,hx⟩
  have hbound : ∀ᵐ t ∂volume, t∈uIoc 0 L → ∀ x∈Metric.ball (s:ℝ) (r/2),
      ‖paramScalar (partialD 0 f) x t‖ ≤ C := by
    filter_upwards [] with t ht x hx
    have ht' : t∈Icc 0 L := by rw [uIoc_of_le hL] at ht; exact Ioc_subset_Icc_self ht
    exact hC (x,t) ⟨Metric.ball_subset_closedBall hx,ht'⟩
  have hdiff : ∀ᵐ t ∂volume, t∈uIoc 0 L → ∀ x∈Metric.ball (s:ℝ) (r/2),
      HasDerivAt (fun y => paramScalar f y t) (paramScalar (partialD 0 f) x t) x := by
    filter_upwards [] with t ht x hx
    have ht' : t∈Icc 0 L := by rw [uIoc_of_le hL] at ht; exact Ioc_subset_Icc_self ht
    exact paramScalar_deriv_s f ⟨x,hclosed (Metric.ball_subset_closedBall hx)⟩ ⟨t,hI ht'⟩
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds _ hhalf) hm (scalar_integrable f hL hI s)
    (param_measurable (partialD 0 f) hL hI s) hbound intervalIntegrable_const hdiff).2

theorem scalar_integral_eq (f h : Scalar (stripDomain J I)) {L : ℝ}
    (hL : 0≤L) (hI : Icc 0 L ⊆ I) (s : J)
    (he : ∀ t : I, (t:ℝ)∈Icc 0 L → f (stripPoint s t)=h (stripPoint s t)) :
    scalarIntegral f L s=scalarIntegral h L s := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hL]
  intro t ht
  have H := he ⟨t,hI ht⟩ ht
  rwa [←paramScalar_value,←paramScalar_value] at H

theorem scalar_integral_zero (f : Scalar (stripDomain J I)) {L : ℝ}
    (hL : 0≤L) (hI : Icc 0 L ⊆ I) (s : J)
    (he : ∀ t : I, (t:ℝ)∈Icc 0 L → f (stripPoint s t)=0) :
    scalarIntegral f L s=0 := by
  rw [scalarIntegral]
  calc
    _ = ∫ _t in (0:ℝ)..L, (0:ℝ) := ?_
    _ = 0 := by simp
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hL]
  intro t ht
  exact (paramScalar_value f s ⟨t,hI ht⟩).trans (he ⟨t,hI ht⟩ ht)

theorem scalar_integral_add (f h : Scalar (stripDomain J I)) {L : ℝ}
    (hL : 0≤L) (hI : Icc 0 L ⊆ I) (s : J) :
    scalarIntegral (f+h) L s=scalarIntegral f L s+scalarIntegral h L s := by
  rw [scalarIntegral,scalarIntegral,scalarIntegral,←intervalIntegral.integral_add
    (scalar_integrable f hL hI s) (scalar_integrable h hL hI s)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hL]
  intro t ht
  change _ = paramScalar f s t + paramScalar h s t
  rw [paramScalar_value _ s ⟨t,hI ht⟩,paramScalar_value f s ⟨t,hI ht⟩,
    paramScalar_value h s ⟨t,hI ht⟩]
  rfl

theorem scalar_integral_sub (f h : Scalar (stripDomain J I)) {L : ℝ}
    (hL : 0≤L) (hI : Icc 0 L ⊆ I) (s : J) :
    scalarIntegral (f-h) L s=scalarIntegral f L s-scalarIntegral h L s := by
  rw [scalarIntegral,scalarIntegral,scalarIntegral,←intervalIntegral.integral_sub
    (scalar_integrable f hL hI s) (scalar_integrable h hL hI s)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hL]
  intro t ht
  change _ = paramScalar f s t - paramScalar h s t
  rw [paramScalar_value _ s ⟨t,hI ht⟩,paramScalar_value f s ⟨t,hI ht⟩,
    paramScalar_value h s ⟨t,hI ht⟩]
  rfl

theorem scalar_integral_scale (f : Scalar (stripDomain J I)) {L : ℝ}
    (hL : 0≤L) (hI : Icc 0 L ⊆ I) (s : J) (c : ℝ) :
    scalarIntegral (c • f) L s=c*scalarIntegral f L s := by
  rw [scalarIntegral,scalarIntegral,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hL]
  intro t ht
  change _ = c*paramScalar f s t
  rw [paramScalar_value _ s ⟨t,hI ht⟩,paramScalar_value f s ⟨t,hI ht⟩]
  rfl

theorem scalar_integral_t_deriv (f : Scalar (stripDomain J I)) {L : ℝ}
    (hL : 0≤L) (hI : Icc 0 L ⊆ I) (s : J) :
    scalarIntegral (partialD 1 f) L s=paramScalar f s L-paramScalar f s 0 := by
  unfold scalarIntegral
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le hL]
    intro t ht
    exact paramScalar_deriv_t f s ⟨t,hI ht⟩
  · exact scalar_integrable _ hL hI s


variable (F : ProductVariation J I U)

abbrev Tfield := velocity F 1
abbrev Sfield := velocity F 0

def fixedEnds (a b : I) : Prop :=
  ∀ s s' : J, F (stripPoint s a)=F (stripPoint s' a) ∧ F (stripPoint s b)=F (stripPoint s' b)

omit [Nonempty ↥U] in
theorem fixed_velocity_zero {a b : I} (hfix : fixedEnds F a b)
    (s : J) (t : I) (ht : t=a ∨ t=b) (k : Fin n) :
    Sfield F k (stripPoint s t)=0 := by
  let f := pullScalar F (targetCoordinate k)
  have H := paramScalar_deriv_s f s t
  have HE : (fun x => paramScalar f x t)=ᶠ[𝓝 (s:ℝ)] (fun _ => paramScalar f s t) := by
    filter_upwards [J.isOpen.mem_nhds s.property] with x hx
    rw [paramScalar_value f ⟨x,hx⟩ t,paramScalar_value f s t]
    change targetCoordinate k (F (stripPoint ⟨x,hx⟩ t))=targetCoordinate k (F (stripPoint s t))
    rcases ht with h | h
    · subst t
      rw [(hfix ⟨x,hx⟩ s).1]
    · subst t
      rw [(hfix ⟨x,hx⟩ s).2]
  have h0 := ((hasDerivAt_const (s:ℝ) (paramScalar f s t)).congr_of_eventuallyEq HE)
  have hz := H.deriv.symm.trans h0.deriv
  rw [paramScalar_value] at hz
  exact hz

theorem fixed_real_velocity_zero {a b : I} (hfix : fixedEnds F a b)
    (s : J) (t : I) (ht : t=a ∨ t=b) :
    realizeAlong F (Sfield F) (stripPoint s t)=0 := by
  apply (tangentBasis (F (stripPoint s t))).repr.injective
  ext k
  rw [realizeAlong_coordinate,fixed_velocity_zero F hfix s t ht k,map_zero,Finsupp.zero_apply]

theorem fixed_pair_zero (g : Metric U) {a b : I} (hfix : fixedEnds F a b)
    (s : J) (t : I) (ht : t=a ∨ t=b)
    (V : AlongComponents (n:=n) (W:=stripDomain J I)) :
    varPair F g (Sfield F) V (stripPoint s t)=0 := by
  rw [varPair_actual,fixed_real_velocity_zero F hfix s t ht,map_zero,LinearMap.zero_apply]

def energy (g : Metric U) (L : ℝ) (s : ℝ) : ℝ :=
  (1/2:ℝ)*scalarIntegral (varPair F g (Tfield F) (Tfield F)) L s

theorem slice_pair_actual (g : Metric U)
    (V W : AlongComponents (n:=n) (W:=stripDomain J I)) (s : J) (t : I) :
    varPair F g V W (stripPoint s t) =
      IndexForm.pair g (timeCurve F s).toC1Curve (timeAlong F s V).toFun (timeAlong F s W).toFun t := by
  rw [IndexForm.pair]
  simp only [timeAlong_reading,alongScalar_value,timeCurve_point]
  change (ContMDiffMap.evalRingHom (stripPoint s t))
    (∑ j,∑ k,pullScalar F (metricCoeff (metricTensor g) j k)*V j*W k) = _
  simp only [map_sum,map_mul]
  rfl

theorem energy_actual (g : Metric U) {L : ℝ} (hL : 0≤L) (hI : Icc 0 L ⊆ I) (s : J) :
    energy F g L s=(1/2:ℝ)*(∫ t in 0..L, speedSquared g (timeCurve F s).toC1Curve t) := by
  rw [energy,scalarIntegral]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hL]
  intro t ht
  let τ : I := ⟨t,hI ht⟩
  rw [paramScalar_value _ s τ,slice_pair_actual,IndexForm.pair_actual,
    timeAlong_velocity,speedSquared_actual g (timeCurve F s).toC1Curve τ]

theorem first_density (g : Metric U) :
    partialD 0 (varPair F g (Tfield F) (Tfield F)) =
      (2:ℝ) • (partialD 1 (varPair F g (Sfield F) (Tfield F)) -
        varPair F g (Sfield F) (covD F (leviCivita g) 1 (Tfield F))) := by
  rw [varPair_derivative, varPair_symm F g (Tfield F) (covD F (leviCivita g) 0 (Tfield F)),
    variation_exchange F (leviCivita g) (leviCivita_properties g).1,varPair_derivative]
  rw [add_sub_cancel_right]
  apply ContMDiffMap.ext
  intro p
  simp only [ContMDiffMap.coe_add,Pi.add_apply,ContMDiffMap.coe_smul,Pi.smul_apply,smul_eq_mul]
  ring

theorem boundary_integral_zero (g : Metric U) {L : ℝ}
    (hL : 0≤L) (hI : Icc 0 L ⊆ I) (hfix : fixedEnds F
      ⟨0,hI ⟨le_rfl,hL⟩⟩ ⟨L,hI ⟨hL,le_rfl⟩⟩) (s : J)
    (V : AlongComponents (n:=n) (W:=stripDomain J I)) :
    scalarIntegral (partialD 1 (varPair F g (Sfield F) V)) L s=0 := by
  rw [scalar_integral_t_deriv _ hL hI s,paramScalar_value _ s ⟨L,hI ⟨hL,le_rfl⟩⟩,
    paramScalar_value _ s ⟨0,hI ⟨le_rfl,hL⟩⟩]
  rw [fixed_pair_zero F g hfix s _ (Or.inr rfl),fixed_pair_zero F g hfix s _ (Or.inl rfl),sub_zero]

theorem firstVariation (g : Metric U) {L : ℝ} (hL : 0≤L) (hI : Icc 0 L ⊆ I)
    (hfix : fixedEnds F ⟨0,hI ⟨le_rfl,hL⟩⟩ ⟨L,hI ⟨hL,le_rfl⟩⟩) (s : J) :
    HasDerivAt (energy F g L)
      (-scalarIntegral (varPair F g (Sfield F) (covD F (leviCivita g) 1 (Tfield F))) L s) s := by
  have H := (scalarIntegral_deriv (varPair F g (Tfield F) (Tfield F)) hL hI s).const_mul (1/2:ℝ)
  change HasDerivAt (energy F g L) _ s at H
  apply H.congr_deriv
  rw [first_density,scalar_integral_scale _ hL hI s,scalar_integral_sub _ _ hL hI s,
    boundary_integral_zero F g hL hI hfix s _]
  ring

theorem slice_velocity_field_eq (s : J) :
    (timeAlong F s (Tfield F)).toAlongField=velocityAlong (timeCurve F s) := by
  have hf : (timeAlong F s (Tfield F)).toAlongField.toFun =
      (velocityAlong (timeCurve F s)).toFun := by
    funext t
    change (timeAlong F s (Tfield F)).toFun t = _
    rw [timeAlong_velocity,velocityAlong_actual]
  cases ha : (timeAlong F s (Tfield F)).toAlongField with
  | mk a ha₁ =>
    cases hb : velocityAlong (timeCurve F s) with
    | mk b hb₁ =>
      simp only [ha,hb] at hf
      cases hf
      rfl

theorem slice_cov_velocity (g : Metric U) (s : J) (t : I) :
    (timeAlong F s (covD F (leviCivita g) 1 (Tfield F))).toFun t =
      covDerivative (leviCivita g) (timeCurve F s).toC1Curve (velocityAlong (timeCurve F s)) t := by
  rw [←slice_velocity_field_eq F s,←covSmooth_actual _ _ (timeCurve_smooth F s),timeAlong_cov]

theorem acceleration_zero (g : Metric U) (s : J) (h : IsGeodesic g (timeCurve F s)) (t : I) :
    realizeAlong F (covD F (leviCivita g) 1 (Tfield F)) (stripPoint s t)=0 := by
  have he := timeAlong_reading F s (covD F (leviCivita g) 1 (Tfield F)) t
  have h0 := slice_cov_velocity F g s t
  rw [h t] at h0
  apply (tangentBasis (F (stripPoint s t))).repr.injective
  ext k
  rw [realizeAlong_coordinate,←he k,alongCoord_read,h0,map_zero,Finsupp.zero_apply,map_zero,Finsupp.zero_apply]

/-- Math Workspace anchor: h-5888e48db0729b97 -/
theorem firstVariation_zero (g : Metric U) {L : ℝ} (hL : 0≤L) (hI : Icc 0 L ⊆ I)
    (hfix : fixedEnds F ⟨0,hI ⟨le_rfl,hL⟩⟩ ⟨L,hI ⟨hL,le_rfl⟩⟩)
    (s : J) (hg : IsGeodesic g (timeCurve F s)) :
    deriv (energy F g L) s=0 := by
  rw [(firstVariation F g hL hI hfix s).deriv]
  rw [scalar_integral_zero _ hL hI s (fun t _ => by
      rw [varPair_actual,acceleration_zero F g s hg t,map_zero]),neg_zero]

/-- Actual two-parameter curvature commutator applied to T. -/
def curvComp (g : Metric U) : AlongComponents (n:=n) (W:=stripDomain J I) :=
  covD F (leviCivita g) 0 (covD F (leviCivita g) 1 (Tfield F)) -
    covD F (leviCivita g) 1 (covD F (leviCivita g) 0 (Tfield F))

theorem curvature_comp_actual (g : Metric U) (p : Strip J I) :
    realizeAlong F (curvComp F g) p =
      curvatureAt (leviCivita g) (F p) (realizeAlong F (Sfield F) p)
        (realizeAlong F (Tfield F) p) (realizeAlong F (Tfield F) p) :=
  variation_curvature_commutator F (leviCivita g) (Tfield F) p

theorem second_density (g : Metric U) :
    partialD 0 (varPair F g (Sfield F) (covD F (leviCivita g) 1 (Tfield F))) =
      (varPair F g (covD F (leviCivita g) 0 (Sfield F)) (covD F (leviCivita g) 1 (Tfield F)) +
        partialD 1 (varPair F g (Sfield F) (covD F (leviCivita g) 1 (Sfield F))) -
        varPair F g (covD F (leviCivita g) 1 (Sfield F)) (covD F (leviCivita g) 1 (Sfield F))) +
      varPair F g (Sfield F) (curvComp F g) := by
  rw [varPair_derivative,varPair_derivative,curvComp,varPair_sub_right,
    variation_exchange F (leviCivita g) (leviCivita_properties g).1]
  ring

theorem timeCov_curv_correct (g : Metric U) (s : J) (t : I) :
    (timeAlong F s (curvComp F g)).toFun t =
      IndexForm.alongCurvature g (timeCurve F s).toC1Curve (timeAlong F s (Sfield F)).toFun t := by
  let γ := (timeCurve F s).toC1Curve
  apply (tangentBasis (point γ t)).repr.injective
  ext k
  rw [←alongCoord_read,←alongCoord_read,timeAlong_reading,IndexForm.alongCurvature_read]
  unfold MathLibrary.DifferentialGeometry.JacobiVariation.curvatureAction
  dsimp only [γ]
  simp only [alongScalar_value,timeAlong_reading,timeCurve_point,timeCurve_velocity]
  have H := congrArg (fun z => (tangentBasis (F (stripPoint s t))).repr z k)
    (curvature_comp_actual F g (stripPoint s t))
  dsimp only at H
  rw [realizeAlong_coordinate,curvatureAt_coordinate_read] at H
  simp only [realizeAlong_coordinate] at H
  exact H

theorem slice_covS_actual (g : Metric U) (s : J) (t : I) {L : ℝ}
    (hL : 0<L) (ht : (t:ℝ)∈Icc 0 L) :
    IndexForm.cov (leviCivita g) (timeCurve F s).toC1Curve (Icc 0 L)
      (timeAlong F s (Sfield F)).toFun t =
      (timeAlong F s (covD F (leviCivita g) 1 (Sfield F))).toFun t := by
  change IndexForm.cov (leviCivita g) (timeCurve F s).toC1Curve (Icc 0 L)
      (timeAlong F s (Sfield F)).toAlongField.toFun t = _
  rw [IndexForm.cov_matches_open _ _ (uniqueDiffOn_Icc hL) _ _ ht,
    ←covSmooth_actual _ _ (timeCurve_smooth F s),timeAlong_cov]

theorem slice_index_expression (g : Metric U) {L : ℝ} (hL : 0<L) (hI : Icc 0 L ⊆ I) (s : J) :
    IndexForm.pieceIndex g (timeCurve F s).toC1Curve 0 L
      (timeAlong F s (Sfield F)).toFun (timeAlong F s (Sfield F)).toFun =
      scalarIntegral (varPair F g (covD F (leviCivita g) 1 (Sfield F))
          (covD F (leviCivita g) 1 (Sfield F))) L s -
      scalarIntegral (varPair F g (Sfield F) (curvComp F g)) L s := by
  rw [←scalar_integral_sub _ _ hL.le hI s]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hL.le]
  intro t ht
  let τ : I := ⟨t,hI ht⟩
  change IndexForm.density g (timeCurve F s).toC1Curve (Icc 0 L) _ _ t =
    paramScalar _ s t
  rw [paramScalar_value _ s τ]
  change _ = varPair F g (covD F (leviCivita g) 1 (Sfield F))
    (covD F (leviCivita g) 1 (Sfield F)) (stripPoint s τ) -
    varPair F g (Sfield F) (curvComp F g) (stripPoint s τ)
  rw [IndexForm.density_actual g (timeCurve F s).toC1Curve (Icc 0 L) _ _ τ,
    slice_covS_actual F g s τ hL ht, slice_pair_actual,slice_pair_actual,
    IndexForm.pair_actual,IndexForm.pair_actual,timeCov_curv_correct]
  rw [IndexForm.alongCurvature,curvature4]
  congr 1
  exact g.symmetric _ _ _

/-- Math Workspace anchor: h-5888e48db0729b97 -/
theorem secondVariation (g : Metric U) {L : ℝ} (hL : 0<L) (hI : Icc 0 L ⊆ I)
    (hfix : fixedEnds F ⟨0,hI ⟨le_rfl,hL.le⟩⟩ ⟨L,hI ⟨hL.le,le_rfl⟩⟩)
    (s : J) (hg : IsGeodesic g (timeCurve F s)) :
    HasDerivAt (deriv (energy F g L))
      (IndexForm.pieceIndex g (timeCurve F s).toC1Curve 0 L
        (timeAlong F s (Sfield F)).toFun (timeAlong F s (Sfield F)).toFun) s := by
  let Q := varPair F g (Sfield F) (covD F (leviCivita g) 1 (Tfield F))
  have Heq : deriv (energy F g L) =ᶠ[𝓝 (s:ℝ)] (fun x => -scalarIntegral Q L x) := by
    filter_upwards [J.isOpen.mem_nhds s.property] with x hx
    exact (firstVariation F g hL.le hI hfix ⟨x,hx⟩).deriv
  have H := ((scalarIntegral_deriv Q hL.le hI s).neg).congr_of_eventuallyEq Heq
  apply H.congr_deriv
  rw [slice_index_expression F g hL hI s]
  dsimp [Q]
  rw [second_density F g,scalar_integral_add _ _ hL.le hI s,
    scalar_integral_sub _ _ hL.le hI s,scalar_integral_add _ _ hL.le hI s,
    scalar_integral_zero _ hL.le hI s (fun t _ => by
      rw [varPair_actual,acceleration_zero F g s hg t,map_zero]),
    boundary_integral_zero F g hL.le hI hfix s _]
  ring


/-- The actual Cauchy–Schwarz inequality needed for length vs energy,
obtained by integrating the nonnegative square around the true mean. -/
theorem integral_square_bound {L : ℝ} (hL : 0<L) (f : ℝ→ℝ)
    (hf : ContinuousOn f (Icc 0 L)) :
    (∫ t in 0..L, f t)^2 ≤ L*(∫ t in 0..L, (f t)^2) := by
  let A := ∫ t in 0..L, f t
  let m := A/L
  have hfi : IntervalIntegrable f volume 0 L := hf.intervalIntegrable_of_Icc hL.le
  have hfi2 : IntervalIntegrable (fun t => (f t)^2) volume 0 L := (hf.pow 2).intervalIntegrable_of_Icc hL.le
  have h0 : 0≤∫ t in 0..L, (f t-m)^2 :=
    intervalIntegral.integral_nonneg_of_forall hL.le (fun _ => sq_nonneg _)
  have H : (∫ t in 0..L, (f t-m)^2) =
      (∫ t in 0..L, (f t)^2) - (2*m)*A + L*m^2 := by
    calc
      _ = ∫ t in 0..L, ((f t)^2-(2*m)*f t)+m^2 := by
        apply intervalIntegral.integral_congr
        intro t _
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hfi2.sub (hfi.const_mul _)) (intervalIntegrable_const (μ:=volume) (a:=0) (b:=L) (c:=m^2)),
          intervalIntegral.integral_sub hfi2 (hfi.const_mul _),intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  rw [H] at h0
  have hm : m*L=A := by dsimp [m]; field_simp [hL.ne']
  change A^2 ≤ _
  nlinarith [mul_nonneg h0 hL.le,sq_nonneg (A-m*L)]

theorem length_energy_bound (g : Metric U) {L : ℝ} (hL : 0<L)
    (hI : Icc 0 L ⊆ I) (s : J) :
    (pathLength g (timeCurve F s).toC1Curve 0 L)^2≤2*L*energy F g L s := by
  have H := integral_square_bound hL (speed g (timeCurve F s).toC1Curve)
    ((speed_continuous g (timeCurve F s).toC1Curve).mono hI)
  have he : (∫ t in 0..L, (speed g (timeCurve F s).toC1Curve t)^2)=
      ∫ t in 0..L, speedSquared g (timeCurve F s).toC1Curve t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hL.le]
    intro t ht
    exact Real.sq_sqrt (speedSquared_nonneg g (timeCurve F s).toC1Curve ⟨t,hI ht⟩)
  rw [he] at H
  rw [energy_actual F g hL.le hI s]
  change (∫ t in 0..L, speed g (timeCurve F s).toC1Curve t)^2 ≤ _
  linarith

theorem unit_energy_length (g : Metric U) {L : ℝ} (hL : 0<L)
    (hI : Icc 0 L ⊆ I) (s : J) (hu : IndexForm.unitSpeedOn g (timeCurve F s).toC1Curve (Icc 0 L)) :
    energy F g L s=L/2 ∧ pathLength g (timeCurve F s).toC1Curve 0 L=L := by
  have hsq : (∫ t in 0..L, speedSquared g (timeCurve F s).toC1Curve t)=L := by
    calc
      _ = ∫ _t in (0:ℝ)..L, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hL.le]
        intro t ht
        rw [speedSquared_actual g _ ⟨t,hI ht⟩]
        exact hu ⟨t,hI ht⟩ ht
      _ = _ := by simp
  have hlen : pathLength g (timeCurve F s).toC1Curve 0 L=L := by
    calc
      _ = ∫ _t in (0:ℝ)..L, (1:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hL.le]
        intro t ht
        rw [speed,speedSquared_actual g _ ⟨t,hI ht⟩,hu ⟨t,hI ht⟩ ht,Real.sqrt_one]
      _ = _ := by simp
  refine ⟨?_,hlen⟩
  rw [energy_actual F g hL.le hI s,hsq]
  ring

/-- Strict two-sided second-derivative test on a genuine open parameter
interval. We use the actual signs of the first derivative and the mean
value theorem, rather than claiming strictness from a nonstrict extremum. -/
theorem strict_second_max {f : ℝ→ℝ} {Js : Set ℝ} (hJs : IsOpen Js) {s : ℝ}
    (hs : s∈Js) (hdiff : ∀ x∈Js,DifferentiableAt ℝ f x)
    (hfirst : deriv f s=0) (hsecond : deriv (deriv f) s<0) :
    ∃ ε>0, ∀ x∈Metric.ball s ε, x≠s → x∈Js ∧ f x<f s := by
  have Hsign := eventually_nhdsWithin_sign_eq_of_deriv_neg hsecond hfirst
  have HH := Hsign.and (hJs.mem_nhds hs)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp HH
  refine ⟨ε,hε,?_⟩
  intro x hx hn
  refine ⟨(hball hx).2,?_⟩
  have hxabs := abs_lt.mp (Real.dist_eq x s ▸ (Metric.mem_ball.mp hx))
  rcases lt_or_gt_of_ne hn with hl | hr
  · have hseg : Icc x s ⊆ Metric.ball s ε := by
      intro t ht
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [ht.1,ht.2,hxabs.1,hxabs.2]
    have hc : ContinuousOn f (Icc x s) :=
      fun t ht => (hdiff t (hball (hseg ht)).2).continuousAt.continuousWithinAt
    obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope f hl hc
      (fun t ht => (hdiff t (hball (hseg ⟨ht.1.le,ht.2.le⟩)).2).differentiableWithinAt)
    have hsign := (hball (hseg ⟨hc'.1.le,hc'.2.le⟩)).1
    have hpos : 0<deriv f c := sign_eq_one_iff.mp (hsign.trans (sign_eq_one_iff.mpr (sub_pos.mpr hc'.2)))
    rw [he] at hpos
    exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hl)).mp hpos)
  · have hseg : Icc s x ⊆ Metric.ball s ε := by
      intro t ht
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [ht.1,ht.2,hxabs.1,hxabs.2]
    have hc : ContinuousOn f (Icc s x) :=
      fun t ht => (hdiff t (hball (hseg ht)).2).continuousAt.continuousWithinAt
    obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope f hr hc
      (fun t ht => (hdiff t (hball (hseg ⟨ht.1.le,ht.2.le⟩)).2).differentiableWithinAt)
    have hsign := (hball (hseg ⟨hc'.1.le,hc'.2.le⟩)).1
    have hneg : deriv f c<0 := sign_eq_neg_one_iff.mp (hsign.trans (sign_eq_neg_one_iff.mpr (sub_neg.mpr hc'.1)))
    rw [he] at hneg
    exact sub_neg.mp (by simpa using (div_lt_iff₀ (sub_pos.mpr hr)).mp hneg)

/-- Math Workspace anchor: h-5888e48db0729b97 -/
theorem negative_variation_shortens (g : Metric U) {L : ℝ} (hL : 0<L)
    (hI : Icc 0 L ⊆ I) (hfix : fixedEnds F ⟨0,hI ⟨le_rfl,hL.le⟩⟩ ⟨L,hI ⟨hL.le,le_rfl⟩⟩)
    (s : J) (hg : IsGeodesic g (timeCurve F s))
    (hu : IndexForm.unitSpeedOn g (timeCurve F s).toC1Curve (Icc 0 L))
    (hn : IndexForm.pieceIndex g (timeCurve F s).toC1Curve 0 L
      (timeAlong F s (Sfield F)).toFun (timeAlong F s (Sfield F)).toFun<0) :
    ∃ ε>0, ∀ x : J, |(x:ℝ)-s|<ε → x≠s →
      pathLength g (timeCurve F x).toC1Curve 0 L <
        pathLength g (timeCurve F s).toC1Curve 0 L := by
  have hdiff (x : ℝ) (hx : x∈J) : DifferentiableAt ℝ (energy F g L) x :=
    (firstVariation F g hL.le hI hfix ⟨x,hx⟩).differentiableAt
  have h₂ := (secondVariation F g hL hI hfix s hg).deriv
  obtain ⟨ε,hε,H⟩ := strict_second_max J.isOpen s.property hdiff
    (firstVariation_zero F g hL.le hI hfix s hg) (h₂ ▸ hn)
  obtain ⟨hE,hpath⟩ := unit_energy_length F g hL hI s hu
  refine ⟨ε,hε,?_⟩
  intro x hx hne
  have hsmall := (H x (by rwa [Metric.mem_ball,Real.dist_eq]) (fun h => hne (Subtype.ext h))).2
  rw [hE] at hsmall
  have hbound := length_energy_bound F g hL hI x
  have hnn : 0≤pathLength g (timeCurve F x).toC1Curve 0 L :=
    intervalIntegral.integral_nonneg_of_forall hL.le (speed_nonneg g (timeCurve F x).toC1Curve)
  rw [hpath]
  nlinarith


/-- Math Workspace anchor: h-5888e48db0729b97
Original second variation at the central parameter zero. Both
ordinary derivatives are of the actual real-valued energy of F. -/
theorem second_variation_at_zero (g : Metric U) {L : ℝ} (hL : 0<L) (hI : Icc 0 L ⊆ I)
    (hfix : fixedEnds F ⟨0,hI ⟨le_rfl,hL.le⟩⟩ ⟨L,hI ⟨hL.le,le_rfl⟩⟩)
    (hzero : (0:ℝ)∈J) (hg : IsGeodesic g (timeCurve F ⟨0,hzero⟩)) :
    deriv (energy F g L) 0=0 ∧
      deriv (deriv (energy F g L)) 0 =
      IndexForm.pieceIndex g (timeCurve F ⟨0,hzero⟩).toC1Curve 0 L
        (timeAlong F ⟨0,hzero⟩ (Sfield F)).toFun (timeAlong F ⟨0,hzero⟩ (Sfield F)).toFun :=
  ⟨firstVariation_zero F g hL.le hI hfix ⟨0,hzero⟩ hg,
    (secondVariation F g hL hI hfix ⟨0,hzero⟩ hg).deriv⟩

section Realize
omit [Nonempty ↥I]
variable (γ : C2Curve U I) (V : SmoothAlongField γ.toC1Curve)

/-- Genuine coordinate representative of any actual smooth section of the
original tangent quotient, with all its original time dependence. -/
def vectorRaw (t : ℝ) : Euclidean n :=
  ∑ k, alongCoord γ.toC1Curve V.toFun k t • EuclideanSpace.basisFun (Fin n) ℝ k

theorem vectorRaw_read (t : ℝ) (k : Fin n) :
    vectorRaw γ V t k=alongCoord γ.toC1Curve V.toFun k t := by
  simp [vectorRaw,EuclideanSpace.basisFun_apply,Pi.single_apply]

theorem vectorRaw_smooth : ContDiffOn ℝ ∞ (vectorRaw γ V) I := by
  apply (contDiffOn_piLp 2).mpr
  intro k
  exact (V.smooth k).congr (fun t _ => vectorRaw_read γ V t k)

theorem vectorRaw_zero (t : I) (h : V.toFun t=0) : vectorRaw γ V t=0 := by
  ext i
  rw [vectorRaw_read,alongCoord_read,h,map_zero,Finsupp.zero_apply]
  rfl

def linearRaw (p : Plane) : Euclidean n := γ.x (p 1)+(p 0) • vectorRaw γ V (p 1)

def rawProduct (p : ℝ×ℝ) : Euclidean n := γ.x p.2+p.1 • vectorRaw γ V p.2

theorem rawProduct_continuous :
    ContinuousOn (rawProduct γ V) ((univ:Set ℝ) ×ˢ (I:Set ℝ)) := by
  apply ContinuousOn.add
  · exact γ.c1.continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2)
  · exact continuous_fst.continuousOn.smul
      ((vectorRaw_smooth γ V).continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2))

/-- A true neighborhood of the whole compact central path, obtained by
the tube lemma with no joint-smooth-flow or exponential-map assumption. -/
structure Domain (I : Opens ℝ) (L : ℝ) where
  param : Opens ℝ
  time : Opens ℝ
  zero_mem : (0:ℝ)∈param
  length_pos : 0<L
  closed_mem : Icc 0 L ⊆ time
  time_sub : (time:Set ℝ) ⊆ I

instance domainParam_nonempty {L : ℝ} (D : Domain I L) : Nonempty ↥D.param :=
  ⟨⟨0,D.zero_mem⟩⟩
instance domainTime_nonempty {L : ℝ} (D : Domain I L) : Nonempty ↥D.time :=
  ⟨⟨0,D.closed_mem ⟨le_rfl,D.length_pos.le⟩⟩⟩

def Domain.origin {L : ℝ} (D : Domain I L) : D.param := ⟨0,D.zero_mem⟩

theorem linearRaw_value {A B : Opens ℝ} (s : A) (t : B) :
    linearRaw γ V (stripPoint s t) = γ.x t+(s:ℝ) • vectorRaw γ V t := by
  simp [linearRaw,stripPoint,planePoint,planeSingle]

theorem realization_domain {L : ℝ} (hL : 0<L) (hI : Icc 0 L ⊆ I) :
    ∃ D : Domain I L, MapsTo (linearRaw γ V) (stripDomain D.param D.time) U := by
  let good : Set (ℝ×ℝ) := ((univ:Set ℝ) ×ˢ (I:Set ℝ)) ∩ rawProduct γ V ⁻¹' (U:Set (Euclidean n))
  have hopen : IsOpen good :=
    (rawProduct_continuous γ V).isOpen_inter_preimage (isOpen_univ.prod I.isOpen) U.isOpen
  have hc : ({0}:Set ℝ) ×ˢ Icc 0 L ⊆ good := by
    intro p hp
    have h0 : p.1=0 := hp.1
    refine ⟨⟨mem_univ _,hI hp.2⟩,?_⟩
    change rawProduct γ V p∈U
    rw [rawProduct,h0,zero_smul,add_zero]
    exact γ.maps (hI hp.2)
  obtain ⟨A,B,hA,hB,h0,hBsub,hAB⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hopen hc
  have hz : (0:ℝ)∈A := h0 (mem_singleton _)
  have hBI : B⊆I := fun t ht => (hAB (show (0,t)∈A×ˢ B from ⟨hz,ht⟩)).1.2
  let D : Domain I L := ⟨⟨A,hA⟩,⟨B,hB⟩,hz,hL,hBsub,hBI⟩
  refine ⟨D,?_⟩
  intro p hp
  exact (hAB (show (p 0,p 1)∈A×ˢ B from ⟨hp.1,hp.2⟩)).2

theorem linearRaw_smooth (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ} (D : Domain I L) :
    ContDiffOn ℝ ∞ (linearRaw γ V) (stripDomain D.param D.time) := by
  have hm : MapsTo (fun p : Plane => p 1) (stripDomain D.param D.time) I :=
    fun _ hp => D.time_sub hp.2
  have hc (k : Fin 2) : ContDiff ℝ ∞ (fun p : Plane => p k) :=
    (EuclideanSpace.proj k : Plane →L[ℝ] ℝ).contDiff
  exact ((geodesic_smooth g γ hg).comp (hc 1).contDiffOn hm).add
    ((hc 0).contDiffOn.smul ((vectorRaw_smooth γ V).comp (hc 1).contDiffOn hm))

/-- The actual smooth variation F(s,t)=γ(t)+sV(t) in the already existing
coordinate neighborhood. A genuine common product neighborhood is proved
above, not postulated. -/
def realizedVariation (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ}
    (D : Domain I L) (hd : MapsTo (linearRaw γ V) (stripDomain D.param D.time) U) :
    ProductVariation D.param D.time U :=
  ⟨fun q => ⟨linearRaw γ V q,hd q.property⟩, by
    let f : Strip D.param D.time → U := fun q => ⟨linearRaw γ V q,hd q.property⟩
    have H : f=(coordinates U).symm ∘ linearRaw γ V ∘ ((↑) : Strip D.param D.time → Plane) := by
      funext q
      apply Subtype.ext
      change linearRaw γ V q = (((coordinates U).symm (linearRaw γ V q)):Euclidean n)
      rw [←coordinates_apply ((coordinates U).symm (linearRaw γ V q)),(coordinates U).right_inv
        (by rw [coordinates_target]; exact (f q).property)]
    change ContMDiff _ _ ∞ f
    rw [H,←contMDiffOn_univ]
    apply (contMDiffOn_symm_of_mem_maximalAtlas
      (show coordinates U ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ ↥U from coordinates_mem)).comp
      ((linearRaw_smooth γ V g hg D).contMDiffOn.comp contMDiff_subtype_val.contMDiffOn
        (fun q _ => q.property))
    intro q _
    rw [coordinates_target]
    exact (f q).property⟩

theorem realized_value (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ}
    (D : Domain I L) (hd : MapsTo (linearRaw γ V) (stripDomain D.param D.time) U)
    (s : D.param) (t : D.time) :
    (realizedVariation γ V g hg D hd (stripPoint s t) : Euclidean n)=
      γ.x t+(s:ℝ) • vectorRaw γ V t :=
  linearRaw_value γ V s t

theorem realized_fixed (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ}
    (D : Domain I L) (hd : MapsTo (linearRaw γ V) (stripDomain D.param D.time) U)
    (h0 : V.toFun ⟨0,D.time_sub (D.closed_mem ⟨le_rfl,D.length_pos.le⟩)⟩=0)
    (hL : V.toFun ⟨L,D.time_sub (D.closed_mem ⟨D.length_pos.le,le_rfl⟩)⟩=0) :
    fixedEnds (realizedVariation γ V g hg D hd)
      ⟨0,D.closed_mem ⟨le_rfl,D.length_pos.le⟩⟩ ⟨L,D.closed_mem ⟨D.length_pos.le,le_rfl⟩⟩ := by
  intro s s'
  constructor <;> apply Subtype.ext <;> rw [realized_value,realized_value]
  · rw [show vectorRaw γ V 0=0 from vectorRaw_zero γ V _ h0,smul_zero,smul_zero]
  · rw [show vectorRaw γ V L=0 from vectorRaw_zero γ V _ hL,smul_zero,smul_zero]

theorem realized_center (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ}
    (D : Domain I L) (hd : MapsTo (linearRaw γ V) (stripDomain D.param D.time) U) :
    EqOn (timeCurve (realizedVariation γ V g hg D hd) D.origin).x γ.x D.time := by
  intro t ht
  change (realizedVariation γ V g hg D hd
    (timePoint D.origin t):Euclidean n)=γ.x t
  rw [timePoint_actual D.origin ⟨t,ht⟩,realized_value]
  change γ.x t+(0:ℝ) • vectorRaw γ V t = γ.x t
  rw [zero_smul,add_zero]

theorem realized_point (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ}
    (D : Domain I L) (hd : MapsTo (linearRaw γ V) (stripDomain D.param D.time) U)
    (t : D.time) :
    point (timeCurve (realizedVariation γ V g hg D hd) D.origin).toC1Curve t =
      point γ.toC1Curve ⟨t,D.time_sub t.property⟩ :=
  Subtype.ext (realized_center γ V g hg D hd t.property)

theorem realized_velocity (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ}
    (D : Domain I L) (hd : MapsTo (linearRaw γ V) (stripDomain D.param D.time) U)
    (t : D.time) :
    deriv (timeCurve (realizedVariation γ V g hg D hd) D.origin).x t=deriv γ.x t := by
  have H : (timeCurve (realizedVariation γ V g hg D hd) D.origin).x =ᶠ[𝓝 (t:ℝ)] γ.x := by
    filter_upwards [D.time.isOpen.mem_nhds t.property] with r hr
    exact realized_center γ V g hg D hd hr
  exact H.deriv_eq

theorem realized_geodesic (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ}
    (D : Domain I L) (hd : MapsTo (linearRaw γ V) (stripDomain D.param D.time) U) :
    IsGeodesic g (timeCurve (realizedVariation γ V g hg D hd) D.origin) := by
  rw [geodesic_equation]
  intro t k
  have hvel := realized_velocity γ V g hg D hd t
  have he : (fun r => deriv (timeCurve (realizedVariation γ V g hg D hd) D.origin).x r k) =ᶠ[𝓝 (t:ℝ)]
      fun r => deriv γ.x r k := by
    filter_upwards [D.time.isOpen.mem_nhds t.property] with r hr
    exact congrArg (fun v : Euclidean n => v k) (realized_velocity γ V g hg D hd ⟨r,hr⟩)
  rw [hvel,he.deriv_eq,realized_point γ V g hg D hd t]
  exact (geodesic_equation g γ).mp hg ⟨t,D.time_sub t.property⟩ k

theorem realized_field_read (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ}
    (D : Domain I L) (hd : MapsTo (linearRaw γ V) (stripDomain D.param D.time) U)
    (t : D.time) (k : Fin n) :
    Sfield (realizedVariation γ V g hg D hd) k (stripPoint D.origin t)=
      alongCoord γ.toC1Curve V.toFun k t := by
  let F' := realizedVariation γ V g hg D hd
  let f := pullScalar F' (targetCoordinate k)
  have he : (fun s => paramScalar f s t) =ᶠ[𝓝 (0:ℝ)]
      fun s => γ.x t k+s*alongCoord γ.toC1Curve V.toFun k t := by
    filter_upwards [D.param.isOpen.mem_nhds D.zero_mem] with x hx
    rw [paramScalar_value f ⟨x,hx⟩ t]
    change (F' (stripPoint ⟨x,hx⟩ t) : Euclidean n) k = _
    rw [realized_value γ V g hg D hd]
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,vectorRaw_read]
  have hD := ((hasDerivAt_const (0:ℝ) (γ.x t k)).add
    ((hasDerivAt_id' (0:ℝ)).mul_const (alongCoord γ.toC1Curve V.toFun k t)))
  have H := paramScalar_deriv_s f D.origin t
  have H' := (hD.congr_of_eventuallyEq he)
  have h := H.deriv.symm.trans H'.deriv
  rw [zero_add,one_mul,paramScalar_value] at h
  exact h

theorem realized_section_actual (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ}
    (D : Domain I L) (hd : MapsTo (linearRaw γ V) (stripDomain D.param D.time) U)
    (t : D.time) :
    HEq ((timeAlong (realizedVariation γ V g hg D hd) D.origin
      (Sfield (realizedVariation γ V g hg D hd))).toFun t) (V.toFun ⟨t,D.time_sub t.property⟩) := by
  let F' := realizedVariation γ V g hg D hd
  let q := point (timeCurve F' D.origin).toC1Curve t
  have hp : q=point γ.toC1Curve ⟨t,D.time_sub t.property⟩ :=
    realized_point γ V g hg D hd t
  have H (p : U) (hP : q=p) (v : Tangent (Euclidean n) p)
      (hr : ∀ k, alongCoord (timeCurve F' D.origin).toC1Curve
        (timeAlong F' D.origin (Sfield F')).toFun k t=(tangentBasis p).repr v k) :
      HEq ((timeAlong F' D.origin (Sfield F')).toFun t) v := by
    subst p
    apply heq_of_eq
    apply (tangentBasis q).repr.injective
    ext k
    rw [←alongCoord_read,hr k]
  apply H _ hp
  intro k
  rw [timeAlong_reading,realized_field_read γ V g hg D hd,←alongCoord_read]


/-- Math Workspace anchor: h-5888e48db0729b97
Existence of a genuine smooth variation with prescribed actual zero
endpoint field, using the actual compact-domain construction above. -/
theorem realize_prescribed_field (g : Metric U) (hg : IsGeodesic g γ)
    {L : ℝ} (hL : 0<L) (hI : Icc 0 L ⊆ I)
    (h0 : V.toFun ⟨0,hI ⟨le_rfl,hL.le⟩⟩=0) (h1 : V.toFun ⟨L,hI ⟨hL.le,le_rfl⟩⟩=0) :
    ∃ (D : Domain I L) (hd : MapsTo (linearRaw γ V) (stripDomain D.param D.time) U),
      fixedEnds (realizedVariation γ V g hg D hd)
        ⟨0,D.closed_mem ⟨le_rfl,D.length_pos.le⟩⟩
        ⟨L,D.closed_mem ⟨D.length_pos.le,le_rfl⟩⟩ ∧
      EqOn (timeCurve (realizedVariation γ V g hg D hd) D.origin).x γ.x D.time ∧
      ∀ t : D.time, HEq ((timeAlong (realizedVariation γ V g hg D hd) D.origin
        (Sfield (realizedVariation γ V g hg D hd))).toFun t)
        (V.toFun ⟨t,D.time_sub t.property⟩) := by
  obtain ⟨D,hd⟩ := realization_domain γ V hL hI
  exact ⟨D,hd,realized_fixed γ V g hg D hd h0 h1,
    realized_center γ V g hg D hd,realized_section_actual γ V g hg D hd⟩

theorem realized_speed_sq (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ}
    (D : Domain I L) (hd : MapsTo (linearRaw γ V) (stripDomain D.param D.time) U) (t : D.time) :
    speedSquared g (timeCurve (realizedVariation γ V g hg D hd) D.origin).toC1Curve t =
      speedSquared g γ.toC1Curve t := by
  unfold speedSquared
  have hv := realized_velocity γ V g hg D hd t
  rw [hv]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [alongScalar_value _ _ t, alongScalar_value γ.toC1Curve _ ⟨t,D.time_sub t.property⟩,
    realized_point γ V g hg D hd t]

theorem realized_unit_speed (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ}
    (D : Domain I L) (hd : MapsTo (linearRaw γ V) (stripDomain D.param D.time) U)
    (hu : IndexForm.unitSpeedOn g γ.toC1Curve (Icc 0 L)) :
    IndexForm.unitSpeedOn g (timeCurve (realizedVariation γ V g hg D hd) D.origin).toC1Curve (Icc 0 L) := by
  intro t ht
  rw [←speedSquared_actual,realized_speed_sq γ V g hg D hd t,
    speedSquared_actual g γ.toC1Curve ⟨t,D.time_sub t.property⟩]
  exact hu ⟨t,D.time_sub t.property⟩ ht

theorem realized_length_eq (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ}
    (D : Domain I L) (hd : MapsTo (linearRaw γ V) (stripDomain D.param D.time) U) :
    pathLength g (timeCurve (realizedVariation γ V g hg D hd) D.origin).toC1Curve 0 L =
      pathLength g γ.toC1Curve 0 L := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le D.length_pos.le]
  intro t ht
  change Real.sqrt (speedSquared g (timeCurve (realizedVariation γ V g hg D hd) D.origin).toC1Curve t)=
    Real.sqrt (speedSquared g γ.toC1Curve t)
  rw [realized_speed_sq γ V g hg D hd ⟨t,D.closed_mem ht⟩]

theorem realized_index_eq (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ}
    (D : Domain I L) (hd : MapsTo (linearRaw γ V) (stripDomain D.param D.time) U) :
    IndexForm.pieceIndex g (timeCurve (realizedVariation γ V g hg D hd) D.origin).toC1Curve 0 L
      (timeAlong (realizedVariation γ V g hg D hd) D.origin
        (Sfield (realizedVariation γ V g hg D hd))).toFun
      (timeAlong (realizedVariation γ V g hg D hd) D.origin
        (Sfield (realizedVariation γ V g hg D hd))).toFun =
    IndexForm.pieceIndex g γ.toC1Curve 0 L V.toFun V.toFun := by
  let F' := realizedVariation γ V g hg D hd
  let η := (timeCurve F' D.origin).toC1Curve
  let Z := (timeAlong F' D.origin (Sfield F')).toFun
  let s := Icc (0:ℝ) L
  have hC (k : Fin n) : EqOn (alongCoord η Z k) (alongCoord γ.toC1Curve V.toFun k) s := by
    intro t ht
    change t∈Icc 0 L at ht
    let τ : D.time := ⟨t,D.closed_mem ht⟩
    change alongCoord (timeCurve F' D.origin).toC1Curve (timeAlong F' D.origin (Sfield F')).toFun k τ =
      alongCoord γ.toC1Curve V.toFun k τ
    rw [timeAlong_reading,realized_field_read γ V g hg D hd]
  have hp (t : ℝ) (ht : t∈s) :
      point η ⟨t,D.closed_mem ht⟩=point γ.toC1Curve ⟨t,D.time_sub (D.closed_mem ht)⟩ :=
    realized_point γ V g hg D hd ⟨t,D.closed_mem ht⟩
  have hv (t : ℝ) (ht : t∈s) : deriv η.x t=deriv γ.x t :=
    realized_velocity γ V g hg D hd ⟨t,D.closed_mem ht⟩
  have hScalar (f : Scalar U) (t : ℝ) (ht : t∈s) :
      alongScalar η f t=alongScalar γ.toC1Curve f t := by
    rw [show alongScalar η f t = f (point η ⟨t,D.closed_mem ht⟩) from
        alongScalar_value η f ⟨t,D.closed_mem ht⟩,
      show alongScalar γ.toC1Curve f t = f (point γ.toC1Curve ⟨t,D.time_sub (D.closed_mem ht)⟩) from
        alongScalar_value γ.toC1Curve f ⟨t,D.time_sub (D.closed_mem ht)⟩,hp t ht]
  have hD (k : Fin n) (t : ℝ) (ht : t∈s) :
      alongCoord η (IndexForm.cov (leviCivita g) η s Z) k t =
      alongCoord γ.toC1Curve (IndexForm.cov (leviCivita g) γ.toC1Curve s V.toFun) k t := by
    rw [show alongCoord η (IndexForm.cov (leviCivita g) η s Z) k t =
        IndexForm.covComp (leviCivita g) η s Z k t from
        IndexForm.cov_read _ _ _ _ ⟨t,D.closed_mem ht⟩ k,
      show alongCoord γ.toC1Curve (IndexForm.cov (leviCivita g) γ.toC1Curve s V.toFun) k t =
        IndexForm.covComp (leviCivita g) γ.toC1Curve s V.toFun k t from
        IndexForm.cov_read _ _ _ _ ⟨t,D.time_sub (D.closed_mem ht)⟩ k]
    unfold IndexForm.covComp
    rw [derivWithin_congr (hC k) (hC k ht),hv t ht]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hScalar _ t ht,hC j ht]
  have hR (k : Fin n) (t : ℝ) (ht : t∈s) :
      alongCoord η (IndexForm.alongCurvature g η Z) k t =
      alongCoord γ.toC1Curve (IndexForm.alongCurvature g γ.toC1Curve V.toFun) k t := by
    rw [show alongCoord η (IndexForm.alongCurvature g η Z) k t =
        curvatureAction (leviCivita g) η t (fun i => alongCoord η Z i t) k from
        IndexForm.alongCurvature_read g η Z ⟨t,D.closed_mem ht⟩ k,
      show alongCoord γ.toC1Curve (IndexForm.alongCurvature g γ.toC1Curve V.toFun) k t =
        curvatureAction (leviCivita g) γ.toC1Curve t (fun i => alongCoord γ.toC1Curve V.toFun i t) k from
        IndexForm.alongCurvature_read g γ.toC1Curve V.toFun ⟨t,D.time_sub (D.closed_mem ht)⟩ k]
    unfold curvatureAction
    rw [hv t ht]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    dsimp only
    rw [hScalar _ t ht,hC i ht]
  change IndexForm.pieceIndex g η 0 L Z Z=_
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le D.length_pos.le]
  intro t ht
  change IndexForm.density g η s Z Z t = IndexForm.density g γ.toC1Curve s V.toFun V.toFun t
  unfold IndexForm.density IndexForm.pair
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hScalar _ t ht,hD i t ht,hD j t ht]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hScalar _ t ht,hR i t ht,hC j ht]

/-- Math Workspace anchor: h-5888e48db0729b97
Negative true index of an arbitrary prescribed smooth fixed-endpoint
section produces a genuinely shorter smooth fixed-endpoint path. -/
theorem negative_field_shortens (g : Metric U) (hg : IsGeodesic g γ) {L : ℝ}
    (hL : 0<L) (hI : Icc 0 L ⊆ I) (hu : IndexForm.unitSpeedOn g γ.toC1Curve (Icc 0 L))
    (h0 : V.toFun ⟨0,hI ⟨le_rfl,hL.le⟩⟩=0) (h1 : V.toFun ⟨L,hI ⟨hL.le,le_rfl⟩⟩=0)
    (hn : IndexForm.pieceIndex g γ.toC1Curve 0 L V.toFun V.toFun<0) :
    ∃ (D : Domain I L) (η : C2Curve U D.time),
      point η.toC1Curve ⟨0,D.closed_mem ⟨le_rfl,hL.le⟩⟩=point γ.toC1Curve ⟨0,hI ⟨le_rfl,hL.le⟩⟩ ∧
      point η.toC1Curve ⟨L,D.closed_mem ⟨hL.le,le_rfl⟩⟩=point γ.toC1Curve ⟨L,hI ⟨hL.le,le_rfl⟩⟩ ∧
      pathLength g η.toC1Curve 0 L<pathLength g γ.toC1Curve 0 L := by
  obtain ⟨D,hd⟩ := realization_domain γ V hL hI
  let F' := realizedVariation γ V g hg D hd
  have hfix := realized_fixed γ V g hg D hd h0 h1
  have hgeo := realized_geodesic γ V g hg D hd
  have hunit := realized_unit_speed γ V g hg D hd hu
  have hindex := realized_index_eq γ V g hg D hd
  obtain ⟨ε,hε,H⟩ := negative_variation_shortens F' g hL D.closed_mem hfix
    D.origin hgeo hunit (hindex.trans_lt hn)
  obtain ⟨r,hr,hrsub⟩ := Metric.isOpen_iff.mp D.param.isOpen 0 D.zero_mem
  let x := min r ε/2
  have hx : 0<x := by dsimp [x]; positivity
  have hxR : x<r := by dsimp [x]; linarith [min_le_left r ε]
  have hxE : x<ε := by dsimp [x]; linarith [min_le_right r ε]
  have hxmem : x∈D.param := hrsub (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx]; exact hxR)
  let X : D.param := ⟨x,hxmem⟩
  have hxneq : X≠D.origin := fun h => hx.ne' (congrArg Subtype.val h)
  have hsmall : pathLength g (timeCurve F' X).toC1Curve 0 L <
      pathLength g (timeCurve F' D.origin).toC1Curve 0 L :=
    H X (by change |x-0|<ε; rwa [sub_zero,abs_of_pos hx]) hxneq
  refine ⟨D,timeCurve F' X,?_,?_,hsmall.trans_eq (realized_length_eq γ V g hg D hd)⟩
  · rw [timeCurve_point,(hfix X D.origin).1,←timeCurve_point,realized_point γ V g hg D hd]
  · rw [timeCurve_point,(hfix X D.origin).2,←timeCurve_point,realized_point γ V g hg D hd]


/-- Math Workspace anchor: h-5888e48db0729b97
Completes the actual shortening consequence of the paired solution
to Exercise 14.2: not merely a negative scalar index, but a genuine
smooth shorter competitor with the original endpoints. -/
theorem sine_field_shortens (g : Metric U) (hg : IsGeodesic g γ) {L K : ℝ}
    (hL : 0<L) (hI : Icc 0 L ⊆ I) (hu : IndexForm.unitSpeedOn g γ.toC1Curve (Icc 0 L))
    (hKpos : 0<K) (hK : IndexForm.constantSectional g K)
    (N : SmoothAlongField γ.toC1Curve) (ho : IndexForm.normalOn g γ.toC1Curve N.toFun (Icc 0 L))
    (hunit : ∀ t : I, (t:ℝ)∈Icc 0 L →
      g.bilinear (point γ.toC1Curve t) (N.toFun t) (N.toFun t)=1)
    (hparallel : ∀ t : I, (t:ℝ)∈Icc 0 L →
      covDerivative (leviCivita g) γ.toC1Curve N.toAlongField t=0)
    (hlong : Real.pi/Real.sqrt K<L) :
    ∃ (D : Domain I L) (η : C2Curve U D.time),
      point η.toC1Curve ⟨0,D.closed_mem ⟨le_rfl,hL.le⟩⟩=point γ.toC1Curve ⟨0,hI ⟨le_rfl,hL.le⟩⟩ ∧
      point η.toC1Curve ⟨L,D.closed_mem ⟨hL.le,le_rfl⟩⟩=point γ.toC1Curve ⟨L,hI ⟨hL.le,le_rfl⟩⟩ ∧
      pathLength g η.toC1Curve 0 L<pathLength g γ.toC1Curve 0 L := by
  let Y := IndexForm.smoothSineField γ.toC1Curve L N
  have H := IndexForm.sine_endpoints γ.toC1Curve hL
    ⟨0,hI ⟨le_rfl,hL.le⟩⟩ ⟨L,hI ⟨hL.le,le_rfl⟩⟩ rfl rfl N.toFun
  have hneg : IndexForm.pieceIndex g γ.toC1Curve 0 L Y.toFun Y.toFun<0 := by
    change IndexForm.pieceIndex g γ.toC1Curve 0 L (IndexForm.sineField γ.toC1Curve L N.toFun)
      (IndexForm.sineField γ.toC1Curve L N.toFun)<0
    rw [IndexForm.sine_index g γ K hK hL hI hu N ho hunit hparallel]
    exact (IndexForm.sine_index_sign hKpos hL).2.2.mpr hlong
  exact negative_field_shortens γ Y g hg hL hI hu H.1 H.2 hneg

end Realize
end
end MathLibrary.DifferentialGeometry.SecondVariation
