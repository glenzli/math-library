import MathLibrary.DifferentialGeometry.JacobiPairing
import MathLibrary.DifferentialGeometry.JacobiVariation
import MathLibrary.DifferentialGeometry.SectionalCurvature
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace MathLibrary.DifferentialGeometry.IndexForm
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
open MathLibrary.DifferentialGeometry.VariationCurvature
open MathLibrary.DifferentialGeometry.JacobiFields
open MathLibrary.DifferentialGeometry.JacobiPairing
open MathLibrary.DifferentialGeometry.JacobiVariation (curvatureAction)
open MathLibrary.DifferentialGeometry.SectionalCurvature

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U] {J : Opens ℝ}

abbrev RegularOn (γ : C1Curve U J) (V : AlongSection γ) (s : Set ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ 1 (alongCoord γ V i) s

/-- Actual pointwise section operations on the genuine tangent fibers. -/
def scale (γ : C1Curve U J) (f : ℝ → ℝ) (V : AlongSection γ) : AlongSection γ :=
  fun t => f t • V t
def plus (γ : C1Curve U J) (V W : AlongSection γ) : AlongSection γ := fun t => V t + W t
def minus (γ : C1Curve U J) (V W : AlongSection γ) : AlongSection γ := fun t => V t - W t

theorem coord_scale (γ : C1Curve U J) (f : ℝ → ℝ) (V : AlongSection γ) (t : J) (i : Fin n) :
    alongCoord γ (scale γ f V) i t = f t * alongCoord γ V i t := by
  rw [alongCoord_read,alongCoord_read,scale,map_smul,Finsupp.smul_apply,smul_eq_mul]
theorem coord_plus (γ : C1Curve U J) (V W : AlongSection γ) (t : J) (i : Fin n) :
    alongCoord γ (plus γ V W) i t = alongCoord γ V i t+alongCoord γ W i t := by
  rw [alongCoord_read,alongCoord_read,alongCoord_read,plus,map_add,Finsupp.add_apply]
theorem coord_minus (γ : C1Curve U J) (V W : AlongSection γ) (t : J) (i : Fin n) :
    alongCoord γ (minus γ V W) i t = alongCoord γ V i t-alongCoord γ W i t := by
  rw [alongCoord_read,alongCoord_read,alongCoord_read,minus,map_sub,Finsupp.sub_apply]

theorem regular_scale (γ : C1Curve U J) {s : Set ℝ} (hs : s ⊆ J)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f s) (V : AlongSection γ) (hV : RegularOn γ V s) :
    RegularOn γ (scale γ f V) s := by
  intro i
  exact (hf.mul (hV i)).congr (fun t ht => coord_scale γ f V ⟨t,hs ht⟩ i)
theorem regular_plus (γ : C1Curve U J) {s : Set ℝ} (hs : s ⊆ J)
    (V W : AlongSection γ) (hV : RegularOn γ V s) (hW : RegularOn γ W s) :
    RegularOn γ (plus γ V W) s := by
  intro i
  exact ((hV i).add (hW i)).congr (fun t ht => coord_plus γ V W ⟨t,hs ht⟩ i)
theorem regular_minus (γ : C1Curve U J) {s : Set ℝ} (hs : s ⊆ J)
    (V W : AlongSection γ) (hV : RegularOn γ V s) (hW : RegularOn γ W s) :
    RegularOn γ (minus γ V W) s := by
  intro i
  exact ((hV i).sub (hW i)).congr (fun t ht => coord_minus γ V W ⟨t,hs ht⟩ i)

def pair (g : Metric U) (γ : C1Curve U J) (V W : AlongSection γ) (t : ℝ) : ℝ :=
  ∑ i, ∑ j, alongScalar γ (metricCoeff (metricTensor g) i j) t *
    alongCoord γ V i t * alongCoord γ W j t
def freeze (γ : C1Curve U J) (V : AlongSection γ) (t : J) : CoordinateConnection.Field U :=
  fun k => realScalar (alongCoord γ V k t)
theorem freeze_actual (γ : C1Curve U J) (V : AlongSection γ) (t : J) :
    realize (freeze γ V t) (point γ t) = V t := by
  apply (tangentBasis (point γ t)).repr.injective
  ext k
  rw [realize_coordinate,freeze,realScalar_apply,alongCoord_read]
theorem pair_actual (g : Metric U) (γ : C1Curve U J) (V W : AlongSection γ) (t : J) :
    pair g γ V W t = g.bilinear (point γ t) (V t) (W t) := by
  rw [←freeze_actual γ V t,←freeze_actual γ W t]
  change _ = (metricTensor g).bilinear (point γ t)
    (realize (freeze γ V t) (point γ t)) (realize (freeze γ W t) (point γ t))
  rw [←pairing_actual,pairing_components]
  simp only [pair,alongScalar_value,freeze,realScalar_apply]
theorem pair_regular (g : Metric U) (γ : C1Curve U J) {s : Set ℝ}
    (hs : s ⊆ J) (V W : AlongSection γ) (hV : RegularOn γ V s) (hW : RegularOn γ W s) :
    ContDiffOn ℝ 1 (pair g γ V W) s := by
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact (((alongScalar_c1 γ (metricCoeff (metricTensor g) i j)).mono hs).mul (hV i)).mul (hW j)
theorem pair_continuous (g : Metric U) (γ : C1Curve U J) {s : Set ℝ}
    (hs : s ⊆ J) (V W : AlongSection γ)
    (hV : ∀ i, ContinuousOn (alongCoord γ V i) s) (hW : ∀ i, ContinuousOn (alongCoord γ W i) s) :
    ContinuousOn (pair g γ V W) s := by
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j _
  exact ((((alongScalar_c1 γ (metricCoeff (metricTensor g) i j)).mono hs).continuousOn).mul (hV i)).mul (hW j)

/-- Within derivatives on the true closed pieces, including endpoints. -/
def covComp (c : Connection U) (γ : C1Curve U J) (s : Set ℝ) (V : AlongSection γ)
    (k : Fin n) (t : ℝ) : ℝ :=
  derivWithin (alongCoord γ V k) s t + ∑ i, ∑ j,
    alongScalar γ (coefficients c k i j) t * deriv γ.x t i * alongCoord γ V j t
def cov (c : Connection U) (γ : C1Curve U J) (s : Set ℝ) (V : AlongSection γ) : AlongSection γ :=
  sectionFromComponents γ (covComp c γ s V)
theorem cov_read (c : Connection U) (γ : C1Curve U J) (s : Set ℝ)
    (V : AlongSection γ) (t : J) (k : Fin n) :
    alongCoord γ (cov c γ s V) k t = covComp c γ s V k t := section_coordinates γ _ t k
theorem cov_agrees (c : Connection U) (γ : C1Curve U J) (s : Set ℝ)
    (V : AlongField γ) (t : J) (ht : s ∈ 𝓝 (t:ℝ)) :
    cov c γ s V.toFun t = covDerivative c γ V t := by
  apply (tangentBasis (point γ t)).repr.injective
  ext k
  rw [←alongCoord_read,cov_read,covDerivative_reading,covComponent,covComp,
    derivWithin_of_mem_nhds ht]
  simp only [alongScalar_value]
theorem cov_continuous (c : Connection U) (γ : C1Curve U J) {s : Set ℝ}
    (hs : s ⊆ J) (hd : UniqueDiffOn ℝ s) (V : AlongSection γ) (hV : RegularOn γ V s)
    (k : Fin n) : ContinuousOn (alongCoord γ (cov c γ s V) k) s := by
  apply ContinuousOn.congr _ (fun t ht => cov_read c γ s V ⟨t,hs ht⟩ k)
  unfold covComp
  apply ContinuousOn.add
  · exact (hV k).continuousOn_derivWithin hd le_rfl
  · apply continuousOn_finset_sum
    intro i _
    apply continuousOn_finset_sum
    intro j _
    have hvel : ContinuousOn (fun t => deriv γ.x t i) J :=
      (EuclideanSpace.proj i : Euclidean n →L[ℝ] ℝ).continuous.comp_continuousOn
        (γ.c1.continuousOn_deriv_of_isOpen J.isOpen le_rfl)
    exact ((((alongScalar_c1 γ (coefficients c k i j)).mono hs).continuousOn).mul
      (hvel.mono hs)).mul (hV j).continuousOn

def dFreeze (γ : C1Curve U J) (s : Set ℝ) (V : AlongSection γ) (t : J) :
    CoordinateConnection.Field U := fun k => realScalar (derivWithin (alongCoord γ V k) s t)
theorem freeze_direction (γ : C1Curve U J) (V : AlongSection γ) (t : J)
    (X : CoordinateConnection.Field U) (k : Fin n) :
    direction X (freeze γ V t k)=0 := by rw [freeze,direction_const]
theorem cov_freeze (c : Connection U) (γ : C1Curve U J) (s : Set ℝ)
    (V : AlongSection γ) (t : J) :
    cov c γ s V t = realize (dFreeze γ s V t +
      c.nabla (velocityField γ t) (freeze γ V t)) (point γ t) := by
  apply (tangentBasis (point γ t)).repr.injective
  ext k
  rw [←alongCoord_read,cov_read,realize_coordinate]
  unfold covComp
  simp only [alongScalar_value]
  change _ = dFreeze γ s V t k (point γ t) +
    c.nabla (velocityField γ t) (freeze γ V t) k (point γ t)
  rw [dFreeze,realScalar_apply,nabla_formula]
  change _ = _ + (ContMDiffMap.evalRingHom (point γ t))
    (direction (velocityField γ t) (freeze γ V t k) +
      ∑ i, ∑ j, velocityField γ t i * freeze γ V t j * coefficients c k i j)
  rw [freeze_direction]
  simp only [zero_add,map_sum,map_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change _ = velocityField γ t i (point γ t) * freeze γ V t j (point γ t) * coefficients c k i j (point γ t)
  rw [velocityField,freeze,realScalar_apply,realScalar_apply]
  ring
theorem spatial_pair (g : Metric U) (γ : C1Curve U J) (V W : AlongSection γ) (t : J) :
    direction (velocityField γ t)
      (pairing (metricTensor g) (freeze γ V t) (freeze γ W t)) (point γ t) =
    ∑ i, ∑ j, (∑ l, deriv γ.x t l * partialD l (metricCoeff (metricTensor g) i j) (point γ t)) *
      alongCoord γ V i t * alongCoord γ W j t := by
  rw [pairing,direction_sum]
  simp only [direction_sum,direction_mul,freeze_direction,mul_zero,add_zero]
  change (ContMDiffMap.evalRingHom (point γ t)) (∑ i, ∑ j, _) = _
  simp only [map_sum,map_mul,direction]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (∑ l, velocityField γ t l (point γ t) *
    partialD l (metricCoeff (metricTensor g) i j) (point γ t)) *
    freeze γ V t i (point γ t) * freeze γ W t j (point γ t) = _
  simp only [velocityField,freeze,realScalar_apply]
theorem pair_derivative_frozen (g : Metric U) (γ : C1Curve U J) {s : Set ℝ}
    (V W : AlongSection γ) (hV : RegularOn γ V s) (hW : RegularOn γ W s)
    (t : J) (ht : (t:ℝ) ∈ s) :
    HasDerivWithinAt (pair g γ V W)
      (direction (velocityField γ t)
        (pairing (metricTensor g) (freeze γ V t) (freeze γ W t)) (point γ t) +
       pairing (metricTensor g) (dFreeze γ s V t) (freeze γ W t) (point γ t) +
       pairing (metricTensor g) (freeze γ V t) (dFreeze γ s W t) (point γ t)) s t := by
  have hY (i : Fin n) := ((hV i).differentiableOn (by simp) _ ht).hasDerivWithinAt
  have hZ (i : Fin n) := ((hW i).differentiableOn (by simp) _ ht).hasDerivWithinAt
  have H : HasDerivWithinAt (pair g γ V W)
    (∑ i, ∑ j, (((∑ l, deriv γ.x t l * partialD l (metricCoeff (metricTensor g) i j) (point γ t)) *
      alongCoord γ V i t + alongScalar γ (metricCoeff (metricTensor g) i j) t *
      derivWithin (alongCoord γ V i) s t) * alongCoord γ W j t +
      alongScalar γ (metricCoeff (metricTensor g) i j) t * alongCoord γ V i t *
      derivWithin (alongCoord γ W j) s t)) s t :=
    HasDerivWithinAt.fun_sum (fun i _ => HasDerivWithinAt.fun_sum (fun j _ =>
      (((alongScalar_deriv γ (metricCoeff (metricTensor g) i j) t).hasDerivWithinAt).mul (hY i)).mul (hZ j)))
  convert H using 1
  rw [spatial_pair,pairing_components,pairing_components]
  simp only [alongScalar_value,freeze,dFreeze,realScalar_apply,add_mul,Finset.sum_add_distrib]
theorem pair_derivative (g : Metric U) (γ : C1Curve U J) {s : Set ℝ}
    (V W : AlongSection γ) (hV : RegularOn γ V s) (hW : RegularOn γ W s)
    (t : J) (ht : (t:ℝ) ∈ s) :
    HasDerivWithinAt (pair g γ V W)
      (g.bilinear (point γ t) (cov (leviCivita g) γ s V t) (W t)+
       g.bilinear (point γ t) (V t) (cov (leviCivita g) γ s W t)) s t := by
  let c := leviCivita g
  let p := point γ t
  let X := velocityField γ t
  let A := freeze γ V t
  let B := freeze γ W t
  let dA := dFreeze γ s V t
  let dB := dFreeze γ s W t
  have H := pair_derivative_frozen g γ V W hV hW t ht
  have hc := (leviCivita_properties g).2 X A B
  change direction X (pairing (metricTensor g) A B) =
    pairing (metricTensor g) (c.nabla X A) B+pairing (metricTensor g) A (c.nabla X B) at hc
  change HasDerivWithinAt (pair g γ V W)
    (direction X (pairing (metricTensor g) A B) p +
      pairing (metricTensor g) dA B p + pairing (metricTensor g) A dB p) s t at H
  rw [hc] at H
  rw [cov_freeze,cov_freeze,←freeze_actual γ V t,←freeze_actual γ W t]
  change HasDerivWithinAt (pair g γ V W)
    ((metricTensor g).bilinear p (realize (dA+c.nabla X A) p) (realize B p) +
      (metricTensor g).bilinear p (realize A p) (realize (dB+c.nabla X B) p)) s t
  rw [←pairing_actual,←pairing_actual,pairing_add_left,pairing_add_right]
  convert H using 1
  simp only [ContMDiffMap.coe_add,Pi.add_apply]
  ring

theorem cov_scale (c : Connection U) (γ : C1Curve U J) {s : Set ℝ}
    (hs : s ⊆ J) (hd : UniqueDiffOn ℝ s) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f s) (V : AlongSection γ) (hV : RegularOn γ V s)
    (t : J) (ht : (t:ℝ)∈s) :
    cov c γ s (scale γ f V) t =
      derivWithin f s t • V t + f t • cov c γ s V t := by
  apply (tangentBasis (point γ t)).repr.injective
  ext k
  simp only [map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [←alongCoord_read,←alongCoord_read,←alongCoord_read,cov_read,cov_read]
  unfold covComp
  have hF := ((hf.differentiableOn (by norm_num)) _ ht).hasDerivWithinAt
  have hA := ((hV k).differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have hD := ((hF.mul hA).congr_of_mem
    (fun r hr => coord_scale γ f V ⟨r,hs hr⟩ k) ht).derivWithin (hd _ ht)
  rw [hD]
  simp only [coord_scale]
  rw [mul_add,add_assoc,add_left_cancel_iff,Finset.mul_sum,add_left_cancel_iff]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem cov_plus (c : Connection U) (γ : C1Curve U J) {s : Set ℝ}
    (hs : s ⊆ J) (hd : UniqueDiffOn ℝ s) (V W : AlongSection γ)
    (hV : RegularOn γ V s) (hW : RegularOn γ W s) (t : J) (ht : (t:ℝ)∈s) :
    cov c γ s (plus γ V W) t = cov c γ s V t + cov c γ s W t := by
  apply (tangentBasis (point γ t)).repr.injective
  ext k
  rw [map_add,Finsupp.add_apply,←alongCoord_read,←alongCoord_read,←alongCoord_read,
    cov_read,cov_read,cov_read]
  unfold covComp
  have hA := ((hV k).differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have hB := ((hW k).differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have hD := ((hA.add hB).congr_of_mem
    (fun r hr => coord_plus γ V W ⟨r,hs hr⟩ k) ht).derivWithin (hd _ ht)
  rw [hD]
  simp only [coord_plus,mul_add,Finset.sum_add_distrib]
  ring

theorem cov_minus (c : Connection U) (γ : C1Curve U J) {s : Set ℝ}
    (hs : s ⊆ J) (hd : UniqueDiffOn ℝ s) (V W : AlongSection γ)
    (hV : RegularOn γ V s) (hW : RegularOn γ W s) (t : J) (ht : (t:ℝ)∈s) :
    cov c γ s (minus γ V W) t = cov c γ s V t - cov c γ s W t := by
  apply (tangentBasis (point γ t)).repr.injective
  ext k
  rw [map_sub,Finsupp.sub_apply,←alongCoord_read,←alongCoord_read,←alongCoord_read,
    cov_read,cov_read,cov_read]
  unfold covComp
  have hA := ((hV k).differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have hB := ((hW k).differentiableOn (by norm_num) _ ht).hasDerivWithinAt
  have hD := ((hA.sub hB).congr_of_mem
    (fun r hr => coord_minus γ V W ⟨r,hs hr⟩ k) ht).derivWithin (hd _ ht)
  rw [hD]
  simp only [coord_minus,mul_sub,Finset.sum_sub_distrib]
  ring

theorem cov_matches_open (c : Connection U) (γ : C1Curve U J) {s : Set ℝ}
    (hd : UniqueDiffOn ℝ s) (V : AlongField γ)
    (t : J) (ht : (t:ℝ)∈s) :
    cov c γ s V.toFun t = covDerivative c γ V t := by
  apply (tangentBasis (point γ t)).repr.injective
  ext k
  rw [←alongCoord_read,cov_read,covDerivative_reading,covComponent,covComp]
  have hD := (((V.c1 k).contDiffAt (J.isOpen.mem_nhds t.property)).differentiableAt
    (by norm_num)).hasDerivAt
  rw [hD.hasDerivWithinAt.derivWithin (hd _ ht)]
  simp only [alongScalar_value]

/-- The curvature endomorphism is applied to a real section of the actual
tangent bundle along this geodesic. -/
def alongCurvature (g : Metric U) (γ : C1Curve U J) (V : AlongSection γ) : AlongSection γ :=
  fun t => curvatureAt (leviCivita g) (point γ t) (V t) (curveVelocity γ t) (curveVelocity γ t)

theorem alongCurvature_read (g : Metric U) (γ : C1Curve U J) (V : AlongSection γ)
    (t : J) (k : Fin n) :
    alongCoord γ (alongCurvature g γ V) k t =
      curvatureAction (leviCivita g) γ t (fun i => alongCoord γ V i t) k := by
  rw [alongCoord_read,alongCurvature,curvatureAt_coordinate_read]
  unfold curvatureAction
  simp only [alongScalar_value,velocity_reading,alongCoord_read]

theorem alongCurvature_continuous (g : Metric U) (γ : C1Curve U J) {s : Set ℝ}
    (hs : s ⊆ J) (V : AlongSection γ) (hV : ∀ i, ContinuousOn (alongCoord γ V i) s)
    (k : Fin n) : ContinuousOn (alongCoord γ (alongCurvature g γ V) k) s := by
  apply ContinuousOn.congr (f := fun t => curvatureAction (leviCivita g) γ t (fun i => alongCoord γ V i t) k) _ (fun t ht => alongCurvature_read g γ V ⟨t,hs ht⟩ k)
  unfold curvatureAction
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j _
  apply continuousOn_finset_sum
  intro l _
  have hvel (i : Fin n) : ContinuousOn (fun t => deriv γ.x t i) J :=
    (EuclideanSpace.proj i : Euclidean n →L[ℝ] ℝ).continuous.comp_continuousOn
      (γ.c1.continuousOn_deriv_of_isOpen J.isOpen le_rfl)
  exact ((((hV i).mul ((hvel j).mono hs)).mul ((hvel l).mono hs)).mul
    ((alongScalar_c1 γ (curvatureMatrix (leviCivita g) i j k l)).continuousOn.mono hs))

/-- Actual curvature operator is self-adjoint in the genuine Riemannian
metric, by the previously verified skew and Bianchi identities. -/
theorem curvature_self_adjoint (g : Metric U) (p : U)
    (v t w : Tangent (Euclidean n) p) :
    curvature4 g p v t t w = curvature4 g p w t t v := by
  have h1 := curvature4_last_skew g p v t t w
  have h2 := curvature4_first_skew g p t w v t
  have h3 := curvature4_last_skew g p w t v t
  have h4 := curvature4_cyclic g p v t w t
  have h5 := curvature4_last_skew g p w v t t
  linarith

/-- Index density as the actual two pairings in (14.1), on each true
interval piece. Values of total coordinate functions outside J are irrelevant. -/
def density (g : Metric U) (γ : C1Curve U J) (s : Set ℝ)
    (V W : AlongSection γ) (t : ℝ) : ℝ :=
  pair g γ (cov (leviCivita g) γ s V) (cov (leviCivita g) γ s W) t -
    pair g γ (alongCurvature g γ V) W t

theorem density_actual (g : Metric U) (γ : C1Curve U J) (s : Set ℝ)
    (V W : AlongSection γ) (t : J) :
    density g γ s V W t =
      g.bilinear (point γ t) (cov (leviCivita g) γ s V t) (cov (leviCivita g) γ s W t) -
      curvature4 g (point γ t) (V t) (curveVelocity γ t) (curveVelocity γ t) (W t) := by
  rw [density,pair_actual,pair_actual,alongCurvature,curvature4]

theorem density_continuous (g : Metric U) (γ : C1Curve U J) {s : Set ℝ}
    (hs : s ⊆ J) (hd : UniqueDiffOn ℝ s) (V W : AlongSection γ)
    (hV : RegularOn γ V s) (hW : RegularOn γ W s) :
    ContinuousOn (density g γ s V W) s := by
  exact (pair_continuous g γ hs _ _ (cov_continuous _ _ hs hd V hV)
    (cov_continuous _ _ hs hd W hW)).sub (pair_continuous g γ hs _ _
      (alongCurvature_continuous _ _ hs V (fun i => (hV i).continuousOn))
      (fun i => (hW i).continuousOn))

theorem density_symmetric (g : Metric U) (γ : C1Curve U J) (s : Set ℝ)
    (V W : AlongSection γ) (t : J) :
    density g γ s V W t = density g γ s W V t := by
  rw [density_actual,density_actual,g.symmetric,curvature_self_adjoint]

theorem density_add_left (g : Metric U) (γ : C1Curve U J) {s : Set ℝ}
    (hs : s ⊆ J) (hd : UniqueDiffOn ℝ s) (V W Z : AlongSection γ)
    (hV : RegularOn γ V s) (hW : RegularOn γ W s) (t : J) (ht : (t:ℝ) ∈ s) :
    density g γ s (plus γ V W) Z t = density g γ s V Z t + density g γ s W Z t := by
  rw [density_actual,density_actual,density_actual,cov_plus _ _ hs hd _ _ hV hW t ht,
    plus,curvature4_add_first,map_add,LinearMap.add_apply]
  ring

theorem density_add_right (g : Metric U) (γ : C1Curve U J) {s : Set ℝ}
    (hs : s ⊆ J) (hd : UniqueDiffOn ℝ s) (Z V W : AlongSection γ)
    (hV : RegularOn γ V s) (hW : RegularOn γ W s) (t : J) (ht : (t:ℝ) ∈ s) :
    density g γ s Z (plus γ V W) t = density g γ s Z V t + density g γ s Z W t := by
  rw [density_symmetric g γ s Z, density_add_left g γ hs hd V W Z hV hW t ht,
    density_symmetric g γ s V Z,density_symmetric g γ s W Z]


def unitSpeedOn (g : Metric U) (γ : C1Curve U J) (s : Set ℝ) : Prop :=
  ∀ t : J, (t : ℝ)∈s → g.bilinear (point γ t) (curveVelocity γ t) (curveVelocity γ t)=1

def normalOn (g : Metric U) (γ : C1Curve U J) (W : AlongSection γ) (s : Set ℝ) : Prop :=
  ∀ t : J, (t : ℝ)∈s → g.bilinear (point γ t) (W t) (curveVelocity γ t)=0

theorem velocity_regular (γ : C2Curve U J) {s : Set ℝ} (hs : s ⊆ J) :
    RegularOn γ.toC1Curve (curveVelocity γ.toC1Curve) s := by
  intro i
  have H := (velocityAlong γ).c1 i
  rw [show (velocityAlong γ).toFun = curveVelocity γ.toC1Curve from funext (velocityAlong_actual γ)] at H
  exact H.mono hs

theorem cov_velocity (g : Metric U) (γ : C2Curve U J) (hg : IsGeodesic g γ)
    {s : Set ℝ} (hd : UniqueDiffOn ℝ s) (t : J) (ht : (t:ℝ)∈s) :
    cov (leviCivita g) γ.toC1Curve s (curveVelocity γ.toC1Curve) t = 0 := by
  rw [←show (velocityAlong γ).toFun = curveVelocity γ.toC1Curve from funext (velocityAlong_actual γ)]
  rw [cov_matches_open _ _ hd _ _ ht]
  exact hg t

theorem normal_cov_normal (g : Metric U) (γ : C2Curve U J) (hg : IsGeodesic g γ)
    {s : Set ℝ} (hs : s ⊆ J) (hd : UniqueDiffOn ℝ s) (W : AlongSection γ.toC1Curve)
    (hW : RegularOn γ.toC1Curve W s) (hN : normalOn g γ.toC1Curve W s)
    (t : J) (ht : (t:ℝ)∈s) :
    g.bilinear (point γ.toC1Curve t) (cov (leviCivita g) γ.toC1Curve s W t)
      (curveVelocity γ.toC1Curve t) = 0 := by
  have h := pair_derivative g γ.toC1Curve W (curveVelocity γ.toC1Curve)
    hW (velocity_regular γ hs) t ht
  rw [cov_velocity g γ hg hd t ht,LinearMap.map_zero,add_zero] at h
  have hzero : HasDerivWithinAt (pair g γ.toC1Curve W (curveVelocity γ.toC1Curve)) 0 s t :=
    (hasDerivWithinAt_const _ _ (0:ℝ)).congr_of_mem (fun x hx => by
      rw [show pair g γ.toC1Curve W (curveVelocity γ.toC1Curve) x =
        _ from pair_actual g γ.toC1Curve W (curveVelocity γ.toC1Curve) ⟨x,hs hx⟩]
      exact hN ⟨x,hs hx⟩ hx) ht
  exact (h.derivWithin (hd _ ht)).symm.trans (hzero.derivWithin (hd _ ht))

theorem cov_tangent_scale (g : Metric U) (γ : C2Curve U J) (hg : IsGeodesic g γ)
    {s : Set ℝ} (hs : s ⊆ J) (hd : UniqueDiffOn ℝ s) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f s) (t : J) (ht : (t:ℝ)∈s) :
    cov (leviCivita g) γ.toC1Curve s (scale γ.toC1Curve f (curveVelocity γ.toC1Curve)) t =
      derivWithin f s t • curveVelocity γ.toC1Curve t := by
  rw [cov_scale _ _ hs hd _ hf _ (velocity_regular γ hs) t ht,
    cov_velocity g γ hg hd t ht,smul_zero,add_zero]

theorem tangent_density (g : Metric U) (γ : C2Curve U J) (hg : IsGeodesic g γ)
    {s : Set ℝ} (hs : s ⊆ J) (hd : UniqueDiffOn ℝ s) (hu : unitSpeedOn g γ.toC1Curve s)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f s) (t : J) (ht : (t:ℝ)∈s) :
    density g γ.toC1Curve s (scale γ.toC1Curve f (curveVelocity γ.toC1Curve))
      (scale γ.toC1Curve f (curveVelocity γ.toC1Curve)) t = (derivWithin f s t)^2 := by
  rw [density_actual,cov_tangent_scale g γ hg hs hd f hf t ht,scale,curvature4_smul_first,
    curvature4_smul_fourth]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [hu t ht,curvature4_first_same]
  ring

theorem mixed_density_zero (g : Metric U) (γ : C2Curve U J) (hg : IsGeodesic g γ)
    {s : Set ℝ} (hs : s ⊆ J) (hd : UniqueDiffOn ℝ s)
    (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f s) (W : AlongSection γ.toC1Curve)
    (hW : RegularOn γ.toC1Curve W s) (hN : normalOn g γ.toC1Curve W s)
    (t : J) (ht : (t:ℝ)∈s) :
    density g γ.toC1Curve s (scale γ.toC1Curve f (curveVelocity γ.toC1Curve)) W t = 0 := by
  rw [density_actual,cov_tangent_scale g γ hg hs hd f hf t ht,scale,curvature4_smul_first,
    curvature4_first_same,mul_zero,sub_zero,map_smul,LinearMap.smul_apply,smul_eq_mul,
    g.symmetric (point γ.toC1Curve t),normal_cov_normal g γ hg hs hd W hW hN t ht,mul_zero]

/-- Tangent-normal decomposition of an arbitrary true field, retaining C¹
regularity on every closed piece and actual zero endpoint values. -/
def tangentCoeff (g : Metric U) (γ : C1Curve U J) (Y : AlongSection γ) : ℝ → ℝ :=
  pair g γ Y (curveVelocity γ)
def tangentPart (g : Metric U) (γ : C1Curve U J) (Y : AlongSection γ) : AlongSection γ :=
  scale γ (tangentCoeff g γ Y) (curveVelocity γ)
def normalPart (g : Metric U) (γ : C1Curve U J) (Y : AlongSection γ) : AlongSection γ :=
  minus γ Y (tangentPart g γ Y)

theorem tangentCoeff_regular (g : Metric U) (γ : C2Curve U J) {s : Set ℝ}
    (hs : s ⊆ J) (Y : AlongSection γ.toC1Curve) (hY : RegularOn γ.toC1Curve Y s) :
    ContDiffOn ℝ 1 (tangentCoeff g γ.toC1Curve Y) s :=
  pair_regular g γ.toC1Curve hs Y _ hY (velocity_regular γ hs)

theorem tangentPart_regular (g : Metric U) (γ : C2Curve U J) {s : Set ℝ}
    (hs : s ⊆ J) (Y : AlongSection γ.toC1Curve) (hY : RegularOn γ.toC1Curve Y s) :
    RegularOn γ.toC1Curve (tangentPart g γ.toC1Curve Y) s :=
  regular_scale γ.toC1Curve hs _ (tangentCoeff_regular g γ hs Y hY) _ (velocity_regular γ hs)
theorem normalPart_regular (g : Metric U) (γ : C2Curve U J) {s : Set ℝ}
    (hs : s ⊆ J) (Y : AlongSection γ.toC1Curve) (hY : RegularOn γ.toC1Curve Y s) :
    RegularOn γ.toC1Curve (normalPart g γ.toC1Curve Y) s :=
  regular_minus γ.toC1Curve hs Y _ hY (tangentPart_regular g γ hs Y hY)

theorem decomp (g : Metric U) (γ : C1Curve U J) (Y : AlongSection γ) :
    plus γ (tangentPart g γ Y) (normalPart g γ Y) = Y := by
  funext t
  simp only [plus,normalPart,minus]
  abel

theorem normalPart_normal (g : Metric U) (γ : C1Curve U J) {s : Set ℝ}
    (hu : unitSpeedOn g γ s) (Y : AlongSection γ) :
    normalOn g γ (normalPart g γ Y) s := by
  intro t ht
  rw [normalPart,minus,tangentPart,scale,map_sub,LinearMap.sub_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul,hu t ht,tangentCoeff,pair_actual,mul_one,sub_self]

theorem decomp_zero (g : Metric U) (γ : C1Curve U J) (Y : AlongSection γ) (t : J)
    (h : Y t = 0) :
    tangentCoeff g γ Y t=0 ∧ tangentPart g γ Y t=0 ∧ normalPart g γ Y t=0 := by
  have hf : tangentCoeff g γ Y t=0 := by rw [tangentCoeff,pair_actual,h,map_zero,LinearMap.zero_apply]
  have hT : tangentPart g γ Y t=0 := by rw [tangentPart,scale,hf,zero_smul]
  exact ⟨hf,hT,by rw [normalPart,minus,h,hT,sub_zero]⟩

theorem density_decomp (g : Metric U) (γ : C2Curve U J) (hg : IsGeodesic g γ)
    {s : Set ℝ} (hs : s ⊆ J) (hd : UniqueDiffOn ℝ s) (hu : unitSpeedOn g γ.toC1Curve s)
    (Y : AlongSection γ.toC1Curve) (hY : RegularOn γ.toC1Curve Y s)
    (t : J) (ht : (t:ℝ)∈s) :
    density g γ.toC1Curve s Y Y t =
      (derivWithin (tangentCoeff g γ.toC1Curve Y) s t)^2 +
      density g γ.toC1Curve s (normalPart g γ.toC1Curve Y) (normalPart g γ.toC1Curve Y) t := by
  let T := tangentPart g γ.toC1Curve Y
  let N := normalPart g γ.toC1Curve Y
  have hT := tangentPart_regular g γ hs Y hY
  have hN := normalPart_regular g γ hs Y hY
  have hTN : density g γ.toC1Curve s T N t = 0 :=
    mixed_density_zero g γ hg hs hd _ (tangentCoeff_regular g γ hs Y hY) N hN
      (normalPart_normal g γ.toC1Curve hu Y) t ht
  have hTT : density g γ.toC1Curve s T T t = _ :=
    tangent_density g γ hg hs hd hu _ (tangentCoeff_regular g γ hs Y hY) t ht
  calc
    density g γ.toC1Curve s Y Y t =
      density g γ.toC1Curve s (plus γ.toC1Curve T N) (plus γ.toC1Curve T N) t := by rw [decomp]
    _ = _ := by
      rw [density_add_left _ _ hs hd _ _ _ hT hN t ht,
        density_add_right _ _ hs hd _ _ _ hT hN t ht,
        density_add_right _ _ hs hd _ _ _ hT hN t ht,
        hTT,hTN,density_symmetric g γ.toC1Curve s N T,hTN]
      ring

/-- Actual index of one closed C¹ piece. Derivatives at folds are within
each particular interval, not artificially assumed to agree across a fold. -/
def pieceIndex (g : Metric U) (γ : C1Curve U J) (a b : ℝ) (V W : AlongSection γ) : ℝ :=
  ∫ t in a..b, density g γ (Icc a b) V W t

def tangentEnergy (a b : ℝ) (f : ℝ→ℝ) : ℝ :=
  ∫ t in a..b, (derivWithin f (Icc a b) t)^2

theorem piece_integrable (g : Metric U) (γ : C1Curve U J) {a b : ℝ}
    (hab : a<b) (hs : Icc a b ⊆ J) (V W : AlongSection γ)
    (hV : RegularOn γ V (Icc a b)) (hW : RegularOn γ W (Icc a b)) :
    IntervalIntegrable (density g γ (Icc a b) V W) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab.le]
  exact density_continuous g γ hs (uniqueDiffOn_Icc hab) V W hV hW

theorem tangentEnergy_integrable {a b : ℝ} (hab : a<b) (f : ℝ→ℝ)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    IntervalIntegrable (fun t => (derivWithin f (Icc a b) t)^2) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab.le]
  exact (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).pow 2

theorem tangentEnergy_nonneg {a b : ℝ} (hab : a≤b) (f : ℝ→ℝ) :
    0≤tangentEnergy a b f :=
  intervalIntegral.integral_nonneg_of_forall hab (fun _ => sq_nonneg _)

theorem piece_symm (g : Metric U) (γ : C1Curve U J) {a b : ℝ}
    (hab : a≤b) (hs : Icc a b ⊆ J) (V W : AlongSection γ) :
    pieceIndex g γ a b V W = pieceIndex g γ a b W V := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  exact fun t ht => density_symmetric g γ (Icc a b) V W ⟨t,hs ht⟩

theorem piece_tangent (g : Metric U) (γ : C2Curve U J) (hg : IsGeodesic g γ)
    {a b : ℝ} (hab : a<b) (hs : Icc a b ⊆ J) (hu : unitSpeedOn g γ.toC1Curve (Icc a b))
    (f : ℝ→ℝ) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    pieceIndex g γ.toC1Curve a b (scale γ.toC1Curve f (curveVelocity γ.toC1Curve))
      (scale γ.toC1Curve f (curveVelocity γ.toC1Curve)) = tangentEnergy a b f := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab.le]
  exact fun t ht => tangent_density g γ hg hs (uniqueDiffOn_Icc hab) hu f hf ⟨t,hs ht⟩ ht

theorem piece_mixed (g : Metric U) (γ : C2Curve U J) (hg : IsGeodesic g γ)
    {a b : ℝ} (hab : a<b) (hs : Icc a b ⊆ J)
    (f : ℝ→ℝ) (hf : ContDiffOn ℝ 1 f (Icc a b)) (W : AlongSection γ.toC1Curve)
    (hW : RegularOn γ.toC1Curve W (Icc a b)) (hN : normalOn g γ.toC1Curve W (Icc a b)) :
    pieceIndex g γ.toC1Curve a b (scale γ.toC1Curve f (curveVelocity γ.toC1Curve)) W = 0 := by
  rw [pieceIndex,←intervalIntegral.integral_zero]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab.le]
  exact fun t ht => mixed_density_zero g γ hg hs (uniqueDiffOn_Icc hab) f hf W hW hN ⟨t,hs ht⟩ ht

theorem piece_decomp (g : Metric U) (γ : C2Curve U J) (hg : IsGeodesic g γ)
    {a b : ℝ} (hab : a<b) (hs : Icc a b ⊆ J) (hu : unitSpeedOn g γ.toC1Curve (Icc a b))
    (Y : AlongSection γ.toC1Curve) (hY : RegularOn γ.toC1Curve Y (Icc a b)) :
    pieceIndex g γ.toC1Curve a b Y Y = tangentEnergy a b (tangentCoeff g γ.toC1Curve Y) +
    pieceIndex g γ.toC1Curve a b (normalPart g γ.toC1Curve Y) (normalPart g γ.toC1Curve Y) := by
  have hN := normalPart_regular g γ hs Y hY
  rw [pieceIndex,tangentEnergy,pieceIndex,←intervalIntegral.integral_add
    (tangentEnergy_integrable hab _ (tangentCoeff_regular g γ hs Y hY))
    (piece_integrable g γ.toC1Curve hab hs _ _ hN hN)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab.le]
  exact fun t ht => density_decomp g γ hg hs (uniqueDiffOn_Icc hab) hu Y hY ⟨t,hs ht⟩ ht


/-- Arbitrary finite ordered closed subdivisions of one actual time interval.
The pieces all use one true section, so the values at shared endpoints
agree. C¹ regularity is only required separately on each closed piece. -/
inductive Partition (J : Opens ℝ) : ℝ → ℝ → Type
  | nil (a : ℝ) : Partition J a a
  | cons {a b d : ℝ} (hab : a < b) (hs : Icc a b ⊆ J) (tail : Partition J b d) : Partition J a d

def piecewiseRegular (γ : C1Curve U J) {a b : ℝ} (P : Partition J a b) (V : AlongSection γ) : Prop :=
  match P with
  | .nil _ => True
  | @Partition.cons _ a b _ _ _ tail => RegularOn γ V (Icc a b) ∧ piecewiseRegular γ tail V

def scalarRegular {a b : ℝ} (P : Partition J a b) (f : ℝ→ℝ) : Prop :=
  match P with
  | .nil _ => True
  | @Partition.cons _ a b _ _ _ tail => ContDiffOn ℝ 1 f (Icc a b) ∧ scalarRegular tail f

def piecewiseUnit (g : Metric U) (γ : C1Curve U J) {a b : ℝ} (P : Partition J a b) : Prop :=
  match P with
  | .nil _ => True
  | @Partition.cons _ a b _ _ _ tail => unitSpeedOn g γ (Icc a b) ∧ piecewiseUnit g γ tail

def piecewiseNormal (g : Metric U) (γ : C1Curve U J) {a b : ℝ}
    (P : Partition J a b) (V : AlongSection γ) : Prop :=
  match P with
  | .nil _ => True
  | @Partition.cons _ a b _ _ _ tail => normalOn g γ V (Icc a b) ∧ piecewiseNormal g γ tail V

/-- Genuine index form for continuous piecewise C¹ fields, (14.1). -/
def index (g : Metric U) (γ : C1Curve U J) {a b : ℝ} (P : Partition J a b)
    (V W : AlongSection γ) : ℝ :=
  match P with
  | .nil _ => 0
  | @Partition.cons _ a b _ _ _ tail => pieceIndex g γ a b V W + index g γ tail V W

def energy {a b : ℝ} (P : Partition J a b) (f : ℝ→ℝ) : ℝ :=
  match P with
  | .nil _ => 0
  | @Partition.cons _ a b _ _ _ tail => tangentEnergy a b f + energy tail f

theorem energy_nonnegative {a b : ℝ} (P : Partition J a b) (f : ℝ→ℝ) :
    0≤energy P f := by
  induction P with
  | nil => rfl
  | @cons a b d hab hs tail ih => exact add_nonneg (tangentEnergy_nonneg hab.le f) ih

/-- Math Workspace anchor: h-efc86753b908b970 -/
theorem index_symmetric (g : Metric U) (γ : C1Curve U J) {a b : ℝ} (P : Partition J a b)
    (V W : AlongSection γ) : index g γ P V W = index g γ P W V := by
  induction P with
  | nil => rfl
  | @cons a b d hab hs tail ih =>
    exact congrArg₂ (·+·) (piece_symm g γ hab.le hs V W) ih

/-- Math Workspace anchor: h-efc86753b908b970 -/
theorem index_tangent (g : Metric U) (γ : C2Curve U J) (hg : IsGeodesic g γ)
    {a b : ℝ} (P : Partition J a b) (hu : piecewiseUnit g γ.toC1Curve P)
    (f : ℝ→ℝ) (hf : scalarRegular P f) :
    index g γ.toC1Curve P (scale γ.toC1Curve f (curveVelocity γ.toC1Curve))
      (scale γ.toC1Curve f (curveVelocity γ.toC1Curve)) = energy P f := by
  induction P with
  | nil => rfl
  | @cons a b d hab hs tail ih =>
    exact congrArg₂ (·+·) (piece_tangent g γ hg hab hs hu.1 f hf.1) (ih hu.2 hf.2)

/-- Math Workspace anchor: h-efc86753b908b970 -/
theorem index_mixed (g : Metric U) (γ : C2Curve U J) (hg : IsGeodesic g γ)
    {a b : ℝ} (P : Partition J a b) (f : ℝ→ℝ) (hf : scalarRegular P f)
    (W : AlongSection γ.toC1Curve) (hW : piecewiseRegular γ.toC1Curve P W)
    (hN : piecewiseNormal g γ.toC1Curve P W) :
    index g γ.toC1Curve P (scale γ.toC1Curve f (curveVelocity γ.toC1Curve)) W = 0 := by
  induction P with
  | nil => rfl
  | @cons a b d hab hs tail ih =>
    change pieceIndex g γ.toC1Curve a b _ W + index g γ.toC1Curve tail _ W = 0
    rw [piece_mixed g γ hg hab hs f hf.1 W hW.1 hN.1,ih hf.2 hW.2 hN.2,add_zero]

theorem normalPart_piecewise_regular (g : Metric U) (γ : C2Curve U J) {a b : ℝ}
    (P : Partition J a b) (Y : AlongSection γ.toC1Curve) (hY : piecewiseRegular γ.toC1Curve P Y) :
    piecewiseRegular γ.toC1Curve P (normalPart g γ.toC1Curve Y) := by
  induction P with
  | nil => trivial
  | @cons a b d hab hs tail ih => exact ⟨normalPart_regular g γ hs Y hY.1,ih hY.2⟩

theorem normalPart_piecewise_normal (g : Metric U) (γ : C1Curve U J) {a b : ℝ}
    (P : Partition J a b) (hu : piecewiseUnit g γ P) (Y : AlongSection γ) :
    piecewiseNormal g γ P (normalPart g γ Y) := by
  induction P with
  | nil => trivial
  | @cons a b d hab hs tail ih => exact ⟨normalPart_normal g γ hu.1 Y,ih hu.2⟩

/-- Math Workspace anchor: h-efc86753b908b970 -/
theorem index_decomp (g : Metric U) (γ : C2Curve U J) (hg : IsGeodesic g γ)
    {a b : ℝ} (P : Partition J a b) (hu : piecewiseUnit g γ.toC1Curve P)
    (Y : AlongSection γ.toC1Curve) (hY : piecewiseRegular γ.toC1Curve P Y) :
    index g γ.toC1Curve P Y Y = energy P (tangentCoeff g γ.toC1Curve Y) +
      index g γ.toC1Curve P (normalPart g γ.toC1Curve Y) (normalPart g γ.toC1Curve Y) := by
  induction P with
  | nil => simp [index,energy]
  | @cons a b d hab hs tail ih =>
    simp only [index,energy]
    rw [piece_decomp g γ hg hab hs hu.1 Y hY.1,ih hu.2 hY.2]
    ring

/-- Math Workspace anchor: h-efc86753b908b970
A nonzero negative index direction needs no tangential component:
the actual normal projection retains both end values, regularity and
strictly negative index for the same true finite subdivision. -/
theorem negative_normal (g : Metric U) (γ : C2Curve U J) (hg : IsGeodesic g γ)
    {a b : J} (P : Partition J a b) (hu : piecewiseUnit g γ.toC1Curve P)
    (Y : AlongSection γ.toC1Curve) (hY : piecewiseRegular γ.toC1Curve P Y)
    (ha : Y a=0) (hb : Y b=0) (hneg : index g γ.toC1Curve P Y Y < 0) :
    ∃ W : AlongSection γ.toC1Curve, piecewiseRegular γ.toC1Curve P W ∧
      piecewiseNormal g γ.toC1Curve P W ∧ W a=0 ∧ W b=0 ∧
      index g γ.toC1Curve P W W < 0 := by
  refine ⟨normalPart g γ.toC1Curve Y,normalPart_piecewise_regular g γ P Y hY,
    normalPart_piecewise_normal g γ.toC1Curve P hu Y,(decomp_zero g γ.toC1Curve Y a ha).2.2,
    (decomp_zero g γ.toC1Curve Y b hb).2.2,?_⟩
  have h := index_decomp g γ hg P hu Y hY
  have H := energy_nonnegative P (tangentCoeff g γ.toC1Curve Y)
  linarith


/-- Constant sectional curvature is stated using the true earlier definition
on every genuine two-dimensional tangent subspace. -/
def constantSectional (g : Metric U) (K : ℝ) : Prop :=
  ∀ (p : U) (σ : SectionPlane p), sectionalCurvature g p σ = K

theorem normal_curvature_quadratic (g : Metric U) (K : ℝ) (hK : constantSectional g K)
    (p : U) (v T : Tangent (Euclidean n) p) (hT : g.bilinear p T T=1)
    (hN : g.bilinear p v T=0) :
    curvature4 g p v T T v=K*g.bilinear p v v := by
  by_cases hv : v=0
  · subst v
    have H := curvature4_smul_first g p (0:ℝ) T T T 0
    simpa using H
  let b : Fin 2 → Tangent (Euclidean n) p := ![v,T]
  have hpos := g.positive p v hv
  have hli : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro w hw
    rw [Fin.sum_univ_two] at hw
    change w 0 • v+w 1 • T=0 at hw
    have H₀ := congrArg (fun z => g.bilinear p z v) hw
    have H₁ := congrArg (fun z => g.bilinear p z T) hw
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.zero_apply,
      map_zero,smul_eq_mul,g.symmetric p T v,hN,hT,mul_zero,mul_one,add_zero,zero_add] at H₀ H₁
    have hz : w 0=0 := (mul_eq_zero.mp H₀).resolve_right hpos.ne'
    intro i
    fin_cases i
    · exact hz
    · exact H₁
  let B := Basis.span hli
  let σ : SectionPlane p := ⟨Submodule.span ℝ (Set.range b),by
    rw [Module.finrank_eq_card_basis B]; simp⟩
  have h := sectionalCurvature_eq g p σ B
  rw [hK] at h
  change K=sectionalRatio g p (↑(Basis.span hli 0)) (↑(Basis.span hli 1)) at h
  rw [Basis.coe_span_apply hli 0,Basis.coe_span_apply hli 1] at h
  change K=sectionalRatio g p v T at h
  rw [sectionalRatio,gramDet,hT,hN,mul_one,zero_pow (by decide : (2:ℕ)≠0),sub_zero] at h
  exact (eq_div_iff hpos.ne').mp h |>.symm

theorem normal_curvature_bilinear (g : Metric U) (K : ℝ) (hK : constantSectional g K)
    (p : U) (v T w : Tangent (Euclidean n) p) (hT : g.bilinear p T T=1)
    (hv : g.bilinear p v T=0) (hw : g.bilinear p w T=0) :
    curvature4 g p v T T w=K*g.bilinear p v w := by
  have hsum : g.bilinear p (v+w) T=0 := by
    rw [map_add,LinearMap.add_apply,hv,hw,add_zero]
  have h₁ := normal_curvature_quadratic g K hK p (v+w) T hT hsum
  have h₂ := normal_curvature_quadratic g K hK p v T hT hv
  have h₃ := normal_curvature_quadratic g K hK p w T hT hw
  simp only [curvature4_add_first,curvature4_add_fourth,map_add,LinearMap.add_apply] at h₁
  rw [curvature_self_adjoint g p w T v,g.symmetric p w v] at h₁
  linarith

/-- Math Workspace anchor: h-b1007024caf16f7b -/
theorem normal_curvature_vector (g : Metric U) (K : ℝ) (hK : constantSectional g K)
    (p : U) (v T : Tangent (Euclidean n) p) (hT : g.bilinear p T T=1)
    (hv : g.bilinear p v T=0) :
    curvatureAt (leviCivita g) p v T T = K • v := by
  let d := curvatureAt (leviCivita g) p v T T - K • v
  have hd : g.bilinear p d T=0 := by
    rw [show d = _ from rfl,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,curvature_pair_same_zero,hv,mul_zero,sub_zero]
  have h := normal_curvature_bilinear g K hK p v T d hT hv hd
  have hd₂ : g.bilinear p d d = 0 := by
    change g.bilinear p (curvatureAt (leviCivita g) p v T T-K • v) d=0
    rw [show g.bilinear p (curvatureAt (leviCivita g) p v T T-K • v) =
      g.bilinear p (curvatureAt (leviCivita g) p v T T)-g.bilinear p (K • v) from map_sub _ _ _,
      LinearMap.sub_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    change curvature4 g p v T T d - K*g.bilinear p v d=0
    linarith
  by_contra hn
  have hne : d≠0 := sub_ne_zero.mpr hn
  exact (g.positive p d hne).ne' hd₂

def sineCoeff (L : ℝ) (t : ℝ) : ℝ := Real.sin ((Real.pi/L)*t)
theorem sineCoeff_smooth (L : ℝ) : ContDiff ℝ ∞ (sineCoeff L) := by
  unfold sineCoeff
  fun_prop
theorem sineCoeff_derivative (L t : ℝ) : HasDerivAt (sineCoeff L)
    ((Real.pi/L)*Real.cos ((Real.pi/L)*t)) t := by
  unfold sineCoeff
  convert (((hasDerivAt_id' t).const_mul (Real.pi/L)).sin) using 1
  ring

theorem sineCoeff_zero {L : ℝ} (hL : 0<L) : sineCoeff L 0=0 ∧ sineCoeff L L=0 := by
  have he : Real.pi/L*L=Real.pi := by field_simp [hL.ne']
  simp [sineCoeff,he]

def sineField (γ : C1Curve U J) (L : ℝ) (N : AlongSection γ) : AlongSection γ :=
  scale γ (sineCoeff L) N
/-- True globally smooth along-field where the source's normal field is smooth. -/
def smoothSineField (γ : C1Curve U J) (L : ℝ) (N : SmoothAlongField γ) :
    SmoothAlongField γ :=
  ⟨sineField γ L N.toFun,fun i => ((sineCoeff_smooth L).contDiffOn.mul (N.smooth i)).congr
    (fun t ht => coord_scale γ (sineCoeff L) N.toFun ⟨t,ht⟩ i)⟩

omit [Nonempty ↥U] in
/-- Math Workspace anchor: h-b1007024caf16f7b -/
theorem sine_endpoints (γ : C1Curve U J) {L : ℝ} (hL : 0<L)
    (a b : J) (ha : (a:ℝ)=0) (hb : (b:ℝ)=L) (N : AlongSection γ) :
    sineField γ L N a=0 ∧ sineField γ L N b=0 := by
  simp [sineField,scale,ha,hb,(sineCoeff_zero hL).1,(sineCoeff_zero hL).2]

/-- Math Workspace anchor: h-b1007024caf16f7b -/
theorem sine_density (g : Metric U) (γ : C1Curve U J) (K : ℝ) (hK : constantSectional g K)
    {s : Set ℝ} (hs : s ⊆ J) (hd : UniqueDiffOn ℝ s) (hu : unitSpeedOn g γ s)
    (N : AlongSection γ) (hN : RegularOn γ N s) (ho : normalOn g γ N s)
    (hunit : ∀ t : J, (t:ℝ)∈s → g.bilinear (point γ t) (N t) (N t)=1)
    (hparallel : ∀ t : J, (t:ℝ)∈s → cov (leviCivita g) γ s N t=0)
    (L : ℝ) (t : J) (ht : (t:ℝ)∈s) :
    density g γ s (sineField γ L N) (sineField γ L N) t =
      (Real.pi/L)^2 * (Real.cos ((Real.pi/L)*t))^2-K*(Real.sin ((Real.pi/L)*t))^2 := by
  rw [density_actual,sineField,cov_scale _ _ hs hd _ ((sineCoeff_smooth L).of_le (by simp)).contDiffOn N hN t ht,
    hparallel t ht,smul_zero,add_zero,(sineCoeff_derivative L t).hasDerivWithinAt.derivWithin (hd _ ht),
    scale,curvature4_smul_first,curvature4_smul_fourth,normal_curvature_quadratic g K hK _
      (N t) (curveVelocity γ t) (hu t ht) (ho t ht),hunit t ht]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hunit t ht,sineCoeff]
  ring

theorem sine_square_integral {L : ℝ} (hL : 0<L) :
    (∫ t in 0..L, Real.sin ((Real.pi/L)*t)^2)=L/2 := by
  have hc : Real.pi/L≠0 := div_ne_zero Real.pi_ne_zero hL.ne'
  have he : Real.pi/L*L=Real.pi := by field_simp [hL.ne']
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x^2) hc]
  simp only [mul_zero,he,smul_eq_mul,integral_sin_sq,Real.sin_zero,Real.sin_pi,zero_mul,sub_zero]
  field_simp [Real.pi_ne_zero]
  ring

theorem cosine_square_integral {L : ℝ} (hL : 0<L) :
    (∫ t in 0..L, Real.cos ((Real.pi/L)*t)^2)=L/2 := by
  have hc : Real.pi/L≠0 := div_ne_zero Real.pi_ne_zero hL.ne'
  have he : Real.pi/L*L=Real.pi := by field_simp [hL.ne']
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x^2) hc]
  simp only [mul_zero,he,smul_eq_mul,integral_cos_sq,Real.sin_zero,Real.sin_pi,mul_zero,sub_zero]
  field_simp [Real.pi_ne_zero]
  ring

/-- Math Workspace anchor: h-b1007024caf16f7b
Exact real index of the source's genuine sine field. -/
theorem sine_index (g : Metric U) (γ : C2Curve U J) (K : ℝ) (hK : constantSectional g K)
    {L : ℝ} (hL : 0<L) (hs : Icc 0 L ⊆ J) (hu : unitSpeedOn g γ.toC1Curve (Icc 0 L))
    (N : SmoothAlongField γ.toC1Curve) (ho : normalOn g γ.toC1Curve N.toFun (Icc 0 L))
    (hunit : ∀ t : J, (t:ℝ)∈Icc 0 L →
      g.bilinear (point γ.toC1Curve t) (N.toFun t) (N.toFun t)=1)
    (hparallel : ∀ t : J, (t:ℝ)∈Icc 0 L →
      covDerivative (leviCivita g) γ.toC1Curve N.toAlongField t=0) :
    pieceIndex g γ.toC1Curve 0 L (sineField γ.toC1Curve L N.toFun)
      (sineField γ.toC1Curve L N.toFun) = (Real.pi^2-K*L^2)/(2*L) := by
  have hN : RegularOn γ.toC1Curve N.toFun (Icc 0 L) := fun i => (N.toAlongField.c1 i).mono hs
  have hP (t : J) (ht : (t:ℝ)∈Icc 0 L) : cov (leviCivita g) γ.toC1Curve (Icc 0 L) N.toFun t=0 := by
    change cov (leviCivita g) γ.toC1Curve (Icc 0 L) N.toAlongField.toFun t=0
    rw [cov_matches_open _ _ (uniqueDiffOn_Icc hL) _ _ ht,hparallel t ht]
  have H : pieceIndex g γ.toC1Curve 0 L (sineField γ.toC1Curve L N.toFun)
      (sineField γ.toC1Curve L N.toFun) =
      ∫ t in 0..L, (Real.pi/L)^2*Real.cos ((Real.pi/L)*t)^2-K*Real.sin ((Real.pi/L)*t)^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hL.le]
    exact fun t ht => sine_density g γ.toC1Curve K hK hs (uniqueDiffOn_Icc hL)
      hu N.toFun hN ho hunit hP L ⟨t,hs ht⟩ ht
  rw [H,intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,sine_square_integral hL,cosine_square_integral hL]
  field_simp [hL.ne']

/-- Math Workspace anchor: h-b1007024caf16f7b -/
theorem sine_index_sign {K L : ℝ} (hK : 0<K) (hL : 0<L) :
    (0<(Real.pi^2-K*L^2)/(2*L) ↔ L<Real.pi/Real.sqrt K) ∧
    ((Real.pi^2-K*L^2)/(2*L)=0 ↔ L=Real.pi/Real.sqrt K) ∧
    ((Real.pi^2-K*L^2)/(2*L)<0 ↔ Real.pi/Real.sqrt K<L) := by
  have hs := Real.sqrt_pos.mpr hK
  have hsq := Real.sq_sqrt hK.le
  have hp := Real.pi_pos
  have hd : 0<2*L := by positivity
  rw [lt_div_iff₀ hs,eq_div_iff hs.ne',div_lt_iff₀ hs]
  rw [lt_div_iff₀ hd,div_eq_zero_iff,div_lt_iff₀ hd]
  have hn : 2*L≠0 := hd.ne'
  simp only [hn,or_false,zero_mul]
  have hu : (L*Real.sqrt K)^2=K*L^2 := by rw [mul_pow,hsq]; ring
  rw [←hu]
  constructor
  · constructor <;> intro H <;> nlinarith [sq_nonneg (Real.pi-L*Real.sqrt K),mul_pos hL hs]
  constructor
  · constructor <;> intro H <;> nlinarith [sq_nonneg (Real.pi-L*Real.sqrt K),mul_pos hL hs]
  · constructor <;> intro H <;> nlinarith [sq_nonneg (Real.pi-L*Real.sqrt K),mul_pos hL hs]

end
end MathLibrary.DifferentialGeometry.IndexForm
