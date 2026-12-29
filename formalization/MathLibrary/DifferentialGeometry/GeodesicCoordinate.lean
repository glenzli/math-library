import MathLibrary.DifferentialGeometry.WarpedCoordinate
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp

namespace MathLibrary.DifferentialGeometry.GeodesicCoordinate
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
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U] {I : Opens ℝ}

/-- A true C¹ curve on its actual nonempty open interval. The arbitrary
total function's values outside I are immaterial. -/
structure C1Curve (U : Opens (Euclidean n)) (I : Opens ℝ) where
  x : ℝ → Euclidean n
  maps : MapsTo x I U
  c1 : ContDiffOn ℝ 1 x I

/-- The corresponding actual curve value in the coordinate domain. -/
def point (γ : C1Curve U I) (t : ↥I) : ↥U := ⟨γ.x t, γ.maps t.property⟩

omit [Nonempty ↥U] in
theorem curve_hasDeriv (γ : C1Curve U I) (t : ↥I) :
    HasDerivAt γ.x (deriv γ.x t) t :=
  ((γ.c1.contDiffAt (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt

/-- Every genuine curve-quotient tangent vector is completely read by the
actual coordinate basis, via the genuine coordinate linear equivalence. -/
theorem tangent_reading (p : U) (v : Tangent (Euclidean n) p) (i : Fin n) :
    (tangentBasis p).repr v i = coordinateLinearEquiv coordinates_mem (coordinates_source p) v i := by
  rw [tangentBasis,coordBasis,Basis.map_repr,EuclideanSpace.basisFun_toBasis,LinearEquiv.trans_apply,LinearEquiv.symm_symm,PiLp.basisFun_repr]

/-- The true tangent vector of a C¹ curve, defined by its actual derivative.
It takes values in the previously constructed smooth-curve quotient even
when the original path is only C¹. -/
def curveVelocity (γ : C1Curve U I) (t : ↥I) : Tangent (Euclidean n) (point γ t) :=
  (coordinateLinearEquiv coordinates_mem (coordinates_source (point γ t))).symm
    (deriv γ.x t)

theorem velocity_reading (γ : C1Curve U I) (t : ↥I) (i : Fin n) :
    (tangentBasis (point γ t)).repr (curveVelocity γ t) i = deriv γ.x t i := by
  rw [tangent_reading,curveVelocity,LinearEquiv.apply_symm_apply]

def realScalar (r : ℝ) : Scalar U := r • 1

omit [Nonempty ↥U] in
theorem realScalar_apply (r : ℝ) (p : U) : realScalar r p = r := by
  change r*1 = r
  ring

def velocityField (γ : C1Curve U I) (t : ↥I) : CoordinateConnection.Field U :=
  fun i => realScalar (deriv γ.x t i)

theorem velocityField_realize (γ : C1Curve U I) (t : ↥I) :
    realize (velocityField γ t) (point γ t) = curveVelocity γ t := by
  apply (tangentBasis (point γ t)).repr.injective
  ext i
  rw [realize_coordinate,velocity_reading,velocityField,realScalar_apply]

abbrev AlongSection (γ : C1Curve U I) :=
    ∀ t : ↥I, Tangent (Euclidean n) (point γ t)

/-- The actual coordinate functions of a section along the path, extended
arbitrarily outside the real interval only for use with ordinary derivatives. -/
def alongCoord (γ : C1Curve U I) (V : AlongSection γ) (i : Fin n) (t : ℝ) : ℝ :=
  by
    classical
    exact if h : t ∈ I then (tangentBasis (point γ ⟨t,h⟩)).repr (V ⟨t,h⟩) i else 0

theorem alongCoord_read (γ : C1Curve U I) (V : AlongSection γ) (i : Fin n) (t : ↥I) :
    alongCoord γ V i t = (tangentBasis (point γ t)).repr (V t) i := by
  classical
  rw [alongCoord,dif_pos t.property]

/-- Math Workspace anchor: h-e1ed0eaca956d8ae
An actual C¹ section along the actual curve, not necessarily the restriction
of any field on U. At repeated visits to one point it may take distinct values. -/
structure AlongField (γ : C1Curve U I) where
  toFun : AlongSection γ
  c1 : ∀ i, ContDiffOn ℝ 1 (alongCoord γ toFun i) I

/-- Construct the genuine section of the actual tangent spaces from arbitrary
C¹ component functions; the components on the true interval are preserved. -/
def sectionFromComponents (γ : C1Curve U I) (v : Fin n → ℝ → ℝ) : AlongSection γ :=
  fun t => ∑ i, v i t • tangentBasis (point γ t) i

theorem section_component (γ : C1Curve U I) (v : Fin n → ℝ → ℝ) (t : ↥I) (i : Fin n) :
    (tangentBasis (point γ t)).repr (sectionFromComponents γ v t) i = v i t := by
  simp [sectionFromComponents,Finsupp.finset_sum_apply,smul_eq_mul,Basis.repr_self,Finsupp.single_apply]

theorem section_coordinates (γ : C1Curve U I) (v : Fin n → ℝ → ℝ) (t : ↥I) (i : Fin n) :
    alongCoord γ (sectionFromComponents γ v) i t = v i t := by
  rw [alongCoord_read,section_component]

def fieldFromComponents (γ : C1Curve U I) (v : Fin n → ℝ → ℝ)
    (hv : ∀ i, ContDiffOn ℝ 1 (v i) I) : AlongField γ :=
  ⟨sectionFromComponents γ v, fun i => (hv i).congr (fun t ht => section_coordinates γ v ⟨t,ht⟩ i)⟩

theorem components_expand (γ : C1Curve U I) (V : AlongSection γ) (t : ↥I) :
    sectionFromComponents γ (alongCoord γ V) t = V t := by
  simp only [sectionFromComponents,alongCoord_read]
  exact (tangentBasis (point γ t)).sum_repr (V t)

theorem component_deriv (γ : C1Curve U I) (v : Fin n → ℝ → ℝ)
    (t : ↥I) (i : Fin n) :
    deriv (alongCoord γ (sectionFromComponents γ v) i) t = deriv (v i) t := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [I.isOpen.mem_nhds t.property] with s hs
  exact section_coordinates γ v ⟨s,hs⟩ i

/-- The actual real coordinate along-curve derivative (9.2), for the
genuine coordinate-domain connection. -/
def covComponent (c : Connection U) (γ : C1Curve U I)
    (V : AlongField γ) (t : ↥I) (k : Fin n) : ℝ :=
  deriv (alongCoord γ V.toFun k) t +
    ∑ i, ∑ j, coefficients c k i j (point γ t) * deriv γ.x t i * alongCoord γ V.toFun j t

/-- Math Workspace anchor: h-e1ed0eaca956d8ae
Actual covariant derivative, a vector in the actual tangent space of the
original curve point, using no extension of V to a neighborhood in U. -/
def covDerivative (c : Connection U) (γ : C1Curve U I)
    (V : AlongField γ) (t : ↥I) : Tangent (Euclidean n) (point γ t) :=
  ∑ k, covComponent c γ V t k • tangentBasis (point γ t) k

theorem covDerivative_reading (c : Connection U) (γ : C1Curve U I)
    (V : AlongField γ) (t : ↥I) (k : Fin n) :
    (tangentBasis (point γ t)).repr (covDerivative c γ V t) k = covComponent c γ V t k := by
  simp [covDerivative,Finsupp.finset_sum_apply,smul_eq_mul,Basis.repr_self,Finsupp.single_apply]

theorem covDerivative_formula (c : Connection U) (γ : C1Curve U I)
    (v : Fin n → ℝ → ℝ) (hv : ∀ i, ContDiffOn ℝ 1 (v i) I) (t : ↥I) (k : Fin n) :
    (tangentBasis (point γ t)).repr (covDerivative c γ (fieldFromComponents γ v hv) t) k =
    deriv (v k) t + ∑ i, ∑ j, coefficients c k i j (point γ t) * deriv γ.x t i * v j t := by
  rw [covDerivative_reading,covComponent]
  change deriv (alongCoord γ (sectionFromComponents γ v) k) t + _ = _
  rw [component_deriv]
  simp only [fieldFromComponents,section_coordinates]

/-- Actual scalar function composed with the path; the chart representation
is meaningful only on the actual interval. -/
def alongScalar (γ : C1Curve U I) (f : Scalar U) : ℝ → ℝ := chartFunction f ∘ γ.x

theorem alongScalar_value (γ : C1Curve U I) (f : Scalar U) (t : ↥I) :
    alongScalar γ f t = f (point γ t) := by
  unfold alongScalar chartFunction
  simp only [Function.comp_apply]
  have H : (coordinates U).symm (γ.x t) = point γ t := by
    simpa only [coordinates_apply] using (coordinates U).left_inv (coordinates_source (point γ t))
  rw [H]

theorem alongScalar_c1 (γ : C1Curve U I) (f : Scalar U) :
    ContDiffOn ℝ 1 (alongScalar γ f) I :=
  ((chartFunction_smooth f).of_le (by simp)).comp γ.c1 γ.maps

private theorem expand_euclidean (v : Euclidean n) :
    v = ∑ i, v i • EuclideanSpace.basisFun (Fin n) ℝ i := by
  exact ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm

/-- Exact chain rule for each true smooth scalar measured along the actual C¹ path. -/
theorem alongScalar_deriv (γ : C1Curve U I) (f : Scalar U) (t : ↥I) :
    HasDerivAt (alongScalar γ f)
      (∑ i, deriv γ.x t i * partialD i f (point γ t)) t := by
  have H := (chartFunction_diff f (point γ t)).hasFDerivAt.comp_hasDerivAt (t : ℝ) (curve_hasDeriv γ t)
  convert H using 1
  have h := congrArg (fun v => fderiv ℝ (chartFunction f) (γ.x t) v)
    (expand_euclidean (deriv γ.x t))
  change fderiv ℝ (chartFunction f) (γ.x t) (deriv γ.x t) =
    fderiv ℝ (chartFunction f) (γ.x t) (∑ i, deriv γ.x t i • EuclideanSpace.basisFun (Fin n) ℝ i) at h
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  exact h.symm

/-- The genuine covariant derivative of a section obtained from arbitrary
C¹ varying coefficients in any smooth frame (not necessarily a chart). -/
def frameComponents (γ : C1Curve U I) (E : Fin n → CoordinateConnection.Field U)
    (b : Fin n → ℝ → ℝ) (k : Fin n) (t : ℝ) : ℝ :=
  ∑ a, b a t * alongScalar γ (E a k) t

theorem frameComponents_c1 (γ : C1Curve U I) (E : Fin n → CoordinateConnection.Field U)
    (b : Fin n → ℝ → ℝ) (hb : ∀ a, ContDiffOn ℝ 1 (b a) I) (k : Fin n) :
    ContDiffOn ℝ 1 (frameComponents γ E b k) I := by
  apply ContDiffOn.sum
  intro a _
  exact (hb a).mul (alongScalar_c1 γ (E a k))

def frameField (γ : C1Curve U I) (E : Fin n → CoordinateConnection.Field U) (b : Fin n → ℝ → ℝ)
    (hb : ∀ a, ContDiffOn ℝ 1 (b a) I) : AlongField γ :=
  fieldFromComponents γ (frameComponents γ E b) (frameComponents_c1 γ E b hb)

theorem frameField_value (γ : C1Curve U I) (E : Fin n → CoordinateConnection.Field U) (b : Fin n → ℝ → ℝ)
    (hb : ∀ a, ContDiffOn ℝ 1 (b a) I) (t : ↥I) :
    (frameField γ E b hb).toFun t = ∑ a, b a t • realize (E a) (point γ t) := by
  apply (tangentBasis (point γ t)).repr.injective
  ext k
  change (tangentBasis (point γ t)).repr (sectionFromComponents γ (frameComponents γ E b) t) k = _
  rw [section_component]
  simp [frameComponents,Finsupp.finset_sum_apply,smul_eq_mul,realize_coordinate,alongScalar_value]

theorem frameComponents_deriv (γ : C1Curve U I) (E : Fin n → CoordinateConnection.Field U)
    (b : Fin n → ℝ → ℝ) (hb : ∀ a, ContDiffOn ℝ 1 (b a) I) (t : ↥I) (k : Fin n) :
    deriv (frameComponents γ E b k) t =
      ∑ a, (deriv (b a) t * E a k (point γ t) +
      b a t * ∑ i, deriv γ.x t i * partialD i (E a k) (point γ t)) := by
  have H : HasDerivAt (frameComponents γ E b k)
      (∑ a, (deriv (b a) t * alongScalar γ (E a k) t +
      b a t * ∑ i, deriv γ.x t i * partialD i (E a k) (point γ t))) t :=
    HasDerivAt.fun_sum (fun a _ =>
      (((hb a).contDiffAt (I.isOpen.mem_nhds t.property)).differentiableAt (by norm_num)).hasDerivAt.mul
        (alongScalar_deriv γ (E a k) t))
  rw [H.deriv]
  simp only [alongScalar_value]

/-- Pointwise expansion of the true connection in a general smooth frame.
This is valid even when the path revisits points or its field is not extendable. -/
theorem frame_derivative (c : Connection U) (γ : C1Curve U I)
    (E : Fin n → CoordinateConnection.Field U) (b : Fin n → ℝ → ℝ)
    (hb : ∀ a, ContDiffOn ℝ 1 (b a) I) (t : ↥I) :
    covDerivative c γ (frameField γ E b hb) t =
      (∑ a, deriv (b a) t • realize (E a) (point γ t)) +
      ∑ a, b a t • realize (c.nabla (velocityField γ t) (E a)) (point γ t) := by
  apply (tangentBasis (point γ t)).repr.injective
  ext k
  rw [show frameField γ E b hb = fieldFromComponents γ (frameComponents γ E b) (frameComponents_c1 γ E b hb) from rfl,
    covDerivative_formula,frameComponents_deriv γ E b hb t k]
  simp only [map_add,map_sum,map_smul,Finsupp.finset_sum_apply,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,
    realize_coordinate,frameComponents,alongScalar_value]
  have H (a : Fin n) : c.nabla (velocityField γ t) (E a) k (point γ t) =
      ∑ i, deriv γ.x t i * partialD i (E a k) (point γ t) +
      ∑ i, ∑ j, deriv γ.x t i * E a j (point γ t) * coefficients c k i j (point γ t) := by
    rw [nabla_formula]
    change (ContMDiffMap.evalRingHom (point γ t))
      (direction (velocityField γ t) (E a k) + ∑ i, ∑ j,
      velocityField γ t i * E a j * coefficients c k i j) = _
    simp only [map_add,map_sum,map_mul,direction,velocityField]
    change ∑ i, realScalar (deriv γ.x t i) (point γ t) * partialD i (E a k) (point γ t) +
      ∑ i, ∑ j, realScalar (deriv γ.x t i) (point γ t) * E a j (point γ t) * coefficients c k i j (point γ t) = _
    simp only [realScalar_apply]
  have hSum : (∑ i, ∑ j, coefficients c k i j (point γ t) * deriv γ.x t i *
       ∑ a, b a t * E a j (point γ t)) = ∑ a, b a t *
       ∑ i, ∑ j, deriv γ.x t i * E a j (point γ t) * coefficients c k i j (point γ t) := by
    simp only [Finset.mul_sum]
    calc
      _ = ∑ i, ∑ a, ∑ j, coefficients c k i j (point γ t) * deriv γ.x t i *
          (b a t * E a j (point γ t)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ a, ∑ i, ∑ j, b a t *
          (deriv γ.x t i * E a j (point γ t) * coefficients c k i j (point γ t)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
  simp only [H,Finset.sum_add_distrib,mul_add]
  rw [hSum]
  ring

/-- Smooth genuine transition Jacobian in each chart on the actual overlap U. -/
def transitionField (e f : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hf : f ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hse : ∀ p : U, p ∈ e.source) (hsf : ∀ p : U, p ∈ f.source)
    (i a : Fin n) : Scalar U :=
  ⟨fun p => jacobian e f p i a, by
    have he' : ContMDiff (𝓘(ℝ,Euclidean n)) (𝓘(ℝ,Euclidean n)) ∞ e :=
      fun p => contMDiffAt_of_mem_maximalAtlas he (hse p)
    have hf' : ContMDiff (𝓘(ℝ,Euclidean n)) (𝓘(ℝ,Euclidean n)) ∞ f :=
      fun p => contMDiffAt_of_mem_maximalAtlas hf (hsf p)
    have ht : ContDiffOn ℝ ∞ (e ∘ f.symm) f.target :=
      contMDiffOn_iff_contDiffOn.mp (he'.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hf))
    have hj := (ht.fderiv_of_isOpen f.open_target (show (∞ : WithTop ℕ∞) + 1 ≤ ∞ by simp)).clm_apply
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Euclidean n => EuclideanSpace.basisFun (Fin n) ℝ a) f.target)
    have hji := (contDiffOn_piLp 2).mp hj i
    rw [← contMDiffOn_univ]
    exact hji.contMDiffOn.comp hf'.contMDiffOn (fun p _ => f.map_source (hsf p))⟩

/-- The actual smooth coordinate basis fields of any other compatible chart
on the common open domain. -/
def chartFrame (e : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hs : ∀ p : U, p ∈ e.source) (a : Fin n) : CoordinateConnection.Field U :=
  fun i => transitionField (coordinates U) e coordinates_mem he coordinates_source hs i a

theorem chartFrame_realize (e : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hs : ∀ p : U, p ∈ e.source) (a : Fin n) (p : U) :
    realize (chartFrame e he hs a) p = coordBasis he (hs p) a := by
  apply (tangentBasis p).repr.injective
  ext i
  rw [realize_coordinate,tangent_reading]
  change jacobian (coordinates U) e p i a = _
  rw [← dx_component coordinates_mem (coordinates_source p),dx_on_other_basis]

/-- Actual coordinate representation of the same C¹ path in a compatible
chart on the common open domain. -/
def chartPath (γ : C1Curve U I) (e : OpenPartialHomeomorph U (Euclidean n)) : ℝ → Euclidean n :=
  (e ∘ (coordinates U).symm) ∘ γ.x

theorem chartPath_smooth (γ : C1Curve U I) (e : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U) (hs : ∀ p : U, p ∈ e.source) :
    ContDiffOn ℝ 1 (chartPath γ e) I := by
  have he' : ContMDiff (𝓘(ℝ,Euclidean n)) (𝓘(ℝ,Euclidean n)) ∞ e :=
    fun p => contMDiffAt_of_mem_maximalAtlas he (hs p)
  have ht : ContDiffOn ℝ ∞ (e ∘ (coordinates U).symm) (U : Set (Euclidean n)) := by
    rw [← coordinates_target]
    exact contMDiffOn_iff_contDiffOn.mp (he'.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas coordinates_mem))
  exact (ht.of_le (by simp)).comp γ.c1 γ.maps

theorem chartPath_velocity (γ : C1Curve U I) (e : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hs : ∀ p : U, p ∈ e.source) (t : ↥I) :
    coordinateLinearEquiv he (hs (point γ t)) (curveVelocity γ t) = deriv (chartPath γ e) t := by
  have he' : ContMDiff (𝓘(ℝ,Euclidean n)) (𝓘(ℝ,Euclidean n)) ∞ e :=
    fun p => contMDiffAt_of_mem_maximalAtlas he (hs p)
  have ht : ContDiffOn ℝ ∞ (e ∘ (coordinates U).symm) (U : Set (Euclidean n)) := by
    rw [← coordinates_target]
    exact contMDiffOn_iff_contDiffOn.mp (he'.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas coordinates_mem))
  have H := ((ht.contDiffAt (U.isOpen.mem_nhds (γ.maps t.property))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (t : ℝ) (curve_hasDeriv γ t)
  have hc := differential_linear_coordinate_formula
    (F := id) (contMDiff_id (I := 𝓘(ℝ,Euclidean n)) (n := ∞))
    coordinates_mem (coordinates_source (point γ t)) he (hs (point γ t)) (curveVelocity γ t)
  rw [differential_id,curveVelocity,LinearEquiv.apply_symm_apply] at hc
  rw [chartPath,H.deriv]
  exact hc

/-- True new-coordinate components of any genuine C¹ section. -/
def chartComponent (γ : C1Curve U I) (V : AlongField γ)
    (e : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hs : ∀ p : U, p ∈ e.source) (a : Fin n) (s : ℝ) : ℝ := by
  classical
  exact if h : s ∈ I then coordinateLinearEquiv he (hs (point γ ⟨s,h⟩)) (V.toFun ⟨s,h⟩) a else 0

theorem chartComponent_value (γ : C1Curve U I) (V : AlongField γ)
    (e : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hs : ∀ p : U, p ∈ e.source) (a : Fin n) (t : ↥I) :
    chartComponent γ V e he hs a t =
      coordinateLinearEquiv he (hs (point γ t)) (V.toFun t) a := by
  classical
  rw [chartComponent,dif_pos t.property]

theorem chartComponent_c1 (γ : C1Curve U I) (V : AlongField γ)
    (e : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hs : ∀ p : U, p ∈ e.source) (a : Fin n) :
    ContDiffOn ℝ 1 (chartComponent γ V e he hs a) I := by
  let B := fun i => transitionField e (coordinates U) he coordinates_mem hs coordinates_source a i
  have H : ContDiffOn ℝ 1 (fun s => ∑ i, alongScalar γ (B i) s * alongCoord γ V.toFun i s) I := by
    apply ContDiffOn.sum
    intro i _
    exact (alongScalar_c1 γ (B i)).mul (V.c1 i)
  apply H.congr
  intro s hs'
  let t : ↥I := ⟨s,hs'⟩
  change chartComponent γ V e he hs a t = ∑ i, alongScalar γ (B i) t * alongCoord γ V.toFun i t
  rw [chartComponent_value,← dx_component]
  have h' := covector_reading coordinates_mem (coordinates_source (point γ t))
    (dx he (hs (point γ t)) a) (V.toFun t)
  rw [h']
  apply Finset.sum_congr rfl
  intro i _
  rw [alongScalar_value,alongCoord_read,tangent_reading,dx_on_other_basis]
  rfl

private theorem alongField_ext {γ : C1Curve U I} {V W : AlongField γ}
    (h : ∀ t, V.toFun t = W.toFun t) : V = W := by
  cases V
  cases W
  congr
  funext t
  exact h t

/-- Every actual along-curve section is precisely reconstructed from its
actual new coordinates, with their proven C¹ regularity. -/
theorem chartField_reconstruct (γ : C1Curve U I) (V : AlongField γ)
    (e : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hs : ∀ p : U, p ∈ e.source) :
    frameField γ (chartFrame e he hs) (chartComponent γ V e he hs) (chartComponent_c1 γ V e he hs) = V := by
  apply alongField_ext
  intro t
  rw [frameField_value]
  simp only [chartFrame_realize,chartComponent_value]
  have H := (coordBasis he (hs (point γ t))).sum_repr (V.toFun t)
  convert H using 2

theorem realize_sum (X : Fin n → CoordinateConnection.Field U) (p : U) :
    realize (∑ i, X i) p = ∑ i, realize (X i) p := by
  apply (tangentBasis p).repr.injective
  ext k
  rw [realize_coordinate,map_sum,Finsupp.finset_sum_apply]
  simp only [realize_coordinate,Finset.sum_apply]
  change (ContMDiffMap.evalRingHom p) (∑ i, X i k) = _
  rw [map_sum]
  rfl

theorem connection_pointwise_first (c : Connection U) (p : U) (X Y Z : CoordinateConnection.Field U)
    (h : realize X p = realize Y p) :
    realize (c.nabla X Z) p = realize (c.nabla Y Z) p := by
  have H (i : Fin n) : X i p = Y i p := by
    have hi := congrArg (fun v => (tangentBasis p).repr v i) h
    simpa only [realize_coordinate] using hi
  rw [nabla_realization,nabla_realization]
  apply Finset.sum_congr rfl
  intro k _
  have hd : direction X (Z k) p = direction Y (Z k) p := by
    rw [direction_actual,direction_actual,h]
  simp only [hd,H]

/-- Coefficients of the same genuine connection in the new actual
coordinate basis, obtained by applying the genuine connection. -/
def chartGamma (c : Connection U) (e : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hs : ∀ p : U, p ∈ e.source) (k i j : Fin n) (p : U) : ℝ :=
  coordinateLinearEquiv he (hs p) (realize (c.nabla (chartFrame e he hs i) (chartFrame e he hs j)) p) k

/-- Derivative of every genuine C¹ along-field is independent of the
compatible coordinate chart. Both sides express the same actual tangent
vector, with the true new-coordinate Christoffel coefficients. -/
theorem covDerivative_chart (c : Connection U) (γ : C1Curve U I) (V : AlongField γ)
    (e : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hs : ∀ p : U, p ∈ e.source) (t : ↥I) (k : Fin n) :
    coordinateLinearEquiv he (hs (point γ t)) (covDerivative c γ V t) k =
      deriv (chartComponent γ V e he hs k) t +
      ∑ i, ∑ j, chartGamma c e he hs k i j (point γ t) * deriv (chartPath γ e) t i *
        chartComponent γ V e he hs j t := by
  let y := deriv (chartPath γ e) t
  let X : CoordinateConnection.Field U := ∑ i : Fin n, y i • chartFrame e he hs i
  have hX : realize X (point γ t) = curveVelocity γ t := by
    change realize (∑ i : Fin n, y i • chartFrame e he hs i) (point γ t) = _
    rw [realize_sum]
    simp only [realize_smul,chartFrame_realize]
    apply (coordinateLinearEquiv he (hs (point γ t))).injective
    rw [chartPath_velocity γ e he hs t]
    simp only [map_sum,map_smul,coordBasis_component]
    exact (expand_euclidean y).symm
  have hN (j : Fin n) : dx he (hs (point γ t)) k
      (realize (c.nabla (velocityField γ t) (chartFrame e he hs j)) (point γ t)) =
      ∑ i, y i * chartGamma c e he hs k i j (point γ t) := by
    rw [connection_pointwise_first c (point γ t) (velocityField γ t) X _ ((velocityField_realize γ t).trans hX.symm)]
    change dx he (hs (point γ t)) k
      (realize (c.nabla (∑ i : Fin n, y i • chartFrame e he hs i) (chartFrame e he hs j)) (point γ t)) = _
    rw [map_sum,LinearMap.sum_apply,realize_sum]
    simp only [map_sum,map_smul,LinearMap.smul_apply,realize_smul,smul_eq_mul,dx_component,chartGamma]
  rw [← dx_component]
  conv_lhs => rw [← chartField_reconstruct γ V e he hs,frame_derivative]
  simp only [map_add,map_sum,map_smul,smul_eq_mul,chartFrame_realize,dx_on_basis,hN]
  rw [show (∑ a, deriv (chartComponent γ V e he hs a) t * (if k = a then 1 else 0)) =
    deriv (chartComponent γ V e he hs k) t by simp [mul_ite]]
  simp only [Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The source's C² path is a C¹ path whose actual coordinate map is C². -/
structure C2Curve (U : Opens (Euclidean n)) (I : Opens ℝ) extends C1Curve U I where
  c2 : ContDiffOn ℝ 2 x I

omit [Nonempty ↥U] in
theorem velocity_c1 (γ : C2Curve U I) (i : Fin n) :
    ContDiffOn ℝ 1 (fun t => deriv γ.x t i) I :=
  (contDiffOn_piLp 2).mp (γ.c2.deriv_of_isOpen I.isOpen (by norm_num)) i

def velocityAlong (γ : C2Curve U I) : AlongField γ.toC1Curve :=
  fieldFromComponents γ.toC1Curve (fun i t => deriv γ.x t i) (velocity_c1 γ)

theorem velocityAlong_actual (γ : C2Curve U I) (t : ↥I) :
    (velocityAlong γ).toFun t = curveVelocity γ.toC1Curve t := by
  apply (tangentBasis (point γ.toC1Curve t)).repr.injective
  ext k
  rw [velocityAlong,fieldFromComponents,section_component,velocity_reading]

/-- Math Workspace anchor: h-12e9ea4b94c243be
A geodesic is an actual C² curve with true zero covariant acceleration
for the actual unique Levi-Civita connection of its metric. -/
def IsGeodesic (g : Metric U) (γ : C2Curve U I) : Prop :=
  ∀ t : ↥I, covDerivative (leviCivita g) γ.toC1Curve (velocityAlong γ) t = 0

/-- Math Workspace anchor: h-12e9ea4b94c243be
The exact coordinate equation, with the actual second derivative rather
than independent data or an additional acceleration hypothesis. -/
theorem geodesic_equation (g : Metric U) (γ : C2Curve U I) :
    IsGeodesic g γ ↔ ∀ (t : ↥I) (k : Fin n),
      deriv (fun s => deriv γ.x s k) t +
        ∑ i, ∑ j, christoffel g k i j (point γ.toC1Curve t) * deriv γ.x t i * deriv γ.x t j = 0 := by
  constructor
  · intro h t k
    have H := congrArg (fun w => (tangentBasis (point γ.toC1Curve t)).repr w k) (h t)
    change (tangentBasis (point γ.toC1Curve t)).repr (covDerivative (leviCivita g) γ.toC1Curve (velocityAlong γ) t) k = (tangentBasis (point γ.toC1Curve t)).repr (0 : Tangent (Euclidean n) (point γ.toC1Curve t)) k at H
    rw [velocityAlong,covDerivative_formula,leviCivita_coefficients,map_zero,Finsupp.zero_apply] at H
    exact H
  · intro h t
    apply (tangentBasis (point γ.toC1Curve t)).repr.injective
    ext k
    rw [velocityAlong,covDerivative_formula,leviCivita_coefficients,map_zero,Finsupp.zero_apply]
    exact h t k

def constantCurve (p : U) (I : Opens ℝ) : C2Curve U I where
  x := fun _ => p
  maps := fun _ _ => p.property
  c1 := contDiffOn_const
  c2 := contDiffOn_const

theorem constant_geodesic (g : Metric U) (p : U) :
    IsGeodesic g (constantCurve p I) := by
  rw [geodesic_equation]
  intro t k
  simp [constantCurve,deriv_const]

/-- In Euclidean straight coordinates (indeed any constant metric matrix),
the genuine Levi-Civita coefficients vanish. -/
theorem constantMetric_coeff (g : Metric U)
    (h : ∀ i j : Fin n, ∃ r : ℝ, metricCoeff (metricTensor g) i j = realScalar r)
    (k i j : Fin n) : christoffel g k i j = 0 := by
  have H (a b l : Fin n) : partialD l (metricCoeff (metricTensor g) a b) = 0 := by
    obtain ⟨r,hr⟩ := h a b
    rw [hr,realScalar,partial_smul,partial_one,smul_zero]
  simp [christoffel_formula,H]

theorem constantMetric_geodesic_iff (g : Metric U)
    (h : ∀ i j : Fin n, ∃ r : ℝ, metricCoeff (metricTensor g) i j = realScalar r)
    (γ : C2Curve U I) :
    IsGeodesic g γ ↔ ∀ (t : ↥I) (k : Fin n), deriv (fun s => deriv γ.x s k) t = 0 := by
  rw [geodesic_equation]
  simp [constantMetric_coeff g h]

omit [Nonempty ↥U] in
/-- The actual coordinates of the vector derivative equal the ordinary
derivative of each coordinate of the original C¹ curve. -/
theorem ordinary_velocity (γ : C1Curve U I) (t : ↥I) (k : Fin n) :
    deriv (fun s => γ.x s k) t = deriv γ.x t k := by
  exact ((EuclideanSpace.proj k : Euclidean n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    (t : ℝ) (curve_hasDeriv γ t)).deriv

omit [Nonempty ↥U] in
theorem ordinary_acceleration (γ : C2Curve U I) (t : ↥I) (k : Fin n) :
    deriv (deriv (fun s => γ.x s k)) t = deriv (fun s => deriv γ.x s k) t := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [I.isOpen.mem_nhds t.property] with s hs
  exact ordinary_velocity γ.toC1Curve ⟨s,hs⟩ k

/-- The exact equation with the ordinary scalar coordinate first and second
derivatives of the actual C² curve. -/
theorem geodesic_ordinary_equation (g : Metric U) (γ : C2Curve U I) :
    IsGeodesic g γ ↔ ∀ (t : ↥I) (k : Fin n),
      deriv (deriv (fun s => γ.x s k)) t +
        ∑ i, ∑ j, christoffel g k i j (point γ.toC1Curve t) *
          deriv (fun s => γ.x s i) t * deriv (fun s => γ.x s j) t = 0 := by
  simp only [ordinary_acceleration γ,ordinary_velocity γ.toC1Curve]
  exact geodesic_equation g γ

/-- In arbitrary actual compatible coordinates the genuine velocity's
new components are exactly the real derivative of the new chart curve. -/
theorem velocity_chart_component (γ : C2Curve U I)
    (e : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hs : ∀ p : U, p ∈ e.source) (a : Fin n) (t : ↥I) :
    chartComponent γ.toC1Curve (velocityAlong γ) e he hs a t =
       deriv (chartPath γ.toC1Curve e) t a := by
  rw [chartComponent_value,velocityAlong_actual,chartPath_velocity γ.toC1Curve e he hs t]

theorem velocity_chart_deriv (γ : C2Curve U I)
    (e : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hs : ∀ p : U, p ∈ e.source) (a : Fin n) (t : ↥I) :
    deriv (chartComponent γ.toC1Curve (velocityAlong γ) e he hs a) t =
       deriv (fun s => deriv (chartPath γ.toC1Curve e) s a) t := by
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [I.isOpen.mem_nhds t.property] with s hs'
  exact velocity_chart_component γ e he hs a ⟨s,hs'⟩

/-- The new coordinate geodesic equation is exactly equivalent to the
old intrinsic equation, in any genuine compatible chart of a common domain. -/
theorem geodesic_chart_equation (g : Metric U) (γ : C2Curve U I)
    (e : OpenPartialHomeomorph U (Euclidean n))
    (he : e ∈ maximalAtlas (𝓘(ℝ,Euclidean n)) ∞ U)
    (hs : ∀ p : U, p ∈ e.source) :
    IsGeodesic g γ ↔ ∀ (t : ↥I) (k : Fin n),
    deriv (fun s => deriv (chartPath γ.toC1Curve e) s k) t +
      ∑ i, ∑ j, chartGamma (leviCivita g) e he hs k i j (point γ.toC1Curve t) *
        deriv (chartPath γ.toC1Curve e) t i * deriv (chartPath γ.toC1Curve e) t j = 0 := by
  have H (t : ↥I) (k : Fin n) := covDerivative_chart (leviCivita g) γ.toC1Curve (velocityAlong γ) e he hs t k
  simp only [velocity_chart_deriv,velocity_chart_component] at H
  constructor
  · intro h t k
    rw [← H t k,h t,map_zero,PiLp.zero_apply]
  · intro h t
    apply (coordinateLinearEquiv he (hs (point γ.toC1Curve t))).injective
    ext k
    rw [H t k,h t k,map_zero,PiLp.zero_apply]

end
end MathLibrary.DifferentialGeometry.GeodesicCoordinate
