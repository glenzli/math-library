import MathLibrary.DifferentialGeometry.VariationCurvature
import MathLibrary.DifferentialGeometry.GeodesicODE

namespace MathLibrary.DifferentialGeometry.JacobiFields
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
open MathLibrary.DifferentialGeometry.VariationCurvature

noncomputable section
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U] {I : Opens ℝ}

/-- A genuine integral curve of the smooth geodesic state vector field has
all orders of ordinary differentiability, by induction using the ODE. -/
theorem state_smooth (g : Metric U) (s : StateSolution g I) :
    ContDiffOn ℝ ∞ s.path I := by
  rw [contDiffOn_infty]
  intro m
  induction m with
  | zero => exact contDiffOn_zero.mpr (state_continuous g s)
  | succ k IH =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen I.isOpen]
    refine ⟨fun t ht => (s.ode t ht).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact (((rhs_smooth g).of_le (show (k : WithTop ℕ∞) ≤ ∞ by exact WithTop.coe_le_coe.mpr le_top)).comp IH s.maps).congr
      (fun t ht => (s.ode t ht).deriv)

/-- Smoothness of the actual C² geodesic path, without strengthening the
book's C² hypothesis. -/
theorem geodesic_smooth (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ) :
    ContDiffOn ℝ ∞ γ.x I := by
  obtain ⟨s,hs⟩ := geodesic_state g γ hg
  have h := contDiff_fst.contDiffOn.comp (state_smooth g s) (mapsTo_univ _ _)
  rw [hs] at h
  exact h

theorem geodesic_velocity_smooth (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ) :
    ContDiffOn ℝ ∞ (deriv γ.x) I :=
  (geodesic_smooth g γ hg).deriv_of_isOpen I.isOpen (by simp)

/-- A genuine smooth section of the curve-quotient tangent spaces along the
given actual curve; smoothness is expressed by its actual chart components. -/
structure SmoothAlongField (γ : C1Curve U I) where
  toFun : AlongSection γ
  smooth : ∀ i, ContDiffOn ℝ ∞ (alongCoord γ toFun i) I

def SmoothAlongField.toAlongField {γ : C1Curve U I} (Y : SmoothAlongField γ) : AlongField γ :=
  ⟨Y.toFun,fun i => (Y.smooth i).of_le (by simp)⟩

def smoothFromComponents (γ : C1Curve U I) (v : Fin n → ℝ → ℝ)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) I) : SmoothAlongField γ :=
  ⟨sectionFromComponents γ v,fun i => (hv i).congr
    (fun t ht => section_coordinates γ v ⟨t,ht⟩ i)⟩

theorem smoothFromComponents_reading (γ : C1Curve U I) (v : Fin n → ℝ → ℝ)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) I) (t : ↥I) (i : Fin n) :
    alongCoord γ (smoothFromComponents γ v hv).toFun i t = v i t :=
  section_coordinates γ v t i

theorem smoothAlongScalar (γ : C1Curve U I) (hγ : ContDiffOn ℝ ∞ γ.x I) (f : Scalar U) :
    ContDiffOn ℝ ∞ (alongScalar γ f) I :=
  (chartFunction_smooth f).comp hγ γ.maps

omit [Nonempty ↥U] in
theorem smoothVelocityComponent (γ : C1Curve U I) (hγ : ContDiffOn ℝ ∞ γ.x I)
    (i : Fin n) : ContDiffOn ℝ ∞ (fun t => deriv γ.x t i) I :=
  (EuclideanSpace.proj i : Euclidean n →L[ℝ] ℝ).contDiff.contDiffOn.comp
    (hγ.deriv_of_isOpen I.isOpen (by simp)) (mapsTo_univ _ _)

def smoothCovComponent (c : Connection U) (γ : C1Curve U I) (Y : SmoothAlongField γ)
    (k : Fin n) (t : ℝ) : ℝ :=
  deriv (alongCoord γ Y.toFun k) t + ∑ i, ∑ j,
    alongScalar γ (coefficients c k i j) t * deriv γ.x t i * alongCoord γ Y.toFun j t

theorem smoothCovComponent_smooth (c : Connection U) (γ : C1Curve U I)
    (hγ : ContDiffOn ℝ ∞ γ.x I) (Y : SmoothAlongField γ) (k : Fin n) :
    ContDiffOn ℝ ∞ (smoothCovComponent c γ Y k) I := by
  apply ContDiffOn.add ((Y.smooth k).deriv_of_isOpen I.isOpen (by simp))
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro j _
  exact (((smoothAlongScalar γ hγ (coefficients c k i j)).mul
    (smoothVelocityComponent γ hγ i)).mul (Y.smooth j))

/-- Covariant differentiation produces a genuine smooth section again. -/
def covSmooth (c : Connection U) (γ : C1Curve U I) (hγ : ContDiffOn ℝ ∞ γ.x I)
    (Y : SmoothAlongField γ) : SmoothAlongField γ :=
  smoothFromComponents γ (smoothCovComponent c γ Y) (smoothCovComponent_smooth c γ hγ Y)

theorem covSmooth_reading (c : Connection U) (γ : C1Curve U I)
    (hγ : ContDiffOn ℝ ∞ γ.x I) (Y : SmoothAlongField γ) (t : ↥I) (k : Fin n) :
    alongCoord γ (covSmooth c γ hγ Y).toFun k t = smoothCovComponent c γ Y k t :=
  smoothFromComponents_reading γ _ _ t k

/-- The smooth construction agrees exactly with the chapter-9 covariant
derivative on actual tangent vectors. -/
theorem covSmooth_actual (c : Connection U) (γ : C1Curve U I)
    (hγ : ContDiffOn ℝ ∞ γ.x I) (Y : SmoothAlongField γ) (t : ↥I) :
    (covSmooth c γ hγ Y).toFun t = covDerivative c γ Y.toAlongField t := by
  apply (tangentBasis (point γ t)).repr.injective
  ext k
  rw [← alongCoord_read, covSmooth_reading, covDerivative_reading]
  simp only [smoothCovComponent,covComponent,SmoothAlongField.toAlongField,alongScalar_value]

/-- The genuine tangent velocity section is smooth for a geodesic. -/
def smoothVelocity (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ) :
    SmoothAlongField γ.toC1Curve :=
  ⟨curveVelocity γ.toC1Curve,fun i =>
    (smoothVelocityComponent γ.toC1Curve (geodesic_smooth g γ hg) i).congr
      (fun t ht => by rw [alongCoord_read γ.toC1Curve _ i ⟨t,ht⟩,velocity_reading])⟩

theorem smoothVelocity_actual (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ) (t : ↥I) :
    (smoothVelocity g γ hg).toFun t = curveVelocity γ.toC1Curve t := rfl

theorem smoothVelocity_parallel (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ) (t : ↥I) :
    (covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg)
      (smoothVelocity g γ hg)).toFun t = 0 := by
  rw [covSmooth_actual]
  have he : (smoothVelocity g γ hg).toAlongField = velocityAlong γ := by
    cases h : smoothVelocity g γ hg with
    | mk f hf =>
      have hfun : f = (velocityAlong γ).toFun := by
        funext r
        rw [velocityAlong_actual]
        exact congrArg (fun Y : SmoothAlongField γ.toC1Curve => Y.toFun r) h.symm
      cases hv : velocityAlong γ with
      | mk v hv₁ =>
        simp only [hv] at hfun
        simp only [SmoothAlongField.toAlongField]
        cases hfun
        rfl
  rw [he]
  exact hg t

/-- Math Workspace anchor: h-375eaa7ee3cda6a9
Definition 11.2 on a real coordinate neighborhood: both summands are
vectors in the genuine curve-quotient tangent space at the original
geodesic point; the covariant derivative and curvature are those of the
same actual Levi-Civita connection. -/
def IsJacobi (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (Y : SmoothAlongField γ.toC1Curve) : Prop :=
  ∀ t : ↥I,
    (covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg)
      (covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg) Y)).toFun t
    + curvatureAt (leviCivita g) (point γ.toC1Curve t) (Y.toFun t)
      (curveVelocity γ.toC1Curve t) (curveVelocity γ.toC1Curve t) = 0

/-- The actual Jacobi fields are the smooth along-sections satisfying the
genuine equation, without a prescribed coordinate-basis assumption. -/
abbrev JacobiField (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ) :=
  {Y : SmoothAlongField γ.toC1Curve // IsJacobi g γ hg Y}

/-- Exact coordinate form of the genuine equation, using the already
proved pointwise expansion of the actual curvature operator. -/
theorem jacobi_coordinate_iff (g : Metric U) (γ : C2Curve U I) (hg : IsGeodesic g γ)
    (Y : SmoothAlongField γ.toC1Curve) :
    IsJacobi g γ hg Y ↔ ∀ (t : ↥I) (k : Fin n),
      smoothCovComponent (leviCivita g) γ.toC1Curve
        (covSmooth (leviCivita g) γ.toC1Curve (geodesic_smooth g γ hg) Y) k t +
      ∑ i, ∑ j, ∑ l,
        alongCoord γ.toC1Curve Y.toFun i t * deriv γ.x t j * deriv γ.x t l *
          curvatureMatrix (leviCivita g) i j k l (point γ.toC1Curve t) = 0 := by
  constructor
  · intro H t k
    have h := congrArg (fun v => (tangentBasis (point γ.toC1Curve t)).repr v k) (H t)
    simp only [map_add,Finsupp.add_apply,map_zero,Finsupp.zero_apply] at h
    rw [← alongCoord_read, covSmooth_reading, curvatureAt_coordinate_read] at h
    simpa only [← alongCoord_read γ.toC1Curve Y.toFun,velocity_reading] using h
  · intro H t
    apply (tangentBasis (point γ.toC1Curve t)).repr.injective
    ext k
    simp only [map_add,Finsupp.add_apply,map_zero,Finsupp.zero_apply]
    rw [← alongCoord_read, covSmooth_reading, curvatureAt_coordinate_read]
    simpa only [← alongCoord_read γ.toC1Curve Y.toFun,velocity_reading] using H t k

end
end MathLibrary.DifferentialGeometry.JacobiFields
