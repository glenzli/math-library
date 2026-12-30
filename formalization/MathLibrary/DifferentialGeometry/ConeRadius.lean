import MathLibrary.DifferentialGeometry.RiemannianDistance
import MathLibrary.DifferentialGeometry.RiemannianMetrics
import Mathlib.Analysis.Calculus.DerivativeTest

namespace MathLibrary.DifferentialGeometry.ConeRadius
open Set Filter Manifold ChartedSpace IsManifold SignType
open scoped Topology ContDiff Manifold
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.RiemannianDistance (nativeTangentEquiv)

noncomputable section
variable {ι : Type*} [Fintype ι]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
variable [IsManifold (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ N]
local notation "E" => EuclideanSpace ℝ ι

/-- An actual C² path (r,y) in the positive cone over an arbitrary
Riemannian manifold, with its genuine open interval of definition. -/
structure ConePath (U : Set ℝ) where
  r : ℝ → ℝ
  y : ℝ → N
  r_smooth : ContDiffOn ℝ 2 r U
  y_smooth : ContMDiffOn 𝓘(ℝ) (𝓘(ℝ,E)) 2 y U
  r_positive : ∀ t∈U, 0<r t

variable {U : Set ℝ} (h : RiemannianMetric (ι:=ι) (M:=N))
variable (γ : ConePath (ι:=ι) (N:=N) U)

/-- The actual manifold derivative of the fiber path y, transported to
the textbook's actual curve-quotient tangent vector, not an arbitrary speed. -/
def fiberVelocity (t : ℝ) : Tangent E (γ.y t) :=
  (nativeTangentEquiv (γ.y t)).symm
    (mfderiv 𝓘(ℝ) (𝓘(ℝ,E)) γ.y t (1 : TangentSpace 𝓘(ℝ) t))

theorem fiberVelocity_native (t : ℝ) :
    nativeTangentEquiv (γ.y t) (fiberVelocity γ t) =
      mfderiv 𝓘(ℝ) (𝓘(ℝ,E)) γ.y t (1 : TangentSpace 𝓘(ℝ) t) :=
  (nativeTangentEquiv (γ.y t)).apply_symm_apply _

def fiberQuadratic (t : ℝ) : ℝ := h.bilinear (γ.y t) (fiberVelocity γ t) (fiberVelocity γ t)

theorem fiberQuadratic_nonneg (t : ℝ) : 0≤fiberQuadratic h γ t := by
  by_cases hv : fiberVelocity γ t=0
  · simp [fiberQuadratic,hv]
  · exact (h.positive _ _ hv).le

def fiberSpeed (t : ℝ) : ℝ := Real.sqrt (fiberQuadratic h γ t)

theorem fiberSpeed_nonneg (t : ℝ) : 0≤fiberSpeed h γ t := Real.sqrt_nonneg _
theorem fiberSpeed_sq (t : ℝ) : (fiberSpeed h γ t)^2=fiberQuadratic h γ t :=
  Real.sq_sqrt (fiberQuadratic_nonneg h γ t)

/-- The actual product-tangent evaluation of g = dr² + r²h, i.e.
the first formula of this chapter specialized to f(r)=r. -/
def conePair (p : N) (r : ℝ) (v w : ℝ × Tangent E p) : ℝ :=
  v.1*w.1+r^2*h.bilinear p v.2 w.2

theorem conePair_self_nonneg (p : N) (r : ℝ) (v : ℝ × Tangent E p) : 0≤conePair h p r v v := by
  have hv : 0≤h.bilinear p v.2 v.2 := by
    by_cases H : v.2=0
    · simp [H]
    · exact (h.positive _ _ H).le
  change 0≤v.1*v.1+r^2*h.bilinear p v.2 v.2
  exact add_nonneg (mul_self_nonneg _) (mul_nonneg (sq_nonneg _) hv)

def speedSq (t : ℝ) : ℝ := conePair h (γ.y t) (γ.r t)
  (deriv γ.r t,fiberVelocity γ t) (deriv γ.r t,fiberVelocity γ t)

theorem speedSq_reading (t : ℝ) : speedSq h γ t=(deriv γ.r t)^2+(γ.r t)^2*(fiberSpeed h γ t)^2 := by
  rw [fiberSpeed_sq]
  unfold speedSq conePair fiberQuadratic
  ring

def momentum (t : ℝ) : ℝ := (γ.r t)^2*fiberSpeed h γ t

/-- Exercise 42.4 explicitly asks to apply the immediately preceding
(42.5) and (42.6). Here their exact antecedent is retained: genuine
unit metric speed, conserved positive ℓ, and the radial component of
the geodesic equation for f(r)=r. This is not a claim to have derived
the general warped-product connection/curvature theorem on all manifolds. -/
structure SourceEquations (ell : ℝ) : Prop where
  unitSpeed : ∀ t∈U, speedSq h γ t=1
  conserved : ∀ t∈U, momentum h γ t=ell
  radial : ∀ t∈U, deriv (deriv γ.r) t=γ.r t*(fiberSpeed h γ t)^2

theorem effective_energy {ell : ℝ} (H : SourceEquations h γ ell) {t : ℝ} (ht : t∈U) :
    (deriv γ.r t)^2+ell^2/(γ.r t)^2=1 := by
  rw [←H.conserved t ht,momentum]
  calc
    (deriv γ.r t)^2+((γ.r t)^2*fiberSpeed h γ t)^2/(γ.r t)^2 = speedSq h γ t := by
      rw [speedSq_reading]
      field_simp [(γ.r_positive t ht).ne']
    _ = 1 := H.unitSpeed t ht

/-- Math Workspace anchor: h-9f07aab50c8373be
The original inequality for every point of every source path, with no
restriction on the dimension, curvature, or chart of the fiber. -/
theorem radius_ge_momentum {ell : ℝ} (hell : 0<ell) (H : SourceEquations h γ ell) {t : ℝ}
    (ht : t∈U) : ell≤γ.r t := by
  have hr := γ.r_positive t ht
  have E₀ := effective_energy h γ H ht
  have E₁ : (deriv γ.r t*γ.r t)^2+ell^2=(γ.r t)^2 := by
    field_simp [hr.ne'] at E₀
    linear_combination E₀
  exact (sq_le_sq₀ hell.le hr.le).mp (by nlinarith [sq_nonneg (deriv γ.r t*γ.r t)])

/-- Exact first- and second-derivative computations at every occurrence
of the critical radius, including the paired answer's value 1/ell. -/
theorem equality_derivatives {ell : ℝ} (hell : 0<ell) (H : SourceEquations h γ ell)
    {t : ℝ} (ht : t∈U) (he : γ.r t=ell) :
    deriv γ.r t=0 ∧ deriv (deriv γ.r) t=1/ell := by
  have HE := effective_energy h γ H ht
  rw [he,div_self (pow_ne_zero 2 hell.ne')] at HE
  have hd : deriv γ.r t=0 := by nlinarith
  have HL := H.conserved t ht
  rw [momentum,he] at HL
  have hs : fiberSpeed h γ t=1/ell := by
    calc
      fiberSpeed h γ t = ell/ell^2 := by
        apply (eq_div_iff (pow_ne_zero 2 hell.ne')).mpr
        linarith
      _ = 1/ell := by field_simp [hell.ne']
  constructor
  · exact hd
  · rw [H.radial t ht,he,hs]
    field_simp [hell.ne']

/-- The paired answer says strict local minimum, not merely stationary.
Since every nearby equality would force a zero derivative, the actual
calculus sign theorem applied to r' excludes a second equality. -/
theorem equality_strict_min {ell : ℝ} (hell : 0<ell) (H : SourceEquations h γ ell)
    (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀∈U) (he : γ.r t₀=ell) :
    ∀ᶠ t in 𝓝 t₀, t≠t₀ → γ.r t₀<γ.r t := by
  obtain ⟨hd,hdd⟩ := equality_derivatives h γ hell H ht₀ he
  have hp : 0<deriv (deriv γ.r) t₀ := by rw [hdd]; positivity
  have hs := eventually_nhdsWithin_sign_eq_of_deriv_pos hp hd
  filter_upwards [hU.mem_nhds ht₀,hs] with t ht hsign
  intro hne
  rw [he]
  apply lt_of_le_of_ne (radius_ge_momentum h γ hell H ht)
  intro ht_eq
  have hdz := (equality_derivatives h γ hell H ht ht_eq.symm).1
  rw [hdz,sign_zero] at hsign
  exact hne (sub_eq_zero.mp (sign_eq_zero_iff.mp hsign.symm))

/-- Math Workspace anchor: h-9f07aab50c8373be
The full exercise and paired answer from the exact prior source equations. -/
theorem exercise42_4 {ell : ℝ} (hell : 0<ell) (H : SourceEquations h γ ell)
    (hU : IsOpen U) :
    (∀ t∈U,ell≤γ.r t) ∧
    (∀ t∈U,γ.r t=ell → deriv γ.r t=0 ∧
      deriv (deriv γ.r) t=1/ell ∧ 0<deriv (deriv γ.r) t ∧
      ∀ᶠ s in 𝓝 t, s≠t → γ.r t<γ.r s) := by
  refine ⟨fun t ht=>radius_ge_momentum h γ hell H ht,?_⟩
  intro t ht he
  obtain ⟨hd,hdd⟩ := equality_derivatives h γ hell H ht he
  exact ⟨hd,hdd,by rw [hdd]; positivity,equality_strict_min h γ hell H hU ht he⟩

end
end MathLibrary.DifferentialGeometry.ConeRadius
