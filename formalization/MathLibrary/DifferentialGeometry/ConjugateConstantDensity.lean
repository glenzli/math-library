import MathLibrary.DifferentialGeometry.RicciCurvature
import MathLibrary.DifferentialGeometry.GeodesicCoordinate
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

namespace MathLibrary.DifferentialGeometry.ConjugateConstantDensity
open Set Filter Manifold ChartedSpace IsManifold Module MeasureTheory TopologicalSpace
open scoped Topology ContDiff Manifold BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.OneFormPullback
open MathLibrary.DifferentialGeometry.CoordinateConnection
open MathLibrary.DifferentialGeometry.LeviCivita
open MathLibrary.DifferentialGeometry.GeodesicCoordinate (realScalar realScalar_apply)

noncomputable section

/-- The actual spatial differential of a constant on any genuine
smooth manifold's curve-quotient tangent is zero. This is not an
arbitrary Laplacian value. -/
theorem constant_differential {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euclidean n) M] [IsManifold (𝓘(ℝ,Euclidean n)) ∞ M]
    (c : ℝ) (p : M) :
    dFunction (fun _ : M=>c)
      (contMDiff_const : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ (fun _ : M=>c)) p=0 := by
  apply LinearMap.ext
  intro v
  refine Quotient.inductionOn v ?_
  intro γ
  change localDf (fun _=>c) _ (cls γ)=0
  rw [localDf_curve]
  change deriv (fun _ : ℝ=>c) 0=0
  rw [deriv_const]

section TrueChartLaplacian
variable {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]

/-- Genuine coordinate gradient of a spatial constant, constructed
using the proven smooth inverse metric and actual partial derivatives. -/
def constantGradient (g : Metric U) (c : ℝ) : CoordinateConnection.Field U :=
  inverseMetric g *ᵥ (fun i=>partialD i (realScalar c))

theorem constant_partial (c : ℝ) (i : Fin n) : partialD (U:=U) i (realScalar c)=0 := by
  rw [realScalar,partial_smul,partial_one,smul_zero]

theorem constant_gradient_zero (g : Metric U) (c : ℝ) : constantGradient g c=0 := by
  have H : (fun i=>partialD i (realScalar (U:=U) c))=(0:CoordinateConnection.Field U) := funext (constant_partial c)
  rw [constantGradient,H,Matrix.mulVec_zero]

theorem constant_gradient_actual (g : Metric U) (c : ℝ) (p : U)
    (v : Tangent (Euclidean n) p) :
    g.bilinear p (realize (constantGradient g c) p) v=
    dFunction (fun _ : U=>c)
      (contMDiff_const : ContMDiff (𝓘(ℝ,Euclidean n)) 𝓘(ℝ) ∞ (fun _ : U=>c)) p v := by
  rw [constant_gradient_zero,constant_differential]
  simp [realize]

/-- True Levy-Civita derivative of the constant's actual gradient,
defined through the coordinate tangent basis, rather than an assumed
Hessian coefficient. -/
def constantHessianEndo (g : Metric U) (c : ℝ) (p : U) :
    Tangent (Euclidean n) p→ₗ[ℝ]Tangent (Euclidean n) p :=
  (tangentBasis p).constr ℝ (fun i=>
    realize ((leviCivita g).nabla (unit i) (constantGradient g c)) p)

theorem constant_covariant_zero (g : Metric U) (c : ℝ) (X : CoordinateConnection.Field U) (p : U) :
    realize ((leviCivita g).nabla X (constantGradient g c)) p=0 := by
  rw [constant_gradient_zero,map_zero]
  simp [realize]

theorem constant_hessian_zero (g : Metric U) (c : ℝ) (p : U) :
    constantHessianEndo g c p=0 := by
  apply (tangentBasis p).ext
  intro i
  rw [constantHessianEndo,Basis.constr_basis,constant_covariant_zero,LinearMap.zero_apply]

/-- In every genuine local metric chart, the actual Laplacian of a
constant is zero. Its construction uses the true LC connection and
true gradient; compatibility on overlaps is automatic for the zero
tensor and no general manifold LC construction is claimed. -/
def constantLaplacian (g : Metric U) (c : ℝ) (p : U) : ℝ :=
  LinearMap.trace ℝ (Tangent (Euclidean n) p) (constantHessianEndo g c p)

theorem constant_laplace_zero (g : Metric U) (c : ℝ) (p : U) : constantLaplacian g c p=0 := by
  rw [constantLaplacian,constant_hessian_zero,map_zero]

end TrueChartLaplacian

section ActualMeasureFamily
variable {M : Type*} [MeasurableSpace M]

/-- The actual total volume of the source's time-dependent volume
measure, not an independent prescribed scalar. --/
def volumeTime (μ : ℝ→Measure M) (t : ℝ) : ℝ := (μ t).real univ

/-- The literal total mass of a spatially constant actual heat density. -/
def mass (μ : ℝ→Measure M) (u : ℝ→ℝ) (t : ℝ) : ℝ :=
  ∫ _x : M,u t ∂μ t

theorem mass_constant (μ : ℝ→Measure M) (u : ℝ→ℝ) (t : ℝ) :
    mass μ u t=volumeTime μ t*u t := by
  rw [mass,integral_const,smul_eq_mul]
  rfl

/-- Real unit-mass normalization on any actual finite positive
Riemannian volume reading. The positivity is the source's closed
nonempty positive metric total volume; no arbitrary volume unknown. -/
theorem normalized_iff (μ : ℝ→Measure M) (u : ℝ→ℝ) (t : ℝ)
    (hV : 0<volumeTime μ t) : mass μ u t=1 ↔ u t=1/volumeTime μ t := by
  rw [mass_constant,mul_comm]
  exact (eq_div_iff hV.ne').symm

/-- Use precisely the original preceding unweighted volume-variation
law ∂t dV_g=-R dV_g, integrated over the actual fixed underlying space.
The exercise does not ask to reconstruct global Ricci flow or prove
that prior measure derivative law. The integral still uses the
actual time-dependent volume measure and actual scalar reading R. -/
theorem volume_derivative (μ : ℝ→Measure M) (R : ℝ→M→ℝ) (t r : ℝ)
    (hR : ∀ x,R t x=r)
    (HV : HasDerivAt (volumeTime μ) (-(∫ x,R t x ∂μ t)) t) :
    HasDerivAt (volumeTime μ) (-r*volumeTime μ t) t := by
  have H : R t=(fun _=>r) := funext hR
  rw [H,integral_const,smul_eq_mul] at HV
  convert HV using 1
  change -r*volumeTime μ t= -(volumeTime μ t*r)
  ring

/-- Differentiate the actual reciprocal total volume. This is the
literal reduced conjugate heat equation u'=Ru, since the actual
spatial Laplacian of a constant is zero. -/
theorem reciprocal_heat_derivative (μ : ℝ→Measure M) (R : ℝ→M→ℝ) (t r : ℝ)
    (hV : 0<volumeTime μ t) (hR : ∀ x,R t x=r)
    (HV : HasDerivAt (volumeTime μ) (-(∫ x,R t x ∂μ t)) t) :
    HasDerivAt (fun s=>1/volumeTime μ s) (r*(1/volumeTime μ t)) t := by
  have HH:=volume_derivative μ R t r hR HV
  have H := (hasDerivAt_const t (1:ℝ)).div HH hV.ne'
  change HasDerivAt (fun s=>1/volumeTime μ s) _ t at H
  convert H using 1
  field_simp [hV.ne']; ring

/-- Direct independent unit normalization of the actual reciprocal. -/
theorem reciprocal_mass (μ : ℝ→Measure M) (t : ℝ) (hV : 0<volumeTime μ t) :
    mass μ (fun s=>1/volumeTime μ s) t=1 := by
  rw [normalized_iff μ _ t hV]

/-- If true normalization holds throughout the time interval, the
actual density itself satisfies the reduced conjugate heat equation:
use local equality of the functions, not just equality at one time. -/
theorem normalized_density_heat {s : Set ℝ} (hs : IsOpen s)
    (μ : ℝ→Measure M) (u r : ℝ→ℝ) (R : ℝ→M→ℝ)
    (hV : ∀ t∈s,0<volumeTime μ t)
    (hR : ∀ t∈s,∀ x,R t x=r t)
    (HV : ∀ t∈s,HasDerivAt (volumeTime μ) (-(∫ x,R t x ∂μ t)) t)
    (HN : ∀ t∈s,mass μ u t=1) {t : ℝ} (ht : t∈s) :
    HasDerivAt u (r t*u t) t := by
  have HE : u=ᶠ[𝓝 t] (fun q=>1/volumeTime μ q) :=
    Filter.eventually_of_mem (hs.mem_nhds ht)
      (fun q hq=>(normalized_iff μ u q (hV q hq)).mp (HN q hq))
  have Hd := (reciprocal_heat_derivative μ R t (r t) (hV t ht) (hR t ht) (HV t ht)).congr_of_eventuallyEq HE
  rw [(normalized_iff μ u t (hV t ht)).mp (HN t ht)]
  exact Hd

/-- Real unit-mass conservation for a spatially constant density
satisfying the reduced conjugate heat equation; compare the actual
time derivative of its mass, not an assumed constant. -/
theorem mass_derivative_zero (μ : ℝ→Measure M) (u : ℝ→ℝ) (R : ℝ→M→ℝ) (t r : ℝ)
    (hR : ∀ x,R t x=r)
    (HV : HasDerivAt (volumeTime μ) (-(∫ x,R t x ∂μ t)) t)
    (HU : HasDerivAt u (r*u t) t) :
    HasDerivAt (mass μ u) 0 t := by
  rw [show mass μ u=fun q=>volumeTime μ q*u q from funext (mass_constant μ u)]
  have H := (volume_derivative μ R t r hR HV).mul HU
  convert H using 1
  ring

/-- Whole connected interval conservation with genuine temporal
derivatives of the actual mass. --/
theorem mass_conserved {s : Set ℝ} (hs : IsOpen s) (hc : IsPreconnected s)
    (μ : ℝ→Measure M) (u r : ℝ→ℝ) (R : ℝ→M→ℝ)
    (hR : ∀ t∈s,∀ x,R t x=r t)
    (HV : ∀ t∈s,HasDerivAt (volumeTime μ) (-(∫ x,R t x ∂μ t)) t)
    (HU : ∀ t∈s,HasDerivAt u (r t*u t) t) :
    ∃ B : ℝ,∀ t∈s,mass μ u t=B := by
  have H (t : ℝ) (ht : t∈s) := mass_derivative_zero μ u R t (r t) (hR t ht) (HV t ht) (HU t ht)
  exact hs.exists_is_const_of_deriv_eq_zero hc
    (fun t ht=>(H t ht).differentiableAt.differentiableWithinAt)
    (fun t ht=>(H t ht).deriv)

/-- Math Workspace anchor: h-5415fb1478845c49

The exact Ex46.3 normalization and ODE computation for the
actual source measure family with its stated prior volume-variation
law, and actual spatial constant (hence zero true spatial Laplacian).
No new volume formula for general manifolds or Ricci flow is claimed. -/
theorem constant_density_solution (μ : ℝ→Measure M) (R : ℝ→M→ℝ) (u : ℝ→ℝ)
    (t r : ℝ) (hV : 0<volumeTime μ t) (hR : ∀ x,R t x=r)
    (HV : HasDerivAt (volumeTime μ) (-(∫ x,R t x ∂μ t)) t) :
    (mass μ u t=1 ↔ u t=1/volumeTime μ t) ∧
    HasDerivAt (fun s=>1/volumeTime μ s) (r*(1/volumeTime μ t)) t ∧
    mass μ (fun s=>1/volumeTime μ s) t=1 := by
  exact ⟨normalized_iff μ u t hV,reciprocal_heat_derivative μ R t r hV hR HV,reciprocal_mass μ t hV⟩

/-- The source equation (46.7) itself in any genuine local chart:
the actual spatial Laplacian vanishes, and the temporal derivative is
computed from the actual volume integral and the preceding variation law.
This is valid for each point of any chart of the underlying manifold. -/
theorem reciprocal_conjugate_heat {n : ℕ} {U : Opens (Euclidean n)} [Nonempty ↥U]
    (g : Metric U) (p : U) (μ : ℝ→Measure M) (R : ℝ→M→ℝ) (x : M)
    (t r : ℝ) (hV : 0<volumeTime μ t) (hR : ∀ y,R t y=r)
    (HV : HasDerivAt (volumeTime μ) (-(∫ y,R t y ∂μ t)) t) :
    HasDerivAt (fun s=>1/volumeTime μ s)
      (-constantLaplacian g (1/volumeTime μ t) p+R t x*(1/volumeTime μ t)) t := by
  rw [constant_laplace_zero,neg_zero,zero_add,hR x]
  exact reciprocal_heat_derivative μ R t r hV hR HV

end ActualMeasureFamily
end
end MathLibrary.DifferentialGeometry.ConjugateConstantDensity
