import MathLibrary.DifferentialGeometry.ConeRadius
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace MathLibrary.DifferentialGeometry.RadialJacobiNorm
open Set Filter Manifold ChartedSpace IsManifold
open scoped Topology ContDiff Manifold
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.RiemannianDistance (nativeTangentEquiv nativeTangent_velocity)
open MathLibrary.DifferentialGeometry.ConeRadius (conePair)

noncomputable section
variable {ι : Type*} [Fintype ι]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
variable [IsManifold (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ N]
local notation "FiberModel" => EuclideanSpace ℝ ι
variable {p : N}

/-- The actual radial family (r,y(s)), with an arbitrary smooth fiber
representative of X. Its natural domain is the product of the two open
intervals; the functions are total only to read ordinary derivatives. -/
def radialFamily (δ : Curve FiberModel p) (s r : ℝ) : ℝ × N := (r,δ.toFun s)

def J (δ : Curve FiberModel p) : ℝ × Tangent FiberModel p := (0,cls (E:=FiberModel) (p:=p) δ)
def T (p : N) : ℝ × Tangent FiberModel p := (1,0)

omit [IsManifold (𝓘(ℝ,FiberModel)) ∞ N] in
/-- The derivative in the actual radial direction has native components (1,0). -/
theorem radial_derivative (δ : Curve FiberModel p) (s r : ℝ) :
    (mfderiv 𝓘(ℝ) ((𝓘(ℝ)).prod (𝓘(ℝ,FiberModel))) (radialFamily δ s) r
      (1 : TangentSpace 𝓘(ℝ) r) : ℝ × FiberModel)=(1,0) := by
  unfold radialFamily
  rw [mfderiv_prod_left]
  rfl

/-- The true variation derivative is the given curve class X in the fiber,
using the already proved native/quotient identification. -/
theorem variation_derivative (δ : Curve FiberModel p) (r : ℝ) :
    (mfderiv 𝓘(ℝ) ((𝓘(ℝ)).prod (𝓘(ℝ,FiberModel))) (fun s => radialFamily δ s r) 0
      (1 : TangentSpace 𝓘(ℝ) (0:ℝ)) : ℝ × FiberModel)=
      (0,(nativeTangentEquiv p (cls (E:=FiberModel) (p:=p) δ) : FiberModel)) := by
  have HD := (δ.smooth.contMDiffAt (δ.domain_open.mem_nhds δ.zero_mem)).mdifferentiableAt (by simp)
  unfold radialFamily
  rw [mfderiv_prodMk mdifferentiableAt_const HD,mfderiv_const]
  change (0,(mfderiv 𝓘(ℝ) (𝓘(ℝ,FiberModel)) δ.toFun 0 (1 : TangentSpace 𝓘(ℝ) (0:ℝ)) : FiberModel)) = _
  rw [nativeTangent_velocity]
  rfl

variable (h : RiemannianMetric (ι:=ι) (M:=N)) (f : ℝ → ℝ)

/-- Genuine bilinear reading of the source metric on the split tangent
space, via the already proved metric expression. -/
def warpPair (r : ℝ) (v w : ℝ × Tangent FiberModel p) : ℝ := conePair h p (f r) v w

def fiberNorm (δ : Curve FiberModel p) : ℝ := Real.sqrt (h.bilinear p (cls (E:=FiberModel) (p:=p) δ) (cls (E:=FiberModel) (p:=p) δ))
def fieldNorm (δ : Curve FiberModel p) (r : ℝ) : ℝ := Real.sqrt (warpPair (p:=p) h f r (J (ι:=ι) (p:=p) δ) (J (ι:=ι) (p:=p) δ))

theorem fiberNorm_pos (δ : Curve FiberModel p) (hx : cls (E:=FiberModel) (p:=p) δ ≠ 0) : 0 < fiberNorm h δ :=
  Real.sqrt_pos.mpr (h.positive _ _ hx)

theorem radial_metric_reading (δ : Curve FiberModel p) (r : ℝ) :
    warpPair (p:=p) h f r (T (ι:=ι) p) (T (ι:=ι) p)=1 ∧
    warpPair (p:=p) h f r (T (ι:=ι) p) (J (ι:=ι) (p:=p) δ)=0 ∧
    warpPair (p:=p) h f r (J (ι:=ι) (p:=p) δ) (J (ι:=ι) (p:=p) δ)=(f r)^2*h.bilinear p (cls (E:=FiberModel) (p:=p) δ) (cls (E:=FiberModel) (p:=p) δ) := by
  simp [warpPair,conePair,T,J]

/-- The family really has radial unit speed, and its variation norm is
exactly f(r) times its fixed fiber norm (for f positive). -/
theorem norm_reading (δ : Curve FiberModel p) {r : ℝ} (hr : 0<f r) : fieldNorm h f δ r=fiberNorm h δ*f r := by
  unfold fieldNorm fiberNorm
  rw [(radial_metric_reading h f δ r).2.2,Real.sqrt_mul (sq_nonneg (f r)),Real.sqrt_sq hr.le]
  ring

variable {U : Set ℝ}

/-- Genuine derivatives of the norm, on the true open radial interval. -/
theorem norm_derivative (δ : Curve FiberModel p) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hp : ∀ r∈U,0<f r) {r : ℝ} (hr : r∈U) :
    deriv (fieldNorm h f δ) r=fiberNorm h δ*deriv f r := by
  have H : fieldNorm h f δ =ᶠ[𝓝 r] fun s=>fiberNorm h δ*f s := by
    filter_upwards [hU.mem_nhds hr] with s hs
    exact norm_reading h f δ (hp s hs)
  rw [H.deriv_eq]
  have Hf : DifferentiableAt ℝ f r := (hf.contDiffAt (hU.mem_nhds hr)).differentiableAt (by simp)
  have H' := ((hasDerivAt_const r (fiberNorm h δ)).mul Hf.hasDerivAt).deriv
  change deriv (fun s => fiberNorm h δ*f s) r = _ at H'
  rw [H']
  simp

theorem norm_second_derivative (δ : Curve FiberModel p) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hp : ∀ r∈U,0<f r) {r : ℝ} (hr : r∈U) :
    deriv (deriv (fieldNorm h f δ)) r=fiberNorm h δ*deriv (deriv f) r := by
  have H : deriv (fieldNorm h f δ) =ᶠ[𝓝 r] fun s=>fiberNorm h δ*deriv f s := by
    filter_upwards [hU.mem_nhds hr] with s hs
    exact norm_derivative h f δ hU hf hp hs
  rw [H.deriv_eq]
  have Hf : DifferentiableAt ℝ (deriv f) r :=
    (((hf.deriv_of_isOpen hU (m:=∞) (by simp)).contDiffAt
      (hU.mem_nhds hr)).differentiableAt (by simp))
  have H' := ((hasDerivAt_const r (fiberNorm h δ)).mul Hf.hasDerivAt).deriv
  change deriv (fun s => fiberNorm h δ*deriv f s) r = _ at H'
  rw [H']
  simp

theorem norm_pos (δ : Curve FiberModel p) {r : ℝ} (hr : 0<f r) (hx : cls (E:=FiberModel) (p:=p) δ ≠ 0) : 0<fieldNorm h f δ r := by
  rw [norm_reading h f δ hr]
  exact mul_pos (fiberNorm_pos h δ hx) hr

/-- Math Workspace anchor: h-bf8b248a336d2356
The original derivative readout from the metric and the nonzero variation
field (nothing is being asserted about an arbitrary Jacobi field). -/
theorem norm_curvature_readout (δ : Curve FiberModel p) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hp : ∀ r∈U,0<f r) (hx : cls (E:=FiberModel) (p:=p) δ ≠ 0) {r : ℝ} (hr : r∈U) :
    -(deriv (deriv (fieldNorm h f δ)) r)/fieldNorm h f δ r= -(deriv (deriv f) r)/f r := by
  rw [norm_second_derivative h f δ hU hf hp hr,norm_reading h f δ (hp r hr)]
  field_simp [(fiberNorm_pos h δ hx).ne',(hp r hr).ne']

/-- Actual Gram determinant and numerator of the radial-sectional ratio.
R denotes the split tangent vector R(T,J)J, subsequently evaluated
using the exact prior curvature theorem 42.2. -/
def radialGram (δ : Curve FiberModel p) (r : ℝ) : ℝ := warpPair (p:=p) h f r (T (ι:=ι) p) (T (ι:=ι) p)*
  warpPair (p:=p) h f r (J (ι:=ι) (p:=p) δ) (J (ι:=ι) (p:=p) δ)-(warpPair (p:=p) h f r (T (ι:=ι) p) (J (ι:=ι) (p:=p) δ))^2

def radialRatio (δ : Curve FiberModel p) (r : ℝ) (R : ℝ × Tangent FiberModel p) : ℝ :=
  warpPair (p:=p) h f r R (T (ι:=ι) p)/radialGram h f δ r

theorem radialGram_reading (δ : Curve FiberModel p) (r : ℝ) : radialGram h f δ r=(f r)^2*h.bilinear p (cls (E:=FiberModel) (p:=p) δ) (cls (E:=FiberModel) (p:=p) δ) := by
  obtain ⟨ht,htj,hj⟩ := radial_metric_reading h f δ r
  simp [radialGram,ht,htj,hj]

theorem radialGram_pos (δ : Curve FiberModel p) {r : ℝ} (hr : 0<f r) (hx : cls (E:=FiberModel) (p:=p) δ≠0) : 0<radialGram h f δ r := by
  rw [radialGram_reading]
  exact mul_pos (sq_pos_of_pos hr) (h.positive _ _ hx)

/-- The source explicitly uses its preceding curvature formula. Using
that same exact input for R(T,J)J (not assuming the requested norm
readout), the genuine metric sectional ratio is its claimed value. -/
theorem source_radial_ratio (δ : Curve FiberModel p) {r : ℝ} (hr : 0<f r) (hx : cls (E:=FiberModel) (p:=p) δ≠0)
    (R : ℝ × Tangent FiberModel p)
    (hR : R=(-f r*deriv (deriv f) r*h.bilinear p (cls (E:=FiberModel) (p:=p) δ) (cls (E:=FiberModel) (p:=p) δ)) • T (ι:=ι) p) :
    radialRatio h f δ r R= -(deriv (deriv f) r)/f r := by
  rw [radialRatio,radialGram_reading,hR]
  simp [warpPair,conePair,T]
  field_simp [hr.ne',(h.positive _ _ hx).ne']

/-- Math Workspace anchor: h-bf8b248a336d2356
Full paired answer of Exercise 42.5: actual variation field and norm,
first/second derivatives and radial sectional readout, using the explicit
prior curvature operator formula for the radial plane. -/
theorem exercise42_5 (δ : Curve FiberModel p) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hp : ∀ r∈U,0<f r) (hx : cls (E:=FiberModel) (p:=p) δ≠0) {r : ℝ} (hr : r∈U)
    (R : ℝ × Tangent FiberModel p)
    (hR : R=(-f r*deriv (deriv f) r*h.bilinear p (cls (E:=FiberModel) (p:=p) δ) (cls (E:=FiberModel) (p:=p) δ)) • T (ι:=ι) p) :
    fieldNorm h f δ r=fiberNorm h δ*f r ∧
    deriv (fieldNorm h f δ) r=fiberNorm h δ*deriv f r ∧
    deriv (deriv (fieldNorm h f δ)) r=fiberNorm h δ*deriv (deriv f) r ∧
    radialRatio h f δ r R= -(deriv (deriv f) r)/f r ∧
    radialRatio h f δ r R= -(deriv (deriv (fieldNorm h f δ)) r)/fieldNorm h f δ r := by
  have hK := source_radial_ratio h f δ (hp r hr) hx R hR
  exact ⟨norm_reading h f δ (hp r hr),norm_derivative h f δ hU hf hp hr,
    norm_second_derivative h f δ hU hf hp hr,hK,
    hK.trans (norm_curvature_readout h f δ hU hf hp hx hr).symm⟩

end
end MathLibrary.DifferentialGeometry.RadialJacobiNorm
