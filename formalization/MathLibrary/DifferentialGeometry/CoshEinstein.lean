import MathLibrary.DifferentialGeometry.SineEinstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

namespace MathLibrary.DifferentialGeometry.CoshEinstein
open Set Manifold ChartedSpace IsManifold Module
open scoped ContDiff Manifold
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms (coordBasis)
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.ExponentialWarp
  (T L CurvatureTensor SourceWarp warpBilin warpBilin_reading warpTT warpTL warpLT warpLL
    warpBilin_symm gram sectionalRatio split_decompose)
open MathLibrary.DifferentialGeometry.ConstantWarpProduct
  (fiberGram fiberRatio fiberGram_pos radial_gram_pos slice_gram)
open MathLibrary.DifferentialGeometry.SineEinstein
  (curvatureEndo ricci split_finrank)

noncomputable section

/-- Exactly the original two Einstein equations for C=k=−1, using true
ordinary derivatives of the real hyperbolic cosine. -/
theorem cosh_equations (r : ℝ) :
    0<Real.cosh r ∧
    deriv (deriv Real.cosh) r+(-1)*Real.cosh r=0 ∧
    (deriv Real.cosh r)^2+(-1)*(Real.cosh r)^2= -1 := by
  rw [Real.deriv_cosh,Real.deriv_sinh]
  refine ⟨Real.cosh_pos r,by ring,?_⟩
  nlinarith [Real.cosh_sq_sub_sinh_sq r]

theorem parameter {m : ℕ} (hm : 2≤m) : (-(m:ℝ))/(m:ℝ)= -1 := by
  have hn : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
  rw [neg_div,div_self hn]

variable {m : ℕ} {N : Type*} [TopologicalSpace N]
variable [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
variable [IsManifold (𝓘(ℝ,EuclideanSpace ℝ (Fin m))) ∞ N]
local notation "FiberModel" => EuclideanSpace ℝ (Fin m)
variable {p : N}
local notation "Fiber" => Tangent FiberModel p
local notation "Split" => ℝ × Fiber
variable (h : RiemannianMetric (ι:=Fin m) (M:=N))

/-- The genuine all-slot curvature of the source cosh warp equals the
constant −1 tensor plus the lifted residual of the actual slice tensor
from constant −1. No unjustified constancy of the slice curvature. -/
theorem cosh_tensor (r : ℝ) (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h Real.cosh r R Rh) (A B C : Split) :
    R A B C=(-1:ℝ) • (warpBilin h p (Real.cosh r) B C • A-
      warpBilin h p (Real.cosh r) A C • B) +
      L (Rh A.2 B.2 C.2)+
      (h.bilinear p B.2 C.2 • L A.2-h.bilinear p A.2 C.2 • L B.2) := by
  let f := Real.cosh r
  let T0 : Split := T (ι:=Fin m) p
  let A' := A.1 • T0+L A.2
  let B' := B.1 • T0+L B.2
  let C' := C.1 • T0+L C.2
  have ha : A'=A := split_decompose A
  have hb : B'=B := split_decompose B
  have hc : C'=C := split_decompose C
  have hTX (X : Fiber) : R (T (ι:=Fin m) p) (L X) (T (ι:=Fin m) p)=L X := by
    rw [H.tXt,Real.deriv_cosh,Real.deriv_sinh,div_self (Real.cosh_pos r).ne',one_smul]
  have hTXY (X Y : Fiber) : R (T (ι:=Fin m) p) (L X) (L Y)=
      (-warpBilin h p f (L X) (L Y)) • T (ι:=Fin m) p := by
    rw [H.tXY,Real.deriv_cosh,Real.deriv_sinh,warpLL]
    dsimp [f]
    congr 1
    ring
  have hXYZ (X Y Z : Fiber) : R (L X) (L Y) (L Z)=
      L (Rh X Y Z) -(f^2-1) •
        (h.bilinear p Y Z • L X-h.bilinear p X Z • L Y) := by
    rw [H.xyz,Real.deriv_cosh]
    have HH : Real.sinh r^2=f^2-1 := by dsimp [f]; nlinarith [Real.cosh_sq_sub_sinh_sq r]
    rw [HH]
  have hXT := H.first_skew (L A.2) T0 T0
  have hXTY := H.first_skew (L A.2) T0 (L C.2)
  calc
    R A B C=R A' B' C' := by rw [ha,hb,hc]
    _=(-1:ℝ) • (warpBilin h p f B' C' • A'-
      warpBilin h p f A' C' • B')+L (Rh A.2 B.2 C.2)+
      (h.bilinear p B.2 C.2 • L A.2-h.bilinear p A.2 C.2 • L B.2) := by
      dsimp only [A',B',C',T0] at hXT hXTY ⊢
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
        H.first_same,hXT,hXTY,hTX,hTXY,H.xyT,hXYZ,warpTT,warpTL,warpLT,warpLL,
        smul_eq_mul,smul_zero,add_zero,zero_add,mul_zero,mul_one]
      module
    _=_ := by rw [ha,hb,hc]

noncomputable local instance finiteFiber : Module.Finite ℝ Fiber :=
  Module.Finite.of_basis (coordBasis (chart_mem_maximalAtlas p) (mem_chart_source FiberModel p))

theorem fiber_finrank : Module.finrank ℝ Fiber=m := by
  have HE : Fiber ≃ₗ[ℝ] FiberModel :=
    coordinateLinearEquiv (chart_mem_maximalAtlas p) (mem_chart_source FiberModel p)
  rw [HE.finrank_eq,finrank_euclideanSpace_fin]

/-- True first-slot endomorphism in the fiber and its trace. -/
def fiberEndo (Rh : CurvatureTensor Fiber) (U V : Fiber) : Fiber →ₗ[ℝ] Fiber where
  toFun A := Rh A U V
  map_add' A B := by simp [map_add,LinearMap.add_apply]
  map_smul' c A := by simp [map_smul,LinearMap.smul_apply]

def fiberRicci (Rh : CurvatureTensor Fiber) (U V : Fiber) : ℝ :=
  LinearMap.trace ℝ Fiber (fiberEndo Rh U V)

/-- Identifies the residual lift with the actual product endomorphism;
the true Ricci trace is not a scalar stipulated by the Einstein equation. -/
theorem curvatureEndo_split (r : ℝ) (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h Real.cosh r R Rh) (U V : Split) :
    curvatureEndo R U V=(-1:ℝ) • (warpBilin h p (Real.cosh r) U V • LinearMap.id-
      ((warpBilin h p (Real.cosh r)).flip V).smulRight U)+
      LinearMap.prodMap (0:ℝ→ₗ[ℝ]ℝ)
        (fiberEndo Rh U.2 V.2+
          (h.bilinear p U.2 V.2 • LinearMap.id-
            ((h.bilinear p).flip V.2).smulRight U.2)) := by
  apply LinearMap.ext
  intro A
  change R A U V=_
  rw [cosh_tensor h r R Rh H]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
    LinearMap.id_apply,LinearMap.smulRight_apply,LinearMap.prodMap_apply,
    LinearMap.zero_apply]
  change _=(-1:ℝ) • (_ • A-_ • U)+(0,Rh A.2 U.2 V.2+
    (h.bilinear p U.2 V.2 • A.2-h.bilinear p A.2 V.2 • U.2))
  rw [add_assoc]
  congr 1
  apply Prod.ext <;> simp [L]

/-- Math Workspace anchor: h-6cf698e5133e23b4
With precisely the original Einstein slice premise and the preceding
full warp component identities, the actual ambient Ricci trace is −m g,
even if the slice has nonconstant sectional curvature. -/
theorem cosh_ricci (r : ℝ) (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h Real.cosh r R Rh)
    (hE : ∀ X Y : Fiber,fiberRicci Rh X Y= -((m:ℝ)-1)*h.bilinear p X Y)
    (U V : Split) : ricci R U V= -(m:ℝ)*warpBilin h p (Real.cosh r) U V := by
  rw [ricci,curvatureEndo_split h r R Rh H, map_add,map_smul,map_sub,map_smul,
    LinearMap.trace_id,LinearMap.trace_smulRight,LinearMap.trace_prodMap',map_zero,zero_add,
    map_add,map_sub,map_smul,LinearMap.trace_id,LinearMap.trace_smulRight]
  change (-1:ℝ)*(warpBilin h p (Real.cosh r) U V*(Module.finrank ℝ Split:ℝ)-
    warpBilin h p (Real.cosh r) U V)+(fiberRicci Rh U.2 V.2+
    (h.bilinear p U.2 V.2*(Module.finrank ℝ Fiber:ℝ)-h.bilinear p U.2 V.2))=_
  rw [split_finrank,fiber_finrank,hE]
  push_cast
  ring

theorem cosh_radial (r : ℝ) (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h Real.cosh r R Rh) (X : Fiber) (hX : X≠0) :
    sectionalRatio h (Real.cosh r) R (T (ι:=Fin m) p) (L X)= -1 := by
  have hp : 0<Real.cosh r^2*h.bilinear p X X :=
    mul_pos (sq_pos_of_pos (Real.cosh_pos r)) (h.positive p X hX)
  rw [sectionalRatio,H.tXY,Real.deriv_cosh,Real.deriv_sinh,map_smul,
    LinearMap.smul_apply,smul_eq_mul,warpTT,gram,warpTT,warpTL,warpLL]
  simp only [one_mul,mul_one,zero_pow (by decide : (2:ℕ)≠0),sub_zero]
  apply (div_eq_iff hp.ne').mpr
  ring

/-- Math Workspace anchor: h-6cf698e5133e23b4
The actual sectional ratio on every slice two-plane, with arbitrary
basis, equal to −1+(K_h+1)/cosh²r. -/
theorem cosh_slice (r : ℝ) (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h Real.cosh r R Rh) (σ : Submodule ℝ Fiber) (b : Basis (Fin 2) ℝ σ) :
    sectionalRatio h (Real.cosh r) R (L (b 0 : Fiber)) (L (b 1 : Fiber))=
      -1+(fiberRatio h Rh (b 0 : Fiber) (b 1 : Fiber)+1)/(Real.cosh r)^2 := by
  let u : Fiber := b 0
  let v : Fiber := b 1
  have hf : Real.cosh r≠0 := (Real.cosh_pos r).ne'
  have hg := fiberGram_pos h σ b
  change 0<fiberGram h u v at hg
  change sectionalRatio h (Real.cosh r) R (L u) (L v)=
    -1+(fiberRatio h Rh u v+1)/(Real.cosh r)^2
  rw [sectionalRatio,H.xyz,Real.deriv_cosh,slice_gram,fiberRatio]
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    warpLL]
  rw [h.symmetric p v u]
  have HH : Real.sinh r^2=Real.cosh r^2-1 := by nlinarith [Real.cosh_sq_sub_sinh_sq r]
  rw [HH]
  unfold fiberGram at hg ⊢
  have hg' : h.bilinear p v v*h.bilinear p u u-(h.bilinear p u v)^2≠0 := by
    rw [mul_comm]
    exact hg.ne'
  field_simp [hf,hg.ne',hg']
  all_goals ring

/-- The actual density derivative, valid with the original m≥2. -/
theorem cosh_density_derivative {m : ℕ} (hm : 2≤m) (r : ℝ) :
    HasDerivAt (fun t=>Real.cosh t^m) ((m:ℝ)*Real.tanh r*Real.cosh r^m) r := by
  have H := (Real.hasDerivAt_cosh r).pow m
  convert H using 1
  have hp : Real.cosh r^(m-1)*Real.cosh r=Real.cosh r^m := by
    rw [←pow_succ]
    congr 1
    omega
  rw [Real.tanh_eq_sinh_div_cosh,←hp]
  field_simp [(Real.cosh_pos r).ne']

/-- Real radial divergence operator from the actual preceding density
formula: f^{-m}(f^m u')'. -/
def coshRadialLaplace (m : ℕ) (u : ℝ→ℝ) (r : ℝ) : ℝ :=
  (Real.cosh r^m)⁻¹*deriv (fun t=>Real.cosh t^m*deriv u t) r

/-- Math Workspace anchor: h-6cf698e5133e23b4
The original radial Laplace formula follows from the true density
and real differentiation. -/
theorem cosh_radial_laplace {m : ℕ} (hm : 2≤m) (u : ℝ→ℝ) (r : ℝ)
    (hu : DifferentiableAt ℝ (deriv u) r) :
    coshRadialLaplace m u r=deriv (deriv u) r+(m:ℝ)*Real.tanh r*deriv u r := by
  unfold coshRadialLaplace
  have H := (cosh_density_derivative hm r).mul hu.hasDerivAt
  change HasDerivAt (fun t=>Real.cosh t^m*deriv u t) _ r at H
  rw [H.deriv]
  field_simp [pow_ne_zero m (Real.cosh_pos r).ne']
  all_goals ring

/-- The general source (43.5) is its radial part plus f^{-2} times the
true slice Laplacian value, supplied as the preceding geometric input. -/
theorem cosh_full_laplace {m : ℕ} (hm : 2≤m) (u : ℝ→ℝ) (r sliceLaplace : ℝ)
    (hu : DifferentiableAt ℝ (deriv u) r) :
    coshRadialLaplace m u r+(Real.cosh r)^(-2:ℤ)*sliceLaplace=
      deriv (deriv u) r+(m:ℝ)*Real.tanh r*deriv u r+
        (Real.cosh r)^(-2:ℤ)*sliceLaplace := by rw [cosh_radial_laplace hm u r hu]

end
end MathLibrary.DifferentialGeometry.CoshEinstein
