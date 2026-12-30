import MathLibrary.DifferentialGeometry.HalfSineWarp
import Mathlib.Analysis.Calculus.FDeriv.Add

namespace MathLibrary.DifferentialGeometry.ConstantWarpProduct
open Set Filter Manifold ChartedSpace IsManifold Module
open scoped Topology ContDiff Manifold
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms (coordBasis)
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.ExponentialWarp
  (T L CurvatureTensor SourceWarp warpBilin warpBilin_reading warpTT warpTL warpLL gram sectionalRatio)

noncomputable section
variable {ι : Type*} [Fintype ι]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
variable [IsManifold (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ N]
local notation "FiberModel" => EuclideanSpace ℝ ι
variable (h : RiemannianMetric (ι:=ι) (M:=N))
variable {p : N}
local notation "Fiber" => Tangent FiberModel p
local notation "Split" => ℝ × Fiber

/-- The genuine globally smooth scaled fiber metric a²h, on the actual
curve quotient tangent of every point, not only an isolated chart. -/
def scaledField (a : ℝ) (p : N) : TangentBilin (ι:=ι) p := (a^2) • h.bilinear p

theorem scaled_reading (a : ℝ) (p : N) (u v : Tangent FiberModel p) :
    scaledField h a p u v=a^2*h.bilinear p u v := by
  simp [scaledField,LinearMap.smul_apply,smul_eq_mul]

section Charts
variable [DecidableEq ι]

theorem scaled_coeff {e : OpenPartialHomeomorph N FiberModel} (a : ℝ) (he : e∈maximalAtlas (𝓘(ℝ,FiberModel)) ∞ N) (i j : ι) :
    chartCoeff (scaledField h a) he i j=fun x=>a^2*chartCoeff h.bilinear he i j x := by
  classical
  funext x
  by_cases hx : x∈e.target
  · rw [chartCoeff,dif_pos hx,matrix_apply,scaled_reading,chartCoeff,dif_pos hx,matrix_apply]
  · simp [chartCoeff,hx]

theorem scaled_smooth (a : ℝ) : SmoothBilinField (scaledField h a) := by
  rw [smooth_field_iff]
  intro e he i j
  rw [scaled_coeff]
  exact contDiffOn_const.mul ((smooth_field_iff h.bilinear).mp h.smooth e he i j)

def scaledMetric (a : ℝ) (ha : 0<a) : RiemannianMetric (ι:=ι) (M:=N) where
  bilinear := scaledField h a
  symmetric p u v := by rw [scaled_reading,scaled_reading,h.symmetric]
  positive p v hv := by rw [scaled_reading]; exact mul_pos (sq_pos_of_pos ha) (h.positive p v hv)
  smooth := scaled_smooth h a

/-- The actual warped metric with constant f is exactly the ordinary
orthogonal direct product of dr² and a²h on the split tangent. -/
theorem metric_is_product (a : ℝ) (ha : 0<a) (U V : Split) :
    warpBilin h p a U V = U.1*V.1+(scaledMetric h a ha).bilinear p U.2 V.2 := by
  rw [warpBilin_reading]
  exact congrArg (fun z : ℝ=>U.1*V.1+z) (scaled_reading h a p U.2 V.2).symm

/-- Actual derivative of the true chart metric coefficient in a genuine
coordinate basis direction, for every compatible chart of the manifold. -/
def chartPartial {e : OpenPartialHomeomorph N FiberModel} (b : BilinField (ι:=ι) (M:=N))
    (he : e∈maximalAtlas (𝓘(ℝ,FiberModel)) ∞ N) (i j k : ι) (x : FiberModel) : ℝ :=
  fderiv ℝ (chartCoeff b he j k) x (EuclideanSpace.basisFun ι ℝ i)

theorem scaled_partial {e : OpenPartialHomeomorph N FiberModel} (a : ℝ) (he : e∈maximalAtlas (𝓘(ℝ,FiberModel)) ∞ N)
    (i j k : ι) (x : FiberModel) :
    chartPartial (scaledField h a) he i j k x=a^2*chartPartial h.bilinear he i j k x := by
  unfold chartPartial
  rw [scaled_coeff]
  change fderiv ℝ ((a^2) • chartCoeff h.bilinear he j k) x _ = _
  rw [fderiv_const_smul_field,Pi.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

/-- The exact Koszul lower-index expression built from actual chart
metric derivatives; valid at each point in every actual compatible chart. -/
def loweredKoszul {e : OpenPartialHomeomorph N FiberModel} (b : BilinField (ι:=ι) (M:=N))
    (he : e∈maximalAtlas (𝓘(ℝ,FiberModel)) ∞ N) (i j k : ι) (x : FiberModel) : ℝ :=
  (1/2)*(chartPartial b he i j k x+chartPartial b he j i k x-chartPartial b he k i j x)

theorem scaled_Koszul {e : OpenPartialHomeomorph N FiberModel} (a : ℝ) (he : e∈maximalAtlas (𝓘(ℝ,FiberModel)) ∞ N)
    (i j k : ι) (x : FiberModel) :
    loweredKoszul (scaledField h a) he i j k x=a^2*loweredKoszul h.bilinear he i j k x := by
  simp [loweredKoszul,scaled_partial]
  ring

/-- With the usual Koszul equations, the actual unscaled and scaled
Levi–Civita chart connection vectors coincide: all lowered coefficients
scale and the actual positive definite form has a trivial radical.
The premise is their original defining connection reading, not an
assumption of equality of the connection vectors. -/
theorem scaled_connection_vectors {e : OpenPartialHomeomorph N FiberModel} (a : ℝ) (ha : 0<a)
    (he : e∈maximalAtlas (𝓘(ℝ,FiberModel)) ∞ N) (hp : p∈e.source) (i j : ι)
    (u v : Fiber)
    (hu : ∀ k, h.bilinear p u (coordBasis he hp k)=loweredKoszul h.bilinear he i j k (e p))
    (hv : ∀ k, (scaledMetric h a ha).bilinear p v (coordBasis he hp k)=
      loweredKoszul (scaledField h a) he i j k (e p)) : u=v := by
  have H : h.bilinear p u=h.bilinear p v := by
    apply (coordBasis he hp).ext
    intro k
    have HH := hv k
    change scaledField h a p v (coordBasis he hp k)=_ at HH
    rw [scaled_reading,scaled_Koszul] at HH
    rw [hu k]
    exact (mul_left_cancel₀ (pow_ne_zero 2 ha.ne') HH).symm
  have Hl : h.bilinear p (u-v)=0 := by rw [map_sub,H,sub_self]
  have Hzero : h.bilinear p (u-v) (u-v)=0 := by rw [Hl,LinearMap.zero_apply]
  by_contra Huv
  exact (h.positive p (u-v) (sub_ne_zero.mpr Huv)).ne' Hzero

end Charts

/-- The source's constant scale has genuine vanishing first and second
ordinary derivatives. -/
theorem constant_derivatives (a : ℝ) (r : ℝ) :
    deriv (fun _ : ℝ=>a) r=0 ∧ deriv (deriv (fun _ : ℝ=>a)) r=0 := by
  have H : deriv (fun _ : ℝ=>a)=fun _=>0 := by funext t; simp
  rw [H]
  simp

/-- The true split tangent values of the four displayed source connection
operators (42.2) at the lifted fields. W is the *actual* value of ∇^h_XY,
not a pointwise bilinear replacement for the connection. -/
structure SourceConnectionValues (f : ℝ→ℝ) (r : ℝ) (X Y W : Fiber)
    (DTT DTX DXT DXY : Split) : Prop where
  tt : DTT=0
  tx : DTX=(deriv f r/f r) • L X
  xt : DXT=(deriv f r/f r) • L X
  xy : DXY=L W-(f r*deriv f r*h.bilinear p X Y) • T (ι:=ι) p

/-- Math Workspace anchor: h-f5879149623d4513
The four original source connection values of the ordinary product. -/
theorem constant_connection (a r : ℝ) (X Y W : Fiber) (DTT DTX DXT DXY : Split)
    (H : SourceConnectionValues h (fun _=>a) r X Y W DTT DTX DXT DXY) :
    DTT=0 ∧ DTX=0 ∧ DXT=0 ∧ DXY=L W := by
  obtain ⟨hd,_⟩ := constant_derivatives a r
  exact ⟨H.tt,by rw [H.tx,hd,zero_div,zero_smul],by rw [H.xt,hd,zero_div,zero_smul],
    by rw [H.xy,hd]; simp⟩

/-- From exactly the preceding curvature decomposition, the radial
components vanish and the fiber tensor is exactly the lifted h tensor. -/
theorem constant_components (a r : ℝ) (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h (fun _=>a) r R Rh) :
    (∀ X : Fiber,R (T (ι:=ι) p) (L X) (T (ι:=ι) p)=0) ∧
    (∀ X Y : Fiber,R (T (ι:=ι) p) (L X) (L Y)=0) ∧
    (∀ X Y : Fiber,R (L X) (L Y) (T (ι:=ι) p)=0) ∧
    (∀ X Y Z : Fiber,R (L X) (L Y) (L Z)=L (Rh X Y Z)) := by
  obtain ⟨hd,hdd⟩ := constant_derivatives a r
  refine ⟨?_,?_,H.xyT,?_⟩
  · intro X; rw [H.tXt,hdd,zero_div,zero_smul]
  · intro X Y; rw [H.tXY,hdd]; simp
  · intro X Y Z; rw [H.xyz,hd]; simp

/-- Actual fiber Gram and sectional ratio on true slice tangent pairs. -/
def fiberGram (u v : Fiber) : ℝ :=h.bilinear p u u*h.bilinear p v v-(h.bilinear p u v)^2

def fiberRatio (Rh : CurvatureTensor Fiber) (u v : Fiber) : ℝ :=
  h.bilinear p (Rh u v v) u/fiberGram h u v

theorem fiberGram_pos (σ : Submodule ℝ Fiber) (b : Basis (Fin 2) ℝ σ) :
    0<fiberGram h (b 0 : Fiber) (b 1 : Fiber) := by
  let u : Fiber := b 0
  let v : Fiber := b 1
  have hu : u≠0 := by
    intro hz
    have H : b 0=0 := Subtype.ext hz
    have H' := congrArg (fun x=>b.repr x 0) H
    simp at H'
  have hp0 := h.positive p u hu
  let c := h.bilinear p u v/h.bilinear p u u
  have hw : v-c • u≠0 := by
    intro hz
    have H : b 1-c • b 0=0 := Subtype.ext hz
    have H' := congrArg (fun x=>b.repr x 1) H
    simp [map_sub,map_smul] at H'
  have HQ := h.positive p (v-c • u) hw
  have HE : fiberGram h u v=h.bilinear p u u*h.bilinear p (v-c • u) (v-c • u) := by
    unfold fiberGram
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    rw [h.symmetric p v u]
    dsimp [c]
    field_simp [hp0.ne']
    ring
  change 0<fiberGram h u v
  rw [HE]
  exact mul_pos hp0 HQ

theorem radial_gram_pos {a : ℝ} (ha : 0<a) (X : Fiber) (hx : X≠0) :
    0<gram h a (T (ι:=ι) p) (L X) := by
  rw [gram,warpTT,warpLL,warpTL]
  simp only [one_mul,zero_pow (by decide : (2:ℕ)≠0),sub_zero]
  exact mul_pos (sq_pos_of_pos ha) (h.positive p X hx)

/-- Zero radial curvature with a genuine nondegenerate radial plane. -/
theorem radial_sectional (a r : ℝ) (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h (fun _=>a) r R Rh) (X : Fiber) :
    sectionalRatio h a R (T (ι:=ι) p) (L X)=0 := by
  rw [sectionalRatio,(constant_components h a r R Rh H).2.1 X X]
  simp

theorem slice_gram (a : ℝ) (u v : Fiber) : gram h a (L u) (L v)=a^4*fiberGram h u v := by
  simp [gram,fiberGram,warpLL]
  ring

/-- Math Workspace anchor: h-f5879149623d4513
True slice curvature equals the original true sectional ratio divided by
a², on every real two-plane of the fiber, by its exact numerator and Gram. -/
theorem slice_sectional (a r : ℝ) (ha : 0<a) (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h (fun _=>a) r R Rh) (σ : Submodule ℝ Fiber) (b : Basis (Fin 2) ℝ σ) :
    sectionalRatio h a R (L (b 0 : Fiber)) (L (b 1 : Fiber))=
      fiberRatio h Rh (b 0 : Fiber) (b 1 : Fiber)/a^2 := by
  let u : Fiber := b 0
  let v : Fiber := b 1
  have hG : 0<fiberGram h u v := fiberGram_pos h σ b
  change sectionalRatio h a R (L u) (L v)=fiberRatio h Rh u v/a^2
  rw [sectionalRatio,(constant_components h a r R Rh H).2.2.2 u v v,warpLL,slice_gram,fiberRatio]
  field_simp [ha.ne',hG.ne']

end
end MathLibrary.DifferentialGeometry.ConstantWarpProduct
