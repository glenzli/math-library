import MathLibrary.DifferentialGeometry.ExponentialWarp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace MathLibrary.DifferentialGeometry.HalfSineWarp
open Set Manifold ChartedSpace IsManifold Module
open scoped ContDiff Manifold
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.ExponentialWarp
  (T L CurvatureTensor SourceWarp warpBilin warpBilin_symm warpLL constant_from_components
   gram basis_gram_pos sectionalRatio)

noncomputable section

/-- The original precise half-sine scale on (0,2π). -/
def halfSin (r : ℝ) : ℝ := 2*Real.sin (r/2)

theorem halfSin_pos {r : ℝ} (hr : 0<r) (hπ : r<2*Real.pi) : 0<halfSin r := by
  unfold halfSin
  exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem halfSin_hasDeriv (r : ℝ) : HasDerivAt halfSin (Real.cos (r/2)) r := by
  have Hd : HasDerivAt (fun x:ℝ=>x/2) (1/2) r := (hasDerivAt_id r).div_const 2
  have H := ((Real.hasDerivAt_sin (r/2)).comp r Hd).const_mul 2
  change HasDerivAt halfSin _ r at H
  convert H using 1
  ring

theorem halfSin_first : deriv halfSin=fun r=>Real.cos (r/2) := by
  funext r
  exact (halfSin_hasDeriv r).deriv

theorem halfSin_second (r : ℝ) : deriv (deriv halfSin) r= -halfSin r/4 := by
  rw [halfSin_first]
  have Hd : HasDerivAt (fun x:ℝ=>x/2) (1/2) r := (hasDerivAt_id r).div_const 2
  have H := (Real.hasDerivAt_cos (r/2)).comp r Hd
  change HasDerivAt (fun x:ℝ=>Real.cos (x/2)) _ r at H
  rw [H.deriv,halfSin]
  ring

theorem halfSin_trig (r : ℝ) : 1-(Real.cos (r/2))^2=(halfSin r)^2/4 := by
  unfold halfSin
  nlinarith [Real.sin_sq_add_cos_sq (r/2)]

/-- Both of the source's special sectional formula values, evaluated with
the actual derivatives, on the exact open interval with positive scale. -/
theorem two_values {r : ℝ} (hr : 0<r) (hπ : r<2*Real.pi) :
    -(deriv (deriv halfSin) r)/halfSin r=1/4 ∧
    (1-(deriv halfSin r)^2)/(halfSin r)^2=1/4 := by
  constructor
  · rw [halfSin_second]
    field_simp [(halfSin_pos hr hπ).ne']
  · rw [halfSin_first,halfSin_trig]
    field_simp [(halfSin_pos hr hπ).ne']

variable {ι : Type*} [Fintype ι]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ ι) N]
variable [IsManifold (𝓘(ℝ,EuclideanSpace ℝ ι)) ∞ N]
local notation "FiberModel" => EuclideanSpace ℝ ι
variable {p : N}
local notation "Fiber" => Tangent FiberModel p
local notation "Split" => ℝ × Fiber
variable (h : RiemannianMetric (ι:=ι) (M:=N))

/-- Lift the actual slice curvature expression into its true split tangent. -/
theorem L_round (X Y Z : Fiber) :
    L (h.bilinear p Y Z • X-h.bilinear p X Z • Y)=
      h.bilinear p Y Z • L X-h.bilinear p X Z • L Y := by
  apply Prod.ext <;> simp [L]

/-- Math Workspace anchor: h-fd65ecd9860ab1bf
The original unit-sphere slice is given its standard constant-curvature
1 tensor in §42.3. This explicitly retains that earlier geometric
fact and the full warped-component theorem as inputs. The conclusion
is equality of the complete ambient tensor for every actual triple.
Consequently it also covers the one-dimensional slice case, not just
those slices with two-dimensional tangent planes. -/
theorem halfSin_constant_tensor {r : ℝ} (hr : 0<r) (hπ : r<2*Real.pi)
    (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h halfSin r R Rh)
    (hround : ∀ X Y Z, Rh X Y Z=h.bilinear p Y Z • X-h.bilinear p X Z • Y)
    (A B C : Split) : R A B C=(1/4:ℝ) •
      (warpBilin h p (halfSin r) B C • A-warpBilin h p (halfSin r) A C • B) := by
  have hp := halfSin_pos hr hπ
  apply constant_from_components h (halfSin r) (1/4) R
    (fun C=>H.first_same _ C) H.first_skew
  · intro X
    rw [H.tXt]
    congr 1
    rw [halfSin_second]
    field_simp [hp.ne']
  · intro X Y
    rw [H.tXY,warpLL,halfSin_second]
    congr 1
    ring
  · exact H.xyT
  · intro X Y Z
    rw [H.xyz,hround,L_round h,halfSin_first,warpLL,warpLL]
    calc
      (h.bilinear p Y Z • L X-h.bilinear p X Z • L Y)-
          (Real.cos (r/2))^2 • (h.bilinear p Y Z • L X-h.bilinear p X Z • L Y) =
        (1-(Real.cos (r/2))^2) • (h.bilinear p Y Z • L X-h.bilinear p X Z • L Y) := by module
      _ = _ := by rw [halfSin_trig]; module

/-- Math Workspace anchor: h-fd65ecd9860ab1bf
Every true ambient two-plane, using any basis, has the promised sectional
curvature 1/4. This genuinely checks the full tensor and positive Gram
rather than concluding incorrectly from equality of special planes.
The given standard round-fiber tensor and the earlier (42.3) relation
are visible hypotheses, not conclusions newly attributed to this file. -/
theorem exercise42_3 {r : ℝ} (hr : 0<r) (hπ : r<2*Real.pi)
    (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h halfSin r R Rh)
    (hround : ∀ X Y Z, Rh X Y Z=h.bilinear p Y Z • X-h.bilinear p X Z • Y)
    (σ : Submodule ℝ Split) (b : Basis (Fin 2) ℝ σ) :
    sectionalRatio h (halfSin r) R (b 0 : Split) (b 1 : Split)=1/4 := by
  let u : Split := b 0
  let v : Split := b 1
  let a := halfSin r
  let g := warpBilin h p a
  have Hpos := basis_gram_pos h (halfSin_pos hr hπ) σ b
  change g (R u v v) u/gram h a u v=1/4
  rw [halfSin_constant_tensor h hr hπ R Rh H hround u v v]
  change g ((1/4:ℝ) • (g v v • u-g u v • v)) u/gram h a u v=1/4
  simp only [map_smul,map_sub,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
  rw [show g v u=g u v from warpBilin_symm h a v u]
  have HG : gram h a u v=g u u*g v v-(g u v)^2 := rfl
  rw [HG]
  change 0<gram h a u v at Hpos
  rw [HG] at Hpos
  apply (div_eq_iff Hpos.ne').mpr
  ring

end
end MathLibrary.DifferentialGeometry.HalfSineWarp
