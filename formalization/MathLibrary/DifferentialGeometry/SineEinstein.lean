import MathLibrary.DifferentialGeometry.ConstantWarpProduct
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace MathLibrary.DifferentialGeometry.SineEinstein
open Set Filter Manifold ChartedSpace IsManifold Module
open scoped Topology ContDiff Manifold BigOperators Matrix
open MathLibrary.DifferentialGeometry.TangentCurves
open MathLibrary.DifferentialGeometry.CotangentOneForms (coordBasis)
open MathLibrary.DifferentialGeometry.RiemannianMetrics
open MathLibrary.DifferentialGeometry.ExponentialWarp
  (T L CurvatureTensor SourceWarp warpBilin warpBilin_pos warpBilin_symm warpLL constant_from_components)
open MathLibrary.DifferentialGeometry.HalfSineWarp (L_round)

noncomputable section
variable {m : ℕ} {N : Type*} [TopologicalSpace N]
variable [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
variable [IsManifold (𝓘(ℝ,EuclideanSpace ℝ (Fin m))) ∞ N]
local notation "FiberModel" => EuclideanSpace ℝ (Fin m)
variable {p : N}
local notation "Fiber" => Tangent FiberModel p
local notation "Split" => ℝ × Fiber
variable (h : RiemannianMetric (ι:=Fin m) (M:=N))

/-- The actual sine scale satisfies the two original Einstein equations
(43.2) for C=k=1, by its actual ordinary derivatives. -/
theorem sine_einstein_equations (r : ℝ) :
    deriv (deriv Real.sin) r+1*Real.sin r=0 ∧
    (deriv Real.sin r)^2+1*(Real.sin r)^2=1 := by
  rw [Real.deriv_sin,Real.deriv_cos]
  constructor
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq r]

/-- The standard unit round-fiber curvature tensor from the source is
an explicit given relation; the full ambient constant 1 tensor follows
from the genuine preceding warp operator components, not just equality
of two special classes of planes. -/
theorem sine_constant_tensor {r : ℝ} (hs : 0<Real.sin r)
    (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h Real.sin r R Rh)
    (hround : ∀ X Y Z, Rh X Y Z=h.bilinear p Y Z • X-h.bilinear p X Z • Y)
    (A B C : Split) : R A B C=
      warpBilin h p (Real.sin r) B C • A-warpBilin h p (Real.sin r) A C • B := by
  have HC : R A B C=(1:ℝ) • (warpBilin h p (Real.sin r) B C • A-warpBilin h p (Real.sin r) A C • B) := by
    apply constant_from_components h (Real.sin r) 1 R (fun C=>H.first_same _ C) H.first_skew
    · intro X
      rw [H.tXt,Real.deriv_sin,Real.deriv_cos,neg_div,div_self hs.ne']
    · intro X Y
      rw [H.tXY,warpLL,Real.deriv_sin,Real.deriv_cos]
      congr 1
      ring
    · exact H.xyT
    · intro X Y Z
      rw [H.xyz,hround,L_round h,Real.deriv_sin,warpLL,warpLL]
      have Htrig : 1-(Real.cos r)^2=(Real.sin r)^2 := by nlinarith [Real.sin_sq_add_cos_sq r]
      calc
        (h.bilinear p Y Z • L X-h.bilinear p X Z • L Y)-
          (Real.cos r)^2 • (h.bilinear p Y Z • L X-h.bilinear p X Z • L Y) =
          (1-(Real.cos r)^2) • (h.bilinear p Y Z • L X-h.bilinear p X Z • L Y) := by module
        _ = _ := by rw [Htrig]; module
  simpa only [one_smul] using HC

/-- Actual dimension of the split curve-quotient tangent. -/
noncomputable local instance finiteFiber : Module.Finite ℝ Fiber :=
  Module.Finite.of_basis (coordBasis (chart_mem_maximalAtlas p) (mem_chart_source FiberModel p))

theorem split_finrank : Module.finrank ℝ Split=m+1 := by
  have HE : Fiber ≃ₗ[ℝ] FiberModel :=
    coordinateLinearEquiv (chart_mem_maximalAtlas p) (mem_chart_source FiberModel p)
  rw [Module.finrank_prod,Module.finrank_self,HE.finrank_eq,finrank_euclideanSpace_fin]
  omega

/-- Actual first-slot curvature endomorphism; Ricci is its mathematical
trace, and not a stipulated directional scalar. -/
def curvatureEndo (R : CurvatureTensor Split) (U V : Split) : Split →ₗ[ℝ] Split where
  toFun A := R A U V
  map_add' A B := by simp [map_add,LinearMap.add_apply]
  map_smul' c A := by simp [map_smul,LinearMap.smul_apply]

def ricci (R : CurvatureTensor Split) (U V : Split) : ℝ :=
  LinearMap.trace ℝ Split (curvatureEndo R U V)

/-- Reuse actual Mathlib trace of identity and rank-one map. This gives
Ricci contraction for a complete constant-curvature tensor on the
actual split tangent space. -/
theorem ricci_of_constant (g : LinearMap.BilinForm ℝ Split) (K : ℝ) (R : CurvatureTensor Split)
    (HR : ∀ A B C, R A B C=K • (g B C • A-g A C • B)) (U V : Split) :
    ricci R U V=K*(m:ℝ)*g U V := by
  have HE : curvatureEndo R U V=K • (g U V • LinearMap.id-(g.flip V).smulRight U) := by
    apply LinearMap.ext
    intro A
    change R A U V = K • (g U V • A-g A V • U)
    exact HR A U V
  rw [ricci,HE,map_smul,map_sub,map_smul,LinearMap.trace_id,LinearMap.trace_smulRight]
  change K*(g U V*(Module.finrank ℝ Split : ℝ)-g U V)=_
  rw [split_finrank]
  push_cast
  ring

/-- Genuine positive metric inner product on the split tangent, so the
orthonormal basis used to read the source Ricci and scalar traces exists. -/
@[implicit_reducible] def metricCore (a : ℝ) (ha : 0<a) : InnerProductSpace.Core ℝ Split where
  inner := fun U V =>warpBilin h p a U V
  conj_inner_symm U V := by simpa using warpBilin_symm h a V U
  re_inner_nonneg U := by
    change 0≤warpBilin h p a U U
    by_cases hz : U=0
    · simp [hz]
    · exact (warpBilin_pos h ha U hz).le
  add_left U V W := by simp [map_add,LinearMap.add_apply]
  smul_left U V c := by simp [map_smul,LinearMap.smul_apply,smul_eq_mul]
  definite U hz := by
    by_contra hn
    exact (warpBilin_pos h ha U hn).ne' hz

def MetricON (a : ℝ) (b : Basis (Fin (m+1)) ℝ Split) : Prop :=
  ∀ i j,warpBilin h p a (b i) (b j)=if i=j then 1 else 0

theorem exists_metric_basis (a : ℝ) (ha : 0<a) :
    ∃ b : Basis (Fin (m+1)) ℝ Split, MetricON h a b := by
  letI : InnerProductSpace.Core ℝ Split := metricCore h a ha
  letI : NormedAddCommGroup Split := InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℝ)
  letI : InnerProductSpace ℝ Split := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ Split)
  let b := (stdOrthonormalBasis ℝ Split).reindex (finCongr (split_finrank (p:=p)))
  refine ⟨b.toBasis,?_⟩
  intro i j
  exact (orthonormal_iff_ite.mp b.orthonormal) i j

theorem metric_basis_repr (a : ℝ) (b : Basis (Fin (m+1)) ℝ Split) (hb : MetricON h a b)
    (x : Split) (i : Fin (m+1)) : b.repr x i=warpBilin h p a x (b i) := by
  have H := congrArg (fun v =>warpBilin h p a v (b i)) (b.sum_repr x)
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] at H
  unfold MetricON at hb
  simp_rw [hb] at H
  simpa [mul_ite] using H

/-- Exact match to the textbook orthonormal-contraction definition. -/
theorem ricci_orthobasis (a : ℝ) (b : Basis (Fin (m+1)) ℝ Split) (hb : MetricON h a b)
    (R : CurvatureTensor Split) (U V : Split) :
    ricci R U V=∑ i,warpBilin h p a (R (b i) U V) (b i) := by
  rw [ricci,LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,metric_basis_repr h a b hb]
  rfl

def scalar (R : CurvatureTensor Split) (b : Basis (Fin (m+1)) ℝ Split) : ℝ := ∑ i,ricci R (b i) (b i)

/-- Math Workspace anchor: h-7b1360d6ff36b112
Einstein constant of the original sine warp of the standard unit round
fiber: the exact Ricci tensor equals m times the actual metric. -/
theorem sine_ricci {r : ℝ} (hs : 0<Real.sin r)
    (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h Real.sin r R Rh)
    (hround : ∀ X Y Z, Rh X Y Z=h.bilinear p Y Z • X-h.bilinear p X Z • Y)
    (U V : Split) : ricci R U V=(m:ℝ)*warpBilin h p (Real.sin r) U V := by
  have HC : ∀ A B C, R A B C=(1:ℝ) •
      (warpBilin h p (Real.sin r) B C • A-warpBilin h p (Real.sin r) A C • B) := by
    intro A B C
    rw [sine_constant_tensor h hs R Rh H hround,one_smul]
  simpa only [one_mul] using ricci_of_constant (warpBilin h p (Real.sin r)) 1 R HC U V

/-- Math Workspace anchor: h-7b1360d6ff36b112
The actual scalar trace with every actual orthonormal basis is m(m+1).
The hypothesis m≥2 of the source is harmless here: the proved contraction
works in dimension m+1 whenever the given round curvature is defined. -/
theorem sine_scalar {r : ℝ} (hs : 0<Real.sin r)
    (R : CurvatureTensor Split) (Rh : CurvatureTensor Fiber)
    (H : SourceWarp h Real.sin r R Rh)
    (hround : ∀ X Y Z, Rh X Y Z=h.bilinear p Y Z • X-h.bilinear p X Z • Y)
    (b : Basis (Fin (m+1)) ℝ Split) (hb : MetricON h (Real.sin r) b) :
    scalar R b=(m:ℝ)*(m+1) := by
  unfold scalar
  calc
    (∑ i,ricci R (b i) (b i)) = ∑ _i : Fin (m+1),(m:ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sine_ricci h hs R Rh H hround,hb i i,if_pos rfl,mul_one]
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]

end
end MathLibrary.DifferentialGeometry.SineEinstein
