import MathLibrary.DifferentialGeometry.CylinderShape
import MathLibrary.DifferentialGeometry.SidedTube

namespace MathLibrary.DifferentialGeometry.GenusTube

open Set MeasureTheory Matrix
open scoped Topology
open MathLibrary.DifferentialGeometry.SidedTube

noncomputable section

section SurfaceMeasure
variable {X : Type*} [MeasurableSpace X]

/-- Actual parallel area, by the source's normal-coordinate determinant
factor (34.2), integrated against the surface area measure. -/
def parallelArea (μ : Measure X) (S : X→Mat) (t : ℝ) : ℝ :=
  ∫ x,density (S x) t ∂μ

def symmetricVolume (μ : Measure X) (S : X→Mat) (ε : ℝ) : ℝ :=
  positiveSide μ S ε+negativeSide μ S ε

theorem density_integrable (μ : Measure X) [IsFiniteMeasure μ] (S : X→Mat) (t : ℝ)
    (hτ : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hK : Integrable (fun x=>Matrix.det (S x)) μ) :
    Integrable (fun x=>density (S x) t) μ := by
  simp_rw [density_expand]
  exact ((integrable_const (1:ℝ)).sub (hτ.const_mul t)).add (hK.const_mul (t^2))

theorem parallel_formula (μ : Measure X) [IsFiniteMeasure μ] (S : X→Mat) (t : ℝ)
    (hτ : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hK : Integrable (fun x=>Matrix.det (S x)) μ) :
    parallelArea μ S t=μ.real univ-t*(∫ x,Matrix.trace (S x) ∂μ)+
      t^2*(∫ x,Matrix.det (S x) ∂μ) := by
  unfold parallelArea
  simp_rw [density_expand]
  have hc : Integrable (fun _ : X=>(1:ℝ)) μ := integrable_const 1
  have hT := hτ.const_mul t
  have hD := hK.const_mul (t^2)
  have Ha : (∫ x,1-t*Matrix.trace (S x)+t^2*Matrix.det (S x) ∂μ)=
      (∫ x,1-t*Matrix.trace (S x) ∂μ)+(∫ x,t^2*Matrix.det (S x) ∂μ) :=
    integral_add (hc.sub hT) hD
  have Hs : (∫ x,1-t*Matrix.trace (S x) ∂μ)=
      (∫ _ : X,(1:ℝ) ∂μ)-(∫ x,t*Matrix.trace (S x) ∂μ) := integral_sub hc hT
  rw [Ha,Hs,integral_const,smul_eq_mul,mul_one,integral_const_mul,integral_const_mul]

theorem area_sum (μ : Measure X) [IsFiniteMeasure μ] (S : X→Mat) (ε : ℝ)
    (hτ : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hK : Integrable (fun x=>Matrix.det (S x)) μ) :
    parallelArea μ S ε+parallelArea μ S (-ε)=
      2*μ.real univ+2*ε^2*(∫ x,Matrix.det (S x) ∂μ) := by
  rw [parallel_formula μ S ε hτ hK,parallel_formula μ S (-ε) hτ hK]
  ring

theorem positive_formula (μ : Measure X) [IsFiniteMeasure μ] (S : X→Mat) (ε : ℝ)
    (hτ : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hK : Integrable (fun x=>Matrix.det (S x)) μ) :
    positiveSide μ S ε=ε*μ.real univ-ε^2/2*(∫ x,Matrix.trace (S x) ∂μ)+
      ε^3/3*(∫ x,Matrix.det (S x) ∂μ) := by
  unfold positiveSide
  simp_rw [plus_integral]
  have hc : Integrable (fun _ : X=>ε) μ := integrable_const ε
  have hT := hτ.const_mul (ε^2/2)
  have hD := hK.const_mul (ε^3/3)
  have Ha : (∫ x,ε-ε^2/2*Matrix.trace (S x)+ε^3/3*Matrix.det (S x) ∂μ)=
      (∫ x,ε-ε^2/2*Matrix.trace (S x) ∂μ)+(∫ x,ε^3/3*Matrix.det (S x) ∂μ) :=
    integral_add (hc.sub hT) hD
  have Hs : (∫ x,ε-ε^2/2*Matrix.trace (S x) ∂μ)=
      (∫ _ : X,ε ∂μ)-(∫ x,ε^2/2*Matrix.trace (S x) ∂μ) := integral_sub hc hT
  rw [Ha,Hs,integral_const,smul_eq_mul,integral_const_mul,integral_const_mul]
  ring

theorem negative_formula (μ : Measure X) [IsFiniteMeasure μ] (S : X→Mat) (ε : ℝ)
    (hτ : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hK : Integrable (fun x=>Matrix.det (S x)) μ) :
    negativeSide μ S ε=ε*μ.real univ+ε^2/2*(∫ x,Matrix.trace (S x) ∂μ)+
      ε^3/3*(∫ x,Matrix.det (S x) ∂μ) := by
  unfold negativeSide
  simp_rw [minus_integral]
  have hc : Integrable (fun _ : X=>ε) μ := integrable_const ε
  have hT := hτ.const_mul (ε^2/2)
  have hD := hK.const_mul (ε^3/3)
  have Ha : (∫ x,ε+ε^2/2*Matrix.trace (S x)+ε^3/3*Matrix.det (S x) ∂μ)=
      (∫ x,ε+ε^2/2*Matrix.trace (S x) ∂μ)+(∫ x,ε^3/3*Matrix.det (S x) ∂μ) :=
    integral_add (hc.add hT) hD
  have Hs : (∫ x,ε+ε^2/2*Matrix.trace (S x) ∂μ)=
      (∫ _ : X,ε ∂μ)+(∫ x,ε^2/2*Matrix.trace (S x) ∂μ) := integral_add hc hT
  rw [Ha,Hs,integral_const,smul_eq_mul,integral_const_mul,integral_const_mul]
  ring

/-- Exact even-density integration, the first equality of (34.3)
from the given normal-coordinate volume formula (34.2). -/
theorem volume_formula (μ : Measure X) [IsFiniteMeasure μ] (S : X→Mat) (ε : ℝ)
    (hτ : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hK : Integrable (fun x=>Matrix.det (S x)) μ) :
    symmetricVolume μ S ε=2*ε*μ.real univ+2*ε^3/3*(∫ x,Matrix.det (S x) ∂μ) := by
  rw [symmetricVolume,positive_formula μ S ε hτ hK,negative_formula μ S ε hτ hK]
  ring

theorem symmetric_hasDeriv (μ : Measure X) [IsFiniteMeasure μ] (S : X→Mat) (ε : ℝ)
    (hτ : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hK : Integrable (fun x=>Matrix.det (S x)) μ) :
    HasDerivAt (symmetricVolume μ S) (parallelArea μ S ε+parallelArea μ S (-ε)) ε := by
  have H : symmetricVolume μ S=(fun e : ℝ =>
    2*e*μ.real univ+2*e^3/3*(∫ x,Matrix.det (S x) ∂μ)) :=
    funext (fun e=>volume_formula μ S e hτ hK)
  rw [H,area_sum μ S ε hτ hK]
  have H' := (((hasDerivAt_id ε).const_mul 2).mul_const (μ.real univ)).add
    ((((hasDerivAt_pow 3 ε).const_mul 2).div_const 3).mul_const
      (∫ x,Matrix.det (S x) ∂μ))
  convert H' using 1
  ring

/-- The source's previously stated Euler/genus relation for connected
closed orientable surfaces (chapter 19); we use this known relation
and the stated Gauss–Bonnet identity, not a circular tube assumption. -/
def eulerFromGenus (g : ℕ) : ℤ := 2-2*(g:ℤ)

theorem genus_two_euler : eulerFromGenus 2= -2 := by norm_num [eulerFromGenus]

def gaussBonnetGenus (μ : Measure X) (S : X→Mat) (g : ℕ) : Prop :=
  (∫ x,Matrix.det (S x) ∂μ)=2*Real.pi*(eulerFromGenus g:ℝ)

theorem genus_two_curvature (μ : Measure X) (S : X→Mat)
    (hGB : gaussBonnetGenus μ S 2) :
    (∫ x,Matrix.det (S x) ∂μ)= -4*Real.pi := by
  unfold gaussBonnetGenus at hGB
  rw [genus_two_euler] at hGB
  push_cast at hGB
  linarith

/-- Math Workspace anchor: h-4a5dddfdc55c6307
The original genus-two surface exercise: the exact volume and sum
of the two true parallel surface area integrals, using the explicitly
given prior genus relation and Gauss–Bonnet theorem. -/
theorem genus_two_formulas (μ : Measure X) [IsFiniteMeasure μ] (S : X→Mat) (ε : ℝ)
    (hτ : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hK : Integrable (fun x=>Matrix.det (S x)) μ)
    (hGB : gaussBonnetGenus μ S 2) :
    symmetricVolume μ S ε=2*ε*μ.real univ-8*Real.pi*ε^3/3 ∧
    parallelArea μ S ε+parallelArea μ S (-ε)=2*μ.real univ-8*Real.pi*ε^2 := by
  rw [volume_formula μ S ε hτ hK,area_sum μ S ε hτ hK,genus_two_curvature μ S hGB]
  constructor <;> ring

theorem genus_two_derivative (μ : Measure X) [IsFiniteMeasure μ] (S : X→Mat) (ε : ℝ)
    (hτ : Integrable (fun x=>Matrix.trace (S x)) μ)
    (hK : Integrable (fun x=>Matrix.det (S x)) μ)
    (hGB : gaussBonnetGenus μ S 2) :
    HasDerivAt (symmetricVolume μ S) (2*μ.real univ-8*Real.pi*ε^2) ε := by
  rw [← (genus_two_formulas μ S ε hτ hK hGB).2]
  exact symmetric_hasDeriv μ S ε hτ hK

end SurfaceMeasure
end
end MathLibrary.DifferentialGeometry.GenusTube
