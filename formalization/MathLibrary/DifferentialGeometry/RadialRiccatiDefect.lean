import MathLibrary.DifferentialGeometry.WeightedDimensionSquare
import Mathlib.LinearAlgebra.Matrix.Trace

namespace MathLibrary.DifferentialGeometry.RadialRiccatiDefect
open scoped BigOperators
noncomputable section

/-- Numerical specialization of the already verified general weighted
Cauchy defect, with the radial dimension n-1=2 and effective N-1=4. -/
theorem cauchy_defect (m q : ℝ) :
    m^2/2+q^2/2-(m-q)^2/4=(m+q)^2/4 := by
  have H := MathLibrary.DifferentialGeometry.WeightedDimensionSquare.weighted_defect
    (d:=2) (N:=4) (by norm_num) (by norm_num) m q
  calc
    _ = ((4-2)*m+2*q)^2/(2*(4-2)*4) := by
      norm_num at H ⊢
      exact H
    _ = _ := by ring

theorem cauchy_equality (m q : ℝ) :
    m^2/2+q^2/2=(m-q)^2/4 ↔ q= -m := by
  constructor
  · intro h
    have H := cauchy_defect m q
    rw [h,sub_self] at H
    have H0 : (m+q)^2=0 := by linarith
    have hz := sq_eq_zero_iff.mp H0
    linarith
  · intro h
    rw [h]
    ring

/-- Actual distance Hessian matrix in a radial orthonormal eigenframe:
its first eigenvalue is zero and the other two are unrestricted. -/
def radialHessian (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![0,a,b]

/-- Squared Hilbert-Schmidt norm, as the sum over every matrix entry. -/
def hessianNormSq (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j)^2

theorem hessian_trace (a b : ℝ) :
    Matrix.trace (radialHessian a b)=a+b := by
  rw [radialHessian,Matrix.trace_diagonal]
  norm_num [Fin.sum_univ_three]
  rfl

theorem hessian_norm (a b : ℝ) :
    hessianNormSq (radialHessian a b)=a^2+b^2 := by
  norm_num [hessianNormSq,radialHessian,Fin.sum_univ_three,Matrix.diagonal_apply]
  rfl

theorem hessian_defect (a b : ℝ) :
    hessianNormSq (radialHessian a b)-(Matrix.trace (radialHessian a b))^2/2=(a-b)^2/2 := by
  rw [hessian_trace,hessian_norm]
  ring

theorem hessian_equality (a b : ℝ) :
    hessianNormSq (radialHessian a b)=(Matrix.trace (radialHessian a b))^2/2 ↔ a=b := by
  constructor
  · intro h
    have H := hessian_defect a b
    rw [h,sub_self] at H
    have H0 : (a-b)^2=0 := by linarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp H0)
  · intro h
    rw [h,hessian_norm,hessian_trace]
    ring

/-- Genuine effective radial Ricci read in n=3, N=5, including
q=f' and q'=f'' along the given geodesic. -/
def effectiveRadialRicci (ric : ℝ) (f : ℝ→ℝ) (t : ℝ) : ℝ :=
  ric+deriv (deriv f) t-(deriv f t)^2/2

/-- Weighted radial expansion from the actual one-dimensional derivative
of the restriction of f to the radial geodesic. -/
def weightedExpansion (m f : ℝ→ℝ) (t : ℝ) : ℝ := m t-deriv f t

/-- With the explicit textbook Riccati identity (50.2) and the radial
orthonormal Hessian frame, the entire pointwise defect in (50.4) is the
sum of the two independent squares and the curvature defect. The
argument does not claim construction of a general manifold Hessian. -/
theorem radial_total_defect (m f : ℝ→ℝ) (t a b ric κ : ℝ)
    (hm : HasDerivAt m (-(hessianNormSq (radialHessian a b))-ric) t)
    (hf : DifferentiableAt ℝ (deriv f) t)
    (htrace : m t=Matrix.trace (radialHessian a b)) :
    -(weightedExpansion m f t)^2/4-4*κ-deriv (weightedExpansion m f) t=
      (a-b)^2/2+(m t+deriv f t)^2/4+(effectiveRadialRicci ric f t-4*κ) := by
  have hd : HasDerivAt (weightedExpansion m f)
      (-(hessianNormSq (radialHessian a b))-ric-deriv (deriv f) t) t := by
    exact hm.sub hf.hasDerivAt
  rw [hd.deriv,weightedExpansion,effectiveRadialRicci,hessian_norm]
  have h := htrace.trans (hessian_trace a b)
  rw [h]
  ring

theorem radial_comparison (m f : ℝ→ℝ) (t a b ric κ : ℝ)
    (hm : HasDerivAt m (-(hessianNormSq (radialHessian a b))-ric) t)
    (hf : DifferentiableAt ℝ (deriv f) t)
    (htrace : m t=Matrix.trace (radialHessian a b))
    (hRic : 4*κ≤effectiveRadialRicci ric f t) :
    deriv (weightedExpansion m f) t≤ -(weightedExpansion m f t)^2/4-4*κ := by
  have H := radial_total_defect m f t a b ric κ hm hf htrace
  have A : 0≤(a-b)^2/2 := div_nonneg (sq_nonneg _) (by norm_num)
  have B : 0≤(m t+deriv f t)^2/4 := div_nonneg (sq_nonneg _) (by norm_num)
  linarith

theorem radial_full_equality (m f : ℝ→ℝ) (t a b ric κ : ℝ)
    (hm : HasDerivAt m (-(hessianNormSq (radialHessian a b))-ric) t)
    (hf : DifferentiableAt ℝ (deriv f) t)
    (htrace : m t=Matrix.trace (radialHessian a b))
    (hRic : 4*κ≤effectiveRadialRicci ric f t) :
    deriv (weightedExpansion m f) t= -(weightedExpansion m f t)^2/4-4*κ ↔
      deriv f t= -m t ∧ a=b ∧ effectiveRadialRicci ric f t=4*κ := by
  have H := radial_total_defect m f t a b ric κ hm hf htrace
  have A : 0≤(a-b)^2/2 := div_nonneg (sq_nonneg _) (by norm_num)
  have B : 0≤(m t+deriv f t)^2/4 := div_nonneg (sq_nonneg _) (by norm_num)
  constructor
  · intro he
    rw [he,sub_self] at H
    have sqA : (a-b)^2=0 := by linarith
    have sqB : (m t+deriv f t)^2=0 := by linarith
    have hz := sq_eq_zero_iff.mp sqB
    exact ⟨by linarith,sub_eq_zero.mp (sq_eq_zero_iff.mp sqA),by linarith⟩
  · rintro ⟨hq,ha,hr⟩
    rw [hr,hq,ha] at H
    have z1 : (b-b)^2=0 := by ring
    have z2 : (m t+ -m t)^2=0 := by ring
    rw [z1,z2] at H
    linarith

/-- Math Workspace anchor: h-528eb9d29fb2238f
Exercise 50.1 and its full paired equality discussion. -/
theorem original_exercise :
    (∀ m q : ℝ, m^2/2+q^2/2-(m-q)^2/4=(m+q)^2/4 ∧
      (m^2/2+q^2/2=(m-q)^2/4 ↔ q= -m)) ∧
    (∀ (m f : ℝ→ℝ) (t a b ric κ : ℝ),
      HasDerivAt m (-(hessianNormSq (radialHessian a b))-ric) t →
      DifferentiableAt ℝ (deriv f) t →
      m t=Matrix.trace (radialHessian a b) →
      4*κ≤effectiveRadialRicci ric f t →
      (deriv (weightedExpansion m f) t≤ -(weightedExpansion m f t)^2/4-4*κ) ∧
      (deriv (weightedExpansion m f) t= -(weightedExpansion m f t)^2/4-4*κ ↔
        deriv f t= -m t ∧ a=b ∧ effectiveRadialRicci ric f t=4*κ)) := by
  constructor
  · intro m q
    exact ⟨cauchy_defect m q,cauchy_equality m q⟩
  · intro m f t a b ric κ hm hf ht hr
    exact ⟨radial_comparison m f t a b ric κ hm hf ht hr,
      radial_full_equality m f t a b ric κ hm hf ht hr⟩

end
end MathLibrary.DifferentialGeometry.RadialRiccatiDefect
