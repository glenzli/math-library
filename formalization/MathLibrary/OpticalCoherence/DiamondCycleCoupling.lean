import MathLibrary.OpticalCoherence.SharedEdgeCycleDeterminant

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix ComplexConjugate ComplexOrder
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-8d3c07ca6121941c。共享边四点图的实际复乘积与主子式。 -/
def diamondCovariance (d : Fin 4 → ℝ) (x y z : ℝ) (a b : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![d 0,x,y,z;x,d 1,a,b;y,conj a,d 2,0;z,conj b,0,d 3]

/-- Math Workspace anchor: h-8d3c07ca6121941c。共享边四点图的实际复乘积与主子式。 -/
theorem diamond_covariance_hermitian (d : Fin 4 → ℝ) (x y z : ℝ) (a b : ℂ) :
    (diamondCovariance d x y z a b).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [diamondCovariance]

/-- Math Workspace anchor: h-8d3c07ca6121941c。共享边四点图的实际复乘积与主子式。 -/
theorem diamond_cycle_product (d : Fin 4 → ℝ) (x y z u v α β : ℝ) :
    let K := diamondCovariance d x y z (graphPhaseEdge u α) (graphPhaseEdge v β)
    K 0 2 * K 2 1 * K 1 3 * K 3 0 = graphPhaseEdge (y*z*u*v) (β-α) := by
  change (y:ℂ)*conj (graphPhaseEdge u α)*graphPhaseEdge v β*(z:ℂ) = _
  rw [graph_phase_edge_conj]
  unfold graphPhaseEdge
  push_cast
  rw [show (y:ℂ)*((u:ℂ)*Complex.exp ((-(α:ℂ))*Complex.I))*((v:ℂ)*Complex.exp ((β:ℂ)*Complex.I))*(z:ℂ) =
      (y:ℂ)*(z:ℂ)*(u:ℂ)*(v:ℂ)*
        (Complex.exp ((-(α:ℂ))*Complex.I)*Complex.exp ((β:ℂ)*Complex.I)) by ring,
      ←Complex.exp_add]
  congr 1
  congr 1
  ring

/-- Math Workspace anchor: h-8d3c07ca6121941c。共享边四点图的实际复乘积与主子式。 -/
theorem diamond_triangle_products (d : Fin 4 → ℝ) (x y z u v α β : ℝ) :
    let K := diamondCovariance d x y z (graphPhaseEdge u α) (graphPhaseEdge v β)
    K 0 1 * K 1 2 * K 2 0 = graphPhaseEdge (x*y*u) α ∧
    K 0 1 * K 1 3 * K 3 0 = graphPhaseEdge (x*z*v) β := by
  change (x:ℂ)*graphPhaseEdge u α*(y:ℂ)=_ ∧
    (x:ℂ)*graphPhaseEdge v β*(z:ℂ)=_
  constructor <;> unfold graphPhaseEdge <;> simp only [Complex.ofReal_mul] <;> ring

/-- Math Workspace anchor: h-8d3c07ca6121941c。共享边四点图的实际复乘积与主子式。 -/
theorem diamond_sin_difference (r θ : ℝ) :
    graphPhaseEdge r θ - conj (graphPhaseEdge r θ) =
      2 * (r:ℂ) * (Real.sin θ:ℂ) * Complex.I := by
  apply Complex.ext
  · simp [graphPhaseEdge,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]
  · simp [graphPhaseEdge,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im]
    rw [←Complex.ofReal_sin,Complex.ofReal_re]
    ring

/-- Math Workspace anchor: h-8d3c07ca6121941c。共享边四点图的实际复乘积与主子式。 -/
theorem diamond_det_flip_algebra (d : Fin 4 → ℝ) (x y z : ℝ) (a b : ℂ) :
    (diamondCovariance d x y z (conj a) b).det -
      (diamondCovariance d x y z a b).det =
        -(y:ℂ)*(z:ℂ)*(a-conj a)*(b-conj b) := by
  rw [Matrix.det_succ_row_zero,Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply]
  simp [diamondCovariance,Fin.succAbove]
  ring

/-- Math Workspace anchor: h-8d3c07ca6121941c。共享边四点图的实际复乘积与主子式。 -/
theorem diamond_det_flip_phase (d : Fin 4 → ℝ) (x y z u v α β : ℝ) :
    (diamondCovariance d x y z (graphPhaseEdge u (-α)) (graphPhaseEdge v β)).det -
      (diamondCovariance d x y z (graphPhaseEdge u α) (graphPhaseEdge v β)).det =
        ((4*y*z*u*v*Real.sin α*Real.sin β:ℝ):ℂ) := by
  rw [←graph_phase_edge_conj,diamond_det_flip_algebra,diamond_sin_difference,diamond_sin_difference]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination -4*(y:ℂ)*(z:ℂ)*(u:ℂ)*(v:ℂ)*(Real.sin α:ℂ)*(Real.sin β:ℂ)*Complex.I_sq

/-- Math Workspace anchor: h-8d3c07ca6121941c。共享边四点图的实际复乘积与主子式。 -/
theorem diamond_cos_flip_ne (α β : ℝ) (h : Real.sin α * Real.sin β ≠ 0) :
    Real.cos (β-α) ≠ Real.cos (β+α) := by
  rw [Real.cos_sub,Real.cos_add]
  intro he
  apply h
  linarith

/-- Math Workspace anchor: h-8d3c07ca6121941c。共享边四点图的实际复乘积与主子式。 -/
theorem diamond_source_phase_coupling {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Ω → EuclideanSpace ℂ (Fin 4)) (B : Ω' → EuclideanSpace ℂ (Fin 4))
    (hA : ProperHilbertGaussian μ A) (hB : ProperHilbertGaussian ν B)
    (d : Fin 4 → ℝ) (x y z u v α β : ℝ)
    (_hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : 0 < u) (hv : 0 < v)
    (hs : Real.sin α * Real.sin β ≠ 0)
    (hKA : finiteRowCovariance μ A = diamondCovariance d x y z (graphPhaseEdge u α) (graphPhaseEdge v β))
    (hKB : finiteRowCovariance ν B = diamondCovariance d x y z (graphPhaseEdge u (-α)) (graphPhaseEdge v β)) :
    let K := finiteRowCovariance μ A
    let Q := finiteRowCovariance ν B
    K 0 2 * K 2 1 * K 1 3 * K 3 0 = graphPhaseEdge (y*z*u*v) (β-α) ∧
    Q 0 2 * Q 2 1 * Q 1 3 * Q 3 0 = graphPhaseEdge (y*z*u*v) (β+α) ∧
    K 0 1 * K 1 2 * K 2 0 = graphPhaseEdge (x*y*u) α ∧
    Q 0 1 * Q 1 2 * Q 2 0 = graphPhaseEdge (x*y*u) (-α) ∧
    K 0 1 * K 1 3 * K 3 0 = graphPhaseEdge (x*z*v) β ∧
    Q 0 1 * Q 1 3 * Q 3 0 = graphPhaseEdge (x*z*v) β ∧
    Real.cos (β-α) ≠ Real.cos (β+α) ∧
    Q.det-K.det = ((4*y*z*u*v*Real.sin α*Real.sin β:ℝ):ℂ) ∧
    Q.det ≠ K.det ∧ finiteIntensityLaw μ A ≠ finiteIntensityLaw ν B := by
  change (finiteRowCovariance μ A) 0 2 * (finiteRowCovariance μ A) 2 1 * (finiteRowCovariance μ A) 1 3 * (finiteRowCovariance μ A) 3 0 = _ ∧
    (finiteRowCovariance ν B) 0 2 * (finiteRowCovariance ν B) 2 1 * (finiteRowCovariance ν B) 1 3 * (finiteRowCovariance ν B) 3 0 = _ ∧
    (finiteRowCovariance μ A) 0 1 * (finiteRowCovariance μ A) 1 2 * (finiteRowCovariance μ A) 2 0 = _ ∧
    (finiteRowCovariance ν B) 0 1 * (finiteRowCovariance ν B) 1 2 * (finiteRowCovariance ν B) 2 0 = _ ∧
    (finiteRowCovariance μ A) 0 1 * (finiteRowCovariance μ A) 1 3 * (finiteRowCovariance μ A) 3 0 = _ ∧
    (finiteRowCovariance ν B) 0 1 * (finiteRowCovariance ν B) 1 3 * (finiteRowCovariance ν B) 3 0 = _ ∧
    Real.cos (β-α) ≠ Real.cos (β+α) ∧
    (finiteRowCovariance ν B).det-(finiteRowCovariance μ A).det = _ ∧
    (finiteRowCovariance ν B).det ≠ (finiteRowCovariance μ A).det ∧ finiteIntensityLaw μ A ≠ finiteIntensityLaw ν B
  refine ⟨by rw [hKA]; exact diamond_cycle_product _ _ _ _ _ _ _ _,
    by rw [hKB]; simpa only [sub_neg_eq_add] using diamond_cycle_product d x y z u v (-α) β,
    by rw [hKA]; exact (diamond_triangle_products _ _ _ _ _ _ _ _).1,
    by rw [hKB]; exact (diamond_triangle_products _ _ _ _ _ _ _ _).1,
    by rw [hKA]; exact (diamond_triangle_products _ _ _ _ _ _ _ _).2,
    by rw [hKB]; exact (diamond_triangle_products _ _ _ _ _ _ _ _).2,
    diamond_cos_flip_ne _ _ hs, by rw [hKA,hKB]; exact diamond_det_flip_phase _ _ _ _ _ _ _ _, ?_, ?_⟩
  · intro he
    have hd := diamond_det_flip_phase d x y z u v α β
    rw [←hKB,←hKA,he,sub_self] at hd
    have hr := congrArg Complex.re hd
    rw [Complex.zero_re,Complex.ofReal_re] at hr
    have h := mul_ne_zero (by positivity : 4*y*z*u*v ≠ 0) hs
    apply h
    rw [←mul_assoc]
    exact hr.symm
  · intro he
    have hd := (finite_joint_gaussian_law_iff_minors A B hA hB).mp he Finset.univ
    rw [principal_minor_univ_actual,principal_minor_univ_actual] at hd
    have hflip := diamond_det_flip_phase d x y z u v α β
    rw [←hKB,←hKA,hd,sub_self] at hflip
    have hr := congrArg Complex.re hflip
    rw [Complex.zero_re,Complex.ofReal_re] at hr
    have h := mul_ne_zero (by positivity : 4*y*z*u*v ≠ 0) hs
    exact h (by rw [←mul_assoc]; exact hr.symm)

end MathLibrary.OpticalCoherence
