import MathLibrary.OpticalCoherence.GaussianIntensityIndependence
import MathLibrary.OpticalCoherence.TrianglePSD

open MeasureTheory ProbabilityTheory InnerProductSpace Matrix
open scoped Matrix ComplexConjugate ComplexOrder InnerProductSpace
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
def finiteEntryConjugate {ι:Type*} (K:Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j=>conj (K i j)

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem finite_entry_conj_hermitian_transpose {ι:Type*} (K:Matrix ι ι ℂ) (hK:K.IsHermitian) :
    finiteEntryConjugate K=Kᵀ:=by
  ext i j
  exact hK.apply j i

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem principal_minor_transpose {ι:Type*} [Fintype ι] [DecidableEq ι] (K:Matrix ι ι ℂ) (B:Finset ι) :
    principalMinor Kᵀ B=principalMinor K B := by
  letI:Fintype {i:ι//i∈B}:=Subtype.fintype _
  unfold principalMinor
  exact Matrix.det_transpose (Matrix.toSquareBlockProp K (fun i=>i∈B))

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem principal_minor_entry_conj {ι:Type*} [Fintype ι] [DecidableEq ι] (K:Matrix ι ι ℂ)
    (hK:K.IsHermitian) (B:Finset ι) :
    principalMinor (finiteEntryConjugate K) B=principalMinor K B := by
  rw [finite_entry_conj_hermitian_transpose K hK,principal_minor_transpose]

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
def finiteDiagonalGauge {ι:Type*} [Fintype ι] [DecidableEq ι] (d:ι→ℂ) (K:Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i=>conj (d i))*K*Matrix.diagonal d

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem finite_diagonal_gauge_entry {ι:Type*} [Fintype ι] [DecidableEq ι] (d:ι→ℂ) (K:Matrix ι ι ℂ)
    (i j:ι) : finiteDiagonalGauge d K i j=conj (d i)*K i j*d j:=by
  simp only [finiteDiagonalGauge,Matrix.mul_diagonal,Matrix.diagonal_mul]

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem finite_diagonal_gauge_minor {ι:Type*} [Fintype ι] [DecidableEq ι] (d:ι→ℂ)
    (hd:∀ i,‖d i‖=1) (K:Matrix ι ι ℂ) (B:Finset ι) :
    principalMinor (finiteDiagonalGauge d K) B=principalMinor K B := by
  letI:Fintype {i:ι//i∈B}:=Subtype.fintype _
  let M:=Matrix.toSquareBlockProp K (fun i=>i∈B)
  let D:=Matrix.diagonal (fun i:{k:ι//k∈B}=>d i)
  let C:=Matrix.diagonal (fun i:{k:ι//k∈B}=>conj (d i))
  have hDC:D*C=1:=by
    rw [show D*C=Matrix.diagonal (fun i:{k:ι//k∈B}=>d i*conj (d i)) from Matrix.diagonal_mul_diagonal _ _]
    have he:(fun i:{k:ι//k∈B}=>d i*conj (d i))=fun _=>1:=by
      funext i
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hd i];norm_num
    rw [he,Matrix.diagonal_one]
  have hsub:Matrix.toSquareBlockProp (finiteDiagonalGauge d K) (fun i=>i∈B)=C*M*D:=by
    ext i j
    change finiteDiagonalGauge d K i j=(C*M*D) i j
    rw [finite_diagonal_gauge_entry]
    simp only [C,M,D,Matrix.mul_diagonal,Matrix.diagonal_mul]
    rfl
  unfold principalMinor
  rw [hsub,Matrix.det_mul,Matrix.det_mul,mul_comm C.det M.det,mul_assoc,mul_comm C.det D.det,
    ←Matrix.det_mul,hDC,Matrix.det_one,mul_one]

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem finite_gaussian_gauge_law {ι Ω Ω':Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ:Measure Ω} {ν:Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A:Ω→EuclideanSpace ℂ ι) (B:Ω'→EuclideanSpace ℂ ι)
    (hA:ProperHilbertGaussian μ A) (hB:ProperHilbertGaussian ν B)
    (d:ι→ℂ) (hd:∀ i,‖d i‖=1)
    (h:finiteRowCovariance ν B=finiteDiagonalGauge d (finiteRowCovariance μ A)) :
    finiteIntensityLaw μ A=finiteIntensityLaw ν B := by
  apply (finite_joint_gaussian_law_iff_minors A B hA hB).mpr
  rw [h]
  exact fun C=>(finite_diagonal_gauge_minor d hd _ C).symm

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem finite_gaussian_conj_law {ι Ω Ω':Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ:Measure Ω} {ν:Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A:Ω→EuclideanSpace ℂ ι) (B:Ω'→EuclideanSpace ℂ ι)
    (hA:ProperHilbertGaussian μ A) (hB:ProperHilbertGaussian ν B)
    (h:finiteRowCovariance ν B=finiteEntryConjugate (finiteRowCovariance μ A)) :
    finiteIntensityLaw μ A=finiteIntensityLaw ν B := by
  apply (finite_joint_gaussian_law_iff_minors A B hA hB).mpr
  rw [h]
  exact fun C=>(principal_minor_entry_conj _ (finite_row_cov_psd A hA.memLp).isHermitian C).symm

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
def triangleLoopProduct (K:Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  K 0 1*K 1 2*K 2 0

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem triangle_loop_gauge_invariant (K:Matrix (Fin 3) (Fin 3) ℂ) (d:Fin 3→ℂ)
    (hd:∀ i,‖d i‖=1) :
    triangleLoopProduct (finiteDiagonalGauge d K)=triangleLoopProduct K:=by
  have h(i:Fin 3):d i*conj (d i)=1:=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hd i];norm_num
  unfold triangleLoopProduct
  simp only [finite_diagonal_gauge_entry]
  calc
    _=(K 0 1*K 1 2*K 2 0)*(d 0*conj (d 0))*(d 1*conj (d 1))*(d 2*conj (d 2)):=by ring
    _=_:=by rw [h,h,h];simp

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem triangle_loop_conj (K:Matrix (Fin 3) (Fin 3) ℂ) :
    triangleLoopProduct (finiteEntryConjugate K)=conj (triangleLoopProduct K):=by
  simp [triangleLoopProduct,finiteEntryConjugate,map_mul]

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
def phaseExampleMiddle : ℂ := (1/4:ℂ)*Complex.exp (((Real.pi/3:ℝ):ℂ)*Complex.I)

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
def phaseExampleMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  triangleMatrix (1/4) phaseExampleMiddle (1/4)

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem phase_example_middle_norm : ‖phaseExampleMiddle‖=1/4:=by
  unfold phaseExampleMiddle
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  norm_num

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem phase_example_posdef : phaseExampleMatrix.PosDef := by
  unfold phaseExampleMatrix
  apply (triangle_posdef_disk _ _ _ (by norm_num) (by rw [phase_example_middle_norm];norm_num)).mpr
  have ha:‖(1/4:ℂ)‖=(1/4:ℝ):=by norm_num
  have hb:=phase_example_middle_norm
  have hh:=norm_sub_le (1/4:ℂ) ((1/4:ℂ)*phaseExampleMiddle)
  rw [norm_mul,ha,hb] at hh
  rw [ha,hb]
  have hs:Real.sqrt ((1-(1/4:ℝ)^2)*(1-(1/4:ℝ)^2))=15/16:=by
    have he:((1-(1/4:ℝ)^2)*(1-(1/4:ℝ)^2))=(15/16:ℝ)^2:=by norm_num
    rw [he,Real.sqrt_sq (by norm_num)]
  rw [hs]
  linarith

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem phase_example_loop : triangleLoopProduct phaseExampleMatrix=(1/64:ℂ)*Complex.exp (((Real.pi/3:ℝ):ℂ)*Complex.I) := by
  change (1/4:ℂ)*phaseExampleMiddle*conj (1/4:ℂ)=_
  have h:conj (1/4:ℂ)=1/4:=by
    have h2:((1/4:ℝ):ℂ)=1/4:=by norm_num
    rw [←h2,Complex.conj_ofReal]
  rw [h]
  unfold phaseExampleMiddle
  ring

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem phase_example_loop_nonreal : triangleLoopProduct phaseExampleMatrix ≠ conj (triangleLoopProduct phaseExampleMatrix) := by
  have hi:0<(triangleLoopProduct phaseExampleMatrix).im:=by
    rw [phase_example_loop,Complex.mul_im,Complex.exp_im]
    simp [Complex.mul_re,Complex.mul_im,Real.sin_pi_div_three]
  intro he
  have he':(triangleLoopProduct phaseExampleMatrix).im=-(triangleLoopProduct phaseExampleMatrix).im:=by
    rw [←Complex.conj_im,←he]
  linarith

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem phase_example_not_gauge : ∀ d:Fin 3→ℂ,(∀ i,‖d i‖=1)→
    finiteDiagonalGauge d phaseExampleMatrix≠finiteEntryConjugate phaseExampleMatrix:=by
  intro d hd h
  have hh:=triangle_loop_gauge_invariant phaseExampleMatrix d hd
  rw [h,triangle_loop_conj] at hh
  exact phase_example_loop_nonreal hh.symm

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem phase_example_conj_posdef : (finiteEntryConjugate phaseExampleMatrix).PosDef := by
  rw [finite_entry_conj_hermitian_transpose _ phase_example_posdef.isHermitian]
  exact phase_example_posdef.transpose

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem phase_example_equal_minors : ∀ B:Finset (Fin 3),
    principalMinor phaseExampleMatrix B=principalMinor (finiteEntryConjugate phaseExampleMatrix) B:=by
  intro B
  exact (principal_minor_entry_conj _ phase_example_posdef.isHermitian B).symm

/-- Math Workspace anchor: h-4ab4d04589ca2770。真实有限 Gaussian 强度独立性与矩阵相位歧义。 -/
theorem phase_example_gaussian_law_ex05 {Ω Ω':Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ:Measure Ω} {ν:Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A:Ω→EuclideanSpace ℂ (Fin 3)) (B:Ω'→EuclideanSpace ℂ (Fin 3))
    (hA:ProperHilbertGaussian μ A) (hB:ProperHilbertGaussian ν B)
    (hKA:finiteRowCovariance μ A=phaseExampleMatrix)
    (hKB:finiteRowCovariance ν B=finiteEntryConjugate phaseExampleMatrix) :
    phaseExampleMatrix.PosDef ∧ (finiteEntryConjugate phaseExampleMatrix).PosDef ∧
    (∀ C:Finset (Fin 3),principalMinor phaseExampleMatrix C=principalMinor (finiteEntryConjugate phaseExampleMatrix) C) ∧
    finiteIntensityLaw μ A=finiteIntensityLaw ν B ∧
    (∀ d:Fin 3→ℂ,(∀ i,‖d i‖=1)→finiteDiagonalGauge d phaseExampleMatrix≠finiteEntryConjugate phaseExampleMatrix) := by
  refine ⟨phase_example_posdef,phase_example_conj_posdef,phase_example_equal_minors,?_,phase_example_not_gauge⟩
  apply (finite_joint_gaussian_law_iff_minors A B hA hB).mpr
  rw [hKA,hKB]
  exact phase_example_equal_minors

end MathLibrary.OpticalCoherence
