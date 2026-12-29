import MathLibrary.OpticalCoherence.CovarianceSum
import MathLibrary.OpticalCoherence.CovarianceProjection

open MeasureTheory Filter InnerProductSpace
open scoped ComplexConjugate InnerProductSpace Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

section TwoModes
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
def twoModeField (b:Fin 2→H) (ξ:Fin 2→Ω→ℂ) (ω:Ω) : H := ξ 0 ω • b 0+ξ 1 ω • b 1

omit [CompleteSpace H] in
/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem two_mode_field_memLp (b:Fin 2→H) (ξ:Fin 2→Ω→ℂ) (hξ:∀ i,MemLp (ξ i) 2 μ) :
    MemLp (twoModeField b ξ) 2 μ := by
  let C (i:Fin 2) : ℂ→L[ℂ]H := (ContinuousLinearMap.id ℂ ℂ).smulRight (b i)
  have h0:= (C 0).comp_memLp' (hξ 0)
  have h1:= (C 1).comp_memLp' (hξ 1)
  exact h0.add h1

omit [MeasurableSpace Ω] [CompleteSpace H] in
/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem two_mode_field_coordinate (b:Fin 2→H) (hb:Orthonormal ℂ b) (ξ:Fin 2→Ω→ℂ) (ω:Ω) (i:Fin 2) :
    inner ℂ (b i) (twoModeField b ξ ω)=ξ i ω := by
  simp only [twoModeField,inner_add_right,inner_smul_right,orthonormal_iff_ite.mp hb]
  fin_cases i <;> norm_num

omit [MeasurableSpace Ω] [CompleteSpace H] in
/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem two_mode_field_norm_sq (b:Fin 2→H) (hb:Orthonormal ℂ b) (ξ:Fin 2→Ω→ℂ) (ω:Ω) :
    ‖twoModeField b ξ ω‖^2=‖ξ 0 ω‖^2+‖ξ 1 ω‖^2 := by
  have hc:inner ℂ (twoModeField b ξ ω) (twoModeField b ξ ω)=(↑(‖twoModeField b ξ ω‖^2):ℂ):=by
    push_cast
    exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) _
  have he:inner ℂ (twoModeField b ξ ω) (twoModeField b ξ ω)=(↑(‖ξ 0 ω‖^2+‖ξ 1 ω‖^2):ℂ):=by
    conv_lhs => rw [twoModeField]
    rw [inner_add_left,inner_smul_left,inner_smul_left]
    change conj (ξ 0 ω)*inner ℂ (b 0) (twoModeField b ξ ω)+conj (ξ 1 ω)*inner ℂ (b 1) (twoModeField b ξ ω)=_
    rw [two_mode_field_coordinate b hb ξ ω 0,two_mode_field_coordinate b hb ξ ω 1]
    simp only [←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Complex.ofReal_add]
  exact Complex.ofReal_injective (hc.symm.trans he)

/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
def twoModeCovarianceExample : Matrix (Fin 2) (Fin 2) ℂ := !![4,1;1,1]

omit [CompleteSpace H] in
/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem two_mode_cross_moments (ξ:Fin 2→Ω→ℂ)
    (h0:(∫ ω,‖ξ 0 ω‖^2 ∂μ)=4) (h1:(∫ ω,‖ξ 1 ω‖^2 ∂μ)=1)
    (hc:(∫ ω,ξ 0 ω*conj (ξ 1 ω) ∂μ)=1) (i j:Fin 2) :
    (∫ ω,ξ i ω*conj (ξ j ω) ∂μ)=twoModeCovarianceExample i j := by
  fin_cases i <;> fin_cases j
  · change (∫ ω,ξ 0 ω*conj (ξ 0 ω) ∂μ)=4
    simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal,h0]
    norm_num
  · exact hc
  · change (∫ ω,ξ 1 ω*conj (ξ 0 ω) ∂μ)=1
    have h:(∫ ω,ξ 1 ω*conj (ξ 0 ω) ∂μ)=conj (∫ ω,ξ 0 ω*conj (ξ 1 ω) ∂μ):=by
      calc
        _=(∫ ω,conj (ξ 0 ω*conj (ξ 1 ω)) ∂μ):=by
          apply integral_congr_ae
          exact Eventually.of_forall fun ω=>by simp [mul_comm]
        _=_:=integral_conj (μ:=μ) (f:=fun ω=>ξ 0 ω*conj (ξ 1 ω))
    rw [h,hc]
    norm_num
  · change (∫ ω,ξ 1 ω*conj (ξ 1 ω) ∂μ)=1
    simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [integral_complex_ofReal,h1]
    norm_num

/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem two_mode_actual_covariance (b:Fin 2→H) (hb:Orthonormal ℂ b) (ξ:Fin 2→Ω→ℂ)
    (hξ:∀ i,MemLp (ξ i) 2 μ) (h0:(∫ ω,‖ξ 0 ω‖^2 ∂μ)=4) (h1:(∫ ω,‖ξ 1 ω‖^2 ∂μ)=1)
    (hc:(∫ ω,ξ 0 ω*conj (ξ 1 ω) ∂μ)=1) :
    covarianceCompressed b (covariance μ (twoModeField b ξ))=twoModeCovarianceExample ∧
    meanEnergy μ (twoModeField b ξ)=5 := by
  have hA:=two_mode_field_memLp b ξ hξ
  constructor
  · ext i j
    rw [covarianceCompressed,covariance_weak_form hA]
    have he (ω:Ω):inner ℂ (twoModeField b ξ ω) (b j)=conj (ξ j ω):=by
      calc
        _=conj (inner ℂ (b j) (twoModeField b ξ ω)):=(inner_conj_symm (𝕜:=ℂ) (twoModeField b ξ ω) (b j)).symm
        _=_:=congrArg (starRingEnd ℂ) (two_mode_field_coordinate b hb ξ ω j)
    simp_rw [he,two_mode_field_coordinate b hb ξ]
    exact two_mode_cross_moments ξ h0 h1 hc i j
  · unfold meanEnergy
    simp_rw [two_mode_field_norm_sq b hb ξ]
    rw [integral_add ((memLp_two_iff_integrable_sq_norm (hξ 0).1).mp (hξ 0)) ((memLp_two_iff_integrable_sq_norm (hξ 1).1).mp (hξ 1)),h0,h1]
    norm_num

end TwoModes

/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
def twoModeLeadingEigenvalue : ℝ := (5+Real.sqrt 13)/2

/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
def twoModeTrailingEigenvalue : ℝ := (5-Real.sqrt 13)/2

/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem two_mode_covariance_trace_det : twoModeCovarianceExample.trace=5 ∧ twoModeCovarianceExample.det=3 := by
  constructor
  · norm_num [twoModeCovarianceExample,Matrix.trace,Fin.sum_univ_two]
  · norm_num [twoModeCovarianceExample,Matrix.det_fin_two]

/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem two_mode_covariance_eigenvalues (z:ℂ) :
    z∈spectrum ℂ twoModeCovarianceExample ↔ z=(twoModeLeadingEigenvalue:ℂ)∨z=(twoModeTrailingEigenvalue:ℂ) := by
  have hs:Real.sqrt 13^2=13:=Real.sq_sqrt (by norm_num)
  have hs':((Real.sqrt 13:ℝ):ℂ)^2=13:=by exact_mod_cast hs
  have hsum:(twoModeLeadingEigenvalue:ℂ)+(twoModeTrailingEigenvalue:ℂ)=5:=by
    unfold twoModeLeadingEigenvalue twoModeTrailingEigenvalue
    push_cast
    ring
  have hprod:(twoModeLeadingEigenvalue:ℂ)*(twoModeTrailingEigenvalue:ℂ)=3:=by
    unfold twoModeLeadingEigenvalue twoModeTrailingEigenvalue
    push_cast
    linear_combination (-1/4:ℂ)*hs'
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,Matrix.charpoly_fin_two,two_mode_covariance_trace_det.1,two_mode_covariance_trace_det.2]
  have he:Polynomial.X^2-Polynomial.C (5:ℂ)*Polynomial.X+Polynomial.C 3=
      (Polynomial.X-Polynomial.C (twoModeLeadingEigenvalue:ℂ))*(Polynomial.X-Polynomial.C (twoModeTrailingEigenvalue:ℂ)):=by
    have hh:=congrArg Polynomial.C hsum
    have hp:=congrArg Polynomial.C hprod
    simp only [map_add,map_mul] at hh hp
    linear_combination Polynomial.X*hh-hp
  rw [he]
  simp [Polynomial.IsRoot,mul_eq_zero,sub_eq_zero]

/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem two_mode_eigenvalue_bounds :
    0<twoModeTrailingEigenvalue ∧ twoModeTrailingEigenvalue<twoModeLeadingEigenvalue ∧
    4<twoModeLeadingEigenvalue ∧ twoModeLeadingEigenvalue<5 ∧
    twoModeLeadingEigenvalue/5=(5+Real.sqrt 13)/10 ∧ (4/5:ℝ)<twoModeLeadingEigenvalue/5 ∧ twoModeLeadingEigenvalue/5<1 := by
  have hp:0<Real.sqrt 13:=by positivity
  have h3:3<Real.sqrt 13:=(Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h5:Real.sqrt 13<5:=(Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold twoModeTrailingEigenvalue twoModeLeadingEigenvalue
  refine ⟨by linarith,by linarith,by linarith,by linarith,by ring,by linarith,by linarith⟩


section Projection
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Math Workspace anchor: h-d0aa1c5901f46578。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
def firstModeOrthogonalProjection (b:Fin 2→H) : H→L[ℂ]H := rankOne ℂ (b 0) (b 0)

omit [CompleteSpace H] in
/-- Math Workspace anchor: h-d0aa1c5901f46578。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem first_mode_projection_properties (b:Fin 2→H) (hb:Orthonormal ℂ b) (x:H) :
    firstModeOrthogonalProjection b x=inner ℂ (b 0) x • b 0 ∧
    firstModeOrthogonalProjection b (firstModeOrthogonalProjection b x)=firstModeOrthogonalProjection b x ∧
    inner ℂ (b 0) (x-firstModeOrthogonalProjection b x)=0 ∧
    firstModeOrthogonalProjection b (b 0)=b 0 ∧ firstModeOrthogonalProjection b (b 1)=0 := by
  simp [firstModeOrthogonalProjection,rankOne_apply,inner_smul_right,inner_sub_right,orthonormal_iff_ite.mp hb,hb.norm_eq_one]

omit [MeasurableSpace Ω] [CompleteSpace H] in
/-- Math Workspace anchor: h-d0aa1c5901f46578。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem first_mode_projected_field (b:Fin 2→H) (hb:Orthonormal ℂ b) (ξ:Fin 2→Ω→ℂ) (ω:Ω) :
    firstModeOrthogonalProjection b (twoModeField b ξ ω)=ξ 0 ω • b 0 := by
  rw [firstModeOrthogonalProjection,rankOne_apply,two_mode_field_coordinate b hb ξ ω 0]

omit [MeasurableSpace Ω] [CompleteSpace H] in
/-- Math Workspace anchor: h-d0aa1c5901f46578。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem first_mode_projection_matrix (b:Fin 2→H) (hb:Orthonormal ℂ b) :
    covarianceCompressed b (firstModeOrthogonalProjection b)=!![1,0;0,0] := by
  ext i j
  simp only [covarianceCompressed,firstModeOrthogonalProjection,rankOne_apply,inner_smul_right,
    orthonormal_iff_ite.mp hb]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Math Workspace anchor: h-d0aa1c5901f46578。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
def projectedTwoModeMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![4,0;0,0]

/-- Math Workspace anchor: h-d0aa1c5901f46578。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem first_mode_actual_covariance_operator (b:Fin 2→H) (hb:Orthonormal ℂ b) (ξ:Fin 2→Ω→ℂ)
    (hξ:∀ i,MemLp (ξ i) 2 μ) (h0:(∫ ω,‖ξ 0 ω‖^2 ∂μ)=4) :
    covariance μ (fun ω=>firstModeOrthogonalProjection b (twoModeField b ξ ω))=
      (4:ℂ) • firstModeOrthogonalProjection b := by
  let A:=fun ω=>firstModeOrthogonalProjection b (twoModeField b ξ ω)
  have hA:MemLp A 2 μ:=(firstModeOrthogonalProjection b).comp_memLp' (two_mode_field_memLp b ξ hξ)
  have hP(ω:Ω):A ω=ξ 0 ω • b 0:=first_mode_projected_field b hb ξ ω
  ext x
  rw [covariance_apply_integral hA]
  have he:(fun ω=>inner ℂ (A ω) x • A ω)=
      (fun ω=>(↑(‖ξ 0 ω‖^2):ℂ) • (inner ℂ (b 0) x • b 0)):=by
    funext ω
    rw [hP,inner_smul_left,smul_smul,smul_smul]
    congr 1
    rw [mul_comm (starRingEnd ℂ (ξ 0 ω)) (inner ℂ (b 0) x),mul_assoc,←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    ring
  rw [he,integral_smul_const]
  have hI:(∫ ω,Complex.ofReal (‖ξ 0 ω‖^2) ∂μ)=(4:ℂ):=
    (integral_complex_ofReal (μ:=μ) (f:=fun ω=>‖ξ 0 ω‖^2)).trans (by rw [h0];norm_num)
  exact congrArg (fun z:ℂ=>z • (inner ℂ (b 0) x • b 0)) hI

/-- Math Workspace anchor: h-d0aa1c5901f46578。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem first_mode_actual_projection (b:Fin 2→H) (hb:Orthonormal ℂ b) (ξ:Fin 2→Ω→ℂ)
    (hξ:∀ i,MemLp (ξ i) 2 μ) (h0:(∫ ω,‖ξ 0 ω‖^2 ∂μ)=4) :
    covarianceCompressed b (covariance μ (fun ω=>firstModeOrthogonalProjection b (twoModeField b ξ ω)))=projectedTwoModeMatrix ∧
    meanEnergy μ (fun ω=>firstModeOrthogonalProjection b (twoModeField b ξ ω))=4 := by
  constructor
  · rw [first_mode_actual_covariance_operator b hb ξ hξ h0]
    ext i j
    simp only [covarianceCompressed,ContinuousLinearMap.smul_apply,firstModeOrthogonalProjection,rankOne_apply,
      inner_smul_right,orthonormal_iff_ite.mp hb]
    fin_cases i <;> fin_cases j <;> norm_num [projectedTwoModeMatrix,Matrix.cons_val_zero,Matrix.cons_val_succ]
  · unfold meanEnergy
    simp_rw [first_mode_projected_field b hb ξ,norm_smul]
    have hnorm:‖b 0‖=1:=hb.norm_eq_one 0
    simpa [hnorm] using h0

/-- Math Workspace anchor: h-d0aa1c5901f46578。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem projected_two_mode_spectrum (z:ℂ) :
    projectedTwoModeMatrix.trace=4 ∧ projectedTwoModeMatrix.det=0 ∧
    (z∈spectrum ℂ projectedTwoModeMatrix ↔ z=4 ∨ z=0) := by
  have ht:projectedTwoModeMatrix.trace=4:=by norm_num [projectedTwoModeMatrix,Matrix.trace,Fin.sum_univ_two]
  have hd:projectedTwoModeMatrix.det=0:=by norm_num [projectedTwoModeMatrix,Matrix.det_fin_two]
  refine ⟨ht,hd,?_⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,Matrix.charpoly_fin_two,ht,hd]
  have he:Polynomial.X^2-Polynomial.C (4:ℂ)*Polynomial.X+Polynomial.C 0=
      (Polynomial.X-Polynomial.C 4)*Polynomial.X:=by simp;ring
  rw [he]
  simp [Polynomial.IsRoot,mul_eq_zero,sub_eq_zero]

omit [CompleteSpace H] in
/-- Math Workspace anchor: h-d0aa1c5901f46578。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem projected_two_mode_fraction_comparison :
    (4:ℝ)/4=1 ∧ twoModeLeadingEigenvalue/5<4/4 ∧ 4<twoModeLeadingEigenvalue := by
  have h:=two_mode_eigenvalue_bounds
  norm_num
  exact ⟨h.2.2.2.2.2.2,h.2.2.1⟩

end Projection


section ActualOperator
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem two_mode_covariance_operator_formula (b:Fin 2→H) (hb:Orthonormal ℂ b) (ξ:Fin 2→Ω→ℂ)
    (hξ:∀ i,MemLp (ξ i) 2 μ) (h0:(∫ ω,‖ξ 0 ω‖^2 ∂μ)=4) (h1:(∫ ω,‖ξ 1 ω‖^2 ∂μ)=1)
    (hc:(∫ ω,ξ 0 ω*conj (ξ 1 ω) ∂μ)=1) (x:H) :
    covariance μ (twoModeField b ξ) x=
      (4*inner ℂ (b 0) x+inner ℂ (b 1) x) • b 0+(inner ℂ (b 0) x+inner ℂ (b 1) x) • b 1 := by
  let A:=twoModeField b ξ
  have hA:MemLp A 2 μ:=two_mode_field_memLp b ξ hξ
  have hcoord(i:Fin 2)(ω:Ω):inner ℂ (b i) (A ω)=ξ i ω:=two_mode_field_coordinate b hb ξ ω i
  have hconj(i:Fin 2)(ω:Ω):inner ℂ (A ω) (b i)=conj (ξ i ω):=
    ((inner_conj_symm (𝕜:=ℂ) (A ω) (b i)).symm).trans (congrArg (starRingEnd ℂ) (hcoord i ω))
  have hint(i j:Fin 2):Integrable (fun ω=>ξ i ω*conj (ξ j ω)) μ:=by
    have hh:=covariance_test_integrable hA (b j) (b i)
    simp_rw [hcoord,hconj] at hh
    exact hh
  apply ext_inner_left ℂ
  intro y
  rw [covariance_weak_form hA]
  let a0:=inner ℂ (b 0) x
  let a1:=inner ℂ (b 1) x
  let d0:=inner ℂ y (b 0)
  let d1:=inner ℂ y (b 1)
  have he:(fun ω=>inner ℂ y (A ω)*inner ℂ (A ω) x)=
      (fun ω=>(d0*a0)*(ξ 0 ω*conj (ξ 0 ω))+(d0*a1)*(ξ 0 ω*conj (ξ 1 ω))+
        (d1*a0)*(ξ 1 ω*conj (ξ 0 ω))+(d1*a1)*(ξ 1 ω*conj (ξ 1 ω))) := by
    funext ω
    unfold A twoModeField
    rw [inner_add_right,inner_add_left,inner_smul_right,inner_smul_right,inner_smul_left,inner_smul_left]
    unfold a0 a1 d0 d1
    ring
  rw [he]
  let f00:=fun ω=>d0*a0*(ξ 0 ω*conj (ξ 0 ω))
  let f01:=fun ω=>d0*a1*(ξ 0 ω*conj (ξ 1 ω))
  let f10:=fun ω=>d1*a0*(ξ 1 ω*conj (ξ 0 ω))
  let f11:=fun ω=>d1*a1*(ξ 1 ω*conj (ξ 1 ω))
  have i00:Integrable f00 μ:=(hint 0 0).const_mul _
  have i01:Integrable f01 μ:=(hint 0 1).const_mul _
  have i10:Integrable f10 μ:=(hint 1 0).const_mul _
  have i11:Integrable f11 μ:=(hint 1 1).const_mul _
  have hi:(∫ ω,(f00+f01+f10+f11) ω ∂μ)=
      (∫ ω,f00 ω ∂μ)+(∫ ω,f01 ω ∂μ)+(∫ ω,f10 ω ∂μ)+(∫ ω,f11 ω ∂μ):=by
    calc
      _=(∫ ω,(f00+f01+f10) ω ∂μ)+(∫ ω,f11 ω ∂μ):=integral_add ((i00.add i01).add i10) i11
      _=(∫ ω,(f00+f01) ω ∂μ)+(∫ ω,f10 ω ∂μ)+(∫ ω,f11 ω ∂μ):=
        congrArg (fun z:ℂ=>z+(∫ ω,f11 ω ∂μ)) (integral_add (i00.add i01) i10)
      _=_:=congrArg (fun z:ℂ=>z+(∫ ω,f10 ω ∂μ)+(∫ ω,f11 ω ∂μ)) (integral_add i00 i01)
  change (∫ ω,(f00+f01+f10+f11) ω ∂μ)=_
  rw [hi]
  have H00:(∫ ω,f00 ω ∂μ)=(d0*a0)*4:=(integral_const_mul (μ:=μ) (d0*a0) (fun ω=>ξ 0 ω*conj (ξ 0 ω))).trans
    (congrArg (fun z:ℂ=>(d0*a0)*z) (two_mode_cross_moments ξ h0 h1 hc 0 0))
  have H01:(∫ ω,f01 ω ∂μ)=(d0*a1)*1:=(integral_const_mul (μ:=μ) (d0*a1) (fun ω=>ξ 0 ω*conj (ξ 1 ω))).trans
    (congrArg (fun z:ℂ=>(d0*a1)*z) (two_mode_cross_moments ξ h0 h1 hc 0 1))
  have H10:(∫ ω,f10 ω ∂μ)=(d1*a0)*1:=(integral_const_mul (μ:=μ) (d1*a0) (fun ω=>ξ 1 ω*conj (ξ 0 ω))).trans
    (congrArg (fun z:ℂ=>(d1*a0)*z) (two_mode_cross_moments ξ h0 h1 hc 1 0))
  have H11:(∫ ω,f11 ω ∂μ)=(d1*a1)*1:=(integral_const_mul (μ:=μ) (d1*a1) (fun ω=>ξ 1 ω*conj (ξ 1 ω))).trans
    (congrArg (fun z:ℂ=>(d1*a1)*z) (two_mode_cross_moments ξ h0 h1 hc 1 1))
  rw [H00,H01,H10,H11]
  rw [inner_add_right,inner_smul_right,inner_smul_right]
  change (d0*a0)*4+(d0*a1)*1+(d1*a0)*1+(d1*a1)*1=(4*a0+a1)*d0+(a0+a1)*d1
  ring


/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem two_mode_quadratic_roots (z:ℂ) :
    z^2-5*z+3=0 ↔ z=(twoModeLeadingEigenvalue:ℂ)∨z=(twoModeTrailingEigenvalue:ℂ) := by
  rw [←two_mode_covariance_eigenvalues z,Matrix.mem_spectrum_iff_isRoot_charpoly,Matrix.charpoly_fin_two,two_mode_covariance_trace_det.1,two_mode_covariance_trace_det.2]
  simp [Polynomial.IsRoot]

/-- Math Workspace anchor: h-35a9f43664e69e1e。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem two_mode_actual_nonzero_eigenvalues (b:Fin 2→H) (hb:Orthonormal ℂ b) (ξ:Fin 2→Ω→ℂ)
    (hξ:∀ i,MemLp (ξ i) 2 μ) (h0:(∫ ω,‖ξ 0 ω‖^2 ∂μ)=4) (h1:(∫ ω,‖ξ 1 ω‖^2 ∂μ)=1)
    (hc:(∫ ω,ξ 0 ω*conj (ξ 1 ω) ∂μ)=1) (z:ℂ) (hz:z≠0) :
    Module.End.HasEigenvalue (covariance μ (twoModeField b ξ) : H→ₗ[ℂ]H) z ↔
      z=(twoModeLeadingEigenvalue:ℂ)∨z=(twoModeTrailingEigenvalue:ℂ) := by
  let K:=covariance μ (twoModeField b ξ)
  have hK(x:H):K x=(4*inner ℂ (b 0) x+inner ℂ (b 1) x) • b 0+(inner ℂ (b 0) x+inner ℂ (b 1) x) • b 1:=
    two_mode_covariance_operator_formula b hb ξ hξ h0 h1 hc x
  rw [Module.End.hasEigenvalue_iff,Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x,hx,hne⟩
    have he:K x=z • x:=Module.End.mem_eigenspace_iff.mp hx
    let a:=inner ℂ (b 0) x
    let d:=inner ℂ (b 1) x
    have e0:4*a+d=z*a:=by
      have hh:=congrArg (inner ℂ (b 0)) he
      rw [hK x] at hh
      simpa [inner_add_right,inner_smul_right,orthonormal_iff_ite.mp hb,a,d,hb.norm_eq_one] using hh
    have e1:a+d=z*d:=by
      have hh:=congrArg (inner ℂ (b 1)) he
      rw [hK x] at hh
      simpa [inner_add_right,inner_smul_right,orthonormal_iff_ite.mp hb,a,d,hb.norm_eq_one] using hh
    have ha:a≠0:=by
      intro ha
      have hd:d=0:=by rw [ha] at e0;simpa using e0
      have hx0:K x=0:=by
        rw [hK x]
        change (4*a+d) • b 0+(a+d) • b 1=0
        simp [ha,hd]
      rw [he] at hx0
      exact hne ((smul_eq_zero.mp hx0).resolve_left hz)
    have hp:(z^2-5*z+3)*a=0:=by linear_combination -(z-1)*e0-e1
    exact (two_mode_quadratic_roots z).mp ((mul_eq_zero.mp hp).resolve_right ha)
  · intro hz'
    have hpoly:z^2-5*z+3=0:=(two_mode_quadratic_roots z).mpr hz'
    let v:=b 0+(z-4) • b 1
    have ha:inner ℂ (b 0) v=1:=by simp [v,inner_add_right,inner_smul_right,orthonormal_iff_ite.mp hb,hb.norm_eq_one]
    have hd:inner ℂ (b 1) v=z-4:=by simp [v,inner_add_right,inner_smul_right,orthonormal_iff_ite.mp hb,hb.norm_eq_one]
    have hv:v≠0:=by intro hn;rw [hn,inner_zero_right] at ha;norm_num at ha
    refine ⟨v,Module.End.mem_eigenspace_iff.mpr ?_,hv⟩
    change K v=z • v
    rw [hK v,ha,hd]
    unfold v
    rw [smul_add,smul_smul]
    congr 1
    · congr 1;ring
    · have he:1+(z-4)=z*(z-4):=by linear_combination -hpoly
      rw [he]


/-- Math Workspace anchor: h-d0aa1c5901f46578。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem first_mode_projection_actual_conjugation (b:Fin 2→H) (ξ:Fin 2→Ω→ℂ) (hξ:∀ i,MemLp (ξ i) 2 μ) :
    covariance μ (fun ω=>firstModeOrthogonalProjection b (twoModeField b ξ ω))=
      (firstModeOrthogonalProjection b).comp ((covariance μ (twoModeField b ξ)).comp (firstModeOrthogonalProjection b).adjoint) :=
  covariance_transport (two_mode_field_memLp b ξ hξ) _

/-- Math Workspace anchor: h-d0aa1c5901f46578。实际Hilbert二模态协方差谱与第一原基正交投影。 -/
theorem first_mode_actual_nonzero_eigenvalue (b:Fin 2→H) (hb:Orthonormal ℂ b) (ξ:Fin 2→Ω→ℂ)
    (hξ:∀ i,MemLp (ξ i) 2 μ) (h0:(∫ ω,‖ξ 0 ω‖^2 ∂μ)=4) (z:ℂ) (hz:z≠0) :
    Module.End.HasEigenvalue (covariance μ (fun ω=>firstModeOrthogonalProjection b (twoModeField b ξ ω)) : H→ₗ[ℂ]H) z ↔ z=4 := by
  let K:=covariance μ (fun ω=>firstModeOrthogonalProjection b (twoModeField b ξ ω))
  have hK(x:H):K x=(4*inner ℂ (b 0) x) • b 0:=by
    change covariance μ (fun ω=>firstModeOrthogonalProjection b (twoModeField b ξ ω)) x=_
    rw [first_mode_actual_covariance_operator b hb ξ hξ h0,ContinuousLinearMap.smul_apply,firstModeOrthogonalProjection,rankOne_apply,smul_smul]
  rw [Module.End.hasEigenvalue_iff,Submodule.ne_bot_iff]
  constructor
  · rintro ⟨x,hx,hne⟩
    have he:K x=z • x:=Module.End.mem_eigenspace_iff.mp hx
    let a:=inner ℂ (b 0) x
    have ha:a≠0:=by
      intro hzero
      have hh:K x=0:=by rw [hK];change (4*a) • b 0=0;simp [hzero]
      rw [he] at hh
      exact hne ((smul_eq_zero.mp hh).resolve_left hz)
    have hh:4*a=z*a:=by
      have hh:=congrArg (inner ℂ (b 0)) he
      rw [hK] at hh
      simpa [inner_smul_right,orthonormal_iff_ite.mp hb,hb.norm_eq_one,a] using hh
    exact (mul_right_cancel₀ ha hh).symm
  · rintro rfl
    have hne:b 0≠0:=by intro hzero;have hh:=hb.norm_eq_one 0;rw [hzero,norm_zero] at hh;norm_num at hh
    refine ⟨b 0,Module.End.mem_eigenspace_iff.mpr ?_,hne⟩
    change K (b 0)=(4:ℂ) • b 0
    rw [hK]
    simp [hb.norm_eq_one]

end ActualOperator

end MathLibrary.OpticalCoherence
