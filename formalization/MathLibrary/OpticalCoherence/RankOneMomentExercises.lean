import MathLibrary.OpticalCoherence.FiniteModes
import MathLibrary.OpticalCoherence.CountableBernoulliMomentWindowExercises
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import MathLibrary.OpticalCoherence.TrianglePSDExamples

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace Matrix
open scoped ENNReal NNReal Topology ProbabilityTheory ComplexConjugate Matrix InnerProductSpace
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

section ScaledField
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem cross_scaled_scalar_field (X:Ω→ℂ) (a b:ℂ) :
    cross μ (fun ω=>a*X ω) (fun ω=>b*X ω)=conj a*b*(intensity μ X:ℂ) := by
  unfold cross
  have he:(fun ω=>conj (a*X ω)*(b*X ω))=fun ω=>(conj a*b)*(conj (X ω)*X ω):=by
    funext ω
    simp only [map_mul]
    ring
  rw [he]
  calc
    _=(conj a*b)*cross μ X X:=integral_const_mul (conj a*b) _
    _=_:=by rw [cross_self]

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
def rankOneSourceVector : Fin 3→ℂ := ![1,Complex.I,-2]
/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
def rankOneSourceMode : Fin 3→ℂ := ![1,-Complex.I,-2]
/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
def rankOneSourceField (X:Ω→ℂ) (i:Fin 3) (ω:Ω) := rankOneSourceVector i*X ω

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
def rankOneSourceMatrix : Matrix (Fin 3) (Fin 3) ℂ := (3:ℂ) • !![1,Complex.I,-2;-Complex.I,1,2*Complex.I;-2,-2*Complex.I,4]

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rank_one_source_actual_matrix (X:Ω→ℂ) (hX:intensity μ X=3) :
    coherence μ (rankOneSourceField X)=rankOneSourceMatrix := by
  ext i j
  change cross μ (fun ω=>rankOneSourceVector i*X ω) (fun ω=>rankOneSourceVector j*X ω)=_
  rw [cross_scaled_scalar_field,hX]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [rankOneSourceVector,rankOneSourceMatrix,Matrix.smul_apply,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rank_one_source_matrix_outer : rankOneSourceMatrix=Matrix.vecMulVec ((3:ℂ) • rankOneSourceMode) (star rankOneSourceMode) := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [rankOneSourceMatrix,rankOneSourceMode,Matrix.vecMulVec,Matrix.smul_apply,Pi.smul_apply,Pi.star_apply,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rank_one_source_mode_norm : dotProduct (star rankOneSourceMode) rankOneSourceMode=6 := by
  rw [dotProduct,Fin.sum_univ_three]
  change conj (1:ℂ)*1+conj (-Complex.I)*(-Complex.I)+conj (-2:ℂ)*(-2)=6
  apply Complex.ext <;> norm_num [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rank_one_source_mode_eigen : rankOneSourceMatrix *ᵥ rankOneSourceMode=(18:ℂ) • rankOneSourceMode := by
  rw [rank_one_source_matrix_outer,Matrix.vecMulVec_mulVec,rank_one_source_mode_norm,op_smul_eq_smul,smul_smul]
  norm_num

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rank_one_source_spectrum (z:ℂ) : z∈spectrum ℂ rankOneSourceMatrix ↔ z=0 ∨ z=18 := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,rank_one_source_matrix_outer,Matrix.charpoly_vecMulVec]
  have h:dotProduct ((3:ℂ) • rankOneSourceMode) (star rankOneSourceMode)=18:=by
    rw [smul_dotProduct,dotProduct_comm rankOneSourceMode,rank_one_source_mode_norm]
    norm_num
  rw [h]
  have he:(Polynomial.X:Polynomial ℂ)^(Fintype.card (Fin 3))- (18:ℂ) • Polynomial.X^(Fintype.card (Fin 3)-1)=
      Polynomial.X^2*(Polynomial.X-Polynomial.C 18):=by
    norm_num [Polynomial.smul_eq_C_mul]
    ring
  rw [he]
  simp [Polynomial.IsRoot,mul_eq_zero,sub_eq_zero]

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
def rankOneSourceMix : Matrix (Fin 3) (Fin 2) ℂ :=
    !![1/(↑(Real.sqrt 2):ℂ),1/(↑(Real.sqrt 6):ℂ);Complex.I/(↑(Real.sqrt 2):ℂ),-Complex.I/(↑(Real.sqrt 6):ℂ);0,-2/(↑(Real.sqrt 6):ℂ)]

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rank_one_source_mix_orthonormal : rankOneSourceMixᴴ*rankOneSourceMix=1 := by
  have h2:0<Real.sqrt 2:=by positivity
  have h6:0<Real.sqrt 6:=by positivity
  have hsq2:((Real.sqrt 2:ℝ):ℂ)^2=2:=by exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ)≤2))
  have hsq6:((Real.sqrt 6:ℝ):ℂ)^2=6:=by exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ)≤6))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rankOneSourceMix,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_three] <;>
    field_simp [Complex.ofReal_ne_zero.mpr h2.ne',Complex.ofReal_ne_zero.mpr h6.ne'] <;>
    simp [hsq2,hsq6,Complex.I_sq] <;> ring_nf
  have hstar:conj (2:ℂ)=2:=map_ofNat _ _
  rw [hstar]
  norm_num

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
def rankOneSourceTransformed (X:Ω→ℂ) (j:Fin 2) (ω:Ω) := ∑ i:Fin 3,rankOneSourceMix i j*rankOneSourceField X i ω

omit [MeasurableSpace Ω] in
/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rank_one_source_transformed_exact (X:Ω→ℂ) (ω:Ω) :
    rankOneSourceTransformed X 0 ω=0 ∧ rankOneSourceTransformed X 1 ω=(↑(Real.sqrt 6):ℂ)*X ω := by
  have h2:0<Real.sqrt 2:=by positivity
  have h6:0<Real.sqrt 6:=by positivity
  have hsq6:((Real.sqrt 6:ℝ):ℂ)^2=6:=by exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ)≤6))
  constructor
  · simp [rankOneSourceTransformed,rankOneSourceMix,rankOneSourceField,rankOneSourceVector,Fin.sum_univ_three]
    field_simp [Complex.ofReal_ne_zero.mpr h2.ne']
    rw [Complex.I_sq]
    ring
  · simp [rankOneSourceTransformed,rankOneSourceMix,rankOneSourceField,rankOneSourceVector,Fin.sum_univ_three]
    field_simp [Complex.ofReal_ne_zero.mpr h6.ne']
    rw [hsq6]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rank_one_source_transformed_covariance (X:Ω→ℂ) (hX:intensity μ X=3) :
    coherence μ (rankOneSourceTransformed X)=Matrix.diagonal ![(0:ℂ),18] := by
  ext i j
  have he:(rankOneSourceTransformed X)=(fun j ω=> (![(0:ℂ), ((Real.sqrt 6:ℝ):ℂ)] j)*X ω):=by
    funext j ω
    fin_cases j
    · simpa using (rank_one_source_transformed_exact X ω).1
    · exact (rank_one_source_transformed_exact X ω).2
  rw [he]
  change cross μ (fun ω=> (![(0:ℂ), ((Real.sqrt 6:ℝ):ℂ)] i)*X ω) (fun ω=> (![(0:ℂ), ((Real.sqrt 6:ℝ):ℂ)] j)*X ω)=_
  rw [cross_scaled_scalar_field,hX]
  have hsq:((Real.sqrt 6:ℝ):ℂ)^2=6:=by exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ)≤6))
  fin_cases i <;> fin_cases j <;> simp
  ring_nf
  norm_num [hsq]

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rank_one_source_trace_preserved (X:Ω→ℂ) (hX:intensity μ X=3) :
    (coherence μ (rankOneSourceField X)).trace=18 ∧ (coherence μ (rankOneSourceTransformed X)).trace=18 := by
  rw [rank_one_source_actual_matrix X hX,rank_one_source_transformed_covariance X hX]
  constructor
  · rw [rank_one_source_matrix_outer,Matrix.trace_vecMulVec,smul_dotProduct,dotProduct_comm rankOneSourceMode,rank_one_source_mode_norm]
    norm_num
  · norm_num [Matrix.trace,Fin.sum_univ_two]

end ScaledField


/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
def rademacherAmplitudeLaw : Measure ℝ := ((1/2:ℝ≥0):ℝ≥0∞) • Measure.dirac (-1)+((1/2:ℝ≥0):ℝ≥0∞) • Measure.dirac 1

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
def sparseSymmetricAmplitudeLaw : Measure ℝ := ((1/4:ℝ≥0):ℝ≥0∞) • Measure.dirac (-Real.sqrt 2)+((1/2:ℝ≥0):ℝ≥0∞) • Measure.dirac 0+((1/4:ℝ≥0):ℝ≥0∞) • Measure.dirac (Real.sqrt 2)

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
instance rademacher_amplitude_prob : IsProbabilityMeasure rademacherAmplitudeLaw := by
  constructor
  unfold rademacherAmplitudeLaw
  simp only [Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem,Set.mem_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.coe_add]
  norm_num

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
instance sparse_symmetric_amplitude_prob : IsProbabilityMeasure sparseSymmetricAmplitudeLaw := by
  constructor
  unfold sparseSymmetricAmplitudeLaw
  simp only [Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem,Set.mem_univ,smul_eq_mul,mul_one]
  rw [←ENNReal.coe_add,←ENNReal.coe_add]
  norm_num

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rademacher_amplitude_atom_masses :
    rademacherAmplitudeLaw {-1}=((1/2:ℝ≥0):ℝ≥0∞) ∧ rademacherAmplitudeLaw {1}=((1/2:ℝ≥0):ℝ≥0∞) := by
  constructor <;> simp [rademacherAmplitudeLaw,Measure.dirac_apply' _ (measurableSet_singleton _)] <;> norm_num [Pi.single_apply]

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem sparse_symmetric_amplitude_atom_masses :
    sparseSymmetricAmplitudeLaw {-Real.sqrt 2}=((1/4:ℝ≥0):ℝ≥0∞) ∧
    sparseSymmetricAmplitudeLaw {0}=((1/2:ℝ≥0):ℝ≥0∞) ∧
    sparseSymmetricAmplitudeLaw {Real.sqrt 2}=((1/4:ℝ≥0):ℝ≥0∞) := by
  have hs:0<Real.sqrt 2:=by positivity
  have hne:-Real.sqrt 2≠Real.sqrt 2:=by linarith
  refine ⟨?_,?_,?_⟩ <;> simp [sparseSymmetricAmplitudeLaw,Measure.dirac_apply' _ (measurableSet_singleton _),hs.ne',neg_ne_zero.mpr hs.ne',hne,Ne.symm hne]

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rademacher_amplitude_integrable_pow (k:ℕ) : Integrable (fun x:ℝ=>x^k) rademacherAmplitudeLaw := by
  unfold rademacherAmplitudeLaw
  have hi(x:ℝ):Integrable (fun y:ℝ=>y^k) (Measure.dirac x):=integrable_dirac (by simp)
  exact ((hi _).smul_measure ENNReal.coe_ne_top).add_measure ((hi _).smul_measure ENNReal.coe_ne_top)

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem sparse_symmetric_amplitude_integrable_pow (k:ℕ) : Integrable (fun x:ℝ=>x^k) sparseSymmetricAmplitudeLaw := by
  unfold sparseSymmetricAmplitudeLaw
  have hi(x:ℝ):Integrable (fun y:ℝ=>y^k) (Measure.dirac x):=integrable_dirac (by simp)
  exact (((hi _).smul_measure ENNReal.coe_ne_top).add_measure ((hi _).smul_measure ENNReal.coe_ne_top)).add_measure ((hi _).smul_measure ENNReal.coe_ne_top)

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rademacher_amplitude_integral_pow (k:ℕ) :
    (∫ x:ℝ,x^k ∂rademacherAmplitudeLaw)=(1/2:ℝ)*(-1)^k+(1/2:ℝ)*1^k := by
  unfold rademacherAmplitudeLaw
  have hi(x:ℝ):Integrable (fun y:ℝ=>y^k) (Measure.dirac x):=integrable_dirac (by simp)
  rw [integral_add_measure ((hi _).smul_measure ENNReal.coe_ne_top) ((hi _).smul_measure ENNReal.coe_ne_top),integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac]
  norm_num

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem sparse_symmetric_amplitude_integral_pow (k:ℕ) :
    (∫ x:ℝ,x^k ∂sparseSymmetricAmplitudeLaw)=(1/4:ℝ)*(-Real.sqrt 2)^k+(1/2:ℝ)*(0:ℝ)^k+(1/4:ℝ)*(Real.sqrt 2)^k := by
  unfold sparseSymmetricAmplitudeLaw
  have hi(x:ℝ):Integrable (fun y:ℝ=>y^k) (Measure.dirac x):=integrable_dirac (by simp)
  rw [integral_add_measure (((hi _).smul_measure ENNReal.coe_ne_top).add_measure ((hi _).smul_measure ENNReal.coe_ne_top)) ((hi _).smul_measure ENNReal.coe_ne_top),integral_add_measure ((hi _).smul_measure ENNReal.coe_ne_top) ((hi _).smul_measure ENNReal.coe_ne_top),integral_smul_measure,integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,integral_dirac]
  norm_num

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem amplitude_laws_actual_moments :
    (∫ x:ℝ,x ∂rademacherAmplitudeLaw)=0 ∧ (∫ x:ℝ,x ∂sparseSymmetricAmplitudeLaw)=0 ∧
    (∫ x:ℝ,x^2 ∂rademacherAmplitudeLaw)=1 ∧ (∫ x:ℝ,x^2 ∂sparseSymmetricAmplitudeLaw)=1 ∧
    (∫ x:ℝ,x^4 ∂rademacherAmplitudeLaw)=1 ∧ (∫ x:ℝ,x^4 ∂sparseSymmetricAmplitudeLaw)=2 := by
  have hZ:=rademacher_amplitude_integral_pow 1
  have hW:=sparse_symmetric_amplitude_integral_pow 1
  simp only [pow_one] at hZ hW
  have hs:Real.sqrt 2^2=2:=Real.sq_sqrt (by norm_num)
  have hs4:Real.sqrt 2^4=4:=by rw [show (4:ℕ)=2*2 by decide,pow_mul,hs];norm_num
  rw [rademacher_amplitude_integral_pow,sparse_symmetric_amplitude_integral_pow,rademacher_amplitude_integral_pow,sparse_symmetric_amplitude_integral_pow]
  norm_num [hZ,hW,neg_pow,hs,hs4]

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem amplitude_laws_intensity_variance :
    Var[fun x:ℝ=>x^2;rademacherAmplitudeLaw]=0 ∧ Var[fun x:ℝ=>x^2;sparseSymmetricAmplitudeLaw]=1 := by
  have hZ:MemLp (fun x:ℝ=>x^2) 2 rademacherAmplitudeLaw:=by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    convert rademacher_amplitude_integrable_pow 4 using 1
    funext x;ring
  have hW:MemLp (fun x:ℝ=>x^2) 2 sparseSymmetricAmplitudeLaw:=by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    convert sparse_symmetric_amplitude_integrable_pow 4 using 1
    funext x;ring
  obtain ⟨_,_,hZ2,hW2,hZ4,hW4⟩:=amplitude_laws_actual_moments
  rw [variance_eq_sub hZ,variance_eq_sub hW]
  simp only [Pi.pow_apply]
  have he:(fun x:ℝ=>(x^2)^2)=fun x=>x^4:=by funext x;ring
  rw [he,hZ2,hW2,hZ4,hW4]
  norm_num

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
def commonRankOneAmplitudeField (i:Fin 2) (x:ℝ) : ℂ := (![1,Complex.I] i)*(x:ℂ)

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
def commonRankOneAmplitudeMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![1,Complex.I;-Complex.I,1]

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem common_rank_one_amplitude_covariance {ν:Measure ℝ} (hν:(∫ x:ℝ,x^2 ∂ν)=1) :
    coherence ν commonRankOneAmplitudeField=commonRankOneAmplitudeMatrix := by
  have hI:intensity ν (fun x:ℝ=>(x:ℂ))=1:=by unfold intensity;simp_rw [Complex.norm_real,Real.norm_eq_abs,sq_abs];exact hν
  ext i j
  change cross ν (fun x:ℝ=> (![1,Complex.I] i)*(x:ℂ)) (fun x:ℝ=>(![1,Complex.I] j)*(x:ℂ))=_
  rw [cross_scaled_scalar_field,hI]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [commonRankOneAmplitudeMatrix,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem common_rank_one_amplitude_memLp {ν:Measure ℝ} (hν:Integrable (fun x:ℝ=>x^2) ν) (i:Fin 2) :
    MemLp (commonRankOneAmplitudeField i) 2 ν := by
  have hM:MemLp (fun x:ℝ=>(x:ℂ)) 2 ν:=by
    apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
    simpa only [Complex.norm_real,Real.norm_eq_abs,sq_abs] using hν
  exact hM.const_smul (![1,Complex.I] i)

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem amplitude_laws_same_linear_average :
    coherence rademacherAmplitudeLaw commonRankOneAmplitudeField=commonRankOneAmplitudeMatrix ∧
    coherence sparseSymmetricAmplitudeLaw commonRankOneAmplitudeField=commonRankOneAmplitudeMatrix ∧
    (∀ c:Fin 2→ℂ,intensity rademacherAmplitudeLaw (fun x=>∑ i,c i*commonRankOneAmplitudeField i x)=
      intensity sparseSymmetricAmplitudeLaw (fun x=>∑ i,c i*commonRankOneAmplitudeField i x)) := by
  obtain ⟨_,_,hZ,hW,_,_⟩:=amplitude_laws_actual_moments
  have hKZ:=common_rank_one_amplitude_covariance hZ
  have hKW:=common_rank_one_amplitude_covariance hW
  refine ⟨hKZ,hKW,fun c=>?_⟩
  have h1:∀ i,MemLp (commonRankOneAmplitudeField i) 2 rademacherAmplitudeLaw:=common_rank_one_amplitude_memLp (rademacher_amplitude_integrable_pow 2)
  have h2:∀ i,MemLp (commonRankOneAmplitudeField i) 2 sparseSymmetricAmplitudeLaw:=common_rank_one_amplitude_memLp (sparse_symmetric_amplitude_integrable_pow 2)
  have e1:=(coherence_quadratic h1 c).1
  have e2:=(coherence_quadratic h2 c).1
  rw [hKZ] at e1
  rw [hKW] at e2
  exact Complex.ofReal_injective (e1.symm.trans e2)


/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem amplitude_laws_actual_intensity_distribution :
    rademacherAmplitudeLaw.map (fun x:ℝ=>x^2)=Measure.dirac 1 ∧
    sparseSymmetricAmplitudeLaw.map (fun x:ℝ=>x^2)=((1/2:ℝ≥0):ℝ≥0∞) • Measure.dirac 0+((1/2:ℝ≥0):ℝ≥0∞) • Measure.dirac 2 := by
  have hm:Measurable (fun x:ℝ=>x^2):=by fun_prop
  constructor
  · unfold rademacherAmplitudeLaw
    rw [Measure.map_add _ _ hm,Measure.map_smul,Measure.map_smul,Measure.map_dirac,Measure.map_dirac]
    have hfirst:(-1:ℝ)^2=1:=by norm_num
    simp only [hfirst,one_pow]
    rw [←add_smul,←ENNReal.coe_add]
    norm_num
  · unfold sparseSymmetricAmplitudeLaw
    rw [Measure.map_add _ _ hm,Measure.map_add _ _ hm,Measure.map_smul,Measure.map_smul,Measure.map_smul,Measure.map_dirac,Measure.map_dirac,Measure.map_dirac]
    have hs:Real.sqrt 2^2=2:=Real.sq_sqrt (by norm_num)
    rw [neg_sq,hs]
    simp only [zero_pow (by norm_num : (2:ℕ)≠0)]
    rw [add_comm (((1/4:ℝ≥0):ℝ≥0∞) • Measure.dirac (2:ℝ)),add_assoc,←add_smul,←ENNReal.coe_add]
    norm_num

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem amplitude_laws_actual_fully_correlated :
    ‖commonRankOneAmplitudeMatrix 0 1‖=1 ∧ commonRankOneAmplitudeMatrix 0 0=1 ∧ commonRankOneAmplitudeMatrix 1 1=1 := by
  norm_num [commonRankOneAmplitudeMatrix]

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
def rankOneSourceUnitMode : Fin 3→ℂ := ((↑(Real.sqrt 6):ℂ)⁻¹) • rankOneSourceMode

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rank_one_source_unit_mode_exact :
    (∀ i:Fin 3,rankOneSourceUnitMode i=rankOneSourceMix i 1) ∧
    dotProduct (star rankOneSourceUnitMode) rankOneSourceUnitMode=1 ∧
    rankOneSourceMatrix *ᵥ rankOneSourceUnitMode=(18:ℂ) • rankOneSourceUnitMode := by
  have hu:∀ i:Fin 3,rankOneSourceUnitMode i=rankOneSourceMix i 1:=by
    intro i
    fin_cases i <;> simp [rankOneSourceUnitMode,rankOneSourceMode,rankOneSourceMix,Pi.smul_apply,div_eq_mul_inv,mul_comm]
  refine ⟨hu,?_,?_⟩
  · have h:=congrFun (congrFun rank_one_source_mix_orthonormal 1) 1
    change (∑ i:Fin 3,conj (rankOneSourceMix i 1)*rankOneSourceMix i 1)=1 at h
    unfold dotProduct
    simp_rw [Pi.star_apply,hu]
    exact h
  · unfold rankOneSourceUnitMode
    rw [Matrix.mulVec_smul,rank_one_source_mode_eigen,smul_comm]

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rank_one_source_matrix_rank : rankOneSourceMatrix.rank=1 := by
  apply le_antisymm
  · rw [rank_one_source_matrix_outer]
    exact Matrix.rank_vecMulVec_le _ _
  · apply Nat.one_le_iff_ne_zero.mpr
    intro h
    change Module.finrank ℂ rankOneSourceMatrix.mulVecLin.range=0 at h
    have hbot:=Submodule.finrank_eq_zero.mp h
    have hm:rankOneSourceMatrix.mulVecLin rankOneSourceMode∈rankOneSourceMatrix.mulVecLin.range:=LinearMap.mem_range_self _ _
    rw [hbot,Submodule.mem_bot,Matrix.mulVecLin_apply,rank_one_source_mode_eigen] at hm
    have hh:=congrFun hm 0
    norm_num [Pi.smul_apply,rankOneSourceMode] at hh


section RankOneActual
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}

/-- Math Workspace anchor: h-bf0a953437222935。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem rank_one_source_actual_gain_congruence (X:Ω→ℂ) (hX:MemLp X 2 μ) (hE:intensity μ X=3) :
    coherence μ (rankOneSourceTransformed X)=rankOneSourceMixᴴ*coherence μ (rankOneSourceField X)*rankOneSourceMix ∧
    rankOneSourceMixᴴ*rankOneSourceMatrix*rankOneSourceMix=Matrix.diagonal ![(0:ℂ),18] := by
  have hA(i:Fin 3):MemLp (rankOneSourceField X i) 2 μ:=hX.const_smul (rankOneSourceVector i)
  have hC:coherence μ (rankOneSourceTransformed X)=rankOneSourceMixᴴ*coherence μ (rankOneSourceField X)*rankOneSourceMix:=
    coherence_linear_outputs hA rankOneSourceMix
  refine ⟨hC,?_⟩
  rw [←rank_one_source_actual_matrix X hE,←hC,rank_one_source_transformed_covariance X hE]

end RankOneActual

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem amplitude_intensity_is_square (x:ℝ) : ‖commonRankOneAmplitudeField 0 x‖^2=x^2 := by
  simp [commonRankOneAmplitudeField,Complex.norm_real,Real.norm_eq_abs,sq_abs]

/-- Math Workspace anchor: h-554e9a4c056aa3b2。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem amplitude_actual_complex_intensity_different_variance :
    (∫ x,‖commonRankOneAmplitudeField 0 x‖^2 ∂rademacherAmplitudeLaw)=1 ∧
    (∫ x,‖commonRankOneAmplitudeField 0 x‖^2 ∂sparseSymmetricAmplitudeLaw)=1 ∧
    Var[fun x=>‖commonRankOneAmplitudeField 0 x‖^2;rademacherAmplitudeLaw]=0 ∧
    Var[fun x=>‖commonRankOneAmplitudeField 0 x‖^2;sparseSymmetricAmplitudeLaw]=1 := by
  simp_rw [amplitude_intensity_is_square]
  obtain ⟨_,_,hZ,hW,_,_⟩:=amplitude_laws_actual_moments
  exact ⟨hZ,hW,amplitude_laws_intensity_variance⟩


open scoped ComplexOrder

/-- Math Workspace anchor: h-f703e47e3c5da924。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
def equalThreePhaseMatrix (φ:ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
    triangleMatrix (3/4) (3/4) ((3/4)*phase φ)

/-- Math Workspace anchor: h-f703e47e3c5da924。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem equal_three_phase_det (φ:ℝ) :
    (equalThreePhaseMatrix φ).det=((27/32*Real.cos φ-11/16:ℝ):ℂ) := by
  have hnorm:Complex.normSq ((3/4:ℂ)*phase φ)=9/16:=by
    rw [Complex.normSq_eq_norm_sq,norm_mul,norm_phase,mul_one]
    norm_num [norm_div]
  rw [equalThreePhaseMatrix,triangle_det_formula,hnorm]
  unfold phase
  congr 1
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,Complex.div_re,Complex.div_im,Complex.I_re,Complex.I_im]
  ring

/-- Math Workspace anchor: h-f703e47e3c5da924。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem equal_three_phase_source_ex042 (φ:ℝ) :
    ((equalThreePhaseMatrix φ).PosSemidef ↔ 22/27≤Real.cos φ) ∧
    (Real.cos φ=22/27→(equalThreePhaseMatrix φ).rank=2) ∧
    (22/27<Real.cos φ→(equalThreePhaseMatrix φ).rank=3) ∧
    (Real.cos φ<22/27→∃ x:Fin 3→ℂ,(dotProduct (star x) ((equalThreePhaseMatrix φ).mulVec x)).re<0) := by
  have hr:‖(3/4:ℂ)‖<1:=by norm_num [norm_div]
  have hPSD:(equalThreePhaseMatrix φ).PosSemidef ↔ 22/27≤Real.cos φ:=by
    rw [equalThreePhaseMatrix,triangle_psd_iff_nonnegative_det _ _ _ hr.le hr.le,←equalThreePhaseMatrix,equal_three_phase_det,Complex.nonneg_iff]
    simp
    rw [Complex.cos_ofReal_re]
    constructor <;> intro hh <;> linarith
  refine ⟨hPSD,?_,?_,?_⟩
  · intro h
    have hd:(equalThreePhaseMatrix φ).det=0:=by rw [equal_three_phase_det,h];norm_num
    exact triangle_rank_zero_det _ _ _ hr hr hd
  · intro h
    have hd:(equalThreePhaseMatrix φ).det≠0:=by
      rw [equal_three_phase_det]
      apply Complex.ofReal_ne_zero.mpr
      linarith
    have hu:IsUnit (equalThreePhaseMatrix φ):=(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
    rw [Matrix.rank_of_isUnit _ hu]
    rfl
  · intro h
    have hn:¬(equalThreePhaseMatrix φ).PosSemidef:=fun hh=>not_le_of_gt h (hPSD.mp hh)
    have hh:(equalThreePhaseMatrix φ).IsHermitian:=by
      unfold Matrix.IsHermitian equalThreePhaseMatrix triangleMatrix
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> norm_num [map_ofNat]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hn
    have hh':¬∀ x,0≤dotProduct (star x) ((equalThreePhaseMatrix φ).mulVec x):=fun hx=>hn ⟨hh,hx⟩
    obtain ⟨x,hx⟩:=not_forall.mp hh'
    refine ⟨x,lt_of_not_ge ?_⟩
    intro hxn
    exact hx (Complex.nonneg_iff.mpr ⟨hxn,(hh.im_star_dotProduct_mulVec_self x).symm⟩)

/-- Math Workspace anchor: h-f703e47e3c5da924。真实秩一随机场、离散概率强度矩及三元相位PSD专门化。 -/
theorem equal_three_phase_actual_realization (φ:ℝ)
    [MeasurableSpace (Option (Fin 3))] [DiscreteMeasurableSpace (Option (Fin 3))] :
    let ν:=ProbabilityTheory.uniformOn (Set.univ:Set (Option (Fin 3)))
    (∃ A:Fin 3→Option (Fin 3)→ℂ,(∀ j,MemLp (A j) 2 ν)∧coherence ν A=equalThreePhaseMatrix φ) ↔ 22/27≤Real.cos φ := by
  dsimp only
  constructor
  · rintro ⟨A,hA,hK⟩
    exact (equal_three_phase_source_ex042 φ).1.mp (hK ▸ (coherence_quadratic hA (0:Fin 3→ℂ)).2.1)
  · intro h
    obtain ⟨_,A,hA,hK,_⟩:=triangle_actual_probability_realization _ _ _ ((equal_three_phase_source_ex042 φ).1.mpr h)
    exact ⟨A,hA,hK⟩

end MathLibrary.OpticalCoherence
