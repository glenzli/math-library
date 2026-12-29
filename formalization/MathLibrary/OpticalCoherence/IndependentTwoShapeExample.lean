import MathLibrary.OpticalCoherence.FiniteModes
import Mathlib.Probability.Independence.Integration

open MeasureTheory ProbabilityTheory Matrix Set
open scoped Matrix ComplexConjugate ComplexOrder
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
def sourceTwoShapeBase {Ω:Type*} (S T:Ω→ℝ) (j:Fin 2) (ω:Ω) : ℂ :=
  ![(S ω:ℂ),(T ω:ℂ)] j

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
def sourceTwoShapeField {Ω:Type*} (S T:Ω→ℝ) (j:Fin 3) (ω:Ω) : ℂ :=
  ![(S ω:ℂ)+Complex.I*(T ω:ℂ),(S ω:ℂ)-Complex.I*(T ω:ℂ),(S ω:ℂ)] j

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
def sourceTwoShapeMix : Matrix (Fin 2) (Fin 3) ℂ :=
  !![1,1,1;Complex.I,-Complex.I,0]

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
def sourceTwoShapeMatrix : Matrix (Fin 3) (Fin 3) ℂ :=
  !![3,1,2;1,3,2;2,2,2]

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_real_cross {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (S T:Ω→ℝ) :
    cross μ (fun ω=>(S ω:ℂ)) (fun ω=>(T ω:ℂ)) =
      ((∫ ω,S ω*T ω ∂μ : ℝ):ℂ) := by
  unfold cross
  simp_rw [Complex.conj_ofReal,←Complex.ofReal_mul,integral_complex_ofReal]

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_base_memLp {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    {S T:Ω→ℝ} (hS:MemLp S 2 μ) (hT:MemLp T 2 μ) (i:Fin 2) :
    MemLp (sourceTwoShapeBase S T i) 2 μ := by
  fin_cases i
  · exact hS.ofReal
  · exact hT.ofReal

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_field_memLp {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    {S T:Ω→ℝ} (hS:MemLp S 2 μ) (hT:MemLp T 2 μ) (i:Fin 3) :
    MemLp (sourceTwoShapeField S T i) 2 μ := by
  have hs : MemLp (fun ω=>(S ω:ℂ)) 2 μ:=hS.ofReal
  have ht : MemLp (fun ω=>(T ω:ℂ)) 2 μ:=hT.ofReal
  fin_cases i
  · exact hs.add (ht.const_mul Complex.I)
  · exact hs.sub (ht.const_mul Complex.I)
  · exact hs

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_field_mix {Ω:Type*} (S T:Ω→ℝ) :
    sourceTwoShapeField S T =
      fun j ω=>∑ i:Fin 2, sourceTwoShapeMix i j*sourceTwoShapeBase S T i ω := by
  funext j ω
  fin_cases j <;>
    simp [sourceTwoShapeField,sourceTwoShapeMix,sourceTwoShapeBase,Fin.sum_univ_two,sub_eq_add_neg]

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_base_matrix {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    {S T:Ω→ℝ} (hS:MemLp S 2 μ) (hT:MemLp T 2 μ)
    (hST:IndepFun S T μ)
    (hS0:(∫ ω,S ω ∂μ)=0) (hT0:(∫ ω,T ω ∂μ)=0)
    (hS2:(∫ ω,(S ω)^2 ∂μ)=2) (hT2:(∫ ω,(T ω)^2 ∂μ)=1) :
    coherence μ (sourceTwoShapeBase S T)=!![2,0;0,1] := by
  have hst : (∫ ω,S ω*T ω ∂μ)=0 := by
    rw [hST.integral_fun_mul_eq_mul_integral hS.aestronglyMeasurable hT.aestronglyMeasurable,hS0,hT0,mul_zero]
  have hts : (∫ ω,T ω*S ω ∂μ)=0 := by simpa only [mul_comm] using hst
  ext i j
  fin_cases i <;> fin_cases j
  · change cross μ (fun ω=>(S ω:ℂ)) (fun ω=>(S ω:ℂ))=2
    rw [source_two_shape_real_cross,←show (fun ω=>S ω^2)=(fun ω=>S ω*S ω) from by funext ω;ring,hS2]
    norm_num
  · change cross μ (fun ω=>(S ω:ℂ)) (fun ω=>(T ω:ℂ))=0
    rw [source_two_shape_real_cross,hst];norm_num
  · change cross μ (fun ω=>(T ω:ℂ)) (fun ω=>(S ω:ℂ))=0
    rw [source_two_shape_real_cross,hts];norm_num
  · change cross μ (fun ω=>(T ω:ℂ)) (fun ω=>(T ω:ℂ))=1
    rw [source_two_shape_real_cross,←show (fun ω=>T ω^2)=(fun ω=>T ω*T ω) from by funext ω;ring,hT2]
    norm_num

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_actual_matrix {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    {S T:Ω→ℝ} (hS:MemLp S 2 μ) (hT:MemLp T 2 μ)
    (hST:IndepFun S T μ)
    (hS0:(∫ ω,S ω ∂μ)=0) (hT0:(∫ ω,T ω ∂μ)=0)
    (hS2:(∫ ω,(S ω)^2 ∂μ)=2) (hT2:(∫ ω,(T ω)^2 ∂μ)=1) :
    coherence μ (sourceTwoShapeField S T)=sourceTwoShapeMatrix := by
  rw [source_two_shape_field_mix,coherence_linear_outputs (source_two_shape_base_memLp hS hT),
    source_two_shape_base_matrix hS hT hST hS0 hT0 hS2 hT2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sourceTwoShapeMix,sourceTwoShapeMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,Complex.I_mul_I]

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
def sourceTwoShapeEigenvectors : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,1,1;1,-1,1;1,0,-2]

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
def sourceTwoShapeEigenvalues : Fin 3→ℂ := ![6,2,0]

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_eigenvectors :
    sourceTwoShapeMatrix*sourceTwoShapeEigenvectors =
      sourceTwoShapeEigenvectors*Matrix.diagonal sourceTwoShapeEigenvalues := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sourceTwoShapeMatrix,sourceTwoShapeEigenvectors,sourceTwoShapeEigenvalues,
      Matrix.mul_apply,Fin.sum_univ_three,Matrix.diagonal_apply,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_orthogonal :
    sourceTwoShapeEigenvectorsᴴ*sourceTwoShapeEigenvectors = !![3,0,0;0,2,0;0,0,6] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sourceTwoShapeEigenvectors,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons,map_ofNat]

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_eigenvectors_unit : IsUnit sourceTwoShapeEigenvectors.det := by
  rw [isUnit_iff_ne_zero,Matrix.det_fin_three]
  norm_num [sourceTwoShapeEigenvectors,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_rank :
    sourceTwoShapeMatrix.rank=2 := by
  rw [←Matrix.rank_mul_eq_left_of_isUnit_det sourceTwoShapeEigenvectors sourceTwoShapeMatrix
      source_two_shape_eigenvectors_unit,
    source_two_shape_eigenvectors,
    Matrix.rank_mul_eq_right_of_isUnit_det sourceTwoShapeEigenvectors _ source_two_shape_eigenvectors_unit,
    Matrix.rank_diagonal,Fintype.card_subtype]
  have he : Finset.univ.filter (fun i:Fin 3=>sourceTwoShapeEigenvalues i≠0)={0,1} := by
    ext i
    fin_cases i <;> norm_num [sourceTwoShapeEigenvalues]
  rw [he]
  decide

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_individual_eigenvectors :
    sourceTwoShapeMatrix *ᵥ ![1,1,1]=(6:ℂ) • (![1,1,1]:Fin 3→ℂ) ∧
    sourceTwoShapeMatrix *ᵥ ![1,-1,0]=(2:ℂ) • (![1,-1,0]:Fin 3→ℂ) ∧
    sourceTwoShapeMatrix *ᵥ ![1,1,-2]=(0:ℂ) • (![1,1,-2]:Fin 3→ℂ) := by
  refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;>
    norm_num [sourceTwoShapeMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.smul_apply,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_trace : sourceTwoShapeMatrix.trace=8 := by
  norm_num [sourceTwoShapeMatrix,Matrix.trace,Fin.sum_univ_three,Matrix.cons_val_two,Matrix.tail_cons,Matrix.head_cons]

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_pointwise {Ω:Type*} (S T:Ω→ℝ) (ω:Ω) :
    sourceTwoShapeField S T 0 ω+sourceTwoShapeField S T 1 ω-2*sourceTwoShapeField S T 2 ω=0 ∧
    (fun i=>sourceTwoShapeField S T i ω)=
      (S ω:ℂ) • (![1,1,1]:Fin 3→ℂ)+(Complex.I*(T ω:ℂ)) • (![1,-1,0]:Fin 3→ℂ) := by
  constructor
  · change ((S ω:ℂ)+Complex.I*(T ω:ℂ))+((S ω:ℂ)-Complex.I*(T ω:ℂ))-2*(S ω:ℂ)=0
    ring
  · funext i
    fin_cases i <;> simp [sourceTwoShapeField]
    all_goals ring

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_normalized_coefficients {Ω:Type*} (S T:Ω→ℝ) (ω:Ω) :
    (fun i=>sourceTwoShapeField S T i ω)=
      ((Real.sqrt 3:ℂ)*(S ω:ℂ)) • (((Real.sqrt 3:ℂ)⁻¹) • (![1,1,1]:Fin 3→ℂ))+
      ((Real.sqrt 2:ℂ)*Complex.I*(T ω:ℂ)) • (((Real.sqrt 2:ℂ)⁻¹) • (![1,-1,0]:Fin 3→ℂ)) := by
  have h3 : (Real.sqrt 3:ℂ)≠0 := by exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)))
  have h2 : (Real.sqrt 2:ℂ)≠0 := by exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)))
  rw [(source_two_shape_pointwise S T ω).2]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp [h2,h3]

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_actual_energy_split {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    {S T:Ω→ℝ} (hS2:(∫ ω,(S ω)^2 ∂μ)=2) (hT2:(∫ ω,(T ω)^2 ∂μ)=1) :
    intensity μ (fun ω=>(Real.sqrt 3:ℂ)*(S ω:ℂ))=6 ∧
    intensity μ (fun ω=>(Real.sqrt 2:ℂ)*Complex.I*(T ω:ℂ))=2 := by
  unfold intensity
  have hS (ω:Ω) : ‖(Real.sqrt 3:ℂ)*(S ω:ℂ)‖^2=3*(S ω)^2 := by
    rw [norm_mul,mul_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,Real.sq_sqrt (by norm_num)]
  have hT (ω:Ω) : ‖(Real.sqrt 2:ℂ)*Complex.I*(T ω:ℂ)‖^2=2*(T ω)^2 := by
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,mul_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,Real.sq_sqrt (by norm_num)]
  simp_rw [hS,hT,integral_const_mul,hS2,hT2]
  norm_num

/-- Math Workspace anchor: h-08deccd9327680ff。真实独立二阶可积实变量的两个确定形状与实际矩阵谱。 -/
theorem source_two_shape_full_example {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
    [IsProbabilityMeasure μ] {S T:Ω→ℝ}
    (hS:MemLp S 2 μ) (hT:MemLp T 2 μ) (hST:IndepFun S T μ)
    (hS0:(∫ ω,S ω ∂μ)=0) (hT0:(∫ ω,T ω ∂μ)=0)
    (hS2:(∫ ω,(S ω)^2 ∂μ)=2) (hT2:(∫ ω,(T ω)^2 ∂μ)=1) :
    (∀ i,MemLp (sourceTwoShapeField S T i) 2 μ) ∧
    coherence μ (sourceTwoShapeField S T)=sourceTwoShapeMatrix ∧
    (coherence μ (sourceTwoShapeField S T)).rank=2 ∧
    (coherence μ (sourceTwoShapeField S T)).trace=8 ∧
    (∀ ω,sourceTwoShapeField S T 0 ω+sourceTwoShapeField S T 1 ω-2*sourceTwoShapeField S T 2 ω=0) ∧
    intensity μ (fun ω=>(Real.sqrt 3:ℂ)*(S ω:ℂ))=6 ∧
    intensity μ (fun ω=>(Real.sqrt 2:ℂ)*Complex.I*(T ω:ℂ))=2 := by
  have hK:=source_two_shape_actual_matrix hS hT hST hS0 hT0 hS2 hT2
  exact ⟨source_two_shape_field_memLp hS hT,hK,hK ▸ source_two_shape_rank,
    hK ▸ source_two_shape_trace,fun ω=>(source_two_shape_pointwise S T ω).1,
    source_two_shape_actual_energy_split hS2 hT2⟩

end MathLibrary.OpticalCoherence
