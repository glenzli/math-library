import MathLibrary.OpticalCoherence.SchurMaximumCompletion
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

open Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
def threeCliqueVertices (k:Fin 3) : Finset (Fin 5) :=
  match k.val with
  | 0 => {0,1,2}
  | 1 => {1,2,3}
  | _ => {2,3,4}

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem three_clique_running_intersections :
    threeCliqueVertices 1 ∩ threeCliqueVertices 0 = {1,2} ∧
    threeCliqueVertices 2 ∩ (threeCliqueVertices 0 ∪ threeCliqueVertices 1) = {2,3} ∧
    ({2,3}:Finset (Fin 5)) ⊆ threeCliqueVertices 1 ∧
    threeCliqueVertices 1 \ threeCliqueVertices 0 = {3} ∧
    threeCliqueVertices 2 \ (threeCliqueVertices 0 ∪ threeCliqueVertices 1) = {4} := by
  decide

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
def cliqueChainValid (R:Matrix (Fin 5) (Fin 5) ℂ) : Prop :=
  R.PosSemidef ∧ (∀ i,R i i=1) ∧
  (∀ i j:Fin 5, i.val < j.val → j.val ≤ i.val+2 → R i j=1/2)

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
def cliqueChainInnovation : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1,0,0,0,0;-1/2,1,0,0,0;-1/3,-1/3,1,0,0;0,-1/3,-1/3,1,0;0,0,-1/3,-1/3,1]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
def cliqueChainInnovationVariance : Fin 5→ℝ := ![1,3/4,2/3,2/3,2/3]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_variance_pos (i:Fin 5) : 0<cliqueChainInnovationVariance i := by
  fin_cases i <;> norm_num [cliqueChainInnovationVariance]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_innovation_det : cliqueChainInnovation.det=1 := by
  rw [Matrix.det_of_lowerTriangular]
  · norm_num [cliqueChainInnovation,Fin.prod_univ_succ]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (first | contradiction | norm_num [cliqueChainInnovation])

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_innovation_diagonal (R:Matrix (Fin 5) (Fin 5) ℂ) (h:cliqueChainValid R)
    (i:Fin 5) :
    (cliqueChainInnovation*R*cliqueChainInnovationᴴ) i i=(cliqueChainInnovationVariance i:ℂ) := by
  obtain ⟨hP,hD,hU⟩:=h
  have hL (i j:Fin 5) (hij:j.val < i.val) (hb:i.val ≤ j.val+2) : R i j=1/2:=by
    have he:=congrArg (fun M:Matrix (Fin 5) (Fin 5) ℂ=>M i j) hP.isHermitian.eq
    simp only [Matrix.conjTranspose_apply] at he
    rw [hU j i hij hb] at he
    simpa using he.symm
  fin_cases i <;> simp [cliqueChainInnovation,cliqueChainInnovationVariance,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_succ,Matrix.conjTranspose_apply] <;>
    simp [hD] <;>
    norm_num [hU,hL,map_ofNat]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_unit_trace_det_bound (A:Matrix (Fin 5) (Fin 5) ℂ)
    (h:A.PosSemidef) (ht:A.trace=5) :
    A.det.re≤1 ∧ (A.det.re=1 ↔ A=1) := by
  let z:=h.isHermitian.eigenvalues
  have hz (i:Fin 5):0≤z i:=h.eigenvalues_nonneg i
  have hs:(∑ i,z i)=5:=by
    have he:=h.isHermitian.trace_eq_sum_eigenvalues
    rw [ht] at he
    change (5:ℂ)=∑ i,(z i:ℂ) at he
    rw [←Complex.ofReal_sum Finset.univ z] at he
    exact_mod_cast he.symm
  have hp:A.det.re=∏ i,z i:=by
    rw [h.isHermitian.det_eq_prod_eigenvalues]
    change (∏ i,(z i:ℂ)).re=∏ i,z i
    rw [←Complex.ofReal_prod Finset.univ z,Complex.ofReal_re]
  have ham : 0<(1/5:ℝ):=by norm_num
  have hsum:(∑ _i:Fin 5,(1/5:ℝ))=1:=by norm_num
  have hw:(∑ i:Fin 5,(1/5:ℝ)*z i)=1:=by rw [←Finset.mul_sum,hs];norm_num
  have hg:=Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _i:Fin 5=>(1/5:ℝ)) z
    (fun i _=>ham.le) hsum (fun i _=>hz i)
  rw [Real.finset_prod_rpow _ _ (fun i _=>hz i),hw] at hg
  have hn:0≤∏ i,z i:=Finset.prod_nonneg fun i _=>hz i
  have hle:(∏ i,z i)≤1:=by
    by_contra! hh
    have:=Real.one_lt_rpow hh ham
    linarith
  refine ⟨hp ▸ hle,?_⟩
  constructor
  · intro he
    have heq:(∏ i,z i)=1:=hp ▸ he
    have harr:(∏ i:Fin 5,z i^(1/5:ℝ))=(∑ i:Fin 5,(1/5:ℝ)*z i):=by
      rw [Real.finset_prod_rpow _ _ (fun i _=>hz i),heq,hw,Real.one_rpow]
    have heig:∀ i,z i=1:=by
      intro i
      have h0:=(Real.geom_mean_eq_arith_mean_weighted_iff' Finset.univ (fun _i:Fin 5=>(1/5:ℝ)) z
        (fun i _=>ham) hsum (fun i _=>hz i)).mp harr i (Finset.mem_univ i)
      rwa [hw] at h0
    rw [h.isHermitian.spectral_theorem]
    have hd:Matrix.diagonal (RCLike.ofReal ∘ z:Fin 5→ℂ)=1:=by
      ext i j
      simp [Matrix.diagonal,Matrix.one_apply,heig]
    rw [hd,map_one]
  · rintro rfl
    simp


/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
def cliqueChainD : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal fun i=>(cliqueChainInnovationVariance i:ℂ)

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
def cliqueChainScale : Matrix (Fin 5) (Fin 5) ℂ :=
  Matrix.diagonal fun i=>((Real.sqrt (cliqueChainInnovationVariance i))⁻¹:ℝ)

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_scale_hermitian : cliqueChainScaleᴴ=cliqueChainScale := by
  ext i j
  by_cases h:i=j
  · subst j
    simp [cliqueChainScale,Matrix.conjTranspose_apply]
  · simp [cliqueChainScale,Matrix.conjTranspose_apply,Matrix.diagonal_apply_ne,h,Ne.symm h]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_scaled_entry (i:Fin 5) :
    ((Real.sqrt (cliqueChainInnovationVariance i))⁻¹:ℝ)*cliqueChainInnovationVariance i*
      (Real.sqrt (cliqueChainInnovationVariance i))⁻¹=1 := by
  have hp:=clique_chain_variance_pos i
  have hh:=Real.sq_sqrt hp.le
  have hne:=ne_of_gt (Real.sqrt_pos.2 hp)
  field_simp
  nlinarith

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_scale_D : cliqueChainScale*cliqueChainD*cliqueChainScaleᴴ=1 := by
  rw [clique_chain_scale_hermitian]
  rw [cliqueChainScale,cliqueChainD,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    exact_mod_cast clique_chain_scaled_entry i
  · simp [Matrix.diagonal_apply_ne,h,Matrix.one_apply_ne]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_D_det : cliqueChainD.det=2/9 := by
  rw [cliqueChainD,Matrix.det_diagonal]
  norm_num [cliqueChainInnovationVariance,Fin.prod_univ_succ]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_scale_det_sq : cliqueChainScale.det * star cliqueChainScale.det = 9/2 := by
  have h:=congrArg Matrix.det clique_chain_scale_D
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,clique_chain_D_det,Matrix.det_one] at h
  calc
    _= ((cliqueChainScale.det*(2/9))*star cliqueChainScale.det)*(9/2) := by ring
    _=_:=by rw [h]; norm_num

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_scale_unit : IsUnit cliqueChainScale := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro h
  have hh:=clique_chain_scale_det_sq
  rw [h,zero_mul] at hh
  norm_num at hh

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
def cliqueChainNormalized (R:Matrix (Fin 5) (Fin 5) ℂ) :=
  cliqueChainScale*(cliqueChainInnovation*R*cliqueChainInnovationᴴ)*cliqueChainScaleᴴ

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_normalized_psd (R:Matrix (Fin 5) (Fin 5) ℂ) (h:cliqueChainValid R) :
    (cliqueChainNormalized R).PosSemidef :=
  (h.1.mul_mul_conjTranspose_same cliqueChainInnovation).mul_mul_conjTranspose_same cliqueChainScale

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_normalized_trace (R:Matrix (Fin 5) (Fin 5) ℂ) (h:cliqueChainValid R) :
    (cliqueChainNormalized R).trace=5 := by
  have hi (i:Fin 5):(cliqueChainNormalized R) i i=1:=by
    unfold cliqueChainNormalized
    rw [clique_chain_scale_hermitian,cliqueChainScale,Matrix.mul_diagonal,Matrix.diagonal_mul,
      clique_chain_innovation_diagonal R h]
    exact_mod_cast clique_chain_scaled_entry i
  simp [Matrix.trace,hi]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_normalized_det (R:Matrix (Fin 5) (Fin 5) ℂ) :
    (cliqueChainNormalized R).det=(9/2)*R.det := by
  simp only [cliqueChainNormalized,Matrix.det_mul, Matrix.det_conjTranspose,clique_chain_innovation_det,star_one,one_mul,mul_one]
  calc
    _=(cliqueChainScale.det*star cliqueChainScale.det)*R.det:=by ring
    _=_:=by rw [clique_chain_scale_det_sq]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_max_det_bound (R:Matrix (Fin 5) (Fin 5) ℂ) (h:cliqueChainValid R) :
    R.det.re≤2/9 ∧ (R.det.re=2/9 ↔ cliqueChainNormalized R=1) := by
  obtain ⟨hb,he⟩:=clique_chain_unit_trace_det_bound _ (clique_chain_normalized_psd R h)
    (clique_chain_normalized_trace R h)
  rw [clique_chain_normalized_det] at hb he
  have hr:((9/2:ℂ)*R.det).re=(9/2:ℝ)*R.det.re:=by
    rw [Complex.mul_re];norm_num
  rw [hr] at hb he
  exact ⟨by linarith,⟨fun hx=>he.mp (by rw [hx];norm_num),fun hx=>by linarith [he.mpr hx]⟩⟩

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
def cliqueChainOptimal : Matrix (Fin 5) (Fin 5) ℂ :=
  !![1,1/2,1/2,1/3,5/18;1/2,1,1/2,1/2,1/3;1/2,1/2,1,1/2,1/2;1/3,1/2,1/2,1,1/2;5/18,1/3,1/2,1/2,1]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_optimal_innovation :
    cliqueChainInnovation*cliqueChainOptimal*cliqueChainInnovationᴴ=cliqueChainD := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cliqueChainInnovation,cliqueChainOptimal,cliqueChainD,cliqueChainInnovationVariance,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.conjTranspose_apply,Fin.sum_univ_succ,
      Matrix.diagonal_apply,map_ofNat]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_optimal_normalized : cliqueChainNormalized cliqueChainOptimal=1 := by
  rw [cliqueChainNormalized,clique_chain_optimal_innovation,clique_chain_scale_D]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_innovation_unit : IsUnit cliqueChainInnovation :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [clique_chain_innovation_det];exact isUnit_one)

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_optimal_pd : cliqueChainOptimal.PosDef := by
  have hd:cliqueChainD.PosDef:=Matrix.PosDef.diagonal fun i=>Complex.pos_iff.mpr ⟨by simpa using clique_chain_variance_pos i,by simp⟩
  have hu: IsUnit cliqueChainInnovationᴴ := by
    simpa using clique_chain_innovation_unit.star
  have hv: IsUnit ((cliqueChainInnovationᴴ)⁻¹) := Matrix.isUnit_nonsing_inv_iff.mpr hu
  have hw:=hd.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hv)
  rw [←clique_chain_optimal_innovation,Matrix.conjTranspose_nonsing_inv,Matrix.conjTranspose_conjTranspose] at hw
  simp only [←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp clique_chain_innovation_unit),
    one_mul] at hw
  rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),Matrix.mul_one] at hw
  exact hw

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_optimal_valid : cliqueChainValid cliqueChainOptimal := by
  refine ⟨clique_chain_optimal_pd.posSemidef,?_,?_⟩
  · intro i
    fin_cases i <;> rfl
  · intro i j hij hj
    fin_cases i <;> fin_cases j <;> (first | contradiction | norm_num [cliqueChainOptimal])

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_optimal_det : cliqueChainOptimal.det=2/9 := by
  have h:=congrArg Matrix.det clique_chain_optimal_innovation
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose,clique_chain_innovation_det,star_one,one_mul,mul_one,
    clique_chain_D_det] at h
  exact h

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_normalized_injective : Function.Injective cliqueChainNormalized := by
  intro R S h
  have hSc: IsUnit cliqueChainScaleᴴ:= by simpa using clique_chain_scale_unit.star
  have hIc: IsUnit cliqueChainInnovationᴴ:= by simpa using clique_chain_innovation_unit.star
  unfold cliqueChainNormalized at h
  exact clique_chain_innovation_unit.mul_left_cancel (hIc.mul_right_cancel
    (clique_chain_scale_unit.mul_left_cancel (hSc.mul_right_cancel h)))

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_optimal_unique (R:Matrix (Fin 5) (Fin 5) ℂ) (h:cliqueChainValid R) :
    R.det.re≤2/9 ∧ (R.det.re=2/9 ↔ R=cliqueChainOptimal) := by
  obtain ⟨hb,he⟩:=clique_chain_max_det_bound R h
  refine ⟨hb,he.trans ?_⟩
  rw [←clique_chain_optimal_normalized]
  exact clique_chain_normalized_injective.eq_iff

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
def cliqueChainPrecision : Matrix (Fin 5) (Fin 5) ℂ :=
  !![3/2,-1/2,-1/2,0,0;-1/2,5/3,-1/3,-1/2,0;-1/2,-1/3,11/6,-1/3,-1/2;0,-1/2,-1/3,5/3,-1/2;0,0,-1/2,-1/2,3/2]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_actual_precision : cliqueChainOptimal⁻¹=cliqueChainPrecision := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cliqueChainPrecision,cliqueChainOptimal,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_precision_zeros (i j:Fin 5) (h:i.val < j.val) :
    cliqueChainOptimal⁻¹ i j=0 ↔ i.val+2 < j.val := by
  rw [clique_chain_actual_precision]
  fin_cases i <;> fin_cases j <;> (first | contradiction | norm_num [cliqueChainPrecision])


/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
def cliqueChainLocalBlock : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,1/2,1/2;1/2,1,1/2;1/2,1/2,1]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
def cliqueChainSeparatorBlock : Matrix (Fin 2) (Fin 2) ℂ := !![1,1/2;1/2,1]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_local_det : cliqueChainLocalBlock.det=1/2 := by
  rw [Matrix.det_fin_three]
  change (1:ℂ)*1*1-1*(1/2)*(1/2)-(1/2)*(1/2)*1+(1/2)*(1/2)*(1/2)+(1/2)*(1/2)*(1/2)-(1/2)*1*(1/2)=1/2
  norm_num

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_separator_det : cliqueChainSeparatorBlock.det=3/4 := by
  rw [Matrix.det_fin_two]
  norm_num [cliqueChainSeparatorBlock]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_local_charpoly :
    cliqueChainLocalBlock.charpoly=(Polynomial.X-Polynomial.C 2)*(Polynomial.X-Polynomial.C (1/2))^2 := by
  rw [Matrix.charpoly,Matrix.det_fin_three]
  simp [cliqueChainLocalBlock]
  let y:=Polynomial.C ((2:ℂ)⁻¹)
  have hy:(2:Polynomial ℂ)*y=1:=by
    dsimp [y]
    rw [←map_ofNat Polynomial.C 2,←map_mul]
    norm_num
  change (Polynomial.X-1)*(Polynomial.X-1)*(Polynomial.X-1) -(Polynomial.X-1)*y*y-y*y*(Polynomial.X-1)+ -(y*y*y)+ -(y*y*y)-y*(Polynomial.X-1)*y=(Polynomial.X-2)*(Polynomial.X-y)^2
  linear_combination (Polynomial.X^2+Polynomial.X*(-2*y-3)+(-y^2+2*y+1))*hy

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
def cliqueChainLocalIndex (k i:Fin 3) : Fin 5 := ⟨k.val+i.val,by omega⟩
/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
def cliqueChainSeparatorIndex (k i:Fin 2) : Fin 5 := ⟨k.val+i.val+1,by omega⟩

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_local_block_exact (R:Matrix (Fin 5) (Fin 5) ℂ) (h:cliqueChainValid R) (k:Fin 3) :
    R.submatrix (cliqueChainLocalIndex k) (cliqueChainLocalIndex k)=cliqueChainLocalBlock := by
  obtain ⟨hP,hD,hU⟩:=h
  have hL (i j:Fin 5) (hij:j.val < i.val) (hb:i.val ≤ j.val+2): R i j=1/2:=by
    have he:=congrArg (fun M:Matrix (Fin 5) (Fin 5) ℂ=>M i j) hP.isHermitian.eq
    simp only [Matrix.conjTranspose_apply] at he
    rw [hU j i hij hb] at he
    simpa using he.symm
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.submatrix_apply,cliqueChainLocalIndex,cliqueChainLocalBlock,hD,hU,hL]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_separator_block_exact (R:Matrix (Fin 5) (Fin 5) ℂ) (h:cliqueChainValid R) (k:Fin 2) :
    R.submatrix (cliqueChainSeparatorIndex k) (cliqueChainSeparatorIndex k)=cliqueChainSeparatorBlock := by
  obtain ⟨hP,hD,hU⟩:=h
  have hL (i j:Fin 5) (hij:j.val < i.val) (hb:i.val ≤ j.val+2): R i j=1/2:=by
    have he:=congrArg (fun M:Matrix (Fin 5) (Fin 5) ℂ=>M i j) hP.isHermitian.eq
    simp only [Matrix.conjTranspose_apply] at he
    rw [hU j i hij hb] at he
    simpa using he.symm
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.submatrix_apply,cliqueChainSeparatorIndex,cliqueChainSeparatorBlock,hD,hU,hL]

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_source_ex05 :
    cliqueChainValid cliqueChainOptimal ∧ cliqueChainOptimal.det=2/9 ∧
      (∀ R:Matrix (Fin 5) (Fin 5) ℂ,cliqueChainValid R →
        R.det.re≤cliqueChainOptimal.det.re ∧ (R.det=cliqueChainOptimal.det → R=cliqueChainOptimal)) ∧
      cliqueChainOptimal⁻¹ 0 3=0 ∧ cliqueChainOptimal⁻¹ 0 4=0 ∧ cliqueChainOptimal⁻¹ 1 4=0 := by
  refine ⟨clique_chain_optimal_valid,clique_chain_optimal_det,?_,?_,?_,?_⟩
  · intro R hR
    rw [clique_chain_optimal_det]
    obtain ⟨hb,he⟩:=clique_chain_optimal_unique R hR
    refine ⟨by simpa using hb,fun h=>he.mp ?_⟩
    rw [h]
    norm_num
  all_goals rw [clique_chain_actual_precision];rfl


/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_covered_pairs (i j:Fin 5) :
    (∃ k:Fin 3,i∈threeCliqueVertices k ∧ j∈threeCliqueVertices k) ↔
      i.val ≤ j.val+2 ∧ j.val ≤ i.val+2 := by
  fin_cases i <;> fin_cases j <;> decide

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_constraints_exact (R:Matrix (Fin 5) (Fin 5) ℂ) :
    cliqueChainValid R ↔ R.PosSemidef ∧ ∀ k:Fin 3,
      R.submatrix (cliqueChainLocalIndex k) (cliqueChainLocalIndex k)=cliqueChainLocalBlock := by
  refine ⟨fun h=>⟨h.1,clique_chain_local_block_exact R h⟩,?_⟩
  rintro ⟨hP,hB⟩
  have hb (k a b:Fin 3):R (cliqueChainLocalIndex k a) (cliqueChainLocalIndex k b)=cliqueChainLocalBlock a b:=
    congrArg (fun M:Matrix (Fin 3) (Fin 3) ℂ=>M a b) (hB k)
  have hh (k a b:Fin 3) : R (cliqueChainLocalIndex k a) (cliqueChainLocalIndex k b)=
    if a=b then 1 else 1/2:=by
    rw [hb]
    fin_cases a <;> fin_cases b <;> norm_num [cliqueChainLocalBlock]
  refine ⟨hP,?_,?_⟩
  · intro i
    fin_cases i
    · exact hh 0 0 0
    · exact hh 0 1 1
    · exact hh 0 2 2
    · exact hh 1 2 2
    · exact hh 2 2 2
  · intro i j hij hj
    fin_cases i <;> fin_cases j <;> first | contradiction | exact hh 0 0 1 | exact hh 0 0 2 | exact hh 0 1 2 | exact hh 1 1 2 | exact hh 1 0 2 | exact hh 2 1 2 | exact hh 2 0 2

/-- Math Workspace anchor: h-3e9997761d16138b。实际三团块链PSD补全、最大行列式与精确逆矩阵零模式。 -/
theorem clique_chain_actual_determinant_ratio :
    cliqueChainOptimal.det=cliqueChainLocalBlock.det^3/cliqueChainSeparatorBlock.det^2 := by
  rw [clique_chain_optimal_det,clique_chain_local_det,clique_chain_separator_det]
  norm_num

end MathLibrary.OpticalCoherence
