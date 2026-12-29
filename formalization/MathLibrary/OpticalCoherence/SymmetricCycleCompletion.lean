import MathLibrary.OpticalCoherence.PSDTraceDeterminant
import MathLibrary.OpticalCoherence.FourCyclePhaseExamples

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Local classical equality, matching the generic matrix determinant. -/
local instance (priority := high) symmetricCycleFin4DecEq : DecidableEq (Fin 4) := Classical.decEq _

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
def symmetricCycle (η h:ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fourCycleMatrix (η:ℂ) (η:ℂ) (η:ℂ) (η:ℂ) (h:ℂ) (h:ℂ)

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
def symmetricCycleU : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1/2,1/2,1/2,1/2;1/2,1/2,-1/2,-1/2;1/2,-1/2,1/2,-1/2;1/2,-1/2,-1/2,1/2]

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
def symmetricCycleEigen (η h:ℝ) : Fin 4→ℝ := ![1+2*η+h,1-h,1-2*η+h,1-h]

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_U_unit : symmetricCycleUᴴ*symmetricCycleU=1 ∧ symmetricCycleU*symmetricCycleUᴴ=1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [symmetricCycleU,Matrix.mul_apply,Fin.sum_univ_four,Matrix.conjTranspose_apply,Matrix.one_apply,
      Matrix.cons_val_two,Matrix.cons_val_three,map_div₀,map_ofNat]

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_U_invertible : IsUnit symmetricCycleU := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro h
  have hh:=congrArg Matrix.det symmetric_cycle_U_unit.2
  rw [Matrix.det_mul,h,zero_mul,Matrix.det_one] at hh
  norm_num at hh

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_factorization (η h:ℝ) : symmetricCycle η h=
    symmetricCycleU*Matrix.diagonal (fun i=>(symmetricCycleEigen η h i:ℂ))*symmetricCycleUᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [symmetricCycle,fourCycleMatrix,symmetricCycleU,symmetricCycleEigen,Matrix.mul_apply,Fin.sum_univ_four,
      Matrix.conjTranspose_apply,Matrix.vecMul_diagonal,Matrix.cons_val_two,Matrix.cons_val_three,map_div₀,map_ofNat] <;>
    ring

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_spectrum (η h:ℝ) :
    symmetricCycleUᴴ*symmetricCycle η h*symmetricCycleU =
      Matrix.diagonal (fun i=>(symmetricCycleEigen η h i:ℂ)) := by
  rw [symmetric_cycle_factorization]
  calc
    _=(symmetricCycleUᴴ*symmetricCycleU)*Matrix.diagonal (fun i=>(symmetricCycleEigen η h i:ℂ))*
        (symmetricCycleUᴴ*symmetricCycleU):=by noncomm_ring
    _=_:=by rw [symmetric_cycle_U_unit.1,one_mul,mul_one]

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_posdef (η h:ℝ) (hpos:∀ i,0<symmetricCycleEigen η h i) : (symmetricCycle η h).PosDef := by
  have hdiag:(Matrix.diagonal (fun i=>(symmetricCycleEigen η h i:ℂ))).PosDef := by
    apply Matrix.PosDef.diagonal
    intro i
    simpa [Complex.pos_iff] using hpos i
  rw [symmetric_cycle_factorization,←Matrix.star_eq_conjTranspose]
  exact symmetric_cycle_U_invertible.posDef_star_right_conjugate_iff.mpr hdiag

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_posdef_iff (η h:ℝ) (hη:0≤η) :
    (symmetricCycle η h).PosDef ↔ 2*η-1<h ∧ h<1 := by
  rw [symmetric_cycle_factorization,←Matrix.star_eq_conjTranspose,
    symmetric_cycle_U_invertible.posDef_star_right_conjugate_iff,Matrix.posDef_diagonal_iff]
  have he : (∀ i, (0:ℂ)<(symmetricCycleEigen η h i:ℂ)) ↔ ∀ i, 0<symmetricCycleEigen η h i:=by simp [Complex.pos_iff]
  rw [he]
  constructor
  · intro hp
    have hl:=hp (2:Fin 4)
    have hr:=hp (1:Fin 4)
    simp [symmetricCycleEigen,Matrix.cons_val_two] at hl hr
    constructor <;> linarith
  · rintro ⟨hl,hr⟩ i
    fin_cases i <;> simp [symmetricCycleEigen,Matrix.cons_val_two,Matrix.cons_val_three] <;> linarith

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_det (η h:ℝ) :
    (symmetricCycle η h).det = (((1-h)^2*((1+h)^2-4*η^2):ℝ):ℂ) := by
  have hU:symmetricCycleU.det*symmetricCycleUᴴ.det=1:=by
    rw [←Matrix.det_mul,symmetric_cycle_U_unit.2,Matrix.det_one]
  rw [symmetric_cycle_factorization,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal]
  calc
    _=symmetricCycleU.det*symmetricCycleUᴴ.det*(∏ i,(symmetricCycleEigen η h i:ℂ)):=by ring
    _=_:=by
      rw [hU,one_mul]
      simp [symmetricCycleEigen,Fin.prod_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]
      ring

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
def symmetricCycleH (η:ℝ) : ℝ := (Real.sqrt (1+8*η^2)-1)/2

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_h_properties (η:ℝ) (hη0:0≤η) (hη1:η<1) :
    let h:=symmetricCycleH η
    0≤h ∧ h<1 ∧ h*(1+h)=2*η^2 ∧ 2*η-1<h := by
  dsimp only
  let s:=Real.sqrt (1+8*η^2)
  have hs0:0≤s:=Real.sqrt_nonneg _
  have hs2:s^2=1+8*η^2:=Real.sq_sqrt (by positivity)
  have hs1:1≤s:=by
    by_contra hh
    have ht:s^2<1^2:=(sq_lt_sq₀ hs0 (by norm_num)).mpr (lt_of_not_ge hh)
    nlinarith [sq_nonneg η]
  have hs3:s<3:=by
    have hη2:η^2<1^2:=(sq_lt_sq₀ hη0 (by norm_num)).mpr hη1
    apply (sq_lt_sq₀ hs0 (by norm_num)).mp
    nlinarith
  let h:=symmetricCycleH η
  have hh0:0≤h:=by unfold h symmetricCycleH;change 0≤(s-1)/2;linarith
  have hh1:h<1:=by unfold h symmetricCycleH;change (s-1)/2<1;linarith
  have hrel:h*(1+h)=2*η^2:=by unfold h symmetricCycleH;change (s-1)/2*(1+(s-1)/2)=2*η^2;nlinarith
  have hp:0<(1+h)*(1-h):=mul_pos (by linarith) (by linarith)
  have hh2:2*η<1+h:=by
    apply (sq_lt_sq₀ (by positivity) (by linarith : 0≤1+h)).mp
    nlinarith [hrel,hp]
  exact ⟨hh0,hh1,hrel,by linarith⟩

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_optimal_eigen_pos (η:ℝ) (hη0:0≤η) (hη1:η<1) :
    ∀ i,0<symmetricCycleEigen η (symmetricCycleH η) i := by
  obtain ⟨h0,h1,_,h2⟩:=symmetric_cycle_h_properties η hη0 hη1
  intro i
  fin_cases i <;> simp [symmetricCycleEigen,Matrix.cons_val_two,Matrix.cons_val_three] <;> linarith

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_inverse (η h:ℝ) (hpos:∀ i,0<symmetricCycleEigen η h i) :
    (symmetricCycle η h)⁻¹=
      symmetricCycleU*Matrix.diagonal (fun i=>(((symmetricCycleEigen η h i)⁻¹:ℝ):ℂ))*symmetricCycleUᴴ := by
  let D:=Matrix.diagonal (fun i=>(symmetricCycleEigen η h i:ℂ))
  let E:=Matrix.diagonal (fun i=>(((symmetricCycleEigen η h i)⁻¹:ℝ):ℂ))
  have hDE:D*E=1 := by
    unfold D E
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij:i=j
    · subst j
      simp [show symmetricCycleEigen η h i≠0 from (hpos i).ne']
    · simp [hij]
  apply Matrix.inv_eq_right_inv
  rw [symmetric_cycle_factorization]
  change (symmetricCycleU*D*symmetricCycleUᴴ)*(symmetricCycleU*E*symmetricCycleUᴴ)=1
  calc
    _=symmetricCycleU*(D*(symmetricCycleUᴴ*symmetricCycleU)*E)*symmetricCycleUᴴ:=by noncomm_ring
    _=_:=by rw [symmetric_cycle_U_unit.1,mul_one,hDE,mul_one,symmetric_cycle_U_unit.2]

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_reciprocal_identity (η h:ℝ) (hrel:h*(1+h)=2*η^2)
    (hpos:∀ i,0<symmetricCycleEigen η h i) :
    (1+2*η+h)⁻¹ + (1-2*η+h)⁻¹ - 2*(1-h)⁻¹=0 := by
  have h0:(1+2*η+h)≠0:=ne_of_gt (hpos 0)
  have h1:(1-h)≠0:=ne_of_gt (hpos 1)
  have h2:(1-2*η+h)≠0:=ne_of_gt (hpos 2)
  field_simp
  nlinarith [hrel]

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_inverse_cross_zero (η h:ℝ) (hrel:h*(1+h)=2*η^2)
    (hpos:∀ i,0<symmetricCycleEigen η h i) :
    (symmetricCycle η h)⁻¹ 0 2=0 ∧ (symmetricCycle η h)⁻¹ 2 0=0 ∧
      (symmetricCycle η h)⁻¹ 1 3=0 ∧ (symmetricCycle η h)⁻¹ 3 1=0 := by
  have hh:=symmetric_cycle_reciprocal_identity η h hrel hpos
  have hc:=congrArg (fun r:ℝ=>(r:ℂ)) hh
  push_cast at hc
  rw [symmetric_cycle_inverse η h hpos]
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [symmetricCycleU,symmetricCycleEigen,Matrix.mul_apply,Fin.sum_univ_four,Matrix.vecMul_diagonal,
      Matrix.conjTranspose_apply,Matrix.cons_val_two,Matrix.cons_val_three,map_div₀,map_ofNat] <;>
    linear_combination hc/4

/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_trace_matching (η h:ℝ) (hrel:h*(1+h)=2*η^2)
    (hpos:∀ i,0<symmetricCycleEigen η h i) (x y:ℂ) :
    ((symmetricCycle η h)⁻¹*fourCycleMatrix (η:ℂ) (η:ℂ) (η:ℂ) (η:ℂ) x y).trace=4 := by
  let Q:=symmetricCycle η h
  have hz:=symmetric_cycle_inverse_cross_zero η h hrel hpos
  have he_aux (M:Matrix (Fin 4) (Fin 4) ℂ) (hm:M 0 2=0 ∧ M 2 0=0 ∧ M 1 3=0 ∧ M 3 1=0) :
      (M*fourCycleMatrix (η:ℂ) (η:ℂ) (η:ℂ) (η:ℂ) x y).trace=(M*symmetricCycle η h).trace := by
    simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_four,fourCycleMatrix,
      hm.1,hm.2.1,hm.2.2.1,hm.2.2.2,symmetricCycle,Matrix.cons_val_two,Matrix.cons_val_three]
  have he:(Q⁻¹*fourCycleMatrix (η:ℂ) (η:ℂ) (η:ℂ) (η:ℂ) x y).trace=(Q⁻¹*Q).trace := he_aux Q⁻¹ hz
  have hQ:=symmetric_cycle_posdef η h hpos
  have hQunit:IsUnit Q.det:=(Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  change (Q⁻¹*fourCycleMatrix (η:ℂ) (η:ℂ) (η:ℂ) (η:ℂ) x y).trace=4
  rw [he,Matrix.nonsing_inv_mul Q hQunit,Matrix.trace_one,Fintype.card_fin]
  norm_num

set_option maxHeartbeats 500000 in
/-- Math Workspace anchor: h-14a8acf834ef4459。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_maximum (η:ℝ) (hη0:0≤η) (hη1:η<1) :
    let h:=symmetricCycleH η
    let Q:=symmetricCycle η h
    Q.PosDef ∧ Q.det=(((1-h)^2*((1+h)^2-4*η^2):ℝ):ℂ) ∧
      ∀ x y:ℂ,(fourCycleMatrix (η:ℂ) (η:ℂ) (η:ℂ) (η:ℂ) x y).PosSemidef →
        (fourCycleMatrix (η:ℂ) (η:ℂ) (η:ℂ) (η:ℂ) x y).det.re≤Q.det.re ∧
        ((fourCycleMatrix (η:ℂ) (η:ℂ) (η:ℂ) (η:ℂ) x y).det.re=Q.det.re ↔
          x=(h:ℂ) ∧ y=(h:ℂ)) := by
  dsimp only
  let h:=symmetricCycleH η
  let Q:=symmetricCycle η h
  obtain ⟨_,_,hrel,_⟩:=symmetric_cycle_h_properties η hη0 hη1
  have hpos:=symmetric_cycle_optimal_eigen_pos η hη0 hη1
  have hQ:=symmetric_cycle_posdef η h hpos
  refine ⟨hQ,symmetric_cycle_det η h,?_⟩
  intro x y hT
  let T:=fourCycleMatrix (η:ℂ) (η:ℂ) (η:ℂ) (η:ℂ) x y
  have ht:(Q⁻¹*T).trace=(Fintype.card (Fin 4):ℂ):=by
    rw [Fintype.card_fin]
    exact symmetric_cycle_trace_matching η h hrel hpos x y
  have hm:=matrix_det_trace_bound Q T hQ hT ht
  refine ⟨hm.1,?_⟩
  change T.det.re=Q.det.re↔x=(h:ℂ) ∧ y=(h:ℂ)
  rw [hm.2]
  constructor
  · intro he
    exact ⟨congrFun (congrFun he (0:Fin 4)) (2:Fin 4), congrFun (congrFun he (1:Fin 4)) (3:Fin 4)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- Math Workspace anchor: h-10c37f5eec816b1c。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_h_half : symmetricCycleH (1/2)=(Real.sqrt 3-1)/2 := by
  unfold symmetricCycleH
  congr 2
  norm_num

/-- Math Workspace anchor: h-10c37f5eec816b1c。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_half_det :
    (symmetricCycle (1/2) (symmetricCycleH (1/2))).det =
      ((3*Real.sqrt 3/2-9/4:ℝ):ℂ) := by
  rw [symmetric_cycle_det,symmetric_cycle_h_half]
  have hs: (Real.sqrt 3)^2=3:=Real.sq_sqrt (by norm_num)
  have h1:(1-(Real.sqrt 3-1)/2)^2=3-(3/2)*Real.sqrt 3:=by nlinarith
  have h2:(1+(Real.sqrt 3-1)/2)^2-4*(1/2:ℝ)^2=Real.sqrt 3/2:=by nlinarith
  rw [h1,h2]
  congr 1
  nlinarith

/-- Math Workspace anchor: h-10c37f5eec816b1c。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_path_half_pd : (symmetricCycle (1/2) (1/4)).PosDef :=
  (symmetric_cycle_posdef_iff _ _ (by norm_num)).mpr (by norm_num)

/-- Math Workspace anchor: h-10c37f5eec816b1c。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_path_half_det : (symmetricCycle (1/2) (1/4)).det=81/256 := by
  rw [symmetric_cycle_det]
  norm_num

/-- Math Workspace anchor: h-10c37f5eec816b1c。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_half_not_path : symmetricCycleH (1/2)≠1/4 := by
  rw [symmetric_cycle_h_half]
  intro h
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

set_option maxHeartbeats 500000 in
/-- Math Workspace anchor: h-10c37f5eec816b1c。实际有限复 Hermitian 谱、迹及全局最大行列式。 -/
theorem symmetric_cycle_source_ex05 :
    let h:=symmetricCycleH (1/2)
    let R:=symmetricCycle (1/2) h
    let T:=symmetricCycle (1/2) (1/4)
    h=(Real.sqrt 3-1)/2 ∧ R.PosDef ∧ R.det=((3*Real.sqrt 3/2-9/4:ℝ):ℂ) ∧
    T.PosDef ∧ T.det=81/256 ∧ T.det.re<R.det.re ∧
    ∀ x y:ℂ,(fourCycleMatrix (1/2) (1/2) (1/2) (1/2) x y).PosSemidef→
      (fourCycleMatrix (1/2) (1/2) (1/2) (1/2) x y).det.re≤R.det.re ∧
      ((fourCycleMatrix (1/2) (1/2) (1/2) (1/2) x y).det.re=R.det.re↔x=(h:ℂ) ∧ y=(h:ℂ)) := by
  dsimp only
  have hm:=symmetric_cycle_maximum (1/2) (by norm_num) (by norm_num)
  dsimp only at hm
  have hpath:(fourCycleMatrix (1/2) (1/2) (1/2) (1/2) (1/4) (1/4)).PosDef := by
    simpa [symmetricCycle] using symmetric_cycle_path_half_pd
  have hh: ∀ x y:ℂ,(fourCycleMatrix (1/2) (1/2) (1/2) (1/2) x y).PosSemidef →
      (fourCycleMatrix (1/2) (1/2) (1/2) (1/2) x y).det.re≤(symmetricCycle (1/2) (symmetricCycleH (1/2))).det.re ∧
      ((fourCycleMatrix (1/2) (1/2) (1/2) (1/2) x y).det.re=(symmetricCycle (1/2) (symmetricCycleH (1/2))).det.re ↔
        x=(symmetricCycleH (1/2):ℂ) ∧ y=(symmetricCycleH (1/2):ℂ)) := by
    norm_num at hm
    exact hm.2.2
  have hmax:=hh (1/4) (1/4) hpath.posSemidef
  refine ⟨symmetric_cycle_h_half,hm.1,symmetric_cycle_half_det,symmetric_cycle_path_half_pd,symmetric_cycle_path_half_det,?_,hh⟩
  have hlt : (fourCycleMatrix (1/2) (1/2) (1/2) (1/2) (1/4) (1/4)).det.re <
      (symmetricCycle (1/2) (symmetricCycleH (1/2))).det.re := by
    apply lt_of_le_of_ne hmax.1
    intro he
    have h2: (1/4:ℂ)=(symmetricCycleH (1/2):ℂ):=(hmax.2.mp he).1
    have heReal:symmetricCycleH (1/2)=1/4:=by
      have hh:=congrArg Complex.re h2.symm
      norm_num [Complex.div_re] at hh
      exact hh
    exact symmetric_cycle_half_not_path heReal
  simpa [symmetricCycle] using hlt

end MathLibrary.OpticalCoherence
