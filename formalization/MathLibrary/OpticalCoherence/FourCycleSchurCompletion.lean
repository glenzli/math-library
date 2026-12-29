import MathLibrary.OpticalCoherence.FourCyclePhaseExamples

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Local classical equality, matching the generic matrix determinant. -/
local instance (priority := high) fourCycleFin2DecEq : DecidableEq (Fin 2) := Classical.decEq _
/-- Local classical equality, matching the generic matrix determinant. -/
local instance (priority := high) fourCycleFin1DecEq : DecidableEq (Fin 1) := Classical.decEq _

/-- Math Workspace anchor: h-47d62668a9955458。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem four_cycle_radius_strict_edges (a b:ℂ) (ha:‖a‖≤1) (hb:‖b‖≤1) (hp:0<fourCycleRadius a b) :
    ‖a‖<1 ∧ ‖b‖<1 := by
  constructor
  · by_contra h
    have he:‖a‖=1:=le_antisymm ha (le_of_not_gt h)
    rw [fourCycleRadius,he] at hp
    norm_num at hp
  · by_contra h
    have he:‖b‖=1:=le_antisymm hb (le_of_not_gt h)
    rw [fourCycleRadius,he] at hp
    norm_num at hp

/-- Math Workspace anchor: h-47d62668a9955458。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem four_cycle_strict_disk_local_pd (a b c d x:ℂ) (ha:‖a‖≤1) (hb:‖b‖≤1) (hc:‖c‖≤1) (hd:‖d‖≤1)
    (h1:‖x-a*b‖<fourCycleRadius a b) (h2:‖x-conj (c*d)‖<fourCycleRadius c d) :
    (Matrix.fromBlocks (fourCycleA x) (fourCycleB a b) (fourCycleB a b)ᴴ fourCycleD).PosDef ∧
    (Matrix.fromBlocks (fourCycleA x) (fourCycleC c d) (fourCycleC c d)ᴴ fourCycleD).PosDef := by
  have hstrict:=four_cycle_radius_strict_edges a b ha hb (lt_of_le_of_lt (norm_nonneg _) h1)
  have hstrict':=four_cycle_radius_strict_edges c d hc hd (lt_of_le_of_lt (norm_nonneg _) h2)
  have htri1:=(triangle_posdef_disk a b x hstrict.1 hstrict.2).mpr h1
  have htri2:=(triangle_posdef_disk (conj d) (conj c) x (by simpa using hstrict'.2) (by simpa using hstrict'.1)).mpr (by
    simpa [fourCycleRadius,map_mul,mul_comm (conj d) (conj c),mul_comm (1-‖d‖^2) (1-‖c‖^2)] using h2)
  have hp:=positive_definite_principal _ htri1 fourCycleTriIndex fourCycleTriIndex.injective
  have hq:=positive_definite_principal _ htri2 fourCycleTriIndex fourCycleTriIndex.injective
  rw [four_cycle_left_reindex] at hp
  rw [four_cycle_right_reindex] at hq
  exact ⟨hp,hq⟩

/-- Math Workspace anchor: h-47d62668a9955458。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
def fourCycleCenterY (a b c d x:ℂ):ℂ := schurCenter (fourCycleA x) (fourCycleB a b) (fourCycleC c d) 0 0

/-- Math Workspace anchor: h-47d62668a9955458。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem four_cycle_det_reindex (a b c d x y:ℂ) :
    (fourCycleMatrix a b c d x y).det=
      (threeBlockMatrix (fourCycleA x) (fourCycleB a b) (fourCycleC c d) fourCycleD fourCycleD (!![y])).det := by
  rw [←Matrix.det_submatrix_equiv_self fourCycleIndex (fourCycleMatrix a b c d x y),four_cycle_block_reindex]

/-- Math Workspace anchor: h-47d62668a9955458。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem four_cycle_one_by_one (M:Matrix (Fin 1) (Fin 1) ℂ) : M=!![M 0 0] := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

/-- Math Workspace anchor: h-47d62668a9955458。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem four_cycle_scalar_det (M:Matrix (Fin 1) (Fin 1) ℂ) : M.det=M 0 0 :=
  (congrArg Matrix.det (four_cycle_one_by_one M)).trans (det_fin_one_classical _)

set_option maxHeartbeats 750000 in
/-- Math Workspace anchor: h-47d62668a9955458。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem four_cycle_fixed_x_optimal (a b c d x:ℂ) (ha:‖a‖≤1) (hb:‖b‖≤1) (hc:‖c‖≤1) (hd:‖d‖≤1)
    (h1:‖x-a*b‖<fourCycleRadius a b) (h2:‖x-conj (c*d)‖<fourCycleRadius c d) :
    let A:=fourCycleA x
    let B:=fourCycleB a b
    let C:=fourCycleC c d
    let y:=fourCycleCenterY a b c d x
    let R:=fourCycleMatrix a b c d x y
    R.PosDef ∧ R.det=A.det*(1-(Bᴴ*A⁻¹*B) 0 0)*(1-(Cᴴ*A⁻¹*C) 0 0) ∧
    ∀ y':ℂ,(fourCycleMatrix a b c d x y').PosSemidef→
      (fourCycleMatrix a b c d x y').det.re≤R.det.re ∧
      ((fourCycleMatrix a b c d x y').det.re=R.det.re ↔ y'=y) := by
  dsimp only
  let A:=fourCycleA x
  let B:=fourCycleB a b
  let C:=fourCycleC c d
  let F':=schurCenter A B C
  let y:=F' 0 0
  have hloc:=four_cycle_strict_disk_local_pd a b c d x ha hb hc hd h1 h2
  have hA:=schur_positive_principal _ _ _ hloc.1
  have hP:=schur_residual_positive _ _ _ hloc.1
  have hF : F'=!![y] := four_cycle_one_by_one F'
  have hR: (fourCycleMatrix a b c d x y).PosDef := by
    apply (four_cycle_pd_reindex _ fourCycleIndex).mp
    rw [four_cycle_block_reindex,←hF]
    exact schur_center_posdef _ _ _ _ _ hloc.1 hloc.2
  refine ⟨hR,?_,?_⟩
  · change (fourCycleMatrix a b c d x y).det = A.det*(1-(Bᴴ*A⁻¹*B) 0 0)*(1-(Cᴴ*A⁻¹*C) 0 0)
    rw [four_cycle_det_reindex,←hF,schur_three_det _ _ _ _ _ _ hA hP,second_schur_center_residual,
      four_cycle_scalar_det,four_cycle_scalar_det]
    rfl
  · intro y' hy'
    have hy:(threeBlockMatrix A B C fourCycleD fourCycleD (!![y'])).PosSemidef := by
      rw [←four_cycle_block_reindex]
      exact hy'.submatrix _
    have hm:=schur_maximum_det A B C fourCycleD fourCycleD hloc.1 hloc.2 (!![y']) hy
    change schurCenter A B C=!![y] at hF
    rw [hF] at hm
    unfold A B C at hm
    rw [←four_cycle_det_reindex a b c d x y',←four_cycle_det_reindex a b c d x y] at hm
    refine ⟨hm.1,?_⟩
    change ((fourCycleMatrix a b c d x y').det.re=(fourCycleMatrix a b c d x y).det.re ↔ y'=y)
    rw [hm.2]
    constructor
    · intro he
      exact congrFun (congrFun he (0:Fin 1)) (0:Fin 1)
    · intro he
      change y'=y at he
      rw [he]

/-- Math Workspace anchor: h-60c6a8fdcd4f7127。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem four_cycle_ex02_disks :
    let a:ℂ:=1/2
    let b:ℂ:=1/2
    let c:ℂ:=-1/2
    let d:ℂ:=-1/2
    a*b=1/4 ∧ conj (c*d)=1/4 ∧ fourCycleRadius a b=3/4 ∧ fourCycleRadius c d=3/4 ∧
      ‖0-a*b‖<fourCycleRadius a b ∧ ‖0-conj (c*d)‖<fourCycleRadius c d := by
  dsimp only
  have hn:‖(1/2:ℂ)‖=1/2:=by norm_num [norm_div]
  have hn':‖(-1/2:ℂ)‖=1/2:=by norm_num [norm_div]
  have hab:(1/2:ℂ)*(1/2)=1/4:=by norm_num
  have hcd:conj ((-1/2:ℂ)*(-1/2))=1/4:=by norm_num [map_mul,map_div₀,map_ofNat]
  have hr:fourCycleRadius (1/2) (1/2)=3/4:=by
    rw [cycle_equal_radius _ _ (1/2) (by norm_num) (by norm_num) hn hn];norm_num
  have hs:fourCycleRadius (-1/2) (-1/2)=3/4:=by
    rw [cycle_equal_radius _ _ (1/2) (by norm_num) (by norm_num) hn' hn'];norm_num
  refine ⟨hab,hcd,hr,hs,?_,?_⟩
  · rw [hab,hr];norm_num [norm_div]
  · rw [hcd,hs];norm_num [norm_div]

/-- Math Workspace anchor: h-60c6a8fdcd4f7127。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem four_cycle_A_zero : fourCycleA 0=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [fourCycleA,Matrix.one_apply]

/-- Math Workspace anchor: h-60c6a8fdcd4f7127。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem four_cycle_ex02_columns :
    fourCycleB (1/2) (1/2)=!![1/2;1/2] ∧ fourCycleC (-1/2) (-1/2)=!![-1/2;-1/2] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [fourCycleB,fourCycleC,map_div₀,map_ofNat]

/-- Math Workspace anchor: h-60c6a8fdcd4f7127。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem four_cycle_ex02_center_residuals :
    let A:=fourCycleA 0
    let B:=fourCycleB (1/2) (1/2)
    let C:=fourCycleC (-1/2) (-1/2)
    fourCycleCenterY (1/2) (1/2) (-1/2) (-1/2) 0 = -1/2 ∧
    1-(Bᴴ*A⁻¹*B) 0 0=1/2 ∧ 1-(Cᴴ*A⁻¹*C) 0 0=1/2 := by
  dsimp only
  unfold fourCycleCenterY schurCenter
  rw [four_cycle_A_zero,inv_one,Matrix.mul_one,
    four_cycle_ex02_columns.1,four_cycle_ex02_columns.2]
  norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,map_div₀,map_ofNat]

set_option maxHeartbeats 500000 in
/-- Math Workspace anchor: h-60c6a8fdcd4f7127。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem four_cycle_source_ex02 :
    let R:=fourCycleMatrix (1/2) (1/2) (-1/2) (-1/2) 0 (-1/2)
    R.PosDef ∧ R.det=1/4 ∧
    ∀ y':ℂ,(fourCycleMatrix (1/2) (1/2) (-1/2) (-1/2) 0 y').PosSemidef →
      (fourCycleMatrix (1/2) (1/2) (-1/2) (-1/2) 0 y').det.re≤R.det.re ∧
      ((fourCycleMatrix (1/2) (1/2) (-1/2) (-1/2) 0 y').det.re=R.det.re ↔ y'= -1/2) := by
  dsimp only
  have h:=four_cycle_fixed_x_optimal (1/2) (1/2) (-1/2) (-1/2) 0
    (by norm_num [norm_div]) (by norm_num [norm_div]) (by norm_num [norm_div]) (by norm_num [norm_div])
    four_cycle_ex02_disks.2.2.2.2.1 four_cycle_ex02_disks.2.2.2.2.2
  dsimp only at h
  rw [four_cycle_ex02_center_residuals.1,four_cycle_ex02_center_residuals.2.1,four_cycle_ex02_center_residuals.2.2,
    four_cycle_A_zero,Matrix.det_one] at h
  norm_num at h ⊢
  exact h

end MathLibrary.OpticalCoherence
