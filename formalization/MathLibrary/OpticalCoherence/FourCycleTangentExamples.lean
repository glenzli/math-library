import MathLibrary.OpticalCoherence.FourCycleSchurCompletion
import Mathlib.LinearAlgebra.Matrix.Rank

open Matrix Complex
open scoped ComplexConjugate ComplexOrder Matrix
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Local classical equality, matching the generic matrix determinant. -/
local instance (priority := high) cycleTangentFin2DecEq : DecidableEq (Fin 2) := Classical.decEq _
/-- Local classical equality, matching the generic matrix determinant. -/
local instance (priority := high) cycleTangentFin1DecEq : DecidableEq (Fin 1) := Classical.decEq _

/-- Math Workspace anchor: h-7c974cce578fca52。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_orthonormal_columns_rank_two (a b c d:ℂ)
    (hB:(fourCycleB a b)ᴴ*fourCycleB a b=1) (hC:(fourCycleC c d)ᴴ*fourCycleC c d=1)
    (hBC:(fourCycleB a b)ᴴ*fourCycleC c d=0) :
    (fourCycleMatrix a b c d 0 0).PosSemidef ∧ (fourCycleMatrix a b c d 0 0).rank=2 := by
  let B:=fourCycleB a b
  let C:=fourCycleC c d
  let D:=Matrix.fromCols B C
  let K:=Matrix.fromCols (1:Matrix (Fin 2) (Fin 2) ℂ) D
  have hCB:Cᴴ*B=0 := by
    have hh:=congrArg Matrix.conjTranspose hBC
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] using hh
  have hDD:Dᴴ*D=Matrix.fromBlocks fourCycleD 0 0 fourCycleD := by
    unfold D
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols]
    change Matrix.fromBlocks (Bᴴ*B) (Bᴴ*C) (Cᴴ*B) (Cᴴ*C)=_
    rw [show Bᴴ*B=1 from hB,show Cᴴ*C=1 from hC,show Bᴴ*C=0 from hBC,hCB]
    have he : fourCycleD=(1:Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j;fin_cases i;fin_cases j;norm_num [fourCycleD]
    rw [he]
  have hKK : Kᴴ*K=Matrix.fromBlocks 1 D Dᴴ (Dᴴ*D) := by
    unfold K
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromRows_mul_fromCols]
    simp
  have hK:(fourCycleMatrix a b c d 0 0).submatrix fourCycleIndex fourCycleIndex=Kᴴ*K := by
    rw [four_cycle_block_reindex,four_cycle_A_zero,hKK,hDD]
    unfold threeBlockMatrix
    have hz : (!![(0:ℂ)]:Matrix (Fin 1) (Fin 1) ℂ)=0 := by
      ext i j;fin_cases i;fin_cases j;rfl
    rw [hz,Matrix.conjTranspose_zero]
  constructor
  · apply (Matrix.posSemidef_submatrix_equiv fourCycleIndex).mp
    rw [hK]
    exact Matrix.posSemidef_conjTranspose_mul_self K
  · let L:=Matrix.fromRows (1:Matrix (Fin 2) (Fin 2) ℂ) (0:Matrix (Fin 1 ⊕ Fin 1) (Fin 2) ℂ)
    have hKL:K*L=1 := by
      unfold K L
      rw [Matrix.fromCols_mul_fromRows,Matrix.mul_one,Matrix.mul_zero,add_zero]
    have hl:=Matrix.rank_mul_le_left K L
    rw [hKL,Matrix.rank_one,Fintype.card_fin] at hl
    have hu:=Matrix.rank_le_card_height K
    rw [Fintype.card_fin] at hu
    rw [←Matrix.rank_submatrix (fourCycleMatrix a b c d 0 0) fourCycleIndex fourCycleIndex,hK,Matrix.rank_conjTranspose_mul_self]
    exact le_antisymm hu hl

/-- Math Workspace anchor: h-7c974cce578fca52。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_tangent_unique_zero (a b c d:ℂ) (ha:‖a‖<1) (hb:‖b‖<1) (hc:‖c‖<1) (hd:‖d‖<1)
    (ht:‖a*b-conj (c*d)‖=fourCycleRadius a b+fourCycleRadius c d)
    (h0:(fourCycleMatrix a b c d 0 0).PosSemidef) :
    ∀ x:ℂ,(∃ y:ℂ,(fourCycleMatrix a b c d x y).PosSemidef) ↔ x=0 := by
  obtain ⟨x0,h0',huniq⟩:=(four_cycle_tangent a b c d ha hb hc hd ht).1
  have he:0=x0:=huniq 0 ⟨0,h0⟩
  intro x
  constructor
  · intro h
    exact (huniq x h).trans he.symm
  · rintro rfl
    exact ⟨0,h0⟩

/-- Math Workspace anchor: h-7c974cce578fca52。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
def cycleEx3a : ℂ := 3/5
/-- Math Workspace anchor: h-7c974cce578fca52。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
def cycleEx3b : ℂ := (4/5)*Complex.I

/-- Math Workspace anchor: h-7c974cce578fca52。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_ex3_norms : ‖cycleEx3a‖=3/5 ∧ ‖cycleEx3b‖=4/5 := by
  constructor
  · norm_num [cycleEx3a,norm_div]
  · norm_num [cycleEx3b,norm_mul,norm_div]

/-- Math Workspace anchor: h-7c974cce578fca52。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_ex3_disks :
    cycleEx3a*cycleEx3b=12*Complex.I/25 ∧ conj (cycleEx3a*cycleEx3b)= -12*Complex.I/25 ∧
    fourCycleRadius cycleEx3a cycleEx3b=12/25 ∧ ‖cycleEx3a*cycleEx3b-conj (cycleEx3a*cycleEx3b)‖=24/25 := by
  have h1:cycleEx3a*cycleEx3b=12*Complex.I/25:=by unfold cycleEx3a cycleEx3b;ring
  have h2:conj (cycleEx3a*cycleEx3b)= -12*Complex.I/25:=by rw [h1];norm_num [map_mul,map_div₀,map_ofNat,Complex.conj_I]
  have h3:fourCycleRadius cycleEx3a cycleEx3b=12/25:=by
    rw [fourCycleRadius,cycle_ex3_norms.1,cycle_ex3_norms.2,
      show (1-(3/5:ℝ)^2)*(1-(4/5:ℝ)^2)=(12/25:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  refine ⟨h1,h2,h3,?_⟩
  rw [h2,h1,show 12*Complex.I/25-(-12*Complex.I/25)=24*Complex.I/25 by ring]
  norm_num [norm_div,norm_mul]

/-- Math Workspace anchor: h-7c974cce578fca52。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_ex3_columns :
    fourCycleB cycleEx3a cycleEx3b=!![3/5;-(4/5)*Complex.I] ∧
    fourCycleC cycleEx3a cycleEx3b=!![-(4/5)*Complex.I;3/5] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [fourCycleB,fourCycleC,cycleEx3a,cycleEx3b,map_mul,map_div₀,map_ofNat,Complex.conj_I]

/-- Math Workspace anchor: h-7c974cce578fca52。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_ex3_orthonormal :
    (fourCycleB cycleEx3a cycleEx3b)ᴴ*fourCycleB cycleEx3a cycleEx3b=1 ∧
    (fourCycleC cycleEx3a cycleEx3b)ᴴ*fourCycleC cycleEx3a cycleEx3b=1 ∧
    (fourCycleB cycleEx3a cycleEx3b)ᴴ*fourCycleC cycleEx3a cycleEx3b=0 := by
  rw [cycle_ex3_columns.1,cycle_ex3_columns.2]
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,map_div₀,map_ofNat,map_mul,Complex.conj_I] <;>
    ring_nf <;> norm_num [Complex.I_sq]

/-- Math Workspace anchor: h-7c974cce578fca52。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_source_ex03 :
    let a:=cycleEx3a
    let b:=cycleEx3b
    let R:=fourCycleMatrix a b a b 0 0
    R.PosSemidef ∧ R.rank=2 ∧
    (∀ x:ℂ,(∃ y:ℂ,(fourCycleMatrix a b a b x y).PosSemidef)↔x=0) := by
  dsimp only
  have h:=cycle_orthonormal_columns_rank_two cycleEx3a cycleEx3b cycleEx3a cycleEx3b cycle_ex3_orthonormal.1 cycle_ex3_orthonormal.2.1 cycle_ex3_orthonormal.2.2
  refine ⟨h.1,h.2,cycle_tangent_unique_zero _ _ _ _ ?_ ?_ ?_ ?_ ?_ h.1⟩
  all_goals try (rw [cycle_ex3_norms.1];norm_num)
  all_goals try (rw [cycle_ex3_norms.2];norm_num)
  rw [cycle_ex3_disks.2.2.2,cycle_ex3_disks.2.2.1]
  norm_num

/-- Math Workspace anchor: h-455b522c8f2ccec9。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
def cycleEx4r : ℝ := 1/Real.sqrt 2

/-- Math Workspace anchor: h-455b522c8f2ccec9。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_ex4_r_pos : 0<cycleEx4r := by unfold cycleEx4r;positivity

/-- Math Workspace anchor: h-455b522c8f2ccec9。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_ex4_r_sq : cycleEx4r^2=1/2 := by
  rw [cycleEx4r,div_pow,Real.sq_sqrt (by norm_num)]
  norm_num

/-- Math Workspace anchor: h-455b522c8f2ccec9。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_ex4_r_lt_one : cycleEx4r<1 := by
  apply (sq_lt_sq₀ cycle_ex4_r_pos.le (by norm_num)).mp
  rw [cycle_ex4_r_sq]
  norm_num

/-- Math Workspace anchor: h-455b522c8f2ccec9。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_ex4_norms : ‖(cycleEx4r:ℂ)‖=cycleEx4r ∧ ‖-(cycleEx4r:ℂ)‖=cycleEx4r := by
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos cycle_ex4_r_pos]

/-- Math Workspace anchor: h-455b522c8f2ccec9。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_ex4_disks :
    let a:ℂ:=cycleEx4r
    a*a=1/2 ∧ conj (a*(-a))= -1/2 ∧
    fourCycleRadius a a=1/2 ∧ fourCycleRadius a (-a)=1/2 ∧ ‖a*a-conj (a*(-a))‖=1 := by
  dsimp only
  have hh: (cycleEx4r:ℂ)^2=1/2:=by rw [←Complex.ofReal_pow,cycle_ex4_r_sq];norm_num
  have h1:(cycleEx4r:ℂ)*(cycleEx4r:ℂ)=1/2:=by simpa [pow_two] using hh
  have h2:conj ((cycleEx4r:ℂ)*(-(cycleEx4r:ℂ)))= -1/2:=by rw [mul_neg,h1];norm_num [map_div₀,map_ofNat]
  have h3:fourCycleRadius (cycleEx4r:ℂ) (cycleEx4r:ℂ)=1/2:=by
    rw [cycle_equal_radius _ _ _ cycle_ex4_r_pos.le cycle_ex4_r_lt_one.le cycle_ex4_norms.1 cycle_ex4_norms.1,cycle_ex4_r_sq];norm_num
  have h4:fourCycleRadius (cycleEx4r:ℂ) (-(cycleEx4r:ℂ))=1/2:=by
    rw [cycle_equal_radius _ _ _ cycle_ex4_r_pos.le cycle_ex4_r_lt_one.le cycle_ex4_norms.1 cycle_ex4_norms.2,cycle_ex4_r_sq];norm_num
  refine ⟨h1,h2,h3,h4,?_⟩
  rw [h2,h1]
  norm_num

/-- Math Workspace anchor: h-455b522c8f2ccec9。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_ex4_columns :
    fourCycleB (cycleEx4r:ℂ) (cycleEx4r:ℂ)=!![(cycleEx4r:ℂ);(cycleEx4r:ℂ)] ∧
    fourCycleC (cycleEx4r:ℂ) (-(cycleEx4r:ℂ))=!![-(cycleEx4r:ℂ);(cycleEx4r:ℂ)] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [fourCycleB,fourCycleC]

/-- Math Workspace anchor: h-455b522c8f2ccec9。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_ex4_orthonormal :
    (fourCycleB (cycleEx4r:ℂ) (cycleEx4r:ℂ))ᴴ*fourCycleB (cycleEx4r:ℂ) (cycleEx4r:ℂ)=1 ∧
    (fourCycleC (cycleEx4r:ℂ) (-(cycleEx4r:ℂ)))ᴴ*fourCycleC (cycleEx4r:ℂ) (-(cycleEx4r:ℂ))=1 ∧
    (fourCycleB (cycleEx4r:ℂ) (cycleEx4r:ℂ))ᴴ*fourCycleC (cycleEx4r:ℂ) (-(cycleEx4r:ℂ))=0 := by
  rw [cycle_ex4_columns.1,cycle_ex4_columns.2]
  have hh:(cycleEx4r:ℂ)^2=1/2:=by rw [←Complex.ofReal_pow,cycle_ex4_r_sq];norm_num
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply] <;> ring_nf <;> norm_num [hh]

/-- Math Workspace anchor: h-455b522c8f2ccec9。实际四点复 Hermitian Schur 最优与 Gram 秩。 -/
theorem cycle_source_ex04 :
    let a:ℂ:=cycleEx4r
    let R:=fourCycleMatrix a a a (-a) 0 0
    R.PosSemidef ∧ R.rank=2 ∧
    (∀ x:ℂ,(∃ y:ℂ,(fourCycleMatrix a a a (-a) x y).PosSemidef)↔x=0) ∧
    ¬∃ x y:ℂ,(fourCycleMatrix (3/4) (3/4) (3/4) (-3/4) x y).PosSemidef := by
  dsimp only
  have h:=cycle_orthonormal_columns_rank_two (cycleEx4r:ℂ) (cycleEx4r:ℂ) (cycleEx4r:ℂ) (-(cycleEx4r:ℂ))
    cycle_ex4_orthonormal.1 cycle_ex4_orthonormal.2.1 cycle_ex4_orthonormal.2.2
  refine ⟨h.1,h.2,cycle_tangent_unique_zero _ _ _ _ ?_ ?_ ?_ ?_ ?_ h.1,cycle_negative_edge_no_psd⟩
  all_goals try (rw [cycle_ex4_norms.1];exact cycle_ex4_r_lt_one)
  all_goals try (rw [cycle_ex4_norms.2];exact cycle_ex4_r_lt_one)
  rw [cycle_ex4_disks.2.2.2.2,cycle_ex4_disks.2.2.1,cycle_ex4_disks.2.2.2.1]
  norm_num

end MathLibrary.OpticalCoherence
