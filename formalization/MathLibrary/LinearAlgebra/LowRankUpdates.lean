import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Exact recovery for low-rank updates

The two linear systems are compared through their actual solutions, including
the singular case. Matrix determinants and nonsingular inverses use Mathlib.
-/

namespace MathLibrary.LinearAlgebra.LowRankUpdates

open Matrix Module
open scoped Matrix

variable {K n r : Type*} [Field K] [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

omit [DecidableEq r] in
private theorem normalized_update_iff (A : Matrix n n K) (U : Matrix n r K) (V : Matrix r n K)
    (hA : IsUnit A.det) (b x : n → K) :
    (A+U*V) *ᵥ x = b ↔ x+(A⁻¹*U) *ᵥ (V *ᵥ x) = A⁻¹ *ᵥ b := by
  have hM : A⁻¹ * (A+U*V) = 1+(A⁻¹*U)*V := by
    rw [Matrix.mul_add,Matrix.nonsing_inv_mul A hA,← Matrix.mul_assoc]
  have hN : A⁻¹ *ᵥ ((A+U*V) *ᵥ x) = x+(A⁻¹*U) *ᵥ (V *ᵥ x) := by
    rw [Matrix.mulVec_mulVec,hM,Matrix.add_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec]
  constructor
  · intro h
    rw [← hN,h]
  · intro h
    have h' := hN.trans h
    calc
      _ = A *ᵥ (A⁻¹ *ᵥ ((A+U*V) *ᵥ x)) := by
        rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A hA,Matrix.one_mulVec]
      _ = A *ᵥ (A⁻¹ *ᵥ b) := congrArg (fun c => A *ᵥ c) h'
      _ = _ := by rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A hA,Matrix.one_mulVec]

/-- The solution sets are in bijection by multiplication by V and recovery
from the right hand side, even when the small matrix is singular. -/
noncomputable def solution_equiv (A : Matrix n n K) (U : Matrix n r K) (V : Matrix r n K)
    (hA : IsUnit A.det) (b : n → K) :
    {x : n → K // (A+U*V) *ᵥ x = b} ≃ {y : r → K // (1+V*(A⁻¹*U)) *ᵥ y = V *ᵥ (A⁻¹ *ᵥ b)} := by
  let P := A⁻¹*U
  let b₀ := A⁻¹ *ᵥ b
  have hForward (x : n → K) (hx : (A+U*V) *ᵥ x = b) :
      (1+V*P) *ᵥ (V *ᵥ x) = V *ᵥ b₀ := by
    have e := congrArg (fun c => V *ᵥ c) ((normalized_update_iff A U V hA b x).mp hx)
    change V *ᵥ (x+P *ᵥ (V *ᵥ x)) = V *ᵥ b₀ at e
    rw [Matrix.mulVec_add,Matrix.mulVec_mulVec] at e
    simpa only [Matrix.add_mulVec,Matrix.one_mulVec] using e
  have hRecover (y : r → K) (hy : (1+V*P) *ᵥ y = V *ᵥ b₀) :
      V *ᵥ (b₀-P *ᵥ y) = y := by
    have e := hy
    rw [Matrix.add_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec] at e
    rw [Matrix.mulVec_sub,← e]
    abel
  have hInverse (y : r → K) (hy : (1+V*P) *ᵥ y = V *ᵥ b₀) :
      (A+U*V) *ᵥ (b₀-P *ᵥ y) = b := by
    apply (normalized_update_iff A U V hA b _).mpr
    change b₀-P *ᵥ y+P *ᵥ (V *ᵥ (b₀-P *ᵥ y)) = b₀
    rw [hRecover y hy]
    abel
  refine {
    toFun := fun x => ⟨V *ᵥ x.val,hForward x.val x.prop⟩
    invFun := fun y => ⟨b₀-P *ᵥ y.val,hInverse y.val y.prop⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    apply Subtype.ext
    change b₀-P *ᵥ (V *ᵥ x.val) = x.val
    have e := (normalized_update_iff A U V hA b x.val).mp x.prop
    change x.val+P *ᵥ (V *ᵥ x.val) = b₀ at e
    rw [← e]
    abel
  · intro y
    apply Subtype.ext
    exact hRecover y.val y.prop

/-- The restriction of multiplication by V identifies the true kernels of
the update and the small matrix. Its inverse is multiplication by `-A⁻¹U`. -/
noncomputable def update_kernel_equiv (A : Matrix n n K) (U : Matrix n r K) (V : Matrix r n K)
    (hA : IsUnit A.det) :
    LinearMap.ker (A+U*V).mulVecLin ≃ₗ[K] LinearMap.ker (1+V*(A⁻¹*U)).mulVecLin := by
  let P := A⁻¹*U
  let S := 1+V*P
  let e := solution_equiv A U V hA (0 : n → K)
  have hF (x : LinearMap.ker (A+U*V).mulVecLin) : V *ᵥ (x : n → K) ∈ LinearMap.ker S.mulVecLin := by
    have hx : (A+U*V) *ᵥ (x : n → K)=0 := x.prop
    have hy := (e ⟨x,hx⟩).prop
    change S *ᵥ (V *ᵥ (x : n → K)) = V *ᵥ (A⁻¹ *ᵥ 0) at hy
    show S *ᵥ (V *ᵥ (x : n → K)) = 0
    simpa only [Matrix.mulVec_zero] using hy
  have hR (y : LinearMap.ker S.mulVecLin) : -(P *ᵥ (y : r → K)) ∈ LinearMap.ker (A+U*V).mulVecLin := by
    have hy : S *ᵥ (y : r → K) = 0 := y.prop
    have hy' : S *ᵥ (y : r → K) = V *ᵥ (A⁻¹ *ᵥ 0) := by simpa using hy
    have hx := (e.symm ⟨y,hy'⟩).prop
    change (A+U*V) *ᵥ ((A⁻¹ *ᵥ 0)-P *ᵥ (y : r → K)) = 0 at hx
    show (A+U*V) *ᵥ (-(P *ᵥ (y : r → K))) = 0
    simpa only [Matrix.mulVec_zero,zero_sub] using hx
  refine {
    toFun := fun x => ⟨V *ᵥ (x : n → K),hF x⟩
    invFun := fun y => ⟨-(P *ᵥ (y : r → K)),hR y⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_
    map_smul' := ?_ }
  · intro x y
    apply Subtype.ext
    exact Matrix.mulVec_add V _ _
  · intro a x
    apply Subtype.ext
    exact Matrix.mulVec_smul V a _

  · intro x
    apply Subtype.ext
    have hx : (A+U*V) *ᵥ (x : n → K) = 0 := x.prop
    have he := (normalized_update_iff A U V hA 0 _).mp hx
    rw [Matrix.mulVec_zero] at he
    change -(P *ᵥ (V *ᵥ (x : n → K))) = (x : n → K)
    calc
      _ = ((x : n → K) + P *ᵥ (V *ᵥ (x : n → K))) - P *ᵥ (V *ᵥ (x : n → K)) := by
        rw [he,zero_sub]
      _ = _ := by abel
  · intro y
    apply Subtype.ext
    have hy : S *ᵥ (y : r → K) = 0 := y.prop
    change (1+V*P) *ᵥ (y : r → K) = 0 at hy
    rw [Matrix.add_mulVec,Matrix.one_mulVec,← Matrix.mulVec_mulVec] at hy
    change V *ᵥ (-(P *ᵥ (y : r → K))) = (y : r → K)
    rw [Matrix.mulVec_neg]
    calc
      _ = ((y : r → K) + V *ᵥ (P *ᵥ (y : r → K))) - V *ᵥ (P *ᵥ (y : r → K)) := by
        rw [hy,zero_sub]
      _ = _ := by abel

/-- Rank-nullity makes the rank identity valid even when the number of columns
of the update factors exceeds the size of the original square matrix. -/
theorem update_rank_eq (A : Matrix n n K) (U : Matrix n r K) (V : Matrix r n K)
    (hA : IsUnit A.det) :
    (A+U*V).rank + Fintype.card r = Fintype.card n + (1+V*(A⁻¹*U)).rank := by
  let B := A+U*V
  let S := 1+V*(A⁻¹*U)
  have hB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hS := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
  have hker := (update_kernel_equiv A U V hA).finrank_eq
  change finrank K (LinearMap.ker B.mulVecLin) = finrank K (LinearMap.ker S.mulVecLin) at hker
  have hBn : B.rank + finrank K (LinearMap.ker B.mulVecLin) = Fintype.card n := by
    simpa [Matrix.rank,Module.finrank_pi_fintype] using hB
  have hSn : S.rank + finrank K (LinearMap.ker S.mulVecLin) = Fintype.card r := by
    simpa [Matrix.rank,Module.finrank_pi_fintype] using hS
  change B.rank + Fintype.card r = Fintype.card n + S.rank
  omega

/-- Invertibility of the full update is equivalent to invertibility of the
small matrix, without a rank hypothesis on either factor. -/
theorem update_isUnit_iff (A : Matrix n n K) (U : Matrix n r K) (V : Matrix r n K)
    (hA : IsUnit A.det) :
    IsUnit (A+U*V) ↔ IsUnit (1+V*(A⁻¹*U)) := by
  rw [Matrix.isUnit_iff_isUnit_det,Matrix.isUnit_iff_isUnit_det,Matrix.det_add_mul U V hA,
    Matrix.mul_assoc,isUnit_iff_ne_zero,isUnit_iff_ne_zero,mul_ne_zero_iff]
  simp [hA.ne_zero]

private theorem update_inverse_of_small_isUnit (A : Matrix n n K) (U : Matrix n r K)
    (V : Matrix r n K) (hA : IsUnit A.det) (hS : IsUnit (1+V*(A⁻¹*U))) :
    (A+U*V)⁻¹ = A⁻¹-A⁻¹*U*(1+V*(A⁻¹*U))⁻¹*V*A⁻¹ := by
  have hA' : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hA
  have hS' : IsUnit ((1 : Matrix r r K)⁻¹ + V*A⁻¹*U) := by
    simpa [Matrix.mul_assoc] using hS
  simpa [Matrix.mul_assoc] using
    (Matrix.add_mul_mul_inv_eq_sub A U (1 : Matrix r r K) V hA' isUnit_one hS')

/-- An invertible small coefficient matrix gives the unique updated solution
by solving with that small matrix and applying the same recovery map. -/
theorem updated_solution_iff_small_inverse (A : Matrix n n K) (U : Matrix n r K) (V : Matrix r n K)
    (hA : IsUnit A.det) (hS : IsUnit (1+V*(A⁻¹*U))) (b x : n → K) :
    (A+U*V) *ᵥ x = b ↔
      x = A⁻¹ *ᵥ b-(A⁻¹*U) *ᵥ ((1+V*(A⁻¹*U))⁻¹ *ᵥ (V *ᵥ (A⁻¹ *ᵥ b))) := by
  let P := A⁻¹*U
  let b₀ := A⁻¹ *ᵥ b
  let S := 1+V*P
  let y := S⁻¹ *ᵥ (V *ᵥ b₀)
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hy : S *ᵥ y = V *ᵥ b₀ := by
    change S *ᵥ (S⁻¹ *ᵥ (V *ᵥ b₀)) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv S hdet,Matrix.one_mulVec]
  have hunique (z : r → K) (hz : S *ᵥ z = V *ᵥ b₀) : z = y := by
    calc
      _ = S⁻¹ *ᵥ (S *ᵥ z) := by
        rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul S hdet,Matrix.one_mulVec]
      _ = y := by rw [hz]
  let e := solution_equiv A U V hA b
  let t : {z : r → K // S *ᵥ z = V *ᵥ b₀} := ⟨y,hy⟩
  change (A+U*V) *ᵥ x = b ↔ x = b₀-P *ᵥ y
  constructor
  · intro hx
    have he : e ⟨x,hx⟩ = t := Subtype.ext (hunique _ (e ⟨x,hx⟩).prop)
    have h : e.symm (e ⟨x,hx⟩) = e.symm t := congrArg (fun z => e.symm z) he
    rw [e.symm_apply_apply] at h
    exact congrArg Subtype.val h
  · intro hx
    rw [hx]
    exact (e.symm t).prop

omit [Fintype r] [DecidableEq r] in
/-- A singular rank-one update is compatible precisely when its scalar
reduced right-hand side vanishes. The free scalar acts on a nonzero direction. -/
theorem singular_rank_one_solutions (A : Matrix n n K) (u v b : n → K)
    (hA : IsUnit A.det) (hs : 1+v ⬝ᵥ (A⁻¹ *ᵥ u) = 0) :
    (A⁻¹ *ᵥ u ≠ 0) ∧ ∀ x : n → K,
      (A+replicateCol (Fin 1) u * replicateRow (Fin 1) v) *ᵥ x = b ↔
      v ⬝ᵥ (A⁻¹ *ᵥ b) = 0 ∧ ∃ y : K, x = A⁻¹ *ᵥ b-y • (A⁻¹ *ᵥ u) := by
  let p := A⁻¹ *ᵥ u
  let b₀ := A⁻¹ *ᵥ b
  let U := replicateCol (Fin 1) u
  let V := replicateRow (Fin 1) v
  have he : v ⬝ᵥ p = -1 := by
    change 1+v ⬝ᵥ p = 0 at hs
    calc
      _ = (1+v ⬝ᵥ p)-1 := by abel
      _ = -1 := by rw [hs,zero_sub]
  constructor
  · intro hp
    rw [show A⁻¹ *ᵥ u = (0 : n → K) from hp,dotProduct_zero,add_zero] at hs
    exact one_ne_zero hs
  · intro x
    have hPV : (A⁻¹*U) *ᵥ (V *ᵥ x) = (v ⬝ᵥ x) • p := by
      change (A⁻¹ * replicateCol (Fin 1) u) *ᵥ (replicateRow (Fin 1) v *ᵥ x) = _
      rw [← Matrix.replicateCol_mulVec,Matrix.replicateRow_mulVec_eq_const]
      funext i
      simp [p,Matrix.mulVec,dotProduct,mul_comm]
    rw [normalized_update_iff _ U V hA,hPV]
    change x+(v ⬝ᵥ x) • p = b₀ ↔ v ⬝ᵥ b₀ = 0 ∧ ∃ y : K, x = b₀-y • p
    constructor
    · intro h
      have hv := congrArg (fun z => v ⬝ᵥ z) h
      change v ⬝ᵥ (x+(v ⬝ᵥ x) • p) = v ⬝ᵥ b₀ at hv
      rw [dotProduct_add,dotProduct_smul,smul_eq_mul,he,mul_neg_one,add_neg_cancel] at hv
      refine ⟨hv.symm,v ⬝ᵥ x,?_⟩
      rw [← h]
      abel
    · rintro ⟨h₀,y,rfl⟩
      have hy : v ⬝ᵥ (b₀-y • p) = y := by
        rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,h₀,he,mul_neg_one,zero_sub,neg_neg]
      rw [hy]
      abel

omit [Fintype r] [DecidableEq r] in
/-- The one-by-one reduced inverse becomes scalar division in the rank-one
formula. The row vector may be chosen as the conjugate of a column. -/
theorem rank_one_inverse (A : Matrix n n K) (u v : n → K) (hA : IsUnit A.det)
    (hs : 1+v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    let U := replicateCol (Fin 1) u
    let V := replicateRow (Fin 1) v
    (A+U*V)⁻¹ = A⁻¹-(1+v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • (A⁻¹*U*V*A⁻¹) := by
  intro U V
  let s := 1+v ⬝ᵥ (A⁻¹ *ᵥ u)
  let S := 1+V*(A⁻¹*U)
  have hS : S = s • (1 : Matrix (Fin 1) (Fin 1) K) := by
    ext i j
    fin_cases i
    fin_cases j
    change ((1+replicateRow (Fin 1) v*(A⁻¹*replicateCol (Fin 1) u)) : Matrix (Fin 1) (Fin 1) K) 0 0 = _
    rw [← Matrix.replicateCol_mulVec,Matrix.add_apply,Matrix.one_apply_eq,
      Matrix.replicateRow_mul_replicateCol_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one]
  have hSunit : IsUnit S := by
    rw [hS,Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_one,Matrix.smul_apply,
      Matrix.one_apply_eq,smul_eq_mul,mul_one,isUnit_iff_ne_zero]
    exact hs
  have hSinv : S⁻¹ = s⁻¹ • (1 : Matrix (Fin 1) (Fin 1) K) := by
    apply Matrix.inv_eq_right_inv
    have hs' : s ≠ 0 := hs
    rw [hS,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ hs',one_smul]
  have hUpdate := update_inverse_of_small_isUnit A U V hA hSunit
  change (A+U*V)⁻¹ = A⁻¹-A⁻¹*U*S⁻¹*V*A⁻¹ at hUpdate
  change (A+U*V)⁻¹ = A⁻¹-s⁻¹ • (A⁻¹*U*V*A⁻¹)
  rw [hUpdate,hSinv,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.smul_mul]

/-- The first exercise checks the determinant by direct expansion in the
original three-by-three matrix as well as in the one-by-one update. -/
theorem exercise_sylvester_direct :
    let U : Matrix (Fin 3) (Fin 1) ℝ := replicateCol (Fin 1) ![1,2,3]
    let V : Matrix (Fin 1) (Fin 3) ℝ := replicateRow (Fin 1) ![2,0,1]
    (V*U) 0 0 = 5 ∧ (1+U*V).det = 6 ∧ (1+V*U).det = 6 := by
  intro U V
  have hv : (V*U) 0 0 = 5 := by
    norm_num [U,V,Matrix.mul_apply,Fin.sum_univ_three,Matrix.cons_val_two]
  have hM : 1+U*V = !![3,0,1;4,1,2;6,0,4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U,V,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_one,Matrix.one_apply,Matrix.cons_val_two]
  refine ⟨hv,?_,?_⟩
  · rw [hM,Matrix.det_fin_three]
    norm_num [Matrix.cons_val_two]
  · rw [Matrix.det_fin_one,Matrix.add_apply,Matrix.one_apply_eq,hv]
    norm_num

/-- The concrete rank-one inverse of diag(2,3), together with the direct
matrix-product verification. -/
theorem exercise_rank_one_inverse :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2,3]
    let U : Matrix (Fin 2) (Fin 1) ℝ := replicateCol (Fin 1) ![1,1]
    let V : Matrix (Fin 1) (Fin 2) ℝ := replicateRow (Fin 1) ![1,1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := (1/11 : ℝ) • !![4,-1;-1,3]
    1+(![1,1] : Fin 2 → ℝ) ⬝ᵥ (A⁻¹ *ᵥ ![1,1]) = 11/6 ∧
      (A+U*V).det = 11 ∧ (A+U*V)⁻¹ = B ∧ (A+U*V)*B = 1 := by
  intro A U V B
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1/2,1/3]
  have hA : IsUnit A.det := by
    norm_num [A,Matrix.det_diagonal,Fin.prod_univ_two,isUnit_iff_ne_zero]
  have hAinv : A⁻¹ = C := by
    apply Matrix.inv_eq_right_inv
    dsimp [A,C]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  have hScalar : 1+(![1,1] : Fin 2 → ℝ) ⬝ᵥ (A⁻¹ *ᵥ ![1,1]) = 11/6 := by
    rw [hAinv]
    norm_num [C,Matrix.mulVec_diagonal,dotProduct,Fin.sum_univ_two]
  have hs : 1+(![1,1] : Fin 2 → ℝ) ⬝ᵥ (A⁻¹ *ᵥ ![1,1]) ≠ 0 := by
    rw [hScalar]
    norm_num
  have hByUpdate : (A+U*V)⁻¹ = B := by
    have h := rank_one_inverse A ![1,1] ![1,1] hA hs
    change (A+U*V)⁻¹ = A⁻¹-(1+(![1,1] : Fin 2 → ℝ) ⬝ᵥ (A⁻¹ *ᵥ ![1,1]))⁻¹ • (A⁻¹*U*V*A⁻¹) at h
    rw [h,hScalar,hAinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [C,U,V,B,Matrix.mul_apply,Fin.sum_univ_one,Fin.sum_univ_two]
  have hM : A+U*V = !![3,1;1,4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A,U,V,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_one]
  refine ⟨hScalar,?_,hByUpdate,?_⟩
  · rw [hM,Matrix.det_fin_two]
    norm_num
  · rw [hM]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,B]

/-- In the singular rank-one exercise exactly the second coordinate is
fixed for the compatible right-hand side. The other one has no solution. -/
theorem exercise_singular_rank_one :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 2) (Fin 1) ℝ := replicateCol (Fin 1) ![1,0]
    let V : Matrix (Fin 1) (Fin 2) ℝ := replicateRow (Fin 1) ![-1,0]
    (∀ x : Fin 2 → ℝ, (A+U*V) *ᵥ x = ![0,2] ↔ x 1 = 2) ∧
      ¬ ∃ x : Fin 2 → ℝ, (A+U*V) *ᵥ x = ![1,2] := by
  intro A U V
  let u : Fin 2 → ℝ := ![1,0]
  let v : Fin 2 → ℝ := ![-1,0]
  have hA : IsUnit A.det := by simp [A]
  have hs : 1+v ⬝ᵥ (A⁻¹ *ᵥ u) = 0 := by
    norm_num [A,u,v,dotProduct,Fin.sum_univ_two]
  constructor
  · intro x
    change (A+replicateCol (Fin 1) u * replicateRow (Fin 1) v) *ᵥ x = ![0,2] ↔ _
    rw [(singular_rank_one_solutions A u v ![0,2] hA hs).2]
    constructor
    · rintro ⟨_,y,rfl⟩
      norm_num [A,u]
    · intro hx
      refine ⟨by norm_num [A,v,dotProduct,Fin.sum_univ_two],-x 0,?_⟩
      funext j
      fin_cases j <;> simp [A,u,hx]
  · rintro ⟨x,hx⟩
    change (A+replicateCol (Fin 1) u * replicateRow (Fin 1) v) *ᵥ x = ![1,2] at hx
    have e := ((singular_rank_one_solutions A u v ![1,2] hA hs).2 x).mp hx
    norm_num [A,v,dotProduct,Fin.sum_univ_two] at e

/-- The rank-two example records the two precise kernels and both maps on
their scalar parameters. -/
theorem exercise_rank_two_kernel :
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1
    let U : Matrix (Fin 3) (Fin 2) ℝ := !![1,0;0,1;0,0]
    let V : Matrix (Fin 2) (Fin 3) ℝ := !![-1,0,1;0,0,2]
    let B := A+U*V
    let S := 1+V*(A⁻¹*U)
    S = Matrix.diagonal ![0,1] ∧ B.det = 0 ∧ B.rank = 2 ∧
      (∀ x : Fin 3 → ℝ, B *ᵥ x = 0 ↔ ∃ a : ℝ, x = ![a,0,0]) ∧
      (∀ y : Fin 2 → ℝ, S *ᵥ y = 0 ↔ ∃ a : ℝ, y = ![a,0]) ∧
      (∀ a : ℝ, V *ᵥ ![a,0,0] = ![-a,0] ∧
        -((A⁻¹*U) *ᵥ ![a,0]) = ![-a,0,0]) := by
  classical
  intro A U V B S
  have hA : IsUnit A.det := by simp [A]
  have hS : S = Matrix.diagonal ![0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S,A,U,V,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,Matrix.cons_val_two]
  have hB : B = !![0,0,1;0,1,2;0,0,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B,A,U,V,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.cons_val_two]
  have hRankS : S.rank = 1 := by
    rw [hS,Matrix.rank_diagonal]
    have he (i : Fin 2) : (![0,1] : Fin 2 → ℝ) i ≠ 0 ↔ i = 1 := by
      fin_cases i <;> norm_num
    let e : {i : Fin 2 // (![0,1] : Fin 2 → ℝ) i ≠ 0} ≃ PUnit.{1} :=
      ⟨fun _ => PUnit.unit, fun _ => ⟨1,(he 1).mpr rfl⟩,
        fun i => Subtype.ext ((he i).mp i.prop).symm,fun _ => rfl⟩
    rw [Fintype.card_congr e]
    simp
  have hRankB : B.rank = 2 := by
    have h := update_rank_eq A U V hA
    change B.rank + Fintype.card (Fin 2) = Fintype.card (Fin 3) + S.rank at h
    rw [hRankS,Fintype.card_fin,Fintype.card_fin] at h
    omega
  refine ⟨hS,?_,hRankB,?_,?_,?_⟩
  · rw [hB,Matrix.det_fin_three]
    norm_num [Matrix.cons_val_two]
  · intro x
    rw [hB]
    constructor
    · intro h
      have h₂ := congrFun h 2
      have h₁ := congrFun h 1
      norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two] at h₂ h₁
      refine ⟨x 0,?_⟩
      funext j
      fin_cases j <;> simp [Matrix.cons_val_two,h₂] at *
      linarith
    · rintro ⟨a,rfl⟩
      funext j
      fin_cases j <;> norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
  · intro y
    rw [hS]
    constructor
    · intro h
      have h₁ := congrFun h 1
      norm_num [Matrix.mulVec_diagonal] at h₁
      refine ⟨y 0,?_⟩
      funext j
      fin_cases j <;> simp [h₁]
    · rintro ⟨a,rfl⟩
      funext j
      fin_cases j <;> norm_num [Matrix.mulVec_diagonal]
  · intro a
    constructor
    · funext j
      fin_cases j <;> norm_num [V,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.cons_val_two]
    · funext j
      fin_cases j <;> norm_num [A,U,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.cons_val_two]

/-- A singular middle factor still gives an invertible update when the true
small matrix is invertible. -/
theorem exercise_singular_middle_factor :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let U : Matrix (Fin 2) (Fin 2) ℝ := 1
    let V : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1,0]
    let S := 1+V*(A⁻¹*(U*C))
    S = Matrix.diagonal ![2,1] ∧ IsUnit S ∧
      (A+U*C*V)⁻¹ = Matrix.diagonal ![1/2,1] ∧ ¬ IsUnit C := by
  intro A U V C S
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1/2,1]
  have hA : IsUnit A.det := by simp [A]
  have hS : S = Matrix.diagonal ![2,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [S,A,U,V,C,Matrix.one_apply]
  have hSu : IsUnit S := by
    rw [hS,Matrix.isUnit_iff_isUnit_det]
    norm_num [Matrix.det_diagonal,Fin.prod_univ_two,isUnit_iff_ne_zero]
  have hSinv : S⁻¹ = D := by
    rw [hS]
    apply Matrix.inv_eq_right_inv
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  refine ⟨hS,hSu,?_,?_⟩
  · have h := update_inverse_of_small_isUnit A (U*C) V hA hSu
    change (A+(U*C)*V)⁻¹ = A⁻¹-A⁻¹*(U*C)*S⁻¹*V*A⁻¹ at h
    change (A+(U*C)*V)⁻¹ = D
    rw [h,hSinv]
    simp only [A,U,V,inv_one,Matrix.one_mul,Matrix.mul_one]
    dsimp [C,D]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  · rw [Matrix.isUnit_iff_isUnit_det]
    norm_num [C,Matrix.det_diagonal,Fin.prod_univ_two]

end MathLibrary.LinearAlgebra.LowRankUpdates
