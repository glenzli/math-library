import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Reflection
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quadratic forms, congruence and inertia

Use Mathlib's positive and negative signatures and the dimension of the radical.
The matrix representation connects these invariants with the chapter's concrete
changes of coordinates.
-/

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra.QuadraticForms

open Matrix Module QuadraticMap Polynomial

noncomputable section

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

/-- The inertia triple records the maximal positive and negative dimensions and
the dimension of the radical. -/
def inertia {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V) :
    ℕ × ℕ × ℕ :=
  (sigPos Q, sigNeg Q, finrank ℝ Q.radical)

theorem inertia_equivalent {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {Q : QuadraticForm ℝ V} {Q' : QuadraticForm ℝ W}
    (h : Equivalent Q Q') : inertia Q = inertia Q' := by
  rw [inertia, inertia, h.sigPos_eq, h.sigNeg_eq, h.rank_radical_eq]

theorem inertia_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) :
    inertia (Matrix.diagonal w).toQuadraticMap' =
      ({i | 0 < w i}.ncard, {i | w i < 0}.ncard, {i | w i = 0}.ncard) := by
  have hd : (Matrix.diagonal w).toQuadraticMap' = weightedSumSquares ℝ w := by
    ext x
    rw [Matrix.toQuadraticMap', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', weightedSumSquares_apply, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec_diagonal, smul_eq_mul]
    ring
  rw [hd, inertia, QuadraticForm.sigPos_weightedSumSquares,
    QuadraticForm.sigNeg_weightedSumSquares, QuadraticForm.radical_weightedSumSquares, Pi.dim_spanSubset]

/-- Pulling back a coordinate quadratic form by a rectangular matrix gives the
transpose product, including when the matrix of the map is noninvertible. -/
theorem quadratic_form_pullback {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix ι ι ℝ) (P : Matrix ι κ ℝ) :
    (Pᵀ * A * P).toQuadraticMap' = A.toQuadraticMap'.comp P.mulVecLin := by
  ext x
  simp only [Matrix.toQuadraticMap', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', QuadraticMap.comp_apply, Matrix.mulVecLin_apply]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private theorem symmetric_matrix_associated {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    QuadraticMap.associated A.toQuadraticMap' = Matrix.toLinearMap₂' ℝ A := by
  unfold Matrix.toQuadraticMap'
  apply QuadraticMap.associated_left_inverse ℝ
  intro x y
  rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', Matrix.dotProduct_mulVec,
    ← Matrix.vecMul_transpose, hA.eq, dotProduct_comm]

theorem symmetric_matrix_recovered {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) : A.toQuadraticMap'.toMatrix' = A := by
  simp [QuadraticMap.toMatrix', symmetric_matrix_associated A hA]

/-- For a symmetric coefficient matrix, the radical of its quadratic form is the
ordinary matrix kernel. -/
theorem radical_symmetric_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) : A.toQuadraticMap'.radical = A.mulVecLin.ker := by
  rw [radical_eq_ker_associated, symmetric_matrix_associated A hA]
  ext x
  simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
    Matrix.toLinearMap₂'_apply', Matrix.mulVecLin_apply]
  have hmul : x ᵥ* A = A *ᵥ x := by
    simpa only [hA.eq] using Matrix.vecMul_transpose A x
  constructor
  · intro h
    funext i
    have hi := h (Pi.single i 1)
    rw [Matrix.dotProduct_mulVec, hmul, dotProduct_single, mul_one] at hi
    exact hi
  · intro hx y
    rw [Matrix.dotProduct_mulVec, hmul, hx, zero_dotProduct]

/-- 「合同」 in the chapter's convention, with the change of coordinates acting
from the second matrix's coordinates to the first. -/
def MatrixCongruent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) : Prop :=
  ∃ P : Matrix ι ι ℝ, IsUnit P ∧ B = Pᵀ * A * P

theorem congruent_iff_forms_equivalent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    MatrixCongruent A B ↔ Equivalent A.toQuadraticMap' B.toQuadraticMap' := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    let e := P.toLinearEquiv' hP.nonempty_invertible.some
    have he : Equivalent (Pᵀ * A * P).toQuadraticMap' A.toQuadraticMap' := by
      refine ⟨{ e with map_app' := fun x => ?_ }⟩
      have hx := congrArg (fun Q : QuadraticForm ℝ (ι → ℝ) => Q x) (quadratic_form_pullback A P)
      exact hx.symm
    exact he.symm
  · intro h
    obtain ⟨e⟩ := h.symm
    let P := e.toLinearMap.toMatrix'
    have hP : IsUnit P := LinearMap.isUnit_toMatrix'_iff.mpr
      ((Module.End.isUnit_iff _).mpr e.toLinearEquiv.bijective)
    have he : (Pᵀ * A * P).toQuadraticMap' = B.toQuadraticMap' := by
      rw [quadratic_form_pullback]
      ext x
      have hcoord : P *ᵥ x = e x :=
        congrArg (fun f : (ι → ℝ) →ₗ[ℝ] ι → ℝ => f x) (Matrix.toLin'_toMatrix' e.toLinearMap)
      simpa only [QuadraticMap.comp_apply, Matrix.mulVecLin_apply, hcoord] using e.map_app x
    have hs : (Pᵀ * A * P).IsSymm := by
      unfold Matrix.IsSymm
      simp [Matrix.transpose_mul, hA.eq, Matrix.mul_assoc]
    exact ⟨P, hP, by
      have hm := congrArg QuadraticMap.toMatrix' he
      rw [symmetric_matrix_recovered _ hs, symmetric_matrix_recovered _ hB] at hm
      exact hm.symm⟩

theorem inertia_congruent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : MatrixCongruent A B) :
    inertia A.toQuadraticMap' = inertia B.toQuadraticMap' :=
  inertia_equivalent ((congruent_iff_forms_equivalent hA hB).mp h)

private theorem sigPos_comp_le {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ V) (f : W →ₗ[ℝ] V) : sigPos (Q.comp f) ≤ sigPos Q := by
  obtain ⟨U, hU, hp⟩ := exists_finrank_eq_sigPos_and_posDef (Q.comp f)
  have hinj : Function.Injective (f.domRestrict U) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    by_contra hne
    have h := hp y hne
    change 0 < Q (f y.val) at h
    change f y.val = 0 at hy
    simp [hy] at h
  have hdim := LinearMap.finrank_range_of_inj hinj
  rw [LinearMap.range_domRestrict] at hdim
  rw [← hU, ← hdim]
  apply le_sigPos_of_posDef Q
  intro ⟨v, hv⟩ hn
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hv
  refine hp ⟨y, hy⟩ fun h => hn ?_
  have hz : y = 0 := congrArg Subtype.val h
  apply Subtype.ext
  simp [hz]

/-- Pullback by an arbitrary rectangular matrix cannot increase the positive or
negative index (ch10-ex03, ch10-ex03-answer). -/
theorem inertia_indices_le_of_pullback {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (P : Matrix ι κ ℝ) :
    sigPos (Pᵀ * A * P).toQuadraticMap' ≤ sigPos A.toQuadraticMap' ∧
      sigNeg (Pᵀ * A * P).toQuadraticMap' ≤ sigNeg A.toQuadraticMap' := by
  rw [quadratic_form_pullback]
  exact ⟨sigPos_comp_le _ _, sigPos_comp_le (-A.toQuadraticMap') P.mulVecLin⟩

section Examples

private theorem ncard_fin_two (p : Fin 2 → Prop) [DecidablePred p] :
    {i | p i}.ncard = (if p 0 then 1 else 0) + (if p 1 then 1 else 0) := by
  rw [Set.ncard_eq_toFinset_card' _, Set.toFinset_setOf, Finset.card_filter]
  have hone : (0 : Fin 1).succ = (1 : Fin 2) := by decide
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hone]

private theorem ncard_fin_three (p : Fin 3 → Prop) [DecidablePred p] :
    {i | p i}.ncard = (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) := by
  rw [Set.ncard_eq_toFinset_card' _, Set.toFinset_setOf, Finset.card_filter]
  have hone : (0 : Fin 2).succ = (1 : Fin 3) := by decide
  have htwo : (0 : Fin 1).succ.succ = (2 : Fin 3) := by decide
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hone, htwo, add_assoc]

private theorem inertia_two_diagonal (a b : ℝ) :
    inertia (Matrix.diagonal ![a, b]).toQuadraticMap' =
      ((if 0 < a then 1 else 0) + (if 0 < b then 1 else 0),
       (if a < 0 then 1 else 0) + (if b < 0 then 1 else 0),
       (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0)) := by
  rw [inertia_diagonal]
  simp only [ncard_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  split_ifs <;> rfl

private theorem inertia_three_diagonal (a b c : ℝ) :
    inertia (Matrix.diagonal ![a, b, c]).toQuadraticMap' =
      ((if 0 < a then 1 else 0) + (if 0 < b then 1 else 0) + (if 0 < c then 1 else 0),
       (if a < 0 then 1 else 0) + (if b < 0 then 1 else 0) + (if c < 0 then 1 else 0),
       (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) + (if c = 0 then 1 else 0)) := by
  rw [inertia_diagonal]
  simp only [ncard_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  split_ifs <;> rfl

private def planar_form : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 2; 2, 1]

private def planar_basis : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 1; 0, 1]

private def planar_new_form : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 3; 3, 6]

/-- The standard matrix, change-of-basis product, and direct coordinate substitution
of the two-variable quadratic form (ch10-ex01, ch10-ex01-answer). -/
theorem planar_change_of_basis (x y s t : ℝ) :
    planar_form.toQuadraticMap' ![x, y] = x ^ 2 + 4 * x * y + y ^ 2 ∧
      IsUnit planar_basis ∧ planar_basisᵀ * planar_form * planar_basis = planar_new_form ∧
      planar_form.toQuadraticMap' ![s + t, t] = s ^ 2 + 6 * s * t + 6 * t ^ 2 ∧
      planar_new_form.toQuadraticMap' ![s, t] = (s + 3 * t) ^ 2 - 3 * t ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [planar_form, Matrix.toQuadraticMap', Matrix.toLinearMap₂'_apply', Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
    ring
  · norm_num [planar_basis, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [planar_basis, planar_form, planar_new_form, Matrix.mul_apply, Fin.sum_univ_succ]
  · simp [planar_form, Matrix.toQuadraticMap', Matrix.toLinearMap₂'_apply', Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
    ring
  · simp [planar_new_form, Matrix.toQuadraticMap', Matrix.toLinearMap₂'_apply', Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
    ring

private def planar_square_coordinates : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -3; 0, 1]

/-- Completing the square gives one positive direction, one negative direction,
and no radical (ch10-ex01). No eigenvalue computation is used. -/
theorem planar_inertia_by_squares : inertia planar_form.toQuadraticMap' = (1, 1, 0) := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -3]
  have hb : planar_new_form.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have ha : planar_form.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hd : D.IsSymm := Matrix.isSymm_diagonal _
  have h₁ := planar_change_of_basis 0 0 0 0
  have h₂ : MatrixCongruent planar_new_form D := by
    refine ⟨planar_square_coordinates, ?_, ?_⟩
    · norm_num [planar_square_coordinates, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, Matrix.det_fin_two]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [D, planar_square_coordinates, planar_new_form, Matrix.mul_apply,
          Matrix.diagonal_apply, Fin.ext_iff, Fin.sum_univ_succ]
  calc
    inertia planar_form.toQuadraticMap' = inertia planar_new_form.toQuadraticMap' :=
      inertia_congruent ha hb ⟨planar_basis, h₁.2.1, h₁.2.2.1.symm⟩
    _ = inertia D.toQuadraticMap' := inertia_congruent hb hd h₂
    _ = _ := by norm_num [D, inertia_two_diagonal]

/-- The completed planar square is normalized with a = s + 3t and b = √3 t,
whose stated inverse recovers both original coordinates (ch10-ex01-answer). -/
theorem planar_unit_squares (s t : ℝ) :
    let a := s + 3 * t
    let b := Real.sqrt 3 * t
    planar_new_form.toQuadraticMap' ![s, t] = a ^ 2 - b ^ 2 ∧
      t = b / Real.sqrt 3 ∧ s = a - 3 * (b / Real.sqrt 3) := by
  intro a b
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have ht : b / Real.sqrt 3 = t := by
    dsimp [b]
    rw [mul_comm, mul_div_cancel_right₀ _ hn]
  refine ⟨?_, ht.symm, by rw [ht]; dsimp [a]; ring⟩
  rw [(planar_change_of_basis 0 0 s t).2.2.2.2]
  dsimp [a, b]
  rw [mul_pow, hs]

private def three_variable_form : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1, 1; 1, 0, -1; 1, -1, -3]

private def three_variable_coordinates : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, -1, 1; 0, 1, -2; 0, 0, 1]

/-- 「三元二次型的配方」. The literal polynomial, forward/inverse coordinate formulas
and diagonal standard form are verified over the real numbers. -/
theorem three_variable_squares (x y z a b c : ℝ) :
    three_variable_form.toQuadraticMap' ![x, y, z] =
      x ^ 2 + 2 * x * y + 2 * x * z - 2 * y * z - 3 * z ^ 2 ∧
      three_variable_form.toQuadraticMap' ![x, y, z] = (x + y + z) ^ 2 - (y + 2 * z) ^ 2 ∧
      three_variable_coordinates *ᵥ ![a, b, c] = ![a - b + c, b - 2 * c, c] ∧
      three_variable_coordinates *ᵥ ![x + y + z, y + 2 * z, z] = ![x, y, z] ∧
      IsUnit three_variable_coordinates ∧
      three_variable_coordinatesᵀ * three_variable_form * three_variable_coordinates =
        Matrix.diagonal ![1, -1, 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [three_variable_form, Matrix.toQuadraticMap', Matrix.toLinearMap₂'_apply',
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  · simp [three_variable_form, Matrix.toQuadraticMap', Matrix.toLinearMap₂'_apply',
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  · funext i
    fin_cases i <;>
      simp [three_variable_coordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    all_goals ring
  · funext i
    fin_cases i <;>
      simp [three_variable_coordinates, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    all_goals ring
  · norm_num [three_variable_coordinates, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      Matrix.det_fin_three, Matrix.cons_val_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [three_variable_form, three_variable_coordinates, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.ext_iff, Fin.sum_univ_succ, Matrix.cons_val_two]

theorem three_variable_inertia : inertia three_variable_form.toQuadraticMap' = (1, 1, 1) := by
  have ha : three_variable_form.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h := three_variable_squares 0 0 0 0 0 0
  rw [inertia_congruent ha (Matrix.isSymm_diagonal _)
    ⟨three_variable_coordinates, h.2.2.2.2.1, h.2.2.2.2.2.symm⟩]
  norm_num [inertia_three_diagonal]

/-- The radical of 「三元二次型的配方」 is exactly the line through (1, −2, 1).
Every vector in the radical has a unique scalar coefficient. -/
theorem three_variable_radical (x : Fin 3 → ℝ) :
    x ∈ three_variable_form.toQuadraticMap'.radical ↔
      ∃! t : ℝ, x = t • (![1, -2, 1] : Fin 3 → ℝ) := by
  have ha : three_variable_form.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [radical_symmetric_matrix _ ha, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    refine ⟨x 2, ?_, ?_⟩
    · have h₀ := congrFun h (0 : Fin 3)
      have h₁ := congrFun h (1 : Fin 3)
      norm_num [three_variable_form, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h₀ h₁
      funext i
      fin_cases i <;> simp [smul_eq_mul]
      all_goals linarith
    · intro t ht
      have h := congrFun ht (2 : Fin 3)
      simpa [smul_eq_mul, Matrix.cons_val_two] using h.symm
  · rintro ⟨t, rfl, _⟩
    funext i
    fin_cases i <;>
      simp [three_variable_form, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, smul_eq_mul]
    all_goals ring

/-- The squared terms can cancel away from the radical, as in the final check of
「三元二次型的配方」. -/
theorem three_variable_isotropic_not_radical :
    three_variable_form.toQuadraticMap' ![0,1,0] = 0 ∧
      (![0,1,0] : Fin 3 → ℝ) ∉ three_variable_form.toQuadraticMap'.radical := by
  constructor
  · norm_num [three_variable_form, Matrix.toQuadraticMap', Matrix.toLinearMap₂'_apply',
      Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · rw [three_variable_radical]
    rintro ⟨t, h, _⟩
    have h₀ := congrFun h (0 : Fin 3)
    have h₁ := congrFun h (1 : Fin 3)
    norm_num [smul_eq_mul] at h₀ h₁
    linarith

end Examples

section ParameterExample

private def parameter_form (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![t, 1, 0; 1, t, 0; 0, 0, 1]

private def parameter_coordinates : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / Real.sqrt 2, 1 / Real.sqrt 2, 0;
     1 / Real.sqrt 2, -1 / Real.sqrt 2, 0;
     0, 0, 1]

/-- The specified basis is orthonormal and diagonalizes the entire parameter
family with entries t+1, t−1, and 1 (ch10-ex02, ch10-ex02-answer). -/
theorem parameter_form_diagonalization (t x y z : ℝ) :
    (parameter_form t).toQuadraticMap' ![x, y, z] = t * (x ^ 2 + y ^ 2) + 2 * x * y + z ^ 2 ∧
      parameter_coordinatesᵀ * parameter_coordinates = 1 ∧
      parameter_coordinatesᵀ * parameter_form t * parameter_coordinates =
        Matrix.diagonal ![t + 1, t - 1, 1] := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp [parameter_form, Matrix.toQuadraticMap', Matrix.toLinearMap₂'_apply', Matrix.mulVec,
      dotProduct, Fin.sum_univ_succ]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [parameter_coordinates, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff,
        Fin.sum_univ_succ, Matrix.cons_val_two]
    all_goals field_simp [hn]
    all_goals nlinarith [hs]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [parameter_form, parameter_coordinates, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.ext_iff, Fin.sum_univ_succ, Matrix.cons_val_two]
    all_goals field_simp [hn]
    all_goals nlinarith [hs, congrArg (t * ·) hs]

/-- All five inertia cases of the parameter family (ch10-ex02, ch10-ex02-answer). -/
theorem parameter_inertia (t : ℝ) :
    let I := inertia (parameter_form t).toQuadraticMap'
    (t < -1 → I = (1, 2, 0)) ∧ (t = -1 → I = (1, 1, 1)) ∧
      (-1 < t → t < 1 → I = (2, 1, 0)) ∧ (t = 1 → I = (2, 0, 1)) ∧
      (1 < t → I = (3, 0, 0)) := by
  intro I
  have ha : (parameter_form t).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h := parameter_form_diagonalization t 0 0 0
  have hc : IsUnit parameter_coordinates :=
    (Matrix.isUnit_iff_isUnit_det _).2
      (Matrix.isUnit_det_of_left_inverse h.2.1)
  have hI : I = inertia (Matrix.diagonal ![t + 1, t - 1, 1]).toQuadraticMap' :=
    inertia_congruent ha (Matrix.isSymm_diagonal _) ⟨parameter_coordinates, hc, h.2.2.symm⟩
  rw [hI, inertia_three_diagonal]
  refine ⟨fun ht => ?_, fun ht => ?_, fun htl htr => ?_, fun ht => ?_, fun ht => ?_⟩
  · have ha : t + 1 < 0 := by linarith
    have hb : t - 1 < 0 := by linarith
    norm_num [ha, hb, not_lt_of_gt ha, not_lt_of_gt hb, ha.ne, hb.ne]
  · subst t
    norm_num
  · have ha : 0 < t + 1 := by linarith
    have hb : t - 1 < 0 := by linarith
    norm_num [ha, hb, not_lt_of_gt ha, not_lt_of_gt hb, ha.ne.symm, hb.ne]
  · subst t
    norm_num
  · have ha : 0 < t + 1 := by linarith
    have hb : 0 < t - 1 := by linarith
    norm_num [ha, hb, not_lt_of_gt ha, not_lt_of_gt hb, ha.ne.symm, hb.ne.symm]

/-- At the two singular parameters, the radical lines have the specified bases.
The equality of every vector with a unique multiple encodes both spanning and
linear independence (ch10-ex02-answer). -/
theorem parameter_radical_lines (x : Fin 3 → ℝ) :
    (x ∈ (parameter_form (-1)).toQuadraticMap'.radical ↔
      ∃! t : ℝ, x = t • (![1, 1, 0] : Fin 3 → ℝ)) ∧
    (x ∈ (parameter_form 1).toQuadraticMap'.radical ↔
      ∃! t : ℝ, x = t • (![1, -1, 0] : Fin 3 → ℝ)) := by
  have ha (t : ℝ) : (parameter_form t).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  simp only [radical_symmetric_matrix _ (ha _), LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor <;> constructor
  · intro hx
    refine ⟨x 0, ?_, ?_⟩
    · have h₀ := congrFun hx (0 : Fin 3)
      have h₂ := congrFun hx (2 : Fin 3)
      norm_num [parameter_form, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.cons_val_two] at h₀ h₂
      funext i
      fin_cases i <;> simp [smul_eq_mul]
      all_goals linarith
    · intro t ht
      simpa [smul_eq_mul] using (congrFun ht (0 : Fin 3)).symm
  · rintro ⟨t, rfl, _⟩
    funext i
    fin_cases i <;>
      norm_num [parameter_form, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, smul_eq_mul]
  · intro hx
    refine ⟨x 0, ?_, ?_⟩
    · have h₀ := congrFun hx (0 : Fin 3)
      have h₂ := congrFun hx (2 : Fin 3)
      norm_num [parameter_form, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.cons_val_two] at h₀ h₂
      funext i
      fin_cases i <;> simp [smul_eq_mul]
      all_goals linarith
    · intro t ht
      simpa [smul_eq_mul] using (congrFun ht (0 : Fin 3)).symm
  · rintro ⟨t, rfl, _⟩
    funext i
    fin_cases i <;>
      norm_num [parameter_form, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, smul_eq_mul]

/-- Both inequalities can be strict for the same nonzero matrix P
(ch10-ex03, ch10-ex03-answer). -/
theorem pullback_strict_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 0]
    P ≠ 0 ∧ Pᵀ * A * P = 0 ∧
      inertia A.toQuadraticMap' = (1, 1, 0) ∧
      inertia (Pᵀ * A * P).toQuadraticMap' = (0, 0, 2) := by
  intro A P
  have hzero : Pᵀ * A * P = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, P, Matrix.mul_apply, Matrix.diagonal_apply, Fin.ext_iff, Fin.sum_univ_succ]
  refine ⟨?_, hzero, ?_, ?_⟩
  · intro h
    have hz := congrFun (congrFun h (0 : Fin 2)) (0 : Fin 2)
    norm_num [P] at hz
  · norm_num [A, inertia_two_diagonal]
  · rw [hzero]
    have hD : (0 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [hD, inertia_two_diagonal]
    norm_num

end ParameterExample

section SimilarityExamples

private theorem trace_eq_of_similarity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h : IsConj A B) : A.trace = B.trace := by
  obtain ⟨U, hU⟩ := h
  change (U : Matrix ι ι ℝ) * A = B * (U : Matrix ι ι ℝ) at hU
  have hc : (U : Matrix ι ι ℝ) * A * (↑U⁻¹ : Matrix ι ι ℝ) = B := by
    simp [hU, Matrix.mul_assoc]
  rw [← hc, Matrix.trace_mul_comm ((U : Matrix ι ι ℝ) * A) (↑U⁻¹ : Matrix ι ι ℝ)]
  rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- 「合同不蕴含相似」 with the displayed diagonal matrices and congruence. -/
theorem congruent_not_similar_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, -1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    IsUnit P ∧ B = Pᵀ * A * P ∧ MatrixCongruent A B ∧ ¬ IsConj A B := by
  intro A B P
  have hP : IsUnit P := by
    norm_num [P, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      Matrix.det_diagonal, Fin.prod_univ_succ]
  have hAB : B = Pᵀ * A * P := by
    dsimp [A, B, P]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> norm_num
  refine ⟨hP, hAB, ⟨P, hP, hAB⟩, ?_⟩
  intro h
  have ht := trace_eq_of_similarity h
  norm_num [A, B, Matrix.trace_diagonal, Fin.sum_univ_succ] at ht

/-- The source's matrix A and −A are congruent via the displayed exchange-and-scale
matrix, and have different traces, so they are not similar (ch10-ex04-answer). -/
theorem negation_congruent_not_similar_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -2]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, Real.sqrt 2; 1 / Real.sqrt 2, 0]
    IsUnit P ∧ -A = Pᵀ * A * P ∧ MatrixCongruent A (-A) ∧ ¬ IsConj A (-A) := by
  intro A P
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  have hP : IsUnit P := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp [P, hn]
  have hPA : -A = Pᵀ * A * P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, P, Matrix.mul_apply, Matrix.diagonal_apply, Fin.ext_iff, Fin.sum_univ_succ]
    all_goals field_simp [hn]
    all_goals nlinarith [hs]
  refine ⟨hP, hPA, ⟨P, hP, hPA⟩, ?_⟩
  intro h
  have ht := trace_eq_of_similarity h
  rw [Matrix.trace_neg] at ht
  norm_num [A, Matrix.trace_diagonal, Fin.sum_univ_succ] at ht

end SimilarityExamples

section Classification

private theorem weighted_signatures {ι : Type*} [Fintype ι] (w : ι → SignType) :
    inertia (weightedSumSquares ℝ (fun i => (w i : ℝ))) =
      ((w ⁻¹' {(1 : SignType)}).ncard, (w ⁻¹' {(-1 : SignType)}).ncard,
        (w ⁻¹' {(0 : SignType)}).ncard) := by
  rw [inertia, QuadraticForm.sigPos_weightedSumSquares, QuadraticForm.sigNeg_weightedSumSquares,
    QuadraticForm.radical_weightedSumSquares, Pi.dim_spanSubset]
  have hp : {i | 0 < (w i : ℝ)} = w ⁻¹' {(1 : SignType)} := by
    ext i
    cases h : w i <;> simp [h]
  have hn : {i | (w i : ℝ) < 0} = w ⁻¹' {(-1 : SignType)} := by
    ext i
    cases h : w i <;> simp [h]
  have hz : {i | (w i : ℝ) = 0} = w ⁻¹' {(0 : SignType)} := by
    ext i
    cases h : w i <;> simp [h]
  rw [hp, hn, hz]

private theorem weighted_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w : ι → ℝ) (v : κ → ℝ) (e : ι ≃ κ) (h : ∀ i, v (e i) = w i) :
    Equivalent (weightedSumSquares ℝ w) (weightedSumSquares ℝ v) := by
  let el := LinearEquiv.funCongrLeft ℝ ℝ e.symm
  refine ⟨{ el with map_app' := fun x => ?_ }⟩
  simp only [weightedSumSquares_apply]
  refine Fintype.sum_equiv e.symm _ _ fun j => ?_
  have hval := h (e.symm j)
  rw [Equiv.apply_symm_apply] at hval
  change v j • (x (e.symm j) * x (e.symm j)) = w (e.symm j) • (x (e.symm j) * x (e.symm j))
  rw [hval]

/-- Two finite-dimensional real quadratic forms are equivalent precisely when
their inertia triples agree. The converse matches the three sign fibers in
their normalized diagonal representations. -/
theorem equivalent_iff_inertia {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (Q : QuadraticForm ℝ V) (T : QuadraticForm ℝ W) :
    Equivalent Q T ↔ inertia Q = inertia T := by
  classical
  refine ⟨inertia_equivalent, fun h => ?_⟩
  obtain ⟨w, hw⟩ := Q.equivalent_signType_weighted_sum_squared
  obtain ⟨v, hv⟩ := T.equivalent_signType_weighted_sum_squared
  rw [inertia_equivalent hw, inertia_equivalent hv, weighted_signatures, weighted_signatures] at h
  have hf (s : SignType) : (w ⁻¹' {s}).ncard = (v ⁻¹' {s}).ncard := by
    cases s
    · exact congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h
    · exact congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) h
    · exact congrArg (fun t : ℕ × ℕ × ℕ => t.1) h
  let fibers (s : SignType) : (w ⁻¹' {s}) ≃ (v ⁻¹' {s}) :=
    Fintype.equivOfCardEq (by simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hf s)
  let e := Equiv.ofPreimageEquiv fibers
  have hmid : Equivalent (weightedSumSquares ℝ (fun i => (w i : ℝ)))
      (weightedSumSquares ℝ (fun i => (v i : ℝ))) :=
    weighted_reindex _ _ e (fun i => congrArg (fun s : SignType => (s : ℝ))
      (Equiv.ofPreimageEquiv_map fibers i))
  exact hw.trans (hmid.trans hv.symm)

/-- The matrix form of Sylvester's congruence criterion. -/
theorem congruent_iff_inertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    MatrixCongruent A B ↔ inertia A.toQuadraticMap' = inertia B.toQuadraticMap' :=
  (congruent_iff_forms_equivalent hA hB).trans (equivalent_iff_inertia _ _)

private theorem ncard_fin_interval {n l k : ℕ} (h : l + k ≤ n) :
    {i : Fin n | l ≤ i.val ∧ i.val < l + k}.ncard = k := by
  let e : {i : Fin n // l ≤ i.val ∧ i.val < l + k} ≃ Fin k :=
    { toFun := fun i => ⟨i.val.val - l, by have := i.property; omega⟩
      invFun := fun j => ⟨⟨l + j.val, by have := j.isLt; omega⟩, by
        change l ≤ l + j.val ∧ l + j.val < l + k
        have := j.isLt
        exact ⟨by omega, by omega⟩⟩
      left_inv := fun i => by
        apply Subtype.ext
        apply Fin.ext
        have := i.property
        dsimp
        omega
      right_inv := fun j => by
        apply Fin.ext
        dsimp
        omega }
  exact (Nat.card_congr e).trans (Nat.card_fin k)

/-- In the ordered standard form, the positive coordinates come first, followed
by the negative coordinates and then the zero coordinates. -/
def ordered_sign_weights (n p m : ℕ) (i : Fin n) : ℝ :=
  if i.val < p then 1 else if i.val < p + m then -1 else 0

theorem inertia_ordered_sign_diagonal {n p m r : ℕ} (h : p + m + r = n) :
    inertia (Matrix.diagonal (ordered_sign_weights n p m)).toQuadraticMap' = (p, m, r) := by
  rw [inertia_diagonal]
  have hp : {i | 0 < ordered_sign_weights n p m i} = {i : Fin n | 0 ≤ i.val ∧ i.val < 0 + p} := by
    ext i
    simp only [Set.mem_setOf_eq, ordered_sign_weights]
    split_ifs <;> norm_num <;> omega
  have hm : {i | ordered_sign_weights n p m i < 0} = {i : Fin n | p ≤ i.val ∧ i.val < p + m} := by
    ext i
    simp only [Set.mem_setOf_eq, ordered_sign_weights]
    split_ifs <;> norm_num <;> omega
  have hr : {i | ordered_sign_weights n p m i = 0} =
      {i : Fin n | p + m ≤ i.val ∧ i.val < p + m + r} := by
    ext i
    have hi := i.isLt
    simp only [Set.mem_setOf_eq, ordered_sign_weights]
    split_ifs <;> norm_num <;> omega
  rw [hp, hm, hr, ncard_fin_interval (by omega), ncard_fin_interval (by omega),
    ncard_fin_interval (by omega)]

/-- 「符号标准形」 with ordered positive, negative, and zero diagonal blocks.
The change-of-coordinate matrix is invertible also in dimension zero. -/
theorem exists_ordered_sign_congruence {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) :
    ∃ p m r : ℕ, p + m + r = n ∧
      ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ Pᵀ * A * P =
        Matrix.diagonal (ordered_sign_weights n p m) := by
  let p := sigPos A.toQuadraticMap'
  let m := sigNeg A.toQuadraticMap'
  let r := finrank ℝ A.toQuadraticMap'.radical
  have h : p + m + r = n := by
    simpa [p, m, r] using QuadraticForm.sigPos_add_sigNeg_add_radical (Q := A.toQuadraticMap')
  let J := Matrix.diagonal (ordered_sign_weights n p m)
  have hJ : inertia J.toQuadraticMap' = (p, m, r) := inertia_ordered_sign_diagonal h
  have hc : MatrixCongruent A J := (congruent_iff_inertia hA (Matrix.isSymm_diagonal _)).mpr hJ.symm
  obtain ⟨P, hP, he⟩ := hc
  exact ⟨p, m, r, h, P, hP, he.symm⟩

/-- The congruence part of the criterion for A and −A (ch10-ex04). -/
theorem congruent_neg_iff_equal_indices {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    MatrixCongruent A (-A) ↔ sigPos A.toQuadraticMap' = sigNeg A.toQuadraticMap' := by
  have hneg : (-A).IsSymm := by simpa [Matrix.IsSymm] using congrArg Neg.neg hA.eq
  have hQ : (-A).toQuadraticMap' = -A.toQuadraticMap' := by
    simp [Matrix.toQuadraticMap']
  rw [congruent_iff_inertia hA hneg, hQ, inertia, inertia, sigPos_neg, sigNeg_neg]
  have hrad : (-A.toQuadraticMap').radical = A.toQuadraticMap'.radical := by
    ext x
    simp [QuadraticMap.mem_radical_iff']
  rw [hrad]
  constructor
  · exact fun h => congrArg Prod.fst h
  · intro h
    simp [h]

end Classification

section SimilarSymmetric

private theorem real_hermitian_of_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) : A.IsHermitian := by
  change Aᴴ = A
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial]

private theorem charpoly_of_isConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h : IsConj A B) : A.charpoly = B.charpoly := by
  obtain ⟨U, hU⟩ := h
  change (U : Matrix ι ι ℝ) * A = B * (U : Matrix ι ι ℝ) at hU
  have hc : (U : Matrix ι ι ℝ) * A * (↑U⁻¹ : Matrix ι ι ℝ) = B := by
    simp [hU, Matrix.mul_assoc]
  rw [← hc, Matrix.charpoly_units_conj]

/-- Similar real symmetric matrices have an explicit orthogonal congruence witness.
Matching characteristic polynomials lets the two orthonormal eigenbases have the
same diagonal coefficients, with all eigenvalue multiplicities preserved. -/
theorem orthogonal_congruence_of_same_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : A.charpoly = B.charpoly) :
    ∃ P : Matrix ι ι ℝ, Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧ B = Pᵀ * A * P := by
  let ha := real_hermitian_of_symmetric hA
  let hb := real_hermitian_of_symmetric hB
  let U := ha.eigenvectorUnitary
  let V := hb.eigenvectorUnitary
  let P : Matrix.unitaryGroup ι ℝ := U * star V
  have he := (ha.eigenvalues_eq_eigenvalues_iff (hB := hb)).2 h
  have hstar : (star P : Matrix ι ι ℝ) = (P : Matrix ι ι ℝ)ᵀ := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨↑P, hstar ▸ Unitary.coe_star_mul_self P, hstar ▸ Unitary.coe_mul_star_self P, ?_⟩
  rw [← hstar]
  change B = Unitary.conjStarAlgAut ℝ _ (star P) A
  have hP : star P = V * star U := by simp [P, StarMul.star_mul]
  rw [hP, Unitary.conjStarAlgAut_mul_apply, ha.conjStarAlgAut_star_eigenvectorUnitary, he]
  exact hb.spectral_theorem

/-- 「实对称矩阵的相似蕴含合同」. The same change of basis is orthogonal. -/
theorem symmetric_similar_orthogonally_congruent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h : IsConj A B) :
    ∃ P : Matrix ι ι ℝ, Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧ B = Pᵀ * A * P :=
  orthogonal_congruence_of_same_charpoly hA hB (charpoly_of_isConj h)

private theorem symmetric_similar_iff_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    IsConj A B ↔ A.charpoly = B.charpoly := by
  refine ⟨charpoly_of_isConj, fun h => ?_⟩
  obtain ⟨P, hleft, hright, hAB⟩ := orthogonal_congruence_of_same_charpoly hA hB h
  let U : (Matrix ι ι ℝ)ˣ := ⟨P, Pᵀ, hright, hleft⟩
  refine ⟨U⁻¹, ?_⟩
  change Pᵀ * A = B * Pᵀ
  rw [hAB, Matrix.mul_assoc (Pᵀ * A), hright, Matrix.mul_one]

private theorem roots_charpoly_neg_of_symmetric {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    (-A).charpoly.roots = A.charpoly.roots.map (fun x => -x) := by
  let ha := real_hermitian_of_symmetric hA
  let U := ha.eigenvectorUnitary
  let w : ι → ℝ := RCLike.ofReal ∘ ha.eigenvalues
  let D : Matrix ι ι ℝ := Matrix.diagonal w
  have hA' : A = (U : Matrix ι ι ℝ) * D * (star U : Matrix ι ι ℝ) :=
    ha.spectral_theorem
  have hN : -A = (U : Matrix ι ι ℝ) * (-D) * (star U : Matrix ι ι ℝ) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, ← hA']
  have hp : (-A).charpoly = (-D).charpoly := by
    rw [hN, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [hp, show -D = Matrix.diagonal (-w) by simp [D], Matrix.charpoly_diagonal,
    Polynomial.roots_prod]
  · rw [ha.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    simp [w]
  · exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)

/-- The similarity part of ch10-ex04. The multiplicity of each nonzero real
eigenvalue equals that of its negative exactly when A and −A are similar. -/
theorem similar_neg_iff_balanced_multiplicities {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm) :
    IsConj A (-A) ↔ ∀ t : ℝ, t ≠ 0 →
      A.charpoly.roots.count t = A.charpoly.roots.count (-t) := by
  have hN : (-A).IsSymm := by simpa [Matrix.IsSymm] using congrArg Neg.neg hA.eq
  have hcount (t : ℝ) : (-A).charpoly.roots.count t = A.charpoly.roots.count (-t) := by
    rw [roots_charpoly_neg_of_symmetric A hA]
    simpa only [neg_neg] using Multiset.count_map_eq_count' (fun x : ℝ => -x) A.charpoly.roots
      neg_injective (-t)
  rw [symmetric_similar_iff_charpoly hA hN]
  constructor
  · intro h t _
    exact (congrArg (fun p : ℝ[X] => p.roots.count t) h).trans (hcount t)
  · intro h
    have hr : A.charpoly.roots = (-A).charpoly.roots := by
      ext t
      rw [hcount]
      by_cases ht : t = 0
      · simp [ht]
      · exact h t ht
    let ha := real_hermitian_of_symmetric hA
    let hn := real_hermitian_of_symmetric hN
    calc
      A.charpoly = _ := ha.splits_charpoly.eq_prod_roots_of_monic A.charpoly_monic
      _ = _ := by rw [hr]
      _ = (-A).charpoly := (hn.splits_charpoly.eq_prod_roots_of_monic (-A).charpoly_monic).symm

end SimilarSymmetric

section SemidefiniteSubspaces

private abbrev BlockIndex (p m r : ℕ) := Fin p ⊕ (Fin m ⊕ Fin r)

private def block_signs (p m r : ℕ) : BlockIndex p m r → SignType :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => -1) (fun _ => 0))

private def block_form (p m r : ℕ) : QuadraticForm ℝ (BlockIndex p m r → ℝ) :=
  weightedSumSquares ℝ (fun i => (block_signs p m r i : ℝ))

private theorem block_form_apply {p m r : ℕ} (x : BlockIndex p m r → ℝ) :
    block_form p m r x =
      (∑ i : Fin p, x (.inl i) ^ 2) - ∑ j : Fin m, x (.inr (.inl j)) ^ 2 := by
  simp [block_form, block_signs, weightedSumSquares_apply, Fintype.sum_sum_type,
    smul_eq_mul, Finset.sum_neg_distrib, pow_two, sub_eq_add_neg]

private theorem block_form_inertia (p m r : ℕ) : inertia (block_form p m r) = (p, m, r) := by
  rw [block_form, weighted_signatures]
  let plus : Fin p → BlockIndex p m r := Sum.inl
  let minus : Fin m → BlockIndex p m r := fun j => .inr (.inl j)
  let zero : Fin r → BlockIndex p m r := fun j => .inr (.inr j)
  have hp : block_signs p m r ⁻¹' {(1 : SignType)} = Set.range plus := by
    ext x
    rcases x with i | (j | k) <;> simp [block_signs, plus]
  have hm : block_signs p m r ⁻¹' {(-1 : SignType)} = Set.range minus := by
    ext x
    rcases x with i | (j | k) <;> simp [block_signs, minus]
  have hr : block_signs p m r ⁻¹' {(0 : SignType)} = Set.range zero := by
    ext x
    rcases x with i | (j | k) <;> simp [block_signs, zero]
  have hi_pos : Function.Injective plus := Sum.inl_injective
  have hi_neg : Function.Injective minus := Sum.inr_injective.comp Sum.inl_injective
  have hi_zero : Function.Injective zero := Sum.inr_injective.comp Sum.inr_injective
  rw [hp, hm, hr, Set.ncard_range_of_injective hi_pos, Set.ncard_range_of_injective hi_neg,
    Set.ncard_range_of_injective hi_zero]
  simp

private def pad_zeros {k n : ℕ} (x : Fin k → ℝ) (i : Fin n) : ℝ :=
  if hi : i.val < k then x ⟨i.val, hi⟩ else 0

private theorem pad_zeros_castLE {k n : ℕ} (h : k ≤ n) (x : Fin k → ℝ) (i : Fin k) :
    pad_zeros x (Fin.castLE h i) = x i := by
  simp [pad_zeros, i.isLt]

private theorem sum_sq_pad_zeros {k n : ℕ} (h : k ≤ n) (x : Fin k → ℝ) :
    (∑ i : Fin n, pad_zeros x i ^ 2) = ∑ i : Fin k, x i ^ 2 := by
  let s := (Finset.univ : Finset (Fin k)).map (Fin.castLEEmb h)
  calc
    (∑ i : Fin n, pad_zeros x i ^ 2) = ∑ i ∈ s, pad_zeros x i ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
      have hb : ¬ i.val < k := by
        intro hik
        apply hi
        exact Finset.mem_map.mpr ⟨⟨i.val, hik⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [pad_zeros, hb]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      change pad_zeros x (Fin.castLE h i) ^ 2 = _
      rw [pad_zeros_castLE]

private theorem nonnegative_block_witness (p m r : ℕ) :
    ∃ U : Submodule ℝ (BlockIndex p m r → ℝ), finrank ℝ U = p + r ∧
      ∀ x ∈ U, 0 ≤ block_form p m r x := by
  let f : ((Fin p → ℝ) × (Fin r → ℝ)) →ₗ[ℝ] (BlockIndex p m r → ℝ) :=
    { toFun x := Sum.elim x.1 (Sum.elim 0 x.2)
      map_add' x y := by funext i; rcases i with i | (j | k) <;> simp
      map_smul' a x := by funext i; rcases i with i | (j | k) <;> simp }
  have hf : Function.Injective f := by
    intro x y h
    exact Prod.ext (funext fun i => congrFun h (.inl i))
      (funext fun j => congrFun h (.inr (.inr j)))
  refine ⟨f.range, ?_, ?_⟩
  · simpa [Module.finrank_prod] using LinearMap.finrank_range_of_inj hf
  · rintro x ⟨y, rfl⟩
    rw [block_form_apply]
    change 0 ≤ (∑ i : Fin p, y.1 i ^ 2) - ∑ _ : Fin m, (0 : ℝ) ^ 2
    simpa using Finset.sum_nonneg (fun i _ => sq_nonneg (y.1 i))

private theorem zero_block_witness (p m r : ℕ) :
    ∃ U : Submodule ℝ (BlockIndex p m r → ℝ), finrank ℝ U = r + min p m ∧
      ∀ x ∈ U, block_form p m r x = 0 := by
  let k := min p m
  let f : ((Fin k → ℝ) × (Fin r → ℝ)) →ₗ[ℝ] (BlockIndex p m r → ℝ) :=
    { toFun x := Sum.elim (pad_zeros x.1) (Sum.elim (pad_zeros x.1) x.2)
      map_add' x y := by
        funext i
        rcases i with i | (j | r)
        · by_cases h : i.val < k <;> simp [pad_zeros, h]
        · by_cases h : j.val < k <;> simp [pad_zeros, h]
        · rfl
      map_smul' a x := by
        funext i
        rcases i with i | (j | r)
        · by_cases h : i.val < k <;> simp [pad_zeros, h]
        · by_cases h : j.val < k <;> simp [pad_zeros, h]
        · rfl }
  have hp : k ≤ p := min_le_left p m
  have hm : k ≤ m := min_le_right p m
  have hf : Function.Injective f := by
    intro x y h
    refine Prod.ext (funext fun i => ?_) (funext fun j => congrFun h (.inr (.inr j)))
    have hi : pad_zeros x.1 (Fin.castLE hp i) = pad_zeros y.1 (Fin.castLE hp i) :=
      congrFun h (.inl (Fin.castLE hp i))
    simpa only [pad_zeros_castLE] using hi
  refine ⟨f.range, ?_, ?_⟩
  · simpa [Module.finrank_prod, k, Nat.add_comm] using LinearMap.finrank_range_of_inj hf
  · rintro x ⟨y, rfl⟩
    rw [block_form_apply]
    change (∑ i : Fin p, pad_zeros y.1 i ^ 2) - (∑ j : Fin m, pad_zeros y.1 j ^ 2) = 0
    rw [sum_sq_pad_zeros hp, sum_sq_pad_zeros hm, sub_self]

/-- The upper bound for a nonnegative subspace in the final exercise (ch10-ex05). -/
theorem finrank_le_nonnegative_subspace {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) {U : Submodule ℝ V} (hU : ∀ x ∈ U, 0 ≤ Q x) :
    finrank ℝ U ≤ sigPos Q + finrank ℝ Q.radical := by
  have hS := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hb := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -Q)
    (V := U) (fun x hx => by simpa using hU x hx)
  rw [sigPos_neg] at hb
  omega

/-- The upper bound for a subspace on which the quadratic form is identically zero
(ch10-ex05). It is the smaller of the two sign bounds, plus the radical. -/
theorem finrank_le_zero_subspace {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) {U : Submodule ℝ V} (hU : ∀ x ∈ U, Q x = 0) :
    finrank ℝ U ≤ finrank ℝ Q.radical + min (sigPos Q) (sigNeg Q) := by
  have hS := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hb := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := Q)
    (V := U) (fun x hx => by simp [hU x hx])
  have ha := finrank_le_nonnegative_subspace Q (U := U) (fun x hx => by simp [hU x hx])
  omega

/-- Both bounds in ch10-ex05 are attained. For the zero subspace, the same free
vector is inserted into the positive and negative blocks, with zeros appended,
and the radical coordinates remain free. -/
theorem attained_nonnegative_and_zero_dimensions {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) :
    (∃ U : Submodule ℝ V, finrank ℝ U = sigPos Q + finrank ℝ Q.radical ∧ ∀ x ∈ U, 0 ≤ Q x) ∧
      ∃ U : Submodule ℝ V, finrank ℝ U = finrank ℝ Q.radical + min (sigPos Q) (sigNeg Q) ∧
        ∀ x ∈ U, Q x = 0 := by
  let p := sigPos Q
  let m := sigNeg Q
  let r := finrank ℝ Q.radical
  have hI : inertia (block_form p m r) = inertia Q := block_form_inertia p m r
  obtain ⟨e⟩ := (equivalent_iff_inertia (block_form p m r) Q).mpr hI
  obtain ⟨U₁, h₁, hU₁⟩ := nonnegative_block_witness p m r
  obtain ⟨U₂, h₂, hU₂⟩ := zero_block_witness p m r
  constructor
  · refine ⟨U₁.map e.toLinearMap, (LinearEquiv.finrank_map_eq e.toLinearEquiv U₁).trans h₁, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    change 0 ≤ Q (e y)
    rw [e.map_app]
    exact hU₁ y hy
  · refine ⟨U₂.map e.toLinearMap, (LinearEquiv.finrank_map_eq e.toLinearEquiv U₂).trans h₂, ?_⟩
    rintro x ⟨y, hy, rfl⟩
    change Q (e y) = 0
    rw [e.map_app]
    exact hU₂ y hy

/-- The maximum dimensions in ch10-ex05, including both attaining subspaces. -/
theorem maximal_nonnegative_and_zero_dimensions {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) :
    IsGreatest {d | ∃ U : Submodule ℝ V, finrank ℝ U = d ∧ ∀ x ∈ U, 0 ≤ Q x}
        (sigPos Q + finrank ℝ Q.radical) ∧
      IsGreatest {d | ∃ U : Submodule ℝ V, finrank ℝ U = d ∧ ∀ x ∈ U, Q x = 0}
        (finrank ℝ Q.radical + min (sigPos Q) (sigNeg Q)) := by
  obtain ⟨hpos, hzero⟩ := attained_nonnegative_and_zero_dimensions Q
  refine ⟨⟨hpos, ?_⟩, ⟨hzero, ?_⟩⟩
  · rintro _ ⟨U, rfl, hU⟩
    exact finrank_le_nonnegative_subspace Q hU
  · rintro _ ⟨U, rfl, hU⟩
    exact finrank_le_zero_subspace Q hU

end SemidefiniteSubspaces

end

end MathLibrary.LinearAlgebra.QuadraticForms
