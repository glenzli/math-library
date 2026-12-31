import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option warningAsError true

open Matrix
open scoped BigOperators

namespace MathLibrary.NetworkFlow.TutteMatrix.AlternatingRank

universe u

variable {K : Type*} [Field K]

/-- Alternating matrices are skew-transpose and have zero diagonal even in characteristic two. -/
structure IsAlternating {I : Type*} (A : Matrix I I K) : Prop where
  skew : ∀ i j, A j i = -(A i j)
  diagonal : ∀ i, A i i = 0

private def submoduleProdEquiv {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module K X] [Module K Y]
    (p : Submodule K X) (q : Submodule K Y) : (p.prod q : Submodule K (X × Y)) ≃ₗ[K] p × q where
  toFun x := (⟨x.val.1, x.property.1⟩, ⟨x.val.2, x.property.2⟩)
  invFun x := ⟨(x.1.val, x.2.val), x.1.property, x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem rank_diagonal_blocks {I J U W : Type*} [Fintype I] [Fintype J] [Fintype U] [Fintype W]
    (A : Matrix I U K) (B : Matrix J W K) : (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  classical
  let eIn := LinearEquiv.sumPiEquivProdPi K U W (fun _ => K)
  let eOut := LinearEquiv.sumPiEquivProdPi K I J (fun _ => K)
  have he : (fromBlocks A 0 0 B).mulVecLin = eOut.symm.toLinearMap.comp
      ((A.mulVecLin.prodMap B.mulVecLin).comp eIn.toLinearMap) := by
    apply LinearMap.ext
    intro x
    ext (i | j) <;> simp [eIn, eOut, Matrix.fromBlocks_mulVec, Function.comp_def]
  unfold Matrix.rank
  rw [he, LinearMap.range_comp, LinearEquiv.finrank_map_eq,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr eIn.surjective), LinearMap.range_prodMap]
  exact (submoduleProdEquiv A.mulVecLin.range B.mulVecLin.range).finrank_eq.trans Module.finrank_prod

private def skewTwo (b : K) : Matrix (Fin 2) (Fin 2) K := !![0, b; -b, 0]

private def inverseSkewTwo (b : K) : Matrix (Fin 2) (Fin 2) K := !![0, -b⁻¹; b⁻¹, 0]

private theorem skewTwo_det (b : K) : (skewTwo b).det = b ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [skewTwo, pow_two]

@[implicit_reducible] private def skewTwoInvertible (b : K) (hb : b ≠ 0) : Invertible (skewTwo b) where
  invOf := inverseSkewTwo b
  invOf_mul_self := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skewTwo, inverseSkewTwo, Matrix.mul_apply, Fin.sum_univ_two, hb]
  mul_invOf_self := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [skewTwo, inverseSkewTwo, Matrix.mul_apply, Fin.sum_univ_two, hb]

private def skewSchur {W : Type*} (b : K) (C : Matrix (Fin 2) W K) (D : Matrix W W K) : Matrix W W K :=
  D + Cᵀ * inverseSkewTwo b * C

private theorem skew_schur_alternating {W : Type*} (b : K) (C : Matrix (Fin 2) W K) {D : Matrix W W K}
    (h : IsAlternating D) : IsAlternating (skewSchur b C D) := by
  constructor
  · intro i j
    simp [skewSchur, inverseSkewTwo, Matrix.mul_apply, Fin.sum_univ_two, h.skew i j]
    ring
  · intro i
    simp [skewSchur, inverseSkewTwo, Matrix.mul_apply, Fin.sum_univ_two, h.diagonal i]
    ring

private theorem rank_pivot_blocks {W : Type*} [Fintype W] (b : K) (hb : b ≠ 0)
    (C : Matrix (Fin 2) W K) (D : Matrix W W K) :
    (fromBlocks (skewTwo b) C (-Cᵀ) D).rank = 2 + (skewSchur b C D).rank := by
  classical
  letI := skewTwoInvertible b hb
  have hL : IsUnit (fromBlocks (1 : Matrix (Fin 2) (Fin 2) K) 0 ((-Cᵀ) * ⅟(skewTwo b)) (1 : Matrix W W K)).det := by
    simp
  have hR : IsUnit (fromBlocks (1 : Matrix (Fin 2) (Fin 2) K) (⅟(skewTwo b) * C) 0 (1 : Matrix W W K)).det := by
    simp
  have hS : D - (-Cᵀ) * ⅟(skewTwo b) * C = skewSchur b C D := by
    change D - (-Cᵀ) * inverseSkewTwo b * C = _
    rw [Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add]
    rfl
  have hB : IsUnit (skewTwo b) := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [skewTwo_det]; exact (isUnit_iff_ne_zero.mpr hb).pow _)
  rw [Matrix.fromBlocks_eq_of_invertible₁₁, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hR,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hL, hS, rank_diagonal_blocks, Matrix.rank_of_isUnit _ hB, Fintype.card_fin]

private noncomputable def pairEquiv {I : Type u} [DecidableEq I] (i j : I) (h : i ≠ j) :
    Fin 2 ≃ ({i, j} : Finset I) := by
  let f (u : Fin 2) : ({i, j} : Finset I) := if u = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    fin_cases x <;> fin_cases y <;> simp_all [f, h.symm]
  · rintro ⟨x, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

private abbrev OutsidePair {I : Type u} [DecidableEq I] (i j : I) := {x : I // x ∉ ({i, j} : Finset I)}

private noncomputable def pivotEquiv {I : Type u} [DecidableEq I] (i j : I) (h : i ≠ j) :
    Fin 2 ⊕ OutsidePair i j ≃ I := by
  classical
  have e : (↑({i, j} : Finset I) : Set I) ⊕ OutsidePair i j ≃ I :=
    Equiv.Set.sumCompl (↑({i, j} : Finset I) : Set I)
  exact (Equiv.sumCongr (pairEquiv i j h) (Equiv.refl (OutsidePair i j))).trans e

private noncomputable def extendedPairEquiv {I : Type u} [DecidableEq I] (i j : I) (h : i ≠ j)
    (U : Finset (OutsidePair i j)) : Fin 2 ⊕ U ≃ ↥(({i, j} : Finset I) ∪ U.image Subtype.val) := by
  let e := pivotEquiv i j h
  let f : Fin 2 ⊕ U → I := fun x => e (Sum.map id Subtype.val x)
  let g : Fin 2 ⊕ U → ↑(({i, j} : Finset I) ∪ U.image Subtype.val)
    | .inl a => ⟨f (.inl a), Finset.mem_union_left _ ((pairEquiv i j h a).property)⟩
    | .inr a => ⟨f (.inr a), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a.val, a.property, rfl⟩)⟩
  have val_g (x : Fin 2 ⊕ U) : (g x).val = f x := by cases x <;> rfl
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro x y he
    have hxy : f x = f y := (val_g x).symm.trans ((congrArg Subtype.val he).trans (val_g y))
    have hx : Sum.map id Subtype.val x = Sum.map id Subtype.val y := e.injective hxy
    exact Sum.map_injective.mpr ⟨Function.injective_id, Subtype.val_injective⟩ hx
  · rintro ⟨x, hx⟩
    rcases Finset.mem_union.mp hx with hp | hU
    · let a := (pairEquiv i j h).symm ⟨x, hp⟩
      refine ⟨Sum.inl a, Subtype.ext ?_⟩
      exact (val_g (Sum.inl a)).trans (congrArg (fun u : ({i, j} : Finset I) => u.val)
        ((pairEquiv i j h).apply_symm_apply ⟨x, hp⟩))
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hU
      exact ⟨Sum.inr ⟨w, hw⟩, rfl⟩

private theorem skew_schur_submatrix {W U : Type*} (b : K) (C : Matrix (Fin 2) W K) (D : Matrix W W K)
    (g : U → W) : (skewSchur b C D).submatrix g g =
      skewSchur b (C.submatrix id g) (D.submatrix g g) := by
  ext i j
  simp [skewSchur, Matrix.mul_apply, Fin.sum_univ_two, Matrix.submatrix_apply]

private theorem rank_principal_aux : ∀ (n : ℕ) (I : Type u) [Fintype I] [DecidableEq I] (A : Matrix I I K),
    Fintype.card I = n → IsAlternating A →
      Even A.rank ∧ ∃ U : Finset I, U.card = A.rank ∧ (A.submatrix (fun x : U => x.val) Subtype.val).det ≠ 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I _ _ A hI hA
    classical
    by_cases hz : A = 0
    · subst A
      simp only [Matrix.rank_zero]
      refine ⟨by decide, ∅, rfl, ?_⟩
      simp
    · have hNZ : ∃ i j, A i j ≠ 0 := by
        by_contra! hzero
        apply hz
        ext i j
        exact hzero i j
      obtain ⟨i, j, hb⟩ := hNZ
      have hij : i ≠ j := fun he => hb (he ▸ hA.diagonal i)
      let b := A i j
      let W := OutsidePair i j
      let e := pivotEquiv i j hij
      let C : Matrix (Fin 2) W K := A.submatrix (fun a => e (.inl a)) Subtype.val
      let D : Matrix W W K := A.submatrix Subtype.val Subtype.val
      let T := skewSchur b C D
      have hFull : A.submatrix e e = fromBlocks (skewTwo b) C (-Cᵀ) D := by
        ext (a | a) (c | c)
        · fin_cases a <;> fin_cases c
          · exact hA.diagonal i
          · rfl
          · exact hA.skew i j
          · exact hA.diagonal j
        · rfl
        · exact hA.skew (e (.inl c)) a.val
        · rfl
      have hRank : A.rank = 2 + T.rank := by
        rw [← Matrix.rank_submatrix A e e, hFull]
        exact rank_pivot_blocks b hb C D
      have hW : Fintype.card W < n := by
        have h := Fintype.card_congr e
        change Fintype.card (Fin 2 ⊕ W) = Fintype.card I at h
        rw [Fintype.card_sum, Fintype.card_fin, hI] at h
        omega
      have hD : IsAlternating D := ⟨fun x y => hA.skew x.val y.val, fun x => hA.diagonal x.val⟩
      obtain ⟨hEven, U, hu, hDet⟩ := ih (Fintype.card W) hW W T rfl (skew_schur_alternating b C hD)
      let P : Finset I := {i, j} ∪ U.image Subtype.val
      let eP : Fin 2 ⊕ U ≃ P := extendedPairEquiv i j hij U
      have hCard : P.card = A.rank := by
        have h := Fintype.card_congr eP
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Fintype.card_coe, hu] at h
        exact h.symm.trans hRank.symm
      refine ⟨hRank.symm ▸ (show Even (2 : ℕ) from by decide).add hEven, P, hCard, ?_⟩
      let M : Matrix P P K := A.submatrix (fun x : P => x.val) (fun x : P => x.val)
      let C' : Matrix (Fin 2) U K := C.submatrix id Subtype.val
      let D' : Matrix U U K := D.submatrix Subtype.val Subtype.val
      have hLoc : M.submatrix eP eP = fromBlocks (skewTwo b) C' (-C'ᵀ) D' := by
        have he : (A.submatrix e e).submatrix (Sum.map id (Subtype.val : U → W))
            (Sum.map id (Subtype.val : U → W)) = fromBlocks (skewTwo b) C' (-C'ᵀ) D' := by
          rw [hFull]
          ext (x | x) (y | y) <;> rfl
        have hIndex (x : Fin 2 ⊕ U) : (eP x).val = e (Sum.map id (Subtype.val : U → W) x) := by
          cases x <;> rfl
        ext x y
        change A (eP x).val (eP y).val = _
        rw [hIndex, hIndex]
        exact congrFun (congrFun he x) y
      letI := skewTwoInvertible b hb
      have hLocalSchur : D' - (-C'ᵀ) * ⅟(skewTwo b) * C' = T.submatrix (fun x : U => x.val) Subtype.val := by
        change D' - (-C'ᵀ) * inverseSkewTwo b * C' = _
        rw [Matrix.neg_mul, Matrix.neg_mul, sub_neg_eq_add, skew_schur_submatrix]
        rfl
      change M.det ≠ 0
      rw [← Matrix.det_submatrix_equiv_self eP M, hLoc, Matrix.det_fromBlocks₁₁, hLocalSchur, skewTwo_det]
      exact mul_ne_zero (pow_ne_zero _ hb) hDet

/-- An alternating matrix over any field has even rank and a nonsingular principal submatrix
whose order is the rank. The zero matrix uses the empty principal submatrix.

Math Workspace anchor: h-940b7c0cbbce9a6f -/
theorem alternating_rank_principal {I : Type u} [Fintype I] [DecidableEq I] {A : Matrix I I K} (hA : IsAlternating A) :
    Even A.rank ∧ ∃ U : Finset I, U.card = A.rank ∧ (A.submatrix (fun x : U => x.val) Subtype.val).det ≠ 0 :=
  rank_principal_aux (Fintype.card I) I A rfl hA

theorem odd_alternating_det_zero {I : Type u} [Fintype I] [DecidableEq I] {A : Matrix I I K}
    (hA : IsAlternating A) (hOdd : Odd (Fintype.card I)) : A.det = 0 := by
  by_contra hn
  have hu := Matrix.rank_of_isUnit A ((Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hn))
  have he := (alternating_rank_principal hA).1
  rw [hu] at he
  exact (Nat.not_even_iff_odd.mpr hOdd) he

end MathLibrary.NetworkFlow.TutteMatrix.AlternatingRank
