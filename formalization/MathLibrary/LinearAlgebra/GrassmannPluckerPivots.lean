import MathLibrary.LinearAlgebra.GrassmannEchelonColumns
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Module

variable {K : Type*} [Field K] {n k : ℕ}

private theorem intersection_step (W : Submodule K (Fin n → K)) (r : Fin n) :
    let b := finrank K ↥(W ⊓ coordinate_prefix K r.castSucc)
    let a := finrank K ↥(W ⊓ coordinate_prefix K r.succ)
    b ≤ a ∧ a ≤ b + 1 := by
  let S := W ⊓ coordinate_prefix K r.succ
  let T := W ⊓ coordinate_prefix K r.castSucc
  let f : S →ₗ[K] K := (LinearMap.proj r).comp S.subtype
  have hMap : f.ker.map S.subtype = T := by
    ext x
    change (∃ y : S, y ∈ f.ker ∧ y.val = x) ↔ x ∈ T
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y.prop.1, (mem_coordinate_prefix_iff _ y.val).mpr fun a ha => ?_⟩
      rcases Nat.eq_or_lt_of_le ha with he | hl
      · have hEq : r = a := Fin.ext he
        subst a
        exact LinearMap.mem_ker.mp hy
      · exact (mem_coordinate_prefix_iff _ y.val).mp y.prop.2 a hl
    · intro hx
      have hxS : x ∈ S := ⟨hx.1, (mem_coordinate_prefix_iff _ x).mpr fun a ha =>
        (mem_coordinate_prefix_iff _ x).mp hx.2 a (Nat.le_trans (Nat.le_succ r.val) ha)⟩
      exact ⟨⟨x, hxS⟩, LinearMap.mem_ker.mpr ((mem_coordinate_prefix_iff _ x).mp hx.2 r le_rfl),
        rfl⟩
  have hKer := (Submodule.equivSubtypeMap S f.ker).finrank_eq
  rw [hMap] at hKer
  have hSum := f.finrank_range_add_finrank_ker
  rw [hKer] at hSum
  have hRange : finrank K f.range ≤ 1 :=
    (Submodule.finrank_le f.range).trans_eq (CommSemiring.finrank_self K)
  change finrank K T ≤ finrank K S ∧ finrank K S ≤ finrank K T + 1
  omega

/-- The dimension jumps of a subspace along the coordinate flag give an increasing pivot tuple.
Math Workspace anchor: h-26579e1398b6bef8 -/
theorem exists_grassmann_pivot_profile (W : Submodule K (Fin n → K))
    (hDim : finrank K W = k) :
    ∃ P : Fin k ↪o Fin n, ∀ cut : Fin (n + 1),
      finrank K ↥(W ⊓ coordinate_prefix K cut) =
        Fintype.card (GrassmannPivotsBefore P cut) := by
  let h : Fin (n + 1) → ℕ := fun i => finrank K ↥(W ⊓ coordinate_prefix K i)
  have hZero : h 0 = 0 := by
    have hBot : coordinate_prefix K (0 : Fin (n + 1)) = ⊥ := by
      refine le_antisymm ?_ bot_le
      intro x hx
      rw [Submodule.mem_bot]
      funext a
      exact (mem_coordinate_prefix_iff _ x).mp hx a (Nat.zero_le a.val)
    simp [h, hBot]
  have hLast : h (Fin.last n) = k := by
    have hTop : coordinate_prefix K (Fin.last n) = ⊤ := by
      apply eq_top_iff.mpr
      intro x _
      exact (mem_coordinate_prefix_iff _ x).mpr (fun a ha => (Nat.not_le_of_lt a.isLt ha).elim)
    dsimp [h]
    rw [hTop, inf_top_eq, hDim]
  have hStep (r : Fin n) :
      h r.succ = h r.castSucc + if h r.castSucc < h r.succ then 1 else 0 := by
    have hBounds : h r.castSucc ≤ h r.succ ∧ h r.succ ≤ h r.castSucc + 1 :=
      intersection_step W r
    split <;> omega
  -- The rows where the dimension increases are counted by each coordinate prefix.
  let jumps := Finset.univ.filter fun r : Fin n => h r.castSucc < h r.succ
  let visited (i : Fin (n + 1)) := jumps.filter fun r : Fin n => r.val < i.val
  have hVisitedStep (r : Fin n) :
      visited r.succ = if h r.castSucc < h r.succ then insert r (visited r.castSucc)
        else visited r.castSucc := by
    ext a
    by_cases ha : a = r
    · subst a
      by_cases hh : h r.castSucc < h r.succ <;> simp [visited, jumps, hh]
    · have hne : a.val ≠ r.val := fun he => ha (Fin.ext he)
      have hf : a ∈ visited r.succ ↔ a ∈ visited r.castSucc := by
        simp only [visited, Finset.mem_filter, Fin.val_succ, Fin.val_castSucc]
        exact and_congr_right fun _ => by omega
      by_cases hh : h r.castSucc < h r.succ
      · simpa only [if_pos hh, Finset.mem_insert, ha, false_or] using hf
      · simpa only [if_neg hh] using hf
  have hVisited (i : Fin (n + 1)) : (visited i).card = h i := by
    induction i using Fin.induction with
    | zero =>
      simp [visited, hZero]
    | succ r ih =>
      calc
        (visited r.succ).card = (visited r.castSucc).card +
            if h r.castSucc < h r.succ then 1 else 0 := by
          by_cases hh : h r.castSucc < h r.succ
          · have hAbsent : r ∉ visited r.castSucc := fun hm =>
              (Nat.lt_irrefl r.val) (Finset.mem_filter.mp hm).2
            rw [hVisitedStep, if_pos hh, if_pos hh, Finset.card_insert_of_notMem hAbsent]
          · rw [hVisitedStep, if_neg hh, if_neg hh, Nat.add_zero]
        _ = h r.succ := by
          rw [ih]
          exact (hStep r).symm
  have hAll : visited (Fin.last n) = jumps := by
    ext a
    simp [visited]
  have hCard : jumps.card = k := by rw [← hAll, hVisited, hLast]
  let e := jumps.orderIsoOfFin hCard
  let P := jumps.orderEmbOfFin hCard
  refine ⟨P, fun cut => ?_⟩
  let f : GrassmannPivotsBefore P cut ≃ ↥(visited cut) := {
    toFun b := ⟨(e b.val).val, Finset.mem_filter.mpr ⟨(e b.val).prop, b.prop⟩⟩
    invFun r := ⟨e.symm ⟨r.val, (Finset.mem_filter.mp r.prop).1⟩, by
      have hr := (Finset.mem_filter.mp r.prop).2
      change (e (e.symm ⟨r.val, (Finset.mem_filter.mp r.prop).1⟩)).val.val < cut.val
      rw [e.apply_symm_apply]
      exact hr⟩
    left_inv b := Subtype.ext (e.symm_apply_apply b.val)
    right_inv r := by
      apply Subtype.ext
      change (e (e.symm ⟨r.val, (Finset.mem_filter.mp r.prop).1⟩)).val = r.val
      rw [e.apply_symm_apply] }
  change h cut = Fintype.card (GrassmannPivotsBefore P cut)
  rw [Fintype.card_congr f, Fintype.card_coe, hVisited]

/-- The determinant of the selected rows of a specified basis matrix.
Math Workspace anchor: h-26579e1398b6bef8 -/
def grassmann_plucker_minor (B : Matrix (Fin n) (Fin k) K) (P : Fin k ↪o Fin n) : K :=
  (B.submatrix P id).det

private theorem row_extract_mulVec (B : Matrix (Fin n) (Fin k) K) (P : Fin k ↪o Fin n) :
    (B.submatrix P id).mulVecLin =
      (LinearMap.funLeft K K (P : Fin k → Fin n)).comp B.mulVecLin := by
  simpa using (Matrix.mulVecLin_submatrix (M := B) (P : Fin k → Fin n) (Equiv.refl (Fin k)))

/-- Restricting any basis matrix to the actual pivot rows gives a nonzero determinant.
Math Workspace anchor: h-26579e1398b6bef8 -/
theorem grassmann_plucker_nonzero_of_profile (B : Matrix (Fin n) (Fin k) K) (P : Fin k ↪o Fin n)
    (hB : Function.Injective B.mulVecLin)
    (hProfile : ∀ cut : Fin (n + 1), finrank K ↥(B.mulVecLin.range ⊓ coordinate_prefix K cut) =
      Fintype.card (GrassmannPivotsBefore P cut)) :
    grassmann_plucker_minor B P ≠ 0 := by
  obtain ⟨C, hC, _⟩ := grassmann_echelon_exists_unique P B.mulVecLin.range hProfile
  have hUnitBlock : C.submatrix P id = 1 := by
    ext i j
    rw [Matrix.submatrix_apply, id_eq, hC.1.pivot, Matrix.one_apply]
  have hRead (x : Fin k → K) : (fun i => C.mulVecLin x (P i)) = x := by
    have h := DFunLike.congr_fun (row_extract_mulVec C P) x
    rw [hUnitBlock, Matrix.mulVecLin_one] at h
    exact h.symm
  have hInj : Function.Injective (B.submatrix P id).mulVecLin := by
    intro x y h
    rw [row_extract_mulVec] at h
    have hX : B.mulVecLin x ∈ C.mulVecLin.range := by
      rw [hC.2.2]
      exact LinearMap.mem_range_self _ _
    have hY : B.mulVecLin y ∈ C.mulVecLin.range := by
      rw [hC.2.2]
      exact LinearMap.mem_range_self _ _
    obtain ⟨u, hu⟩ := LinearMap.mem_range.mp hX
    obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hY
    have hUV : u = v := by
      rw [← hRead u, ← hRead v, hu, hv]
      exact h
    apply hB
    rw [← hu, ← hv, hUV]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hInj)).ne_zero

private theorem pivot_prefix_card (P : Fin k ↪o Fin n) (i : Fin k) :
    Fintype.card (GrassmannPivotsBefore P (P i).succ) = i.val + 1 := by
  let f : GrassmannPivotsBefore P (P i).succ ≃ ↥(Finset.Iic i) :=
    Equiv.subtypeEquivRight fun b => by
      rw [Finset.mem_Iic]
      change (P b).val < (P i).val + 1 ↔ b ≤ i
      rw [Nat.lt_succ_iff]
      exact P.le_iff_le
  rw [Fintype.card_congr f, Fintype.card_coe, Fin.card_Iic]

/-- Every nonzero row minor has its indices componentwise bounded by the actual pivots.
Math Workspace anchor: h-26579e1398b6bef8 -/
theorem grassmann_plucker_le_of_profile (B : Matrix (Fin n) (Fin k) K) (P J : Fin k ↪o Fin n)
    (hB : Function.Injective B.mulVecLin)
    (hProfile : ∀ cut : Fin (n + 1), finrank K ↥(B.mulVecLin.range ⊓ coordinate_prefix K cut) =
      Fintype.card (GrassmannPivotsBefore P cut))
    (hMinor : grassmann_plucker_minor B J ≠ 0) (i : Fin k) : J i ≤ P i := by
  by_contra hh
  have hBad : P i < J i := lt_of_not_ge hh
  let cut := (P i).succ
  let T := B.submatrix (Subtype.val : TailRows cut → Fin n) id
  let rows : ↥(Finset.Ici i) → TailRows cut := fun j =>
    ⟨J j.val, Nat.succ_le_of_lt (hBad.trans_le (J.monotone (Finset.mem_Ici.mp j.prop)))⟩
  let family := fun j : ↥(Finset.Ici i) => T.row (rows j)
  have hIndependent : LinearIndependent K family :=
    (Matrix.linearIndependent_rows_of_det_ne_zero hMinor).comp Subtype.val Subtype.val_injective
  have hSpan : Submodule.span K (Set.range family) ≤ Submodule.span K (Set.range T.row) :=
    Submodule.span_mono (Set.range_comp_subset_range rows T.row)
  have hCard : k - i.val ≤ T.rank := by
    rw [Matrix.rank_eq_finrank_span_row, ← Fin.card_Ici, ← Fintype.card_coe]
    exact ((linearIndependent_iff_card_eq_finrank_span.mp hIndependent).le).trans
      (Submodule.finrank_mono hSpan)
  have hRank : i.val + 1 = k - T.rank := by
    rw [← pivot_prefix_card P i, ← hProfile]
    exact finrank_inter_coordinate_prefix B hB cut
  have hi := i.isLt
  omega

/-- The pivot tuple is characterized by its nonzero minor and by vanishing outside its componentwise bounds.
Math Workspace anchor: h-26579e1398b6bef8 -/
theorem grassmann_plucker_pivot_criterion (B : Matrix (Fin n) (Fin k) K) (P : Fin k ↪o Fin n)
    (hB : Function.Injective B.mulVecLin) :
    (∀ cut : Fin (n + 1), finrank K ↥(B.mulVecLin.range ⊓ coordinate_prefix K cut) =
      Fintype.card (GrassmannPivotsBefore P cut)) ↔
      grassmann_plucker_minor B P ≠ 0 ∧
        ∀ J : Fin k ↪o Fin n, (¬ ∀ i, J i ≤ P i) → grassmann_plucker_minor B J = 0 := by
  constructor
  · intro hProfile
    refine ⟨grassmann_plucker_nonzero_of_profile B P hB hProfile, fun J hJ => ?_⟩
    by_contra hMinor
    exact hJ (grassmann_plucker_le_of_profile B P J hB hProfile hMinor)
  · rintro ⟨hP, hOutside⟩
    have hDim : finrank K B.mulVecLin.range = k := by
      rw [LinearMap.finrank_range_of_inj hB, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    obtain ⟨Q, hQ⟩ := exists_grassmann_pivot_profile B.mulVecLin.range hDim
    have hPQ := grassmann_plucker_le_of_profile B Q P hB hQ hP
    have hQP : ∀ i, Q i ≤ P i := by
      by_contra hNot
      exact (grassmann_plucker_nonzero_of_profile B Q hB hQ) (hOutside Q hNot)
    obtain rfl : P = Q := by
      ext i
      exact le_antisymm (hPQ i) (hQP i)
    exact hQ

end MathLibrary.LinearAlgebra
