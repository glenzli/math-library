import MathLibrary.LinearAlgebra.CoordinateFlags
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Module
open scoped Matrix

variable {K : Type*} [Field K] {n k : ℕ}

/-- Columns whose pivot rows belong to the given coordinate prefix.
Math Workspace anchor: h-0051a31c66b3faa7 -/
abbrev GrassmannPivotsBefore (p : Fin k ↪o Fin n) (cut : Fin (n + 1)) :=
  {b : Fin k // (p b).val < cut.val}

/-- The pivot rows form an identity block, and each column vanishes after its pivot.
Math Workspace anchor: h-0051a31c66b3faa7 -/
structure GrassmannEchelonColumns (p : Fin k ↪o Fin n) (B : Matrix (Fin n) (Fin k) K) : Prop where
  pivot : ∀ a b, B (p a) b = if a = b then 1 else 0
  below_pivot : ∀ a b, p b < a → B a b = 0

private theorem read_pivot {p : Fin k ↪o Fin n} {B : Matrix (Fin n) (Fin k) K}
    (hB : GrassmannEchelonColumns p B) (c : Fin k → K) (a : Fin k) :
    B.mulVecLin c (p a) = c a := by
  change ∑ b, B (p a) b * c b = _
  rw [Finset.sum_eq_single a]
  · rw [hB.pivot, if_pos rfl, one_mul]
  · intro b _ hb
    rw [hB.pivot, if_neg hb.symm, zero_mul]
  · exact fun h => (h (Finset.mem_univ a)).elim

/-- The pivot rows recover the coefficients of a column combination.
Math Workspace anchor: h-0051a31c66b3faa7 -/
theorem grassmann_echelon_injective {p : Fin k ↪o Fin n} {B : Matrix (Fin n) (Fin k) K}
    (hB : GrassmannEchelonColumns p B) : Function.Injective B.mulVecLin := by
  intro x y h
  funext a
  exact (read_pivot hB x a).symm.trans ((congrFun h (p a)).trans (read_pivot hB y a))

private theorem eq_zero_of_pivots_zero (p : Fin k ↪o Fin n) (W : Submodule K (Fin n → K))
    (hProfile : ∀ cut : Fin (n + 1),
      finrank K ↥(W ⊓ coordinate_prefix K cut) = Fintype.card (GrassmannPivotsBefore p cut))
    (x : Fin n → K) (hx : x ∈ W) (hPivots : ∀ j, x (p j) = 0) : x = 0 := by
  classical
  by_contra hNonzero
  let support := Finset.univ.filter fun a : Fin n => x a ≠ 0
  have hSupport : support.Nonempty := by
    by_contra hEmpty
    apply hNonzero
    funext a
    by_contra ha
    exact hEmpty ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  let r := support.max' hSupport
  have hr : x r ≠ 0 := (Finset.mem_filter.mp (support.max'_mem hSupport)).2
  have hNotPivot (j : Fin k) : (p j).val ≠ r.val := by
    intro h
    exact hr ((Fin.ext h : p j = r) ▸ hPivots j)
  have hCount : Fintype.card (GrassmannPivotsBefore p r.castSucc) =
      Fintype.card (GrassmannPivotsBefore p r.succ) := by
    apply Fintype.card_congr
    refine Equiv.subtypeEquivRight fun j => ?_
    change (p j).val < r.val ↔ (p j).val < r.val + 1
    have hne := hNotPivot j
    omega
  have hLe : W ⊓ coordinate_prefix K r.castSucc ≤ W ⊓ coordinate_prefix K r.succ := by
    refine inf_le_inf_left W ?_
    intro y hy
    refine (mem_coordinate_prefix_iff _ y).mpr fun a ha => ?_
    exact (mem_coordinate_prefix_iff _ y).mp hy a (Nat.le_trans (Nat.le_succ r.val) ha)
  -- A nonpivot row cannot enlarge the intersection.
  have hEqual := Submodule.eq_of_le_of_finrank_eq hLe (by rw [hProfile, hProfile, hCount])
  have hu : x ∈ W ⊓ coordinate_prefix K r.succ := ⟨hx, (mem_coordinate_prefix_iff _ x).mpr (by
    intro a ha
    by_contra haZero
    have haS : a ∈ support := Finset.mem_filter.mpr ⟨Finset.mem_univ a, haZero⟩
    exact (not_le_of_gt (show r < a from ha)) (support.le_max' a haS))⟩
  rw [← hEqual] at hu
  exact hr ((mem_coordinate_prefix_iff _ x).mp hu.2 r le_rfl)

private theorem eq_of_pivots_eq (p : Fin k ↪o Fin n) (W : Submodule K (Fin n → K))
    (hProfile : ∀ cut : Fin (n + 1),
      finrank K ↥(W ⊓ coordinate_prefix K cut) = Fintype.card (GrassmannPivotsBefore p cut))
    {x y : Fin n → K} (hx : x ∈ W) (hy : y ∈ W)
    (hPivots : ∀ j, x (p j) = y (p j)) : x = y :=
  sub_eq_zero.mp (eq_zero_of_pivots_zero p W hProfile (x - y) (W.sub_mem hx hy)
    (fun j => sub_eq_zero.mpr (hPivots j)))

private def restrict_pivots (p : Fin k ↪o Fin n) (W : Submodule K (Fin n → K))
    (cut : Fin (n + 1)) :
    ↥(W ⊓ coordinate_prefix K cut) →ₗ[K] (GrassmannPivotsBefore p cut → K) :=
  (LinearMap.funLeft K K (fun b : GrassmannPivotsBefore p cut => p b.val)).comp
    (W ⊓ coordinate_prefix K cut).subtype

private theorem restrict_pivots_surjective (p : Fin k ↪o Fin n) (W : Submodule K (Fin n → K))
    (hProfile : ∀ cut : Fin (n + 1),
      finrank K ↥(W ⊓ coordinate_prefix K cut) = Fintype.card (GrassmannPivotsBefore p cut))
    (cut : Fin (n + 1)) : Function.Surjective (restrict_pivots p W cut) := by
  have hDim : finrank K ↥(W ⊓ coordinate_prefix K cut) =
      finrank K (GrassmannPivotsBefore p cut → K) := by
    rw [hProfile, Module.finrank_fintype_fun_eq_card]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hDim).mp
  intro x y h
  apply Subtype.ext
  apply eq_of_pivots_eq p W hProfile x.prop.1 y.prop.1
  intro j
  by_cases hj : (p j).val < cut.val
  · exact congrFun h ⟨j, hj⟩
  · have hl := (mem_coordinate_prefix_iff cut x.val).mp x.prop.2 (p j) (Nat.le_of_not_lt hj)
    have hr := (mem_coordinate_prefix_iff cut y.val).mp y.prop.2 (p j) (Nat.le_of_not_lt hj)
    exact hl.trans hr.symm

/-- A subspace with the given intersection dimensions has a unique echelon basis matrix.
Math Workspace anchor: h-0051a31c66b3faa7 -/
theorem grassmann_echelon_exists_unique (p : Fin k ↪o Fin n) (W : Submodule K (Fin n → K))
    (hProfile : ∀ cut : Fin (n + 1),
      finrank K ↥(W ⊓ coordinate_prefix K cut) = Fintype.card (GrassmannPivotsBefore p cut)) :
    ∃! B : Matrix (Fin n) (Fin k) K,
      GrassmannEchelonColumns p B ∧ Function.Injective B.mulVecLin ∧ B.mulVecLin.range = W := by
  classical
  have hColumns (b : Fin k) :
      ∃ v : ↥(W ⊓ coordinate_prefix K (p b).succ),
        ∀ j : Fin k, v.val (p j) = if j = b then 1 else 0 := by
    obtain ⟨v, hv⟩ := restrict_pivots_surjective p W hProfile (p b).succ
      (fun j => if j.val = b then 1 else 0)
    refine ⟨v, fun j => ?_⟩
    by_cases hj : (p j).val < (p b).succ.val
    · exact congrFun hv ⟨j, hj⟩
    · have hne : j ≠ b := by
        intro h
        subst j
        exact hj (Nat.lt_succ_self (p b).val)
      rw [if_neg hne]
      exact (mem_coordinate_prefix_iff _ v.val).mp v.prop.2 _ (Nat.le_of_not_lt hj)
  choose v hv using hColumns
  let B : Matrix (Fin n) (Fin k) K := Matrix.of fun a b => (v b).val a
  have hB : GrassmannEchelonColumns p B := by
    refine ⟨fun a b => hv b a, fun a b hab => ?_⟩
    exact (mem_coordinate_prefix_iff _ (v b).val).mp (v b).prop.2 a hab
  have hRangeLE : B.mulVecLin.range ≤ W := by
    rintro _ ⟨c, rfl⟩
    have hSum : B.mulVecLin c = ∑ b, c b • (v b).val := by
      funext a
      change (∑ b, (v b).val a * c b) = (∑ b, c b • (v b).val) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hSum]
    exact W.sum_mem fun b _ => W.smul_mem (c b) (v b).prop.1
  have hWLE : W ≤ B.mulVecLin.range := by
    intro x hx
    let c : Fin k → K := fun b => x (p b)
    have hBcx : B.mulVecLin c ∈ W := hRangeLE (LinearMap.mem_range_self _ c)
    exact LinearMap.mem_range.mpr ⟨c, eq_of_pivots_eq p W hProfile hBcx hx (read_pivot hB c)⟩
  have hRange := le_antisymm hRangeLE hWLE
  refine ⟨B, ⟨hB, grassmann_echelon_injective hB, hRange⟩, fun A hA => ?_⟩
  have column_mem (M : Matrix (Fin n) (Fin k) K)
      (hM : M.mulVecLin.range = W) (b : Fin k) : (fun a => M a b) ∈ W := by
    have h : M.mulVecLin (Pi.single b 1) ∈ W := by
      rw [← hM]
      exact LinearMap.mem_range_self _ _
    simpa only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using h
  ext a b
  exact congrFun (eq_of_pivots_eq p W hProfile (column_mem A hA.2.2 b)
    (column_mem B hRange b) (fun j => (hA.1.pivot j b).trans (hB.pivot j b).symm)) a

/-- The prefix intersection of an echelon column space has one dimension for each pivot it contains.
Math Workspace anchor: h-0051a31c66b3faa7 -/
theorem grassmann_echelon_profile {p : Fin k ↪o Fin n} {B : Matrix (Fin n) (Fin k) K}
    (hB : GrassmannEchelonColumns p B) (cut : Fin (n + 1)) :
    finrank K ↥(B.mulVecLin.range ⊓ coordinate_prefix K cut) =
      Fintype.card (GrassmannPivotsBefore p cut) := by
  let f := restrict_pivots p B.mulVecLin.range cut
  have hInj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨c, hc⟩ := LinearMap.mem_range.mp x.prop.1
    have hCoefficients : c = 0 := by
      funext j
      rw [← read_pivot hB c j, hc]
      by_cases hj : (p j).val < cut.val
      · exact congrFun (LinearMap.mem_ker.mp hx) ⟨j, hj⟩
      · exact (mem_coordinate_prefix_iff _ x.val).mp x.prop.2 _ (Nat.le_of_not_lt hj)
    apply Subtype.ext
    simpa only [hCoefficients, map_zero] using hc.symm
  have hSurj : Function.Surjective f := by
    intro u
    let c : Fin k → K := fun b => if h : (p b).val < cut.val then u ⟨b, h⟩ else 0
    have hPrefix : B.mulVecLin c ∈ coordinate_prefix K cut := by
      refine (mem_coordinate_prefix_iff _ _).mpr fun a ha => ?_
      change ∑ b, B a b * c b = 0
      apply Finset.sum_eq_zero
      intro b _
      by_cases hb : (p b).val < cut.val
      · have hBelow : p b < a := show (p b).val < a.val from Nat.lt_of_lt_of_le hb ha
        rw [hB.below_pivot a b hBelow, zero_mul]
      · rw [show c b = 0 from dif_neg hb, mul_zero]
    refine ⟨⟨B.mulVecLin c, LinearMap.mem_range_self _ _, hPrefix⟩, ?_⟩
    funext j
    change B.mulVecLin c (p j.val) = u j
    rw [read_pivot hB c j.val]
    exact dif_pos j.prop
  rw [(LinearEquiv.ofBijective f ⟨hInj, hSurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- A row before its column pivot which is absent from the pivot rows.
Math Workspace anchor: h-0051a31c66b3faa7 -/
abbrev GrassmannFreeEntry (p : Fin k ↪o Fin n) :=
  {e : Fin n × Fin k // e.1 < p e.2 ∧ ∀ j, e.1 ≠ p j}

/-- Fill the free positions and place the identity block on the pivot rows.
Math Workspace anchor: h-0051a31c66b3faa7 -/
def grassmann_echelon_matrix (p : Fin k ↪o Fin n) (u : GrassmannFreeEntry p → K) :
    Matrix (Fin n) (Fin k) K :=
  Matrix.of fun a b =>
    if a = p b then 1
    else if h : a < p b ∧ ∀ j, a ≠ p j then u ⟨(a, b), h⟩
    else 0

/-- Every echelon matrix is recovered by reading its free entries and filling those positions.
Math Workspace anchor: h-0051a31c66b3faa7 -/
theorem grassmann_echelon_eq_matrix {p : Fin k ↪o Fin n} {B : Matrix (Fin n) (Fin k) K}
    (hB : GrassmannEchelonColumns p B) :
    B = grassmann_echelon_matrix p (fun e => B e.val.1 e.val.2) := by
  ext a b
  by_cases hp : a = p b
  · subst a
    rw [hB.pivot]
    simp [grassmann_echelon_matrix]
  · simp only [grassmann_echelon_matrix, Matrix.of_apply, if_neg hp]
    by_cases hFree : a < p b ∧ ∀ j, a ≠ p j
    · simp only [dif_pos hFree]
    · rw [dif_neg hFree]
      by_cases hBelow : p b < a
      · exact hB.below_pivot a b hBelow
      · have ha : a < p b := lt_of_le_of_ne (le_of_not_gt hBelow) hp
        have hSome : ¬ ∀ j, a ≠ p j := fun h => hFree ⟨ha, h⟩
        push Not at hSome
        obtain ⟨j, rfl⟩ := hSome
        have hne : j ≠ b := fun h => hp (congrArg p h)
        rw [hB.pivot, if_neg hne]

/-- Any free coefficients are realized in an echelon matrix with the prescribed full intersection profile.
Math Workspace anchor: h-0051a31c66b3faa7 -/
theorem grassmann_echelon_matrix_realizes (p : Fin k ↪o Fin n) (u : GrassmannFreeEntry p → K) :
    let B := grassmann_echelon_matrix p u
    GrassmannEchelonColumns p B ∧
      (∀ e : GrassmannFreeEntry p, B e.val.1 e.val.2 = u e) ∧
      Function.Injective B.mulVecLin ∧
      finrank K ↥B.mulVecLin.range = k ∧
      ∀ cut : Fin (n + 1), finrank K ↥(B.mulVecLin.range ⊓ coordinate_prefix K cut) =
        Fintype.card (GrassmannPivotsBefore p cut) := by
  let B := grassmann_echelon_matrix p u
  have hB : GrassmannEchelonColumns p B := by
    constructor
    · intro a b
      by_cases h : a = b
      · subst a
        simp [B, grassmann_echelon_matrix]
      · have hne : p a ≠ p b := fun he => h (p.injective he)
        have hForbidden : ¬ (p a < p b ∧ ∀ j, p a ≠ p j) := fun hh => hh.2 a rfl
        simp only [B, grassmann_echelon_matrix, Matrix.of_apply, if_neg hne, dif_neg hForbidden,
          if_neg h]
    · intro a b h
      have hForbidden : ¬ (a < p b ∧ ∀ j, a ≠ p j) := fun hh => h.asymm hh.1
      simp only [B, grassmann_echelon_matrix, Matrix.of_apply, if_neg h.ne.symm, dif_neg hForbidden]
  have hInj := grassmann_echelon_injective hB
  refine ⟨hB, fun e => ?_, hInj, ?_, grassmann_echelon_profile hB⟩
  · simp only [grassmann_echelon_matrix, Matrix.of_apply, if_neg (e.prop.2 e.val.2), dif_pos e.prop]
  · rw [LinearMap.finrank_range_of_inj hInj, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

end MathLibrary.LinearAlgebra
