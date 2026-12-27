import MathLibrary.LinearAlgebra.GrassmannEchelonColumns
import MathLibrary.LinearAlgebra.CoordinateFlagRanks
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin

set_option autoImplicit false

namespace MathLibrary.LinearAlgebra

open Module
open scoped BigOperators

variable {K : Type*} [Field K] {n k : ℕ}

/-- The actual subspaces with dimension and coordinate-flag profile prescribed by the pivot rows.
Math Workspace anchor: h-f139abd88b1b687f -/
abbrev GrassmannCell (K : Type*) [Field K] (p : Fin k ↪o Fin n) :=
  {W : Submodule K (Fin n → K) // finrank K W = k ∧
    ∀ cut : Fin (n + 1), finrank K ↥(W ⊓ coordinate_prefix K cut) =
      Fintype.card (GrassmannPivotsBefore p cut)}

/-- Fill the free entries and send the resulting basis matrix to its column space.
Math Workspace anchor: h-f139abd88b1b687f -/
def grassmann_cell_of_parameters (p : Fin k ↪o Fin n) (u : GrassmannFreeEntry p → K) :
    GrassmannCell K p :=
  ⟨(grassmann_echelon_matrix p u).mulVecLin.range,
    (grassmann_echelon_matrix_realizes p u).2.2.2.1,
    (grassmann_echelon_matrix_realizes p u).2.2.2.2⟩

private theorem grassmann_cell_of_parameters_injective (p : Fin k ↪o Fin n) :
    Function.Injective (grassmann_cell_of_parameters (K := K) p) := by
  intro u v h
  let U := grassmann_echelon_matrix p u
  let V := grassmann_echelon_matrix p v
  have hU := grassmann_echelon_matrix_realizes p u
  have hV := grassmann_echelon_matrix_realizes p v
  have hRange : V.mulVecLin.range = U.mulVecLin.range := (congrArg Subtype.val h).symm
  have hEq : U = V := (grassmann_echelon_exists_unique p U.mulVecLin.range hU.2.2.2.2).unique
    ⟨hU.1, hU.2.2.1, rfl⟩ ⟨hV.1, hV.2.2.1, hRange⟩
  funext e
  exact (hU.2.1 e).symm.trans
    ((congrArg (fun B : Matrix (Fin n) (Fin k) K => B e.val.1 e.val.2) hEq).trans (hV.2.1 e))

private theorem grassmann_cell_of_parameters_surjective (p : Fin k ↪o Fin n) :
    Function.Surjective (grassmann_cell_of_parameters (K := K) p) := by
  intro W
  obtain ⟨B, hB, _⟩ := grassmann_echelon_exists_unique p W.val W.prop.2
  refine ⟨fun e => B e.val.1 e.val.2, Subtype.ext ?_⟩
  change (grassmann_echelon_matrix p (fun e => B e.val.1 e.val.2)).mulVecLin.range = W.val
  rw [← grassmann_echelon_eq_matrix hB.1, hB.2.2]

/-- Free coefficients and actual Grassmann subspaces of the chosen pivot profile are in bijection.
Math Workspace anchor: h-f139abd88b1b687f -/
noncomputable def grassmann_cell_parameterization (K : Type*) [Field K] (p : Fin k ↪o Fin n) :
    (GrassmannFreeEntry p → K) ≃ GrassmannCell K p :=
  Equiv.ofBijective (grassmann_cell_of_parameters p)
    ⟨grassmann_cell_of_parameters_injective p, grassmann_cell_of_parameters_surjective p⟩

private def earlier_pivots (p : Fin k ↪o Fin n) (b : Fin k) : Finset (Fin n) :=
  (Finset.Iio b).image (p : Fin k → Fin n)

private def free_rows (p : Fin k ↪o Fin n) (b : Fin k) : Finset (Fin n) :=
  Finset.Iio (p b) \ earlier_pivots p b

private theorem mem_free_rows (p : Fin k ↪o Fin n) (a : Fin n) (b : Fin k) :
    a ∈ free_rows p b ↔ a < p b ∧ ∀ j, a ≠ p j := by
  rw [free_rows, Finset.mem_sdiff, Finset.mem_Iio]
  constructor
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun j he => h ?_⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Iio.mpr (p.lt_iff_lt.mp (he ▸ ha)), he.symm⟩
  · rintro ⟨ha, h⟩
    refine ⟨ha, fun hm => ?_⟩
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hm
    exact h j he.symm

private def free_entry_equiv_sigma (p : Fin k ↪o Fin n) :
    GrassmannFreeEntry p ≃ Σ b : Fin k, ↥(free_rows p b) where
  toFun e := ⟨e.val.2, ⟨e.val.1, (mem_free_rows p e.val.1 e.val.2).mpr e.prop⟩⟩
  invFun e := ⟨(e.2.val, e.1), (mem_free_rows p e.2.val e.1).mp e.2.prop⟩
  left_inv e := Subtype.ext rfl
  right_inv e := by rcases e with ⟨b, a⟩; rfl

private theorem card_free_rows (p : Fin k ↪o Fin n) (b : Fin k) :
    (free_rows p b).card = (p b).val - b.val := by
  have hSubset : earlier_pivots p b ⊆ Finset.Iio (p b) := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_Iio.mpr (p.strictMono (Finset.mem_Iio.mp hj))
  rw [free_rows, Finset.card_sdiff_of_subset hSubset, earlier_pivots,
    Finset.card_image_of_injective _ p.injective, Fin.card_Iio, Fin.card_Iio]

/-- The number of scalar coordinates is the sum of the pivot index minus its column index.
Math Workspace anchor: h-b69dbcdf2ef460a6 -/
theorem card_grassmann_free_entries (p : Fin k ↪o Fin n) :
    Fintype.card (GrassmannFreeEntry p) = ∑ b, ((p b).val - b.val) := by
  rw [Fintype.card_congr (free_entry_equiv_sigma p), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.card_coe, card_free_rows]

/-- The earliest possible pivots leave no free positions.
Math Workspace anchor: h-c0c4626ed78e21d7 -/
theorem card_earliest_grassmann_free_entries (hk : k ≤ n) :
    Fintype.card (GrassmannFreeEntry (Fin.castLEOrderEmb hk)) = 0 := by
  rw [card_grassmann_free_entries]
  apply Finset.sum_eq_zero
  intro b _
  exact Nat.sub_self b.val

/-- The cell of the earliest pivots consists of the corresponding coordinate prefix.
Math Workspace anchor: h-c0c4626ed78e21d7 -/
theorem grassmann_earliest_cell (K : Type*) [Field K] (hk : k ≤ n)
    (W : Submodule K (Fin n → K)) :
    (finrank K W = k ∧ ∀ i : Fin (n + 1), finrank K ↥(W ⊓ coordinate_prefix K i) =
      Fintype.card (GrassmannPivotsBefore (Fin.castLEOrderEmb hk) i)) ↔
      W = coordinate_prefix K ⟨k, Nat.lt_succ_of_le hk⟩ := by
  let cut : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  let p := Fin.castLEOrderEmb hk
  have hCard : Fintype.card (GrassmannPivotsBefore p cut) = k := by
    let e : GrassmannPivotsBefore p cut ≃ Fin k := {
      toFun := Subtype.val
      invFun := fun b => ⟨b, b.isLt⟩
      left_inv := fun b => Subtype.ext rfl
      right_inv := fun _ => rfl }
    exact (Fintype.card_congr e).trans (Fintype.card_fin k)
  have hUnique (C : GrassmannCell K p) : C.val = coordinate_prefix K cut := by
    have hDim := (C.prop.2 cut).trans (hCard.trans C.prop.1.symm)
    have hInter : C.val ⊓ coordinate_prefix K cut = C.val :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left hDim
    have hLe : C.val ≤ coordinate_prefix K cut := by
      rw [← hInter]
      exact inf_le_right
    exact Submodule.eq_of_le_of_finrank_eq hLe (C.prop.1.trans (finrank_coordinate_prefix cut).symm)
  change (finrank K W = k ∧ ∀ i : Fin (n + 1), finrank K ↥(W ⊓ coordinate_prefix K i) =
    Fintype.card (GrassmannPivotsBefore p i)) ↔ W = coordinate_prefix K cut
  refine ⟨fun h => hUnique ⟨W, h⟩, fun h => ?_⟩
  let C := grassmann_cell_of_parameters p (fun _ => (0 : K))
  rw [h, ← hUnique C]
  exact C.prop

/-- The latest pivots are the final consecutive row indices.
Math Workspace anchor: h-c0c4626ed78e21d7 -/
def grassmann_latest_pivots (hk : k ≤ n) : Fin k ↪o Fin n :=
  (Fin.natAddOrderEmb (n - k)).trans (Fin.castOrderIso (Nat.sub_add_cancel hk)).toOrderEmbedding

/-- The latest pivots allow exactly n minus k coefficients in each of the k columns.
Math Workspace anchor: h-c0c4626ed78e21d7 -/
theorem card_latest_grassmann_free_entries (hk : k ≤ n) :
    Fintype.card (GrassmannFreeEntry (grassmann_latest_pivots hk)) = k * (n - k) := by
  rw [card_grassmann_free_entries]
  have h (b : Fin k) : (grassmann_latest_pivots hk b).val - b.val = n - k := by
    change n - k + b.val - b.val = n - k
    omega
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]

end MathLibrary.LinearAlgebra
