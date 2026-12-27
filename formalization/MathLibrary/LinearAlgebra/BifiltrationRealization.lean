import MathLibrary.LinearAlgebra.BifiltrationIntersections
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace MathLibrary.LinearAlgebra.Bifiltration

open Module

/-- Math Workspace anchor: h-4b6915555db1f4e5
The coordinate labels, with exactly the prescribed number in each cell. -/
abbrev RealizationIndex {r s : ℕ} (m : Fin r → Fin s → ℕ) :=
  (p : Fin r × Fin s) × Fin (m p.1 p.2)

/-- Math Workspace anchor: h-4b6915555db1f4e5
The coordinate direct sum of one copy of the scalars for each label. -/
abbrev RealizationSpace (K : Type*) [Zero K] {r s : ℕ} (m : Fin r → Fin s → ℕ) :=
  RealizationIndex m →₀ K

variable (K : Type*) [DivisionRing K] {r s : ℕ} (m : Fin r → Fin s → ℕ)

/-- Math Workspace anchor: h-4b6915555db1f4e5
The filtration by subspaces supported in row prefixes. -/
def realization_rows : Fin (r + 1) →o Submodule K (RealizationSpace K m) where
  toFun i := Finsupp.supported K K {x | x.1.1.val < i.val}
  monotone' := fun _ _ h => Finsupp.supported_mono (fun _ hx => Nat.lt_of_lt_of_le hx h)

/-- Math Workspace anchor: h-4b6915555db1f4e5
The filtration by subspaces supported in column prefixes. -/
def realization_columns : Fin (s + 1) →o Submodule K (RealizationSpace K m) where
  toFun j := Finsupp.supported K K {x | x.1.2.val < j.val}
  monotone' := fun _ _ h => Finsupp.supported_mono (fun _ hx => Nat.lt_of_lt_of_le hx h)

/-- Math Workspace anchor: h-4b6915555db1f4e5
The intersection of prefix layers is the coordinate subspace supported in the rectangle. -/
theorem realization_intersection (i : Fin (r + 1)) (j : Fin (s + 1)) :
    realization_rows K m i ⊓ realization_columns K m j =
      Finsupp.supported K K {x | x.1.1.val < i.val ∧ x.1.2.val < j.val} := by
  exact (Finsupp.supported_inter (M := K) (R := K) {x : RealizationIndex m | x.1.1.val < i.val}
    {x : RealizationIndex m | x.1.2.val < j.val}).symm

private theorem realization_cell_dimension (a : Fin r) (b : Fin s) :
    cell_dimension_difference (realization_rows K m a.castSucc) (realization_rows K m a.succ)
      (realization_columns K m b.castSucc) (realization_columns K m b.succ) = (m a b : ℤ) := by
  classical
  let F := realization_rows K m
  let G := realization_columns K m
  let rectangle (i : Fin (r + 1)) (j : Fin (s + 1)) : Set (RealizationIndex m) :=
    {x | x.1.1.val < i.val ∧ x.1.2.val < j.val}
  let previous := rectangle a.castSucc b.succ ∪ rectangle a.succ b.castSucc
  let block : Set (RealizationIndex m) := {x | x.1 = (a, b)}
  let upper := F a.succ ⊓ G b.succ
  let lower := (F a.castSucc ⊓ G b.succ) ⊔ (F a.succ ⊓ G b.castSucc)
  let piece := Finsupp.supported K K block
  -- The current rectangle adds exactly the coordinates of its newest cell.
  have hPartition : previous ∪ block = rectangle a.succ b.succ := by
    ext x
    simp only [previous, rectangle, block, Set.mem_union, Set.mem_setOf_eq, Fin.val_castSucc,
      Fin.val_succ, Prod.ext_iff, ← Fin.val_eq_val]
    omega
  have hSeparate : Disjoint previous block := by
    refine Set.disjoint_left.mpr fun x hprev hblock => ?_
    change x.1 = (a, b) at hblock
    simp only [previous, rectangle, Set.mem_union, Set.mem_setOf_eq, hblock,
      Fin.val_castSucc, Fin.val_succ] at hprev
    omega
  have hLower : lower = Finsupp.supported K K previous := by
    simp only [lower, F, G, previous, rectangle, realization_intersection, Finsupp.supported_union]
  have hUpper : upper = Finsupp.supported K K (rectangle a.succ b.succ) :=
    realization_intersection K m a.succ b.succ
  have hSup : lower ⊔ piece = upper := by
    rw [hLower, hUpper, show piece = Finsupp.supported K K block from rfl,
      ← Finsupp.supported_union, hPartition]
  have hDisjoint : Disjoint lower piece := by
    rw [hLower]
    exact Finsupp.disjoint_supported_supported (M := K) (R := K) hSeparate
  letI : Fintype block := Fintype.ofFinite _
  have hBlock : finrank K piece = m a b := calc
    _ = finrank K (block →₀ K) := (Finsupp.supportedEquivFinsupp (R := K) (M := K) block).finrank_eq
    _ = Fintype.card block := Module.finrank_finsupp_self K
    _ = Fintype.card (Fin (m a b)) := Fintype.card_congr (Equiv.sigmaSubtype (a, b))
    _ = m a b := Fintype.card_fin _
  have hDim := Submodule.finrank_sup_add_finrank_inf_eq lower piece
  rw [hSup, hDisjoint.eq_bot, finrank_bot, add_zero, hBlock] at hDim
  have hLowerLe : lower ≤ upper := hSup ▸ le_sup_left
  have hQuot := Submodule.finrank_quotient_add_finrank (lower.comap upper.subtype)
  rw [(Submodule.comapSubtypeEquivOfLe hLowerLe).finrank_eq] at hQuot
  change finrank K (CellQuotient (F a.castSucc) (F a.succ) (G b.castSucc) (G b.succ)) +
    finrank K lower = finrank K upper at hQuot
  change cell_dimension_difference (F a.castSucc) (F a.succ) (G b.castSucc) (G b.succ) =
    (m a b : ℤ)
  rw [(cell_quotient_dimension (F a.castSucc) (F a.succ) (G b.castSucc) (G b.succ)
    (F.monotone (Fin.castSucc_le_succ a)) (G.monotone (Fin.castSucc_le_succ b))).2]
  omega

/-- Math Workspace anchor: h-4b6915555db1f4e5
The coordinate filtrations run from zero to the whole space, and the signed mixed dimension
difference at each cell is the prescribed entry. -/
theorem realizes_bifiltration_table :
    realization_rows K m 0 = ⊥ ∧ realization_rows K m (Fin.last r) = ⊤ ∧
      realization_columns K m 0 = ⊥ ∧ realization_columns K m (Fin.last s) = ⊤ ∧
      ∀ (a : Fin r) (b : Fin s),
        cell_dimension_difference (realization_rows K m a.castSucc) (realization_rows K m a.succ)
          (realization_columns K m b.castSucc) (realization_columns K m b.succ) = (m a b : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, realization_cell_dimension K m⟩
  · change Finsupp.supported K K {x : RealizationIndex m | x.1.1.val < 0} = ⊥
    simp
  · change Finsupp.supported K K {x : RealizationIndex m | x.1.1.val < r} = ⊤
    simp
  · change Finsupp.supported K K {x : RealizationIndex m | x.1.2.val < 0} = ⊥
    simp
  · change Finsupp.supported K K {x : RealizationIndex m | x.1.2.val < s} = ⊤
    simp


end MathLibrary.LinearAlgebra.Bifiltration
