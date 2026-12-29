import MathLibrary.GeometricMeasureTheory.DyadicCapacity.FinitePartitionMass
import MathLibrary.GeometricMeasureTheory.GridDiameterComparison.GridDiameterSubdivision
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace MathLibrary.GeometricMeasureTheory

open Set
open scoped BigOperators

/-- An axis-parallel half-open Euclidean cube with a freely chosen origin. -/
structure DyadicEuclideanCube (d : ℕ) where
  origin : EuclideanSpace ℝ (Fin d)
  side : ℝ
  side_pos : 0 < side
  index : Fin d → ℤ

namespace DyadicEuclideanCube

variable {d : ℕ}

def cell (q : DyadicEuclideanCube d) : Set (EuclideanSpace ℝ (Fin d)) :=
  (q.origin + ·) '' halfOpenGridCell q.side q.index

noncomputable def child (q : DyadicEuclideanCube d) (i : Fin d → Fin 2) : DyadicEuclideanCube d :=
  { origin := q.origin
    side := q.side / 2
    side_pos := div_pos q.side_pos (by norm_num)
    index := fun j => 2 * q.index j + (i j).val }

theorem child_cell (q : DyadicEuclideanCube d) (i : Fin d → Fin 2) :
    (q.child i).cell = (q.origin + ·) '' halfOpenGridSubcell q.side q.index i :=
  rfl

theorem cell_eq_iUnion_child (q : DyadicEuclideanCube d) :
    q.cell = ⋃ i : Fin d → Fin 2, (q.child i).cell := by
  change Set.image (fun x => q.origin + x) (halfOpenGridCell q.side q.index) = _
  simp only [child_cell]
  rw [← image_iUnion, ← halfOpenGridCell_eq_iUnion_subcells q.side_pos (by decide : 0 < (2 : ℕ))]

theorem pairwise_disjoint_child (q : DyadicEuclideanCube d) :
    Pairwise (fun i j : Fin d → Fin 2 => Disjoint (q.child i).cell (q.child j).cell) := by
  intro i j hij
  rw [child_cell,child_cell,Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
  have hEqual : y=x := add_left_cancel hyx
  have hDis := pairwise_disjoint_halfOpenGridSubcells q.side_pos (by decide : 0 < (2 : ℕ)) q.index hij
  exact (Set.disjoint_left.1 hDis) hx (hEqual ▸ hy)

/-- The real translated dyadic partition with the original side-length
power as its cost. -/
noncomputable def partition (s : ℝ) :
    FinitePartition (Fin d → Fin 2) (DyadicEuclideanCube d) (EuclideanSpace ℝ (Fin d)) where
  cell := cell
  child := child
  weight := fun q => q.side ^ s
  weight_nonneg := fun q => Real.rpow_nonneg q.side_pos.le _
  partition := cell_eq_iUnion_child
  disjoint := pairwise_disjoint_child

end DyadicEuclideanCube

/-- The number of actual binary refinements from the root. -/
def partitionNodeDepth {I : Type} : (n : ℕ) → PartitionNode I n → ℕ
  | 0,_ => 0
  | _+1,Sum.inl _ => 0
  | n+1,Sum.inr (_,p) => partitionNodeDepth n p+1

/-- Math Workspace anchor: h-d355d3bd74c69a04
-/
theorem dyadic_side_at_node {d n : ℕ} (s : ℝ) (q : DyadicEuclideanCube d)
    (p : PartitionNode (Fin d → Fin 2) n) :
    ((DyadicEuclideanCube.partition s).label n q p).side =
      q.side * (2⁻¹ : ℝ) ^ partitionNodeDepth n p := by
  induction n generalizing q with
  | zero => simp [FinitePartition.label,partitionNodeDepth]
  | succ n ih =>
    change Unit ⊕ ((Fin d → Fin 2) × PartitionNode (Fin d → Fin 2) n) at p
    rcases p with ⟨⟩|⟨i,u⟩
    · simp [FinitePartition.label,partitionNodeDepth]
    · change ((DyadicEuclideanCube.partition s).label n (q.child i) u).side =
        q.side * (2⁻¹ : ℝ) ^ (partitionNodeDepth n u+1)
      rw [ih,pow_succ]
      change q.side/2 * _ = _
      ring

private theorem dyadic_cover_iff {d n : ℕ} (s : ℝ) (q : DyadicEuclideanCube d)
    (E : Set (EuclideanSpace ℝ (Fin d))) (hE : E ⊆ q.cell)
    (pick : PartitionNode (Fin d → Fin 2) n → Bool) :
    (DyadicEuclideanCube.partition s).IsCover E n q pick ↔
      E ⊆ ⋃ p, ⋃ (_ : pick p = true), ((DyadicEuclideanCube.partition s).label n q p).cell := by
  constructor
  · intro cover x hx
    obtain ⟨p,hp,hxP⟩ := cover x ⟨hx,hE hx⟩
    exact mem_iUnion.2 ⟨p,mem_iUnion.2 ⟨hp,hxP⟩⟩
  · intro cover x hx
    obtain ⟨p,hp⟩ := mem_iUnion.1 (cover hx.1)
    obtain ⟨hpTrue,hxP⟩ := mem_iUnion.1 hp
    exact ⟨p,hpTrue,hxP⟩

/-- The actual finite dyadic cover minimum agrees with the capacity
recurrence, which also supplies a conservative mass table on every node.

Math Workspace anchor: h-d355d3bd74c69a04
-/
theorem dyadicEuclidean_capacity_isLeast_and_feasibleMass {d : ℕ} (s : ℝ)
    (q : DyadicEuclideanCube d) (E : Set (EuclideanSpace ℝ (Fin d))) (hE : E ⊆ q.cell)
    (n : ℕ) :
    let T := DyadicEuclideanCube.partition s (d := d)
    let C := T.capacity E n q
    IsLeast {c : ℝ | ∃ pick, (E ⊆ ⋃ p, ⋃ (_ : pick p = true), (T.label n q p).cell) ∧
      T.cost n q pick = c} C ∧
    ∃ m, m (partitionRoot (Fin d → Fin 2) n) = C ∧ T.FeasibleMass E n q m ∧
      (∀ p, 0 ≤ m p ∧ m p ≤ T.nodeCapacity E n q p) ∧
      ∀ p, ¬ (E ∩ (T.label n q p).cell).Nonempty → m p = 0 := by
  dsimp only
  let T := DyadicEuclideanCube.partition s (d := d)
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨pick,hCover,hCost⟩ := T.exists_cover_cost_eq_capacity E n q
    exact ⟨pick,(dyadic_cover_iff s q E hE pick).1 hCover,hCost⟩
  · rintro c ⟨pick,hCover,rfl⟩
    exact T.capacity_le_cost_of_cover E n q pick ((dyadic_cover_iff s q E hE pick).2 hCover)
  · obtain ⟨m,hRoot,hMass⟩ :=
      T.exists_feasibleMass E n q (T.capacity_nonneg E n q) le_rfl
    exact ⟨m,hRoot,hMass,T.feasibleMass_bounds E n q hMass,
      T.feasibleMass_eq_zero_of_unoccupied E n q hMass⟩

end MathLibrary.GeometricMeasureTheory
