import MathLibrary.Combinatorics.ChainDecompositions.Konig.MatchingCovers
import MathLibrary.Combinatorics.ChainDecompositions.Matchings.PathPartitions
import Mathlib.Order.Antichain

/-!
# Chain and antichain witnesses from the same matching and cover

The left and right sides carry separate copies of the same partial order.
Uncovered original points are identified with the actual roots of the matching.
-/

namespace MathLibrary.Combinatorics.ChainDecompositions.MatchingWitnesses

universe u v

variable {P : Type u} [PartialOrder P]
variable (M : BipartiteMatching (fun x y : P => x < y))

/-- Use the same edge set in the path-partition construction. -/
def asStrictMatching : StrictMatching P :=
  ⟨M.edges, M.supported, M.unique_right, M.unique_left⟩

private theorem partition_injOn_antichain {I : Type v}
    (partition : IndexedChainPartition P I) {A : Set P} (anti : IsAntichain (· ≤ ·) A) :
    Set.InjOn partition.part A := by
  intro x hx y hy same
  rcases partition.comparable same with xy | yx
  · exact anti.eq hx hy xy
  · exact (anti.eq hy hx yx).symm

variable [Fintype P] (C : BipartiteCover (fun x y : P => x < y))

/-- Original vertices for which the cover selects neither copy. -/
noncomputable def uncovered : Finset P := by
  classical
  exact Finset.univ \ (C.left ∪ C.right)

@[simp] theorem mem_uncovered {x : P} : x ∈ uncovered C ↔ x ∉ C.left ∧ x ∉ C.right := by
  classical
  simp [uncovered, not_or]

theorem uncovered_antichain : IsAntichain (· ≤ ·) (uncovered C : Set P) := by
  intro x hx y hy different ordered
  have leftAbsent := (mem_uncovered C).mp hx
  have rightAbsent := (mem_uncovered C).mp hy
  exact (C.covers (lt_of_le_of_ne ordered different)).elim leftAbsent.1 rightAbsent.2

/-- Taking the union of the two sets of original points can only lower the cover count. -/
theorem card_le_uncovered_add_cover : Fintype.card P ≤ (uncovered C).card + C.size := by
  classical
  have count := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (C.left ∪ C.right))
  rw [Finset.card_univ] at count
  have unionBound := Finset.card_union_le C.left C.right
  change Fintype.card P ≤ (Finset.univ \ (C.left ∪ C.right)).card + (C.left.card + C.right.card)
  omega

/-- Restrict the actual root map to the uncovered original points. -/
noncomputable def uncoveredRoot (x : uncovered C) : (asStrictMatching M).Roots :=
  (asStrictMatching M).rootOf x.val

theorem uncoveredRoot_bijective (sameSize : M.edges.card = C.size) :
    Function.Bijective (uncoveredRoot M C) := by
  letI : Fintype (asStrictMatching M).Roots := Fintype.ofFinite _
  have injective : Function.Injective (uncoveredRoot M C) := by
    intro x y same
    apply Subtype.ext
    exact partition_injOn_antichain (asStrictMatching M).toChainPartition (uncovered_antichain C)
      x.property y.property same
  have upper := Fintype.card_le_of_injective (uncoveredRoot M C) injective
  have count := (asStrictMatching M).card_edges_add_card_roots
  change M.edges.card + Fintype.card (asStrictMatching M).Roots = Fintype.card P at count
  have lower := card_le_uncovered_add_cover C
  have rootLe : Fintype.card (asStrictMatching M).Roots ≤ Fintype.card (uncovered C) := by
    rw [Fintype.card_coe]
    omega
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨injective, le_antisymm upper rootLe⟩

/-- The equivalence uses the very same root map that indexes the path partition. -/
noncomputable def uncoveredRootEquiv (sameSize : M.edges.card = C.size) :
    uncovered C ≃ (asStrictMatching M).Roots :=
  Equiv.ofBijective (uncoveredRoot M C) (uncoveredRoot_bijective M C sameSize)

theorem card_uncovered_add_matching (sameSize : M.edges.card = C.size) :
    (uncovered C).card + M.edges.card = Fintype.card P := by
  letI : Fintype (asStrictMatching M).Roots := Fintype.ofFinite _
  have count := (asStrictMatching M).card_edges_add_card_roots
  change M.edges.card + Fintype.card (asStrictMatching M).Roots = Fintype.card P at count
  have cards := Fintype.card_congr (uncoveredRootEquiv M C sameSize)
  rw [Fintype.card_coe] at cards
  omega

/-- In every actual matching path, exactly one original point avoids both sides of the cover. -/
theorem each_chain_exactly_one (sameSize : M.edges.card = C.size) (r : (asStrictMatching M).Roots) :
    ∃! x : P, x ∈ uncovered C ∧ (asStrictMatching M).toChainPartition.part x = r := by
  have bijective := uncoveredRoot_bijective M C sameSize
  obtain ⟨x, reaches⟩ := bijective.surjective r
  refine ⟨x.val, ⟨x.property, reaches⟩, ?_⟩
  intro y hy
  have same : uncoveredRoot M C ⟨y, hy.1⟩ = uncoveredRoot M C x := hy.2.trans reaches.symm
  exact congrArg Subtype.val (bijective.injective same)

/-- Every antichain injects into these actual roots. The uncovered one fills them. -/
theorem uncovered_is_maximum (sameSize : M.edges.card = C.size) :
    IsGreatest {k : ℕ | ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = k}
      (uncovered C).card := by
  letI : Fintype (asStrictMatching M).Roots := Fintype.ofFinite _
  refine ⟨⟨uncovered C, uncovered_antichain C, rfl⟩, ?_⟩
  rintro k ⟨A, anti, rfl⟩
  have injective : Function.Injective (fun x : A => (asStrictMatching M).rootOf x.val) := by
    intro x y same
    exact Subtype.ext (partition_injOn_antichain (asStrictMatching M).toChainPartition
      anti x.property y.property same)
  have upper := Fintype.card_le_of_injective _ injective
  have cards := Fintype.card_congr (uncoveredRootEquiv M C sameSize)
  rw [Fintype.card_coe] at upper cards
  exact upper.trans_eq cards.symm

/-- The chain count of the matching is minimal, witnessed by the uncovered antichain. -/
theorem matching_chain_count_is_minimum (sameSize : M.edges.card = C.size) :
    IsLeast {k : ℕ | Nonempty (IndexedChainPartition P (Fin k))} (uncovered C).card := by
  refine ⟨(chain_partition_iff_matching _).mpr ?_, ?_⟩
  · refine ⟨asStrictMatching M, ?_⟩
    change M.edges.card + (uncovered C).card = Fintype.card P
    rw [Nat.add_comm, card_uncovered_add_matching M C sameSize]
  · rintro k ⟨partition⟩
    have injective : Function.Injective (fun x : uncovered C => partition.part x.val) := by
      intro x y same
      exact Subtype.ext (partition_injOn_antichain partition (uncovered_antichain C)
        x.property y.property same)
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ injective

/-- The Kőnig witnesses give the maximum antichain and the actual minimal chain partition together. -/
theorem konig_chain_antichain_witnesses :
    ∃ matching : BipartiteMatching (fun x y : P => x < y),
    ∃ cover : BipartiteCover (fun x y : P => x < y),
      matching.edges.card = cover.size ∧
      (∀ other : BipartiteMatching (fun x y : P => x < y), other.edges.card ≤ matching.edges.card) ∧
      (∀ other : BipartiteCover (fun x y : P => x < y), cover.size ≤ other.size) ∧
      Function.Bijective (uncoveredRoot matching cover) ∧
      IsGreatest {k : ℕ | ∃ A : Finset P, IsAntichain (· ≤ ·) (A : Set P) ∧ A.card = k}
        (uncovered cover).card ∧
      IsLeast {k : ℕ | Nonempty (IndexedChainPartition P (Fin k))} (uncovered cover).card ∧
      ∀ r : (asStrictMatching matching).Roots, ∃! x : P, x ∈ uncovered cover ∧
        (asStrictMatching matching).toChainPartition.part x = r := by
  obtain ⟨matching, cover, sameSize, maxMatching, minCover⟩ :=
    konig_matching_cover (fun x y : P => x < y)
  exact ⟨matching, cover, sameSize, maxMatching, minCover, uncoveredRoot_bijective matching cover sameSize,
    uncovered_is_maximum matching cover sameSize, matching_chain_count_is_minimum matching cover sameSize,
    each_chain_exactly_one matching cover sameSize⟩

end MathLibrary.Combinatorics.ChainDecompositions.MatchingWitnesses
