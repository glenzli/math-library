import MathLibrary.Combinatorics.ChainDecompositions.Dilworth.WidthPartitions
import MathLibrary.Combinatorics.ChainDecompositions.Matchings.PathPartitions
import MathLibrary.Combinatorics.ChainDecompositions.Mirsky.HeightPartitions
import Mathlib.Order.Cover

namespace MathLibrary.Combinatorics.ChainDecompositions.Exercises

private theorem two_le_parts {P I : Type*} [PartialOrder P] [Fintype I]
    (partition : IndexedChainPartition P I) {x y : P} (apart : ¬ (x ≤ y ∨ y ≤ x)) :
    2 ≤ Fintype.card I := by
  have different : partition.part x ≠ partition.part y :=
    fun equal => apart (partition.comparable equal)
  exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨partition.part x, partition.part y, different⟩⟩

namespace FourPoints

inductive Point
  | a | b | c | d
  deriving DecidableEq

open Point

instance : Fintype Point where
  elems := {a, b, c, d}
  complete x := by cases x <;> decide

private def before (x y : Point) : Prop :=
  (x = a ∧ (y = c ∨ y = d)) ∨ (x = b ∧ y = c)

private instance : DecidableRel before := fun x y => by
  unfold before
  infer_instance

private def weak (x y : Point) : Prop := x = y ∨ before x y

private instance : DecidableRel weak := fun x y => by
  unfold weak
  infer_instance

instance : PartialOrder Point where
  le := weak
  lt := before
  le_refl x := Or.inl rfl
  le_trans := by decide
  le_antisymm := by decide
  lt_iff_le_not_ge := by decide

instance : DecidableRel ((· ≤ ·) : Point → Point → Prop) :=
  fun x y => inferInstanceAs (Decidable (weak x y))

instance : DecidableRel ((· < ·) : Point → Point → Prop) :=
  fun x y => inferInstanceAs (Decidable (before x y))

theorem strict_comparisons (x y : Point) :
    x < y ↔ (x = a ∧ (y = c ∨ y = d)) ∨ (x = b ∧ y = c) :=
  Iff.rfl

private instance (C : Finset Point) : Decidable (IsChain (· ≤ ·) (C : Set Point)) :=
  inferInstanceAs (Decidable (∀ x : Point, x ∈ C → ∀ y : Point, y ∈ C → x ≠ y → x ≤ y ∨ y ≤ x))

private instance (A : Finset Point) : Decidable (IsAntichain (· ≤ ·) (A : Set Point)) :=
  inferInstanceAs (Decidable (∀ x : Point, x ∈ A → ∀ y : Point, y ∈ A → x ≠ y → ¬ x ≤ y))

theorem incomparable_pairs (x y : Point) :
    ¬ (x ≤ y ∨ y ≤ x) ↔
      ({x, y} : Finset Point) = {a, b} ∨ ({x, y} : Finset Point) = {b, d} ∨
        ({x, y} : Finset Point) = {c, d} :=
  (by decide : ∀ x y : Point, ¬ (x ≤ y ∨ y ≤ x) ↔
    ({x, y} : Finset Point) = {a, b} ∨ ({x, y} : Finset Point) = {b, d} ∨
      ({x, y} : Finset Point) = {c, d}) x y

private theorem antichain_card_le (A : Finset Point) :
    IsAntichain (· ≤ ·) (A : Set Point) → A.card ≤ 2 :=
  (by decide : ∀ A : Finset Point, IsAntichain (· ≤ ·) (A : Set Point) → A.card ≤ 2) A

theorem width_eq_two : Dilworth.width (Finset.univ : Finset Point) = 2 := by
  obtain ⟨A, _, antichain, size⟩ := Dilworth.exists_width_antichain (Finset.univ : Finset Point)
  have upper := antichain_card_le A antichain
  rw [size] at upper
  have lower := Dilworth.card_antichain_le_width
    (Finset.subset_univ ({a, b} : Finset Point))
    (by decide : IsAntichain (· ≤ ·) (({a, b} : Finset Point) : Set Point))
  exact le_antisymm upper lower

/-- The three unordered pairs are exactly the maximum antichains. -/
theorem maximum_antichains (A : Finset Point) :
    IsAntichain (· ≤ ·) (A : Set Point) ∧ A.card = Dilworth.width (Finset.univ : Finset Point) ↔
      A = {a, b} ∨ A = {b, d} ∨ A = {c, d} := by
  rw [width_eq_two]
  exact (by decide : ∀ A : Finset Point, IsAntichain (· ≤ ·) (A : Set Point) ∧ A.card = 2 ↔
    A = {a, b} ∨ A = {b, d} ∨ A = {c, d}) A

theorem height_eq_two : Mirsky.height Point = 2 := by
  obtain ⟨C, chain, size⟩ := Mirsky.height_attained (P := Point)
  have upper := (by decide : ∀ C : Finset Point, IsChain (· ≤ ·) (C : Set Point) → C.card ≤ 2) C chain
  rw [size] at upper
  have lower := Mirsky.card_le_height
    (by decide : IsChain (· ≤ ·) (({a, d} : Finset Point) : Set Point))
  exact le_antisymm upper lower

private def chainIndex : Point → Fin 2
  | a | d => 0
  | b | c => 1

def chainPartition : IndexedChainPartition Point (Fin 2) where
  part := chainIndex
  onto := by decide
  comparable := by decide

theorem chain_blocks_exact :
    {x | chainPartition.part x = 0} = ({a, d} : Set Point) ∧
    {x | chainPartition.part x = 1} = ({b, c} : Set Point) := by
  constructor
  · ext x
    change chainIndex x = 0 ↔ x = a ∨ x = d
    cases x <;> decide
  · ext x
    change chainIndex x = 1 ↔ x = b ∨ x = c
    cases x <;> decide

theorem minimum_chain_count :
    IsLeast {k : ℕ | Nonempty (IndexedChainPartition Point (Fin k))} 2 := by
  refine ⟨⟨chainPartition⟩, ?_⟩
  rintro k ⟨partition⟩
  simpa only [Fintype.card_fin] using
    two_le_parts partition (by decide : ¬ (a ≤ b ∨ b ≤ a))

private theorem equal_of_both_different {i j k : Fin 2} (hi : i ≠ k) (hj : j ≠ k) : i = j :=
  (by decide : ∀ i j k : Fin 2, i ≠ k → j ≠ k → i = j) i j k hi hj

/-- Any optimal partition induces exactly the same grouping, irrespective of its labels. -/
theorem optimal_partition_unique (partition : IndexedChainPartition Point (Fin 2)) (x y : Point) :
    partition.part x = partition.part y ↔ chainPartition.part x = chainPartition.part y := by
  have ab : partition.part a ≠ partition.part b :=
    fun h => (by decide : ¬ (a ≤ b ∨ b ≤ a)) (partition.comparable h)
  have db : partition.part d ≠ partition.part b :=
    fun h => (by decide : ¬ (d ≤ b ∨ b ≤ d)) (partition.comparable h)
  have dc : partition.part d ≠ partition.part c :=
    fun h => (by decide : ¬ (d ≤ c ∨ c ≤ d)) (partition.comparable h)
  have ad := equal_of_both_different ab db
  have bc := equal_of_both_different (Ne.symm db) (Ne.symm dc)
  cases x <;> cases y <;> simp [chainPartition, chainIndex, ← ad, ← bc, ab, Ne.symm ab]

private def layerIndex : Point → Fin 2
  | a | b => 0
  | c | d => 1

private instance (x : Point) (C : Finset Point) : Decidable (Mirsky.EndsAt x C) :=
  inferInstanceAs (Decidable (IsChain (· ≤ ·) (C : Set Point) ∧ x ∈ C ∧ ∀ y : Point, y ∈ C → y ≤ x))

private def endingChain : Point → Finset Point
  | a => {a}
  | b => {b}
  | c => {a, c}
  | d => {a, d}

theorem longest_ending_lengths (x : Point) : Mirsky.rho x = (layerIndex x).val + 1 := by
  obtain ⟨C, ends, largest⟩ := Mirsky.rho_attained x
  have upper := (by decide : ∀ (x : Point) (C : Finset Point),
    Mirsky.EndsAt x C → C.card ≤ (layerIndex x).val + 1) x C ends
  rw [largest] at upper
  have lower := Mirsky.card_le_rho
    ((by decide : ∀ x : Point, Mirsky.EndsAt x (endingChain x)) x)
  rw [(by decide : ∀ x : Point, (endingChain x).card = (layerIndex x).val + 1) x] at lower
  exact le_antisymm upper lower

def antichainPartition : Mirsky.AntichainPartition Point 2 where
  label := layerIndex
  usesAll := by decide
  antichain := by
    intro i x hx y hy different xy
    change layerIndex x = i at hx
    change layerIndex y = i at hy
    exact (by decide : ∀ x y : Point, layerIndex x = layerIndex y → x ≠ y → ¬ x ≤ y)
      x y (hx.trans hy.symm) different xy

theorem antichain_blocks_exact :
    antichainPartition.block 0 = ({a, b} : Set Point) ∧
    antichainPartition.block 1 = ({c, d} : Set Point) := by
  constructor
  · ext x
    change layerIndex x = 0 ↔ x = a ∨ x = b
    cases x <;> decide
  · ext x
    change layerIndex x = 1 ↔ x = c ∨ x = d
    cases x <;> decide

theorem minimum_antichain_count :
    IsLeast {k : ℕ | Nonempty (Mirsky.AntichainPartition Point k)} 2 := by
  refine ⟨⟨antichainPartition⟩, ?_⟩
  rintro k ⟨partition⟩
  simpa only [height_eq_two] using Mirsky.height_le_partition partition

end FourPoints

namespace FivePoints

inductive Point
  | a | b | u | c | d
  deriving DecidableEq

open Point

instance : Fintype Point where
  elems := {a, b, u, c, d}
  complete x := by cases x <;> decide

theorem point_card : Fintype.card Point = 5 := by decide

/-- The four edges originally given in the exercise. -/
def Hasse (x y : Point) : Prop :=
  ((x = a ∨ x = b) ∧ y = u) ∨ (x = u ∧ (y = c ∨ y = d))

private instance : DecidableRel Hasse := fun x y => by
  unfold Hasse
  infer_instance

private def before (x y : Point) : Prop :=
  Hasse x y ∨ ((x = a ∨ x = b) ∧ (y = c ∨ y = d))

private instance : DecidableRel before := fun x y => by
  unfold before
  infer_instance

private def weak (x y : Point) : Prop := x = y ∨ before x y

private instance : DecidableRel weak := fun x y => by
  unfold weak
  infer_instance

instance : PartialOrder Point where
  le := weak
  lt := before
  le_refl x := Or.inl rfl
  le_trans := by decide
  le_antisymm := by decide
  lt_iff_le_not_ge := by decide

instance : DecidableRel ((· ≤ ·) : Point → Point → Prop) :=
  fun x y => inferInstanceAs (Decidable (weak x y))

instance : DecidableRel ((· < ·) : Point → Point → Prop) :=
  fun x y => inferInstanceAs (Decidable (before x y))

theorem strict_comparisons (x y : Point) :
    x < y ↔ Hasse x y ∨ ((x = a ∨ x = b) ∧ (y = c ∨ y = d)) :=
  Iff.rfl

/-- The prescribed relation really generates this strict partial order. -/
theorem generated_by_hasse (x y : Point) : Relation.TransGen Hasse x y ↔ x < y := by
  constructor
  · intro path
    induction path with
    | single edge => exact Or.inl edge
    | tail _ edge ih => exact ih.trans (show _ < _ from Or.inl edge)
  · intro comparison
    rcases (strict_comparisons x y).mp comparison with edge | ⟨low, high⟩
    · exact .single edge
    · exact (Relation.TransGen.single (show Hasse x u from Or.inl ⟨low, rfl⟩)).tail
        (Or.inr ⟨rfl, high⟩)

theorem covers_exact (x y : Point) : x ⋖ y ↔ Hasse x y :=
  (by decide : ∀ x y : Point, (x < y ∧ ∀ z : Point, x < z → ¬ z < y) ↔ Hasse x y) x y

/-- The allowed edges are restricted to real covers in this auxiliary matching problem. -/
def UsesCovers (M : StrictMatching Point) : Prop :=
  ∀ {x y}, (x, y) ∈ M.edges → x ⋖ y

theorem cover_matching_le_two (M : StrictMatching Point) (onlyCovers : UsesCovers M) :
    M.edges.card ≤ 2 := by
  let group (e : Point × Point) : Fin 2 := if e.2 = u then 0 else 1
  have incident {x y : Point} (inM : (x, y) ∈ M.edges) : y = u ∨ x = u := by
    rcases (covers_exact x y).mp (onlyCovers inM) with ⟨_, eq⟩ | ⟨eq, _⟩
    · exact Or.inl eq
    · exact Or.inr eq
  have injectiveOn : Set.InjOn group (M.edges : Set (Point × Point)) := by
    rintro ⟨x, y⟩ hp ⟨z, w⟩ hq same
    have hp' : (x, y) ∈ M.edges := hp
    have hq' : (z, w) ∈ M.edges := hq
    by_cases hy : y = u
    · have hw : w = u := by
        by_contra no
        simp [group, hy, no] at same
      subst y
      subst w
      exact congrArg (fun v => (v, u)) (M.unique_source hp' hq')
    · have hw : w ≠ u := by
        intro yes
        simp [group, hy, yes] at same
      have hx := (incident hp').resolve_left hy
      have hz := (incident hq').resolve_left hw
      subst x
      subst z
      exact congrArg (fun v => (u, v)) (M.unique_target hp' hq')
  have bound := Finset.card_le_univ (M.edges.image group)
  simpa only [Finset.card_image_of_injOn injectiveOn, Fintype.card_fin] using bound

private def coverEdges : Finset (Point × Point) := {(a, u), (u, c)}

def coverWitness : StrictMatching Point where
  edges := coverEdges
  strict := by decide
  unique_target := by decide
  unique_source := by decide

theorem cover_witness_valid : UsesCovers coverWitness := by
  intro x y edge
  apply (covers_exact x y).mpr
  exact (by decide : ∀ x y : Point, (x, y) ∈ coverEdges → Hasse x y) x y edge

theorem cover_matching_maximum :
    IsGreatest {k : ℕ | ∃ M : StrictMatching Point, UsesCovers M ∧ M.edges.card = k} 2 := by
  refine ⟨⟨coverWitness, cover_witness_valid, by decide⟩, ?_⟩
  rintro k ⟨M, onlyCovers, rfl⟩
  exact cover_matching_le_two M onlyCovers

private def allWitnessEdges : Finset (Point × Point) := {(a, c), (b, u), (u, d)}

def strictWitness : StrictMatching Point where
  edges := allWitnessEdges
  strict := by decide
  unique_target := by decide
  unique_source := by decide

theorem strict_matching_maximum :
    IsGreatest {k : ℕ | ∃ M : StrictMatching Point, M.edges.card = k} 3 := by
  classical
  refine ⟨⟨strictWitness, by decide⟩, ?_⟩
  rintro k ⟨M, rfl⟩
  letI : Fintype M.Roots := Fintype.ofFinite _
  have roots := two_le_parts M.toChainPartition (by decide : ¬ (a ≤ b ∨ b ≤ a))
  have sum := M.card_edges_add_card_roots
  rw [point_card] at sum
  omega

private def pathIndex : Point → Fin 2
  | a | c => 0
  | b | u | d => 1

def chainPartition : IndexedChainPartition Point (Fin 2) where
  part := pathIndex
  onto := by decide
  comparable := by decide

theorem chain_blocks_exact :
    {x | chainPartition.part x = 0} = ({a, c} : Set Point) ∧
    {x | chainPartition.part x = 1} = ({b, u, d} : Set Point) := by
  constructor
  · ext x
    change pathIndex x = 0 ↔ x = a ∨ x = c
    cases x <;> decide
  · ext x
    change pathIndex x = 1 ↔ x = b ∨ x = u ∨ x = d
    cases x <;> decide

/-- The three-edge matching is exactly the one obtained from the two displayed chains. -/
theorem strict_witness_is_partition_matching : chainPartition.toMatching.edges = strictWitness.edges := by
  ext e
  obtain ⟨x, y⟩ := e
  change chainPartition.toMatching.Step x y ↔ (x, y) ∈ allWitnessEdges
  rw [chainPartition.toMatching_step_iff]
  exact (by decide : ∀ x y : Point, (x < y ∧ pathIndex x = pathIndex y ∧
    ∀ z : Point, pathIndex z = pathIndex x → ¬ (x < z ∧ z < y)) ↔ (x, y) ∈ allWitnessEdges) x y

theorem minimum_chain_count :
    IsLeast {k : ℕ | Nonempty (IndexedChainPartition Point (Fin k))} 2 := by
  refine ⟨⟨chainPartition⟩, ?_⟩
  rintro k ⟨partition⟩
  simpa only [Fintype.card_fin] using
    two_le_parts partition (by decide : ¬ (a ≤ b ∨ b ≤ a))

theorem count_from_covers : Fintype.card Point - 2 = 3 := by
  rw [point_card]

end FivePoints

end MathLibrary.Combinatorics.ChainDecompositions.Exercises
