import MathLibrary.Combinatorics.ChainDecompositions.Dilworth.WidthPartitions
import MathLibrary.Combinatorics.ChainDecompositions.Mirsky.HeightPartitions
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sum.Order
import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Widths and heights of finite grids and sums

For a grid, coordinate fibers and rank fibers attain the partition bounds.
The opposite diagonal and a boundary path witness the width and height.
For sums, concatenating labels or embedding them into the same initial
interval implements the two ways of composing partitions.
-/

namespace MathLibrary.Combinatorics.ChainDecompositions.CompositeExamples

open scoped Classical
open Dilworth Mirsky

noncomputable section

universe u v

/-- The entire finite poset as a finite set. -/
abbrev whole (P : Type*) [Fintype P] : Finset P := Finset.univ

/-- The width of the entire finite poset. -/
abbrev finiteWidth (P : Type*) [Fintype P] [PartialOrder P] : ℕ := width (whole P)

private def partitionFromLabels {P : Type*} [Fintype P] [PartialOrder P] {k : ℕ}
    (f : P → Fin k) (onto : Function.Surjective f)
    (comparable : ∀ {x y}, f x = f y → x ≤ y ∨ y ≤ x) : ChainPartition (whole P) k where
  label x := f x.val
  fiber_chain := fun h => comparable h
  onto i := by
    obtain ⟨x, hx⟩ := onto i
    exact ⟨⟨x, Finset.mem_univ _⟩, hx⟩

section Grid

variable {m n : ℕ}

/-- Partition the grid into full columns indexed by the first coordinate. -/
def firstCoordinatePartition (hn : 0 < n) : ChainPartition (whole (Fin m × Fin n)) m :=
  partitionFromLabels Prod.fst (fun i => ⟨(i, ⟨0, hn⟩), rfl⟩) fun {x y} h =>
    (le_total x.2 y.2).imp (fun hxy => ⟨h.le, hxy⟩) (fun hyx => ⟨h.symm.le, hyx⟩)

/-- Partition the grid into full rows indexed by the second coordinate. -/
def secondCoordinatePartition (hm : 0 < m) : ChainPartition (whole (Fin m × Fin n)) n :=
  partitionFromLabels Prod.snd (fun j => ⟨(⟨0, hm⟩, j), rfl⟩) fun {x y} h =>
    (le_total x.1 y.1).imp (fun hxy => ⟨hxy, h.le⟩) (fun hyx => ⟨hyx, h.symm.le⟩)

/-- Use as many coordinate fibers as the smaller grid dimension. -/
def gridChainPartition (hm : 0 < m) (hn : 0 < n) : ChainPartition (whole (Fin m × Fin n)) (min m n) := by
  by_cases h : m ≤ n
  · rw [min_eq_left h]
    exact firstCoordinatePartition hn
  · rw [min_eq_right (le_of_not_ge h)]
    exact secondCoordinatePartition hm

private def diagonalEmbedding (hmn : m ≤ n) : Fin m ↪ (Fin m × Fin n) where
  toFun i := (i, i.rev.castLE hmn)
  inj' := fun _ _ h => congrArg Prod.fst h

private def diagonalOfLE (hmn : m ≤ n) : Finset (Fin m × Fin n) :=
  Finset.univ.map (diagonalEmbedding hmn)

private theorem diagonalOfLE_isAntichain (hmn : m ≤ n) :
    IsAntichain (· ≤ ·) (diagonalOfLE hmn : Set (Fin m × Fin n)) := by
  intro x hx y hy hne hle
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
  have hij : i ≤ j := hle.1
  have hrev : i.rev ≤ j.rev := hle.2
  exact hne (congrArg (diagonalEmbedding hmn) (hij.antisymm (Fin.rev_le_rev.mp hrev)))

/-- The opposite diagonal in the square on the shorter side of the rectangle. -/
def gridAntidiagonal (m n : ℕ) : Finset (Fin m × Fin n) :=
  if hmn : m ≤ n then diagonalOfLE hmn
  else (diagonalOfLE (le_of_not_ge hmn)).map
    (OrderIso.prodComm (α := Fin n) (β := Fin m)).toEquiv.toEmbedding

theorem gridAntidiagonal_card (m n : ℕ) : (gridAntidiagonal m n).card = min m n := by
  by_cases h : m ≤ n
  · rw [gridAntidiagonal, dif_pos h, min_eq_left h]
    simp [diagonalOfLE]
  · rw [gridAntidiagonal, dif_neg h, min_eq_right (le_of_not_ge h)]
    simp [diagonalOfLE]

theorem gridAntidiagonal_isAntichain (m n : ℕ) :
    IsAntichain (· ≤ ·) (gridAntidiagonal m n : Set (Fin m × Fin n)) := by
  by_cases h : m ≤ n
  · simpa only [gridAntidiagonal, dif_pos h] using diagonalOfLE_isAntichain h
  · rw [gridAntidiagonal, dif_neg h, Finset.coe_map]
    exact (diagonalOfLE_isAntichain (le_of_not_ge h)).image_embedding
      (OrderIso.prodComm (α := Fin n) (β := Fin m)).toOrderEmbedding

/-- The zero-based coordinate-sum rank in the product order. -/
def gridRank (p : Fin m × Fin n) : ℕ := p.1.val + p.2.val

theorem gridRank_strictMono : StrictMono (gridRank (m := m) (n := n)) := by
  intro x y h
  have h1 : x.1.val ≤ y.1.val := h.le.1
  have h2 : x.2.val ≤ y.2.val := h.le.2
  apply lt_of_le_of_ne (Nat.add_le_add h1 h2)
  intro he
  change x.1.val + x.2.val = y.1.val + y.2.val at he
  exact h.ne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- Walk from the lower corner along the first coordinate, then along the second. -/
def gridPathPoint (hm : 0 < m) (hn : 0 < n) (t : Fin (m + n - 1)) : Fin m × Fin n :=
  (⟨min t.val (m - 1), by omega⟩, ⟨t.val - (m - 1), by have ht := t.isLt; omega⟩)

theorem gridPathPoint_rank (hm : 0 < m) (hn : 0 < n) (t : Fin (m + n - 1)) :
    gridRank (gridPathPoint hm hn t) = t.val := by
  change min t.val (m - 1) + (t.val - (m - 1)) = t.val
  omega

theorem gridPathPoint_first (hm : 0 < m) (hn : 0 < n) :
    gridPathPoint hm hn ⟨0, by omega⟩ = (⟨0, hm⟩, ⟨0, hn⟩) := by
  apply Prod.ext <;> apply Fin.ext <;> simp [gridPathPoint]

theorem gridPathPoint_last (hm : 0 < m) (hn : 0 < n) :
    gridPathPoint hm hn ⟨m + n - 2, by omega⟩ = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) := by
  apply Prod.ext <;> apply Fin.ext <;> dsimp [gridPathPoint] <;> omega

private theorem gridPathPoint_monotone (hm : 0 < m) (hn : 0 < n) :
    Monotone (gridPathPoint hm hn) := by
  intro i j h
  change min i.val (m - 1) ≤ min j.val (m - 1) ∧ i.val - (m - 1) ≤ j.val - (m - 1)
  exact ⟨min_le_min_right (m - 1) (show i.val ≤ j.val from h), Nat.sub_le_sub_right h _⟩

/-- The boundary path as the actual finite set of grid vertices. -/
def gridLongestChain (hm : 0 < m) (hn : 0 < n) : Finset (Fin m × Fin n) :=
  Finset.univ.map ⟨gridPathPoint hm hn, fun i j h => Fin.ext (by
    simpa only [gridPathPoint_rank] using congrArg gridRank h)⟩

theorem gridLongestChain_card (hm : 0 < m) (hn : 0 < n) :
    (gridLongestChain hm hn).card = m + n - 1 := by
  simp [gridLongestChain]

theorem gridLongestChain_corners (hm : 0 < m) (hn : 0 < n) :
    (⟨0, hm⟩, ⟨0, hn⟩) ∈ gridLongestChain hm hn ∧
      (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) ∈ gridLongestChain hm hn := by
  exact ⟨Finset.mem_map.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, gridPathPoint_first hm hn⟩,
    Finset.mem_map.mpr ⟨⟨m + n - 2, by omega⟩, Finset.mem_univ _, gridPathPoint_last hm hn⟩⟩

theorem gridLongestChain_isChain (hm : 0 < m) (hn : 0 < n) :
    IsChain (· ≤ ·) (gridLongestChain hm hn : Set (Fin m × Fin n)) := by
  intro x hx y hy _
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
  exact (le_total i j).imp (fun h => gridPathPoint_monotone hm hn h) (fun h => gridPathPoint_monotone hm hn h)

/-- The coordinate-sum fibers partition the grid into antichains. -/
def gridRankPartition (hm : 0 < m) (hn : 0 < n) : AntichainPartition (Fin m × Fin n) (m + n - 1) where
  label p := ⟨gridRank p, by have h1 := p.1.isLt; have h2 := p.2.isLt; unfold gridRank; omega⟩
  usesAll t := ⟨gridPathPoint hm hn t, Fin.ext (gridPathPoint_rank hm hn t)⟩
  antichain i := by
    intro x hx y hy hne hle
    exact (gridRank_strictMono (lt_of_le_of_ne hle hne)).ne (congrArg Fin.val (hx.trans hy.symm))

theorem grid_width (hm : 0 < m) (hn : 0 < n) : finiteWidth (Fin m × Fin n) = min m n := by
  refine (gridChainPartition hm hn).chain_count_ge_width.antisymm ?_
  calc
    min m n = (gridAntidiagonal m n).card := (gridAntidiagonal_card m n).symm
    _ ≤ _ := card_antichain_le_width (Finset.subset_univ _) (gridAntidiagonal_isAntichain m n)

theorem grid_height (hm : 0 < m) (hn : 0 < n) : height (Fin m × Fin n) = m + n - 1 := by
  refine (height_le_partition (gridRankPartition hm hn)).antisymm ?_
  calc
    m + n - 1 = (gridLongestChain hm hn).card := (gridLongestChain_card hm hn).symm
    _ ≤ _ := card_le_height (gridLongestChain_isChain hm hn)

theorem grid_optimal_counts (hm : 0 < m) (hn : 0 < n) :
    IsLeast {k : ℕ | Nonempty (ChainPartition (whole (Fin m × Fin n)) k)} (min m n) ∧
      IsLeast {k : ℕ | Nonempty (AntichainPartition (Fin m × Fin n) k)} (m + n - 1) := by
  exact ⟨by simpa only [grid_width hm hn] using (dilworth (whole (Fin m × Fin n))).1,
    by simpa only [grid_height hm hn] using (mirsky (P := Fin m × Fin n))⟩

end Grid

section Sums

variable {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
variable [Fintype P] [Fintype Q]

private def wholeLabel {m : ℕ} (D : ChainPartition (whole P) m) (x : P) : Fin m :=
  D.label ⟨x, Finset.mem_univ _⟩

private theorem wholeLabel_surjective {m : ℕ} (D : ChainPartition (whole P) m) :
    Function.Surjective (wholeLabel D) := by
  intro i
  obtain ⟨x, hx⟩ := D.onto i
  exact ⟨x.val, hx⟩

private theorem wholeLabel_compare {m : ℕ} (D : ChainPartition (whole P) m) {x y : P}
    (h : wholeLabel D x = wholeLabel D y) : x ≤ y ∨ y ≤ x := D.fiber_chain h

private def concatLabels {m n : ℕ} (a : P → Fin m) (b : Q → Fin n) (z : P ⊕ Q) : Fin (m + n) :=
  finSumFinEquiv (Sum.map a b z)

omit [PartialOrder P] [PartialOrder Q] [Fintype P] [Fintype Q] in
private theorem concatLabels_surjective {m n : ℕ} {a : P → Fin m} {b : Q → Fin n}
    (ha : Function.Surjective a) (hb : Function.Surjective b) : Function.Surjective (concatLabels a b) := by
  intro i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  rcases j with j | j
  · obtain ⟨x, rfl⟩ := ha j
    exact ⟨Sum.inl x, rfl⟩
  · obtain ⟨y, rfl⟩ := hb j
    exact ⟨Sum.inr y, rfl⟩

private def paddedLabels {m n : ℕ} (a : P → Fin m) (b : Q → Fin n) : P ⊕ Q → Fin (max m n) :=
  Sum.elim (fun x => (a x).castLE (le_max_left _ _)) (fun y => (b y).castLE (le_max_right _ _))

omit [PartialOrder P] [PartialOrder Q] [Fintype P] [Fintype Q] in
private theorem paddedLabels_surjective {m n : ℕ} {a : P → Fin m} {b : Q → Fin n}
    (ha : Function.Surjective a) (hb : Function.Surjective b) : Function.Surjective (paddedLabels a b) := by
  intro i
  rcases le_total m n with h | h
  · let j : Fin n := ⟨i.val, by have hi := i.isLt; omega⟩
    obtain ⟨y, hy⟩ := hb j
    refine ⟨Sum.inr y, Fin.ext ?_⟩
    change (b y).val = i.val
    exact congrArg Fin.val hy
  · let j : Fin m := ⟨i.val, by have hi := i.isLt; omega⟩
    obtain ⟨x, hx⟩ := ha j
    refine ⟨Sum.inl x, Fin.ext ?_⟩
    change (a x).val = i.val
    exact congrArg Fin.val hx

/-- The chain partitions of the two disjoint summands are concatenated. -/
def disjointChainPartition {m n : ℕ} (A : ChainPartition (whole P) m)
    (B : ChainPartition (whole Q) n) : ChainPartition (whole (P ⊕ Q)) (m + n) := by
  refine partitionFromLabels (concatLabels (wholeLabel A) (wholeLabel B))
    (concatLabels_surjective (wholeLabel_surjective A) (wholeLabel_surjective B)) ?_
  intro x y h
  have hs := finSumFinEquiv.injective h
  rcases x with x | x <;> rcases y with y | y <;> simp at hs
  · exact (wholeLabel_compare A hs).imp Sum.inl_le_inl_iff.mpr Sum.inl_le_inl_iff.mpr
  · exact (wholeLabel_compare B hs).imp Sum.inr_le_inr_iff.mpr Sum.inr_le_inr_iff.mpr

/-- Pair antichain blocks by their initial indices, padding the shorter list. -/
def disjointAntichainPartition {m n : ℕ} (A : AntichainPartition P m)
    (B : AntichainPartition Q n) : AntichainPartition (P ⊕ Q) (max m n) where
  label := paddedLabels A.label B.label
  usesAll := paddedLabels_surjective A.usesAll B.usesAll
  antichain i := by
    intro x hx y hy hne hle
    rcases x with x | x <;> rcases y with y | y
    · have hc : A.label x = A.label y := (Fin.castLEEmb (le_max_left m n)).injective (hx.trans hy.symm)
      exact A.antichain (A.label y) hc rfl (fun h => hne (congrArg Sum.inl h)) (Sum.inl_le_inl_iff.mp hle)
    · exact Sum.not_inl_le_inr hle
    · exact Sum.not_inr_le_inl hle
    · have hc : B.label x = B.label y := (Fin.castLEEmb (le_max_right m n)).injective (hx.trans hy.symm)
      exact B.antichain (B.label y) hc rfl (fun h => hne (congrArg Sum.inr h)) (Sum.inr_le_inr_iff.mp hle)

/-- Pair chain blocks by their initial indices, with the left block preceding the right block. -/
def ordinalChainPartition {m n : ℕ} (A : ChainPartition (whole P) m)
    (B : ChainPartition (whole Q) n) : ChainPartition (whole (P ⊕ₗ Q)) (max m n) := by
  refine partitionFromLabels (paddedLabels (wholeLabel A) (wholeLabel B) ∘ ofLex)
    ((paddedLabels_surjective (wholeLabel_surjective A) (wholeLabel_surjective B)).comp ofLex.surjective) ?_
  intro x y heq
  obtain ⟨x, rfl⟩ := toLex.surjective x
  obtain ⟨y, rfl⟩ := toLex.surjective y
  rcases x with x | x <;> rcases y with y | y
  · have hc : wholeLabel A x = wholeLabel A y := (Fin.castLEEmb (le_max_left m n)).injective heq
    exact (wholeLabel_compare A hc).imp Sum.Lex.inl_le_inl_iff.mpr Sum.Lex.inl_le_inl_iff.mpr
  · exact Or.inl (Sum.Lex.inl_le_inr x y)
  · exact Or.inr (Sum.Lex.inl_le_inr y x)
  · have hc : wholeLabel B x = wholeLabel B y := (Fin.castLEEmb (le_max_right m n)).injective heq
    exact (wholeLabel_compare B hc).imp Sum.Lex.inr_le_inr_iff.mpr Sum.Lex.inr_le_inr_iff.mpr

/-- Antichain blocks stay in separate summands in the ordinal sum. -/
def ordinalAntichainPartition {m n : ℕ} (A : AntichainPartition P m)
    (B : AntichainPartition Q n) : AntichainPartition (P ⊕ₗ Q) (m + n) where
  label := concatLabels A.label B.label ∘ ofLex
  usesAll := (concatLabels_surjective A.usesAll B.usesAll).comp ofLex.surjective
  antichain i := by
    intro x hx y hy hne hle
    have hh := finSumFinEquiv.injective (hx.trans hy.symm)
    obtain ⟨x, rfl⟩ := toLex.surjective x
    obtain ⟨y, rfl⟩ := toLex.surjective y
    rcases x with x | x <;> rcases y with y | y <;> simp at hh
    · exact A.antichain (A.label y) hh rfl
        (fun h => hne (congrArg (fun a => toLex (Sum.inl a)) h)) (Sum.Lex.inl_le_inl_iff.mp hle)
    · exact B.antichain (B.label y) hh rfl
        (fun h => hne (congrArg (fun b => toLex (Sum.inr b)) h)) (Sum.Lex.inr_le_inr_iff.mp hle)

private def disjointInl : P ↪o P ⊕ Q := ⟨Function.Embedding.inl, Sum.inl_le_inl_iff⟩
private def disjointInr : Q ↪o P ⊕ Q := ⟨Function.Embedding.inr, Sum.inr_le_inr_iff⟩
private def ordinalInl : P ↪o P ⊕ₗ Q :=
  ⟨Function.Embedding.inl.trans toLex.toEmbedding, Sum.Lex.inl_le_inl_iff⟩
private def ordinalInr : Q ↪o P ⊕ₗ Q :=
  ⟨Function.Embedding.inr.trans toLex.toEmbedding, Sum.Lex.inr_le_inr_iff⟩

private theorem width_le_of_embedding {R : Type*} {T : Type*} [Fintype R] [Fintype T]
    [PartialOrder R] [PartialOrder T] (e : R ↪o T) : finiteWidth R ≤ finiteWidth T := by
  obtain ⟨A, _, hA, hcard⟩ := exists_width_antichain (whole R)
  calc
    finiteWidth R = (A.map e.toEmbedding).card := by simpa only [Finset.card_map] using hcard.symm
    _ ≤ _ := card_antichain_le_width (Finset.subset_univ _) (by
      simpa only [Finset.coe_map] using hA.image_embedding e)

private theorem height_le_of_embedding {R : Type*} {T : Type*} [Finite R] [Finite T]
    [PartialOrder R] [PartialOrder T] (e : R ↪o T) : height R ≤ height T := by
  obtain ⟨C, hC, hcard⟩ := height_attained (P := R)
  calc
    height R = (C.map e.toEmbedding).card := by simpa only [Finset.card_map] using hcard.symm
    _ ≤ _ := card_le_height (by simpa only [Finset.coe_map] using hC.image e)

omit [Fintype P] [Fintype Q] in
/-- Combine actual antichains by disjoint union. -/
theorem disjoint_antichain (A : Finset P) (B : Finset Q)
    (ha : IsAntichain (· ≤ ·) (A : Set P)) (hb : IsAntichain (· ≤ ·) (B : Set Q)) :
    IsAntichain (· ≤ ·) (A.disjSum B : Set (P ⊕ Q)) := by
  intro x hx y hy hn hle
  rcases x with x | x <;> rcases y with y | y
  · exact ha (Finset.inl_mem_disjSum.mp hx) (Finset.inl_mem_disjSum.mp hy)
      (fun h => hn (congrArg Sum.inl h)) (Sum.inl_le_inl_iff.mp hle)
  · exact Sum.not_inl_le_inr hle
  · exact Sum.not_inr_le_inl hle
  · exact hb (Finset.inr_mem_disjSum.mp hx) (Finset.inr_mem_disjSum.mp hy)
      (fun h => hn (congrArg Sum.inr h)) (Sum.inr_le_inr_iff.mp hle)

omit [Fintype P] [Fintype Q] in
/-- Concatenate two actual chains in the ordinal sum. -/
theorem ordinal_chain (C : Finset P) (D : Finset Q)
    (hc : IsChain (· ≤ ·) (C : Set P)) (hd : IsChain (· ≤ ·) (D : Set Q)) :
    IsChain (· ≤ ·) ((C.disjSum D).map toLex.toEmbedding : Set (P ⊕ₗ Q)) := by
  intro x hx y hy hn
  obtain ⟨x, hxm, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y, hym, rfl⟩ := Finset.mem_map.mp hy
  rcases x with x | x <;> rcases y with y | y
  · exact (hc (Finset.inl_mem_disjSum.mp hxm) (Finset.inl_mem_disjSum.mp hym)
      (fun h => hn (congrArg (fun a => toLex (Sum.inl a)) h))).imp
        Sum.Lex.inl_le_inl_iff.mpr Sum.Lex.inl_le_inl_iff.mpr
  · exact Or.inl (Sum.Lex.inl_le_inr x y)
  · exact Or.inr (Sum.Lex.inl_le_inr y x)
  · exact (hd (Finset.inr_mem_disjSum.mp hxm) (Finset.inr_mem_disjSum.mp hym)
      (fun h => hn (congrArg (fun b => toLex (Sum.inr b)) h))).imp
        Sum.Lex.inr_le_inr_iff.mpr Sum.Lex.inr_le_inr_iff.mpr

omit [Fintype P] [Fintype Q] in
/-- A chain of the disjoint sum lies wholly in one summand. -/
theorem disjoint_chain_one_side (C : Finset (P ⊕ Q)) (hC : IsChain (· ≤ ·) (C : Set (P ⊕ Q))) :
    (∀ x : P, Sum.inl x ∉ C) ∨ (∀ y : Q, Sum.inr y ∉ C) := by
  by_cases h : ∃ x : P, Sum.inl x ∈ C
  · obtain ⟨x, hx⟩ := h
    right
    intro y hy
    rcases hC hx hy (by simp) with hxy | hyx
    · exact Sum.not_inl_le_inr hxy
    · exact Sum.not_inr_le_inl hyx
  · exact Or.inl fun x hx => h ⟨x, hx⟩

omit [Fintype P] [Fintype Q] in
/-- An antichain of the ordinal sum lies wholly in one summand. -/
theorem ordinal_antichain_one_side (A : Finset (P ⊕ₗ Q))
    (hA : IsAntichain (· ≤ ·) (A : Set (P ⊕ₗ Q))) :
    (∀ x : P, toLex (Sum.inl x) ∉ A) ∨ (∀ y : Q, toLex (Sum.inr y) ∉ A) := by
  by_cases h : ∃ x : P, toLex (Sum.inl x) ∈ A
  · obtain ⟨x, hx⟩ := h
    right
    intro y hy
    have hne : (toLex (Sum.inl x) : P ⊕ₗ Q) ≠ toLex (Sum.inr y) := by
      intro he
      have hs : (Sum.inl x : P ⊕ Q) = Sum.inr y := (@toLex (P ⊕ Q)).injective he
      cases hs
    exact hA hx hy hne (Sum.Lex.inl_le_inr x y)
  · exact Or.inl fun x hx => h ⟨x, hx⟩

theorem disjoint_width : finiteWidth (P ⊕ Q) = finiteWidth P + finiteWidth Q := by
  obtain ⟨CP⟩ := exists_chain_partition (whole P)
  obtain ⟨CQ⟩ := exists_chain_partition (whole Q)
  refine (disjointChainPartition CP CQ).chain_count_ge_width.antisymm ?_
  obtain ⟨A, _, ha, hA⟩ := exists_width_antichain (whole P)
  obtain ⟨B, _, hb, hB⟩ := exists_width_antichain (whole Q)
  calc
    finiteWidth P + finiteWidth Q = (A.disjSum B).card := by rw [Finset.card_disjSum, hA, hB]
    _ ≤ _ := card_antichain_le_width (Finset.subset_univ _) (disjoint_antichain A B ha hb)

theorem disjoint_height : height (P ⊕ Q) = max (height P) (height Q) :=
  (height_le_partition (disjointAntichainPartition (heightPartition (P := P)) (heightPartition (P := Q)))).antisymm
    (max_le (height_le_of_embedding (disjointInl (P := P) (Q := Q)))
      (height_le_of_embedding (disjointInr (P := P) (Q := Q))))

theorem ordinal_width : finiteWidth (P ⊕ₗ Q) = max (finiteWidth P) (finiteWidth Q) := by
  obtain ⟨CP⟩ := exists_chain_partition (whole P)
  obtain ⟨CQ⟩ := exists_chain_partition (whole Q)
  exact (ordinalChainPartition CP CQ).chain_count_ge_width.antisymm
    (max_le (width_le_of_embedding (ordinalInl (P := P) (Q := Q)))
      (width_le_of_embedding (ordinalInr (P := P) (Q := Q))))

theorem ordinal_height : height (P ⊕ₗ Q) = height P + height Q := by
  refine (height_le_partition (ordinalAntichainPartition (heightPartition (P := P)) (heightPartition (P := Q)))).antisymm ?_
  obtain ⟨C, hc, hC⟩ := height_attained (P := P)
  obtain ⟨D, hd, hD⟩ := height_attained (P := Q)
  calc
    height P + height Q = ((C.disjSum D).map toLex.toEmbedding).card := by
      rw [Finset.card_map, Finset.card_disjSum, hC, hD]
    _ ≤ _ := card_le_height (ordinal_chain C D hc hd)

theorem disjoint_optimal_counts :
    IsLeast {k : ℕ | Nonempty (ChainPartition (whole (P ⊕ Q)) k)} (finiteWidth P + finiteWidth Q) ∧
      IsLeast {k : ℕ | Nonempty (AntichainPartition (P ⊕ Q) k)} (max (height P) (height Q)) :=
  ⟨by simpa only [disjoint_width] using (dilworth (whole (P ⊕ Q))).1,
    by simpa only [disjoint_height] using (mirsky (P := P ⊕ Q))⟩

theorem ordinal_optimal_counts :
    IsLeast {k : ℕ | Nonempty (ChainPartition (whole (P ⊕ₗ Q)) k)} (max (finiteWidth P) (finiteWidth Q)) ∧
      IsLeast {k : ℕ | Nonempty (AntichainPartition (P ⊕ₗ Q) k)} (height P + height Q) :=
  ⟨by simpa only [ordinal_width] using (dilworth (whole (P ⊕ₗ Q))).1,
    by simpa only [ordinal_height] using (mirsky (P := P ⊕ₗ Q))⟩

end Sums

end

end MathLibrary.Combinatorics.ChainDecompositions.CompositeExamples
