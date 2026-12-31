import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Diagonal blocks in the symmetries of a square

The actual dihedral group acts on the four cyclically numbered vertices.
A quarter-turn witnesses failure for both adjacent pairs through zero. The
diagonal through zero has orbit size two and setwise stabilizer order four.
-/

open scoped Pointwise
open DihedralGroup

namespace MathLibrary.AbstractAlgebra.SquareDiagonalBlocks

abbrev Square := DihedralGroup 4
abbrev Vertex := ZMod 4

/-- A rotation adds its index; `sr k` first rotates by `k` and then reflects. -/
def move : Square → Vertex → Vertex
  | r k, x => k + x
  | sr k, x => -k - x

/-- The standard action of all eight square symmetries on the four vertices. -/
scoped instance squareVertexAction : MulAction Square Vertex where
  smul := move
  one_smul x := by
    change move 1 x = x
    simpa only [one_def, move] using (zero_add x)
  mul_smul g h x := by
    change move (g * h) x = move g (move h x)
    cases g <;> cases h
    · simp only [r_mul_r, move]
      ring
    · simp only [r_mul_sr, move]
      ring
    · simp only [sr_mul_r, move]
      ring
    · simp only [sr_mul_sr, move]
      ring

open scoped MathLibrary.AbstractAlgebra.SquareDiagonalBlocks

local instance squarePretransitive : MulAction.IsPretransitive Square Vertex where
  exists_smul_eq x y := ⟨r (y - x), by
    change y - x + x = y
    exact sub_add_cancel y x⟩

private theorem same_images_of_zero_one : ∀ g h : Square,
    move g 0 = move h 0 → move g 1 = move h 1 → g = h := by decide

/-- The eight dihedral elements induce distinct permutations of the vertices. -/
theorem square_action_faithful : FaithfulSMul Square Vertex :=
  ⟨fun {g h} he => same_images_of_zero_one g h (he 0) (he 1)⟩

/-- The square symmetry group has eight elements. -/
theorem square_group_card : Nat.card Square = 8 := DihedralGroup.nat_card (n := 4)

/-- The pair of opposite vertices which contains zero. -/
def diagonal : Finset Vertex := {0, 2}

/-- The pair of opposite vertices which does not contain zero. -/
def otherDiagonal : Finset Vertex := {1, 3}

private def translate (g : Square) (B : Finset Vertex) : Finset Vertex := B.image (move g)

private theorem coe_translate (g : Square) (B : Finset Vertex) :
    (translate g B : Set Vertex) = g • (B : Set Vertex) := by
  calc
    _ = (fun x : Vertex => g • x) '' (B : Set Vertex) := Finset.coe_image
    _ = _ := Set.image_smul (a := g) (t := (B : Set Vertex))

private theorem rotate_next :
    translate (r 1) ({0, 1} : Finset Vertex) = {1, 2} := by decide

private theorem rotate_previous :
    translate (r 1) ({0, 3} : Finset Vertex) = {0, 1} := by decide

private theorem not_block_of_intersecting_image (g : Square) (B T : Finset Vertex)
    (hT : translate g B = T) (x y : Vertex) (hxT : x ∈ T) (hxB : x ∈ B)
    (hyT : y ∈ T) (hyB : y ∉ B) : ¬ MulAction.IsBlock Square (B : Set Vertex) := by
  intro hB
  have hset : g • (B : Set Vertex) = (T : Set Vertex) :=
    (coe_translate g B).symm.trans (congrArg (fun U : Finset Vertex => (U : Set Vertex)) hT)
  have hn : (g • (B : Set Vertex) ∩ (B : Set Vertex)).Nonempty := by
    rw [hset]
    exact ⟨x, hxT, hxB⟩
  have h : (T : Set Vertex) = (B : Set Vertex) := hset.symm.trans (hB.smul_eq_of_nonempty hn)
  have hy : y ∈ (T : Set Vertex) := hyT
  rw [h] at hy
  exact hyB hy

/-- Math Workspace anchor: h-496e2b508404a2d6

The quarter-turn sends each adjacent pair through zero to the indicated pair. -/
theorem adjacent_rotation_images :
    (r 1 : Square) • ({0, 1} : Set Vertex) = {1, 2} ∧
      (r 1 : Square) • ({0, 3} : Set Vertex) = {0, 1} := by
  have h₁ := (coe_translate (r 1) ({0, 1} : Finset Vertex)).symm.trans
    (congrArg (fun U : Finset Vertex => (U : Set Vertex)) rotate_next)
  have h₂ := (coe_translate (r 1) ({0, 3} : Finset Vertex)).symm.trans
    (congrArg (fun U : Finset Vertex => (U : Set Vertex)) rotate_previous)
  simpa only [Finset.coe_insert, Finset.coe_singleton] using And.intro h₁ h₂

/-- Math Workspace anchor: h-496e2b508404a2d6

Each of the two adjacent pairs through zero overlaps a distinct translate. -/
theorem adjacent_pairs_not_blocks :
    ¬ MulAction.IsBlock Square ({0, 1} : Set Vertex) ∧
      ¬ MulAction.IsBlock Square ({0, 3} : Set Vertex) := by
  have h₁ := not_block_of_intersecting_image (r 1) {0, 1} {1, 2} rotate_next 1 2
    (by decide) (by decide) (by decide) (by decide)
  have h₂ := not_block_of_intersecting_image (r 1) {0, 3} {0, 1} rotate_previous 0 1
    (by decide) (by decide) (by decide) (by decide)
  simpa only [Finset.coe_insert, Finset.coe_singleton] using And.intro h₁ h₂

private theorem diagonal_images_finite : ∀ g : Square,
    translate g diagonal = diagonal ∨ translate g diagonal = otherDiagonal := by decide

private theorem turn_diagonal_finite : translate (r 1) diagonal = otherDiagonal := by decide

private theorem turn_diagonal :
    (r 1 : Square) • (diagonal : Set Vertex) = (otherDiagonal : Set Vertex) :=
  (coe_translate (r 1) diagonal).symm.trans
    (congrArg (fun U : Finset Vertex => (U : Set Vertex)) turn_diagonal_finite)

private theorem diagonal_disjoint : Disjoint (otherDiagonal : Set Vertex) (diagonal : Set Vertex) := by
  have h : ∀ x : Vertex, x ∈ otherDiagonal → x ∉ diagonal := by decide
  exact Set.disjoint_left.mpr fun {x} hx => h x hx

private theorem diagonal_ne : (diagonal : Set Vertex) ≠ (otherDiagonal : Set Vertex) := by
  intro h
  have hz : (0 : Vertex) ∈ (diagonal : Set Vertex) := (show (0 : Vertex) ∈ diagonal from by decide)
  rw [h] at hz
  exact (show (0 : Vertex) ∉ otherDiagonal from by decide) hz

private theorem diagonal_images (g : Square) :
    g • (diagonal : Set Vertex) = (diagonal : Set Vertex) ∨
      g • (diagonal : Set Vertex) = (otherDiagonal : Set Vertex) := by
  rw [← coe_translate]
  rcases diagonal_images_finite g with h | h
  · exact Or.inl (congrArg (fun U : Finset Vertex => (U : Set Vertex)) h)
  · exact Or.inr (congrArg (fun U : Finset Vertex => (U : Set Vertex)) h)

/-- Math Workspace anchor: h-496e2b508404a2d6

The pair of opposite vertices through zero is a block. -/
theorem diagonal_isBlock : MulAction.IsBlock Square (diagonal : Set Vertex) := by
  rw [MulAction.isBlock_iff_smul_eq_or_disjoint]
  intro g
  rcases diagonal_images g with h | h
  · exact Or.inl h
  · exact Or.inr (h.symm ▸ diagonal_disjoint)

/-- Math Workspace anchor: h-496e2b508404a2d6

A nontrivial block through zero has exactly two vertices. -/
theorem nontrivial_block_card {B : Set Vertex} (h0 : 0 ∈ B)
    (hB : MulAction.IsBlock Square B) (hnt : ¬ MulAction.IsTrivialBlock B) : B.ncard = 2 := by
  have hs : ¬ B.Subsingleton := fun h => hnt (Or.inl h)
  have hu : B ≠ Set.univ := fun h => hnt (Or.inr h)
  have hlo : 1 < B.ncard := Set.one_lt_ncard_iff_nontrivial.mpr (Set.not_subsingleton_iff.mp hs)
  have hhi : B.ncard < 4 := by
    simpa only [Nat.card_zmod] using Set.ncard_lt_card hu
  have hd : B.ncard ∣ 4 := by
    simpa only [Nat.card_zmod] using hB.ncard_dvd_card ⟨0, h0⟩
  have hm := Nat.mem_divisors.mpr ⟨hd, (by decide : (4 : ℕ) ≠ 0)⟩
  rw [show (4 : ℕ).divisors = {1, 2, 4} by decide] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hm | hm | hm <;> omega

private theorem diagonal_not_trivial : ¬ MulAction.IsTrivialBlock (diagonal : Set Vertex) := by
  rintro (h | h)
  · have hz : (0 : Vertex) ∈ (diagonal : Set Vertex) := (show (0 : Vertex) ∈ diagonal from by decide)
    have ht : (2 : Vertex) ∈ (diagonal : Set Vertex) := (show (2 : Vertex) ∈ diagonal from by decide)
    exact (by decide : (0 : Vertex) ≠ 2) (h hz ht)
  · have hn : (1 : Vertex) ∉ diagonal := by decide
    have hm : (1 : Vertex) ∈ (diagonal : Set Vertex) := h.symm ▸ Set.mem_univ (1 : Vertex)
    exact hn hm

/-- Math Workspace anchor: h-496e2b508404a2d6

The diagonal is the unique nontrivial block containing vertex zero. -/
theorem nontrivial_origin_blocks (B : Set Vertex) :
    (0 ∈ B ∧ MulAction.IsBlock Square B ∧ ¬ MulAction.IsTrivialBlock B) ↔
      B = (diagonal : Set Vertex) := by
  constructor
  · rintro ⟨h0, hB, hnt⟩
    obtain ⟨x, y, hxy, hp⟩ := Set.ncard_eq_two.mp (nontrivial_block_card h0 hB hnt)
    have hz : (0 : Vertex) = x ∨ 0 = y := by
      rw [hp] at h0
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h0
    obtain ⟨z, hzne, hBz⟩ : ∃ z : Vertex, z ≠ 0 ∧ B = {0, z} := by
      rcases hz with hz | hz
      · subst x
        exact ⟨y, Ne.symm hxy, hp⟩
      · subst y
        exact ⟨x, hxy, hp.trans (Set.pair_comm _ _)⟩
    rw [hBz] at hB ⊢
    fin_cases z
    · exact (hzne rfl).elim
    · exact (adjacent_pairs_not_blocks.1 hB).elim
    · change ({0, 2} : Set Vertex) = (diagonal : Set Vertex)
      simp only [diagonal, Finset.coe_insert, Finset.coe_singleton]
    · exact (adjacent_pairs_not_blocks.2 hB).elim
  · rintro rfl
    exact ⟨(show (0 : Vertex) ∈ diagonal from by decide), diagonal_isBlock, diagonal_not_trivial⟩

/-- Math Workspace anchor: h-496e2b508404a2d6

The actual orbit of a diagonal consists of both diagonals. -/
theorem diagonal_orbit : MulAction.orbit Square (diagonal : Set Vertex) =
    {(diagonal : Set Vertex), (otherDiagonal : Set Vertex)} := by
  ext B
  constructor
  · rintro ⟨g, rfl⟩
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using diagonal_images g
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl
    · exact MulAction.mem_orbit_self _
    · exact ⟨r 1, turn_diagonal⟩

/-- Math Workspace anchor: h-496e2b508404a2d6

The setwise stabilizer of the diagonal through zero has four elements. -/
theorem diagonal_setwise_stabilizer_card :
    Nat.card (MulAction.stabilizer Square (diagonal : Set Vertex)) = 4 := by
  have horbit : Nat.card ↥(MulAction.orbit Square (diagonal : Set Vertex)) = 2 := by
    rw [Nat.card_coe_set_eq, diagonal_orbit, Set.ncard_pair diagonal_ne]
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup Square (diagonal : Set Vertex))
  rw [Nat.card_prod, horbit, square_group_card] at h
  omega

end MathLibrary.AbstractAlgebra.SquareDiagonalBlocks
