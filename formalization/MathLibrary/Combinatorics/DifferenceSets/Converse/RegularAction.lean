import MathLibrary.Combinatorics.DifferenceSets.Development
import Mathlib.Data.ZMod.Basic

namespace MathLibrary.Combinatorics.DifferenceSets

open Finset
open scoped Pointwise

noncomputable section

variable {G P : Type*} [AddCommGroup G] [AddAction G P]

/-- The point reached from the base point by each group element. -/
def orbit_coordinates (base_point : P)
    (point_regular : Function.Bijective (fun s : G => s +ᵥ base_point)) : G ≃ P :=
  Equiv.ofBijective (fun s : G => s +ᵥ base_point) point_regular

/-- Label every point of a block by its unique group element. -/
def labeled_block (base_point : P)
    (point_regular : Function.Bijective (fun s : G => s +ᵥ base_point)) (block : Finset P) :
    Finset G :=
  (orbit_coordinates base_point point_regular).symm.finsetCongr block

private theorem mem_labeled_block (base_point : P)
    (point_regular : Function.Bijective (fun s : G => s +ᵥ base_point)) (block : Finset P) (x : G) :
    x ∈ labeled_block base_point point_regular block ↔ x +ᵥ base_point ∈ block := by
  simp [labeled_block, Equiv.finsetCongr_apply, orbit_coordinates]

variable [DecidableEq G] [DecidableEq P]

private theorem labeled_translate (base_point : P)
    (point_regular : Function.Bijective (fun s : G => s +ᵥ base_point))
    (block : Finset P) (s : G) :
    labeled_block base_point point_regular (s +ᵥ block) =
      s +ᵥ labeled_block base_point point_regular block := by
  ext x
  rw [mem_labeled_block, ← Finset.neg_vadd_mem_iff, ← Finset.neg_vadd_mem_iff,
    mem_labeled_block, vadd_eq_add, add_vadd]

variable [Fintype G] [Fintype P]

/-- The base block of a symmetric design with regular point and block actions is a difference set
in its coordinates. Regularity is bijectivity of the actual orbit maps. -/
theorem recover_difference_set {k lam : ℕ} (blocks : Finset (Finset P))
    (design : IsSimpleSymmetricDesign blocks k lam)
    (base_point : P) (base_block : blocks)
    (stable : ∀ (s : G) (B : Finset P), B ∈ blocks → s +ᵥ B ∈ blocks)
    (point_regular : Function.Bijective (fun s : G => s +ᵥ base_point))
    (block_regular : Function.Bijective
      (fun s : G => (⟨s +ᵥ base_block.val, stable s _ base_block.property⟩ : blocks))) :
    IsDifferenceSet (labeled_block base_point point_regular base_block.val) k lam := by
  classical
  let label := (orbit_coordinates base_point point_regular).symm.finsetCongr
  let D := labeled_block base_point point_regular base_block.val
  have block_size : D.card = k := by
    change (base_block.val.map (orbit_coordinates base_point point_regular).symm.toEmbedding).card = _
    rw [card_map]
    exact design.block_size base_block.val base_block.property
  have translated (s : G) : label (s +ᵥ base_block.val) = s +ᵥ D :=
    labeled_translate base_point point_regular base_block.val s
  have mapped_blocks : blocks.map label.toEmbedding = development D := by
    ext B
    rw [development, mem_image]
    constructor
    · intro h
      obtain ⟨original, h_original, rfl⟩ := mem_map.mp h
      obtain ⟨s, hs⟩ := block_regular.surjective ⟨original, h_original⟩
      refine ⟨s, mem_univ _, ?_⟩
      rw [← translated]
      exact congrArg (fun B : blocks => label B.val) hs
    · rintro ⟨s, _, rfl⟩
      exact mem_map.mpr ⟨s +ᵥ base_block.val, stable s _ base_block.property, translated s⟩
  have translates_injective : Function.Injective (fun s : G => s +ᵥ D) := by
    intro s t eq
    apply block_regular.injective
    apply Subtype.ext
    apply label.injective
    exact (translated s).trans (eq.trans (translated t).symm)
  have membership (B : Finset P) (x : G) : x ∈ label B ↔ x +ᵥ base_point ∈ B :=
    mem_labeled_block base_point point_regular B x
  refine ⟨block_size, ?_⟩
  intro t ht
  have different : t +ᵥ base_point ≠ (0 : G) +ᵥ base_point :=
    fun equality => ht (point_regular.injective equality)
  have same_filtered :
      (development D).filter (fun B => t ∈ B ∧ 0 ∈ B) =
      (blocks.filter (fun B => t +ᵥ base_point ∈ B ∧ (0 : G) +ᵥ base_point ∈ B)).map
        label.toEmbedding := by
    rw [← mapped_blocks, filter_map]
    congr 1
    ext B
    simp [Function.comp_def, membership]
  calc
    differenceCount D t = ((development D).filter (fun B => t ∈ B ∧ 0 ∈ B)).card := by
      simpa using (point_pair_degree D translates_injective t 0).symm
    _ = lam := by
      rw [same_filtered, card_map]
      exact design.pair_degree _ _ different

omit [DecidableEq P] in
/-- Cyclic coordinates have as many possible labels as there are points. -/
theorem cyclic_orbit_cardinality {v : ℕ} [NeZero v] [AddAction (ZMod v) P]
    (base_point : P) (regular : Function.Bijective (fun s : ZMod v => s +ᵥ base_point)) :
    Fintype.card P = v := by
  exact (Fintype.card_congr (orbit_coordinates base_point regular)).symm.trans (ZMod.card v)

end

end MathLibrary.Combinatorics.DifferenceSets
