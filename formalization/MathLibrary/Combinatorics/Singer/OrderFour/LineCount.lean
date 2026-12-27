import MathLibrary.Combinatorics.Singer.Construction.SingerDifferenceSet
import MathLibrary.Combinatorics.Singer.TraceHyperplanes.Incidence
import Mathlib.FieldTheory.Finite.Extension

namespace MathLibrary.Combinatorics.Singer.OrderFour

open DifferenceSets QuotientIntersection
open scoped BigOperators Pointwise

variable {P : Type*} [DecidableEq P]

/-- The lines through `p` other than the fixed line `ell`. -/
def otherLinesThrough (lines : Finset (Finset P)) (ell : Finset P) (p : P) :
    Finset (Finset P) :=
  (lines.filter fun m => p ∈ m).erase ell

/-- Forgetting the intersection point gives a bijection from the disjoint union
of the point fibers to all the other lines. -/
noncomputable def otherLinesByIntersection (lines : Finset (Finset P)) (ell : Finset P)
    (uniquePoint : ∀ m ∈ lines.erase ell, (ell ∩ m).card = 1) :
    (Σ p : ell, ↥(otherLinesThrough lines ell (p : P))) ≃ ↥(lines.erase ell) := by
  let forgetPoint :
      (Σ p : ell, ↥(otherLinesThrough lines ell (p : P))) → ↥(lines.erase ell) :=
    fun ⟨p, m⟩ =>
      ⟨m, Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp m.property).1,
          (Finset.mem_filter.mp (Finset.mem_erase.mp m.property).2).1⟩⟩
  have pointInIntersection (fiber : Σ p : ell, ↥(otherLinesThrough lines ell (p : P))) :
      (fiber.1 : P) ∈ ell ∩ (forgetPoint fiber : Finset P) :=
    Finset.mem_inter.mpr
      ⟨fiber.1.property, (Finset.mem_filter.mp (Finset.mem_erase.mp fiber.2.property).2).2⟩
  apply Equiv.ofBijective forgetPoint
  constructor
  · rintro ⟨p, m⟩ ⟨q, n⟩ same
    have sameLine : (forgetPoint ⟨p, m⟩ : Finset P) = forgetPoint ⟨q, n⟩ :=
      congrArg Subtype.val same
    obtain ⟨x, singleton⟩ :=
      Finset.card_eq_one.mp (uniquePoint _ (forgetPoint ⟨p, m⟩).property)
    have hp := pointInIntersection ⟨p, m⟩
    have hq := pointInIntersection ⟨q, n⟩
    rw [singleton] at hp
    rw [← sameLine, singleton] at hq
    have samePoint : p = q :=
      Subtype.ext ((Finset.mem_singleton.mp hp).trans (Finset.mem_singleton.mp hq).symm)
    subst q
    have sameFiberLine : m = n := Subtype.ext sameLine
    subst n
    rfl
  · intro m
    obtain ⟨x, singleton⟩ := Finset.card_eq_one.mp (uniquePoint m m.property)
    have hx : x ∈ ell ∩ (m : Finset P) := by rw [singleton]; exact Finset.mem_singleton_self x
    obtain ⟨hell, hm⟩ := Finset.mem_inter.mp hx
    obtain ⟨different, inLines⟩ := Finset.mem_erase.mp m.property
    refine ⟨⟨⟨x, hell⟩, ⟨m, ?_⟩⟩, Subtype.ext rfl⟩
    exact Finset.mem_erase.mpr ⟨different, Finset.mem_filter.mpr ⟨inLines, hm⟩⟩

/-- An actual order-four development has five lines through each point. For any
fixed line, the other lines have singleton intersections and split into five
fibers of size four. -/
theorem incidence_of_difference_set [AddCommGroup P] [Fintype P] {D : Finset P}
    (parameters : IsDifferenceSet D 5 1) (pointCount : Fintype.card P = 21) :
    let lines := development D
    lines.card = 21 ∧
    (∀ ell ∈ lines, ell.card = 5) ∧
    (∀ p : P, (lines.filter fun m => p ∈ m).card = 5) ∧
    ∀ ell ∈ lines,
      (∀ m ∈ lines.erase ell, (ell ∩ m).card = 1) ∧
      (∀ p ∈ ell, (otherLinesThrough lines ell p).card = 4) ∧
      (lines.erase ell).card = 5 * 4 ∧
      (lines.erase ell).card = lines.card - 1 := by
  dsimp only
  obtain ⟨design, pointDegree, intersections, _, _⟩ :=
    development_is_symmetric_design parameters (by decide) (by rw [pointCount]; decide)
  refine ⟨design.blocks_card.trans pointCount, design.block_size, pointDegree, ?_⟩
  intro ell hell
  have single : ∀ m ∈ (development D).erase ell, (ell ∩ m).card = 1 := by
    intro m hm
    obtain ⟨different, inLines⟩ := Finset.mem_erase.mp hm
    exact intersections ell hell m inLines (Ne.symm different)
  have four : ∀ p ∈ ell, (otherLinesThrough (development D) ell p).card = 4 := by
    intro p hp
    have membership : ell ∈ (development D).filter (fun m => p ∈ m) :=
      Finset.mem_filter.mpr ⟨hell, hp⟩
    rw [otherLinesThrough, Finset.card_erase_of_mem membership, pointDegree]
  refine ⟨single, four, ?_, Finset.card_erase_of_mem hell⟩
  have fiberCount := Fintype.card_congr (otherLinesByIntersection (development D) ell single)
  rw [Fintype.card_sigma, Fintype.card_coe] at fiberCount
  calc
    ((development D).erase ell).card =
        ∑ p : ell, Fintype.card ↥(otherLinesThrough (development D) ell (p : P)) :=
      fiberCount.symm
    _ = ell.card * 4 := by simp [Fintype.card_coe, four]
    _ = 5 * 4 := by rw [design.block_size ell hell]

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The four-element base field has characteristic two and degree two over its prime field. -/
abbrev Base := GaloisField 2 2

/-- A genuine cubic extension of the four-element field. -/
abbrev Cubic := FiniteField.Extension Base 2 3

/-- Points are nonzero extension elements modulo base-field scalars. -/
abbrev Point := Additive (SingerQuotient Base Cubic)

noncomputable local instance : Fintype Point := Fintype.ofFinite _
noncomputable local instance : DecidableEq Point := Classical.decEq _

theorem base_card : Nat.card Base = 4 := GaloisField.card 2 2 (by decide)

theorem cubic_degree : Module.finrank Base Cubic = 3 := FiniteField.finrank_extension Base 2 3

theorem cubic_card : Nat.card Cubic = 64 := by
  rw [FiniteField.natCard_extension, base_card]
  decide

/-- The actual trace-zero cosets, regarded as an additive difference set. -/
noncomputable def traceDifferenceSet : Finset Point := additive_trace_support Base Cubic

/-- Lines are the distinct translates of the trace-zero block. -/
noncomputable def lines : Finset (Finset Point) := development traceDifferenceSet

/-- Incidence with a translated trace block is membership of the representative
in the corresponding two-dimensional subspace. -/
theorem translate_mem_iff_plane (a x : Cubicˣ) :
    Additive.ofMul (unit_class Base Cubic x) ∈
        Additive.ofMul (unit_class Base Cubic a) +ᵥ traceDifferenceSet ↔
      (x : Cubic) ∈ translated_trace_kernel Base Cubic a := by
  rw [← Finset.mem_coe, Finset.coe_vadd_finset, traceDifferenceSet, coe_additive_trace_support]
  exact unit_class_mem_translated_kernel_block_iff Base Cubic a x

/-- The developed blocks are exactly the projective lines of the cubic extension. -/
theorem two_dimensional_iff_developed_line (W : Submodule Base Cubic) :
    Module.finrank Base W = 2 ↔
      ∃ B ∈ lines, ∀ u : Cubicˣ, Additive.ofMul (unit_class Base Cubic u) ∈ B ↔
        (u : Cubic) ∈ W := by
  constructor
  · intro dimension
    obtain ⟨a, rfl⟩ := exists_trace_kernel_translate Base Cubic cubic_degree W dimension
    refine ⟨Additive.ofMul (unit_class Base Cubic a) +ᵥ traceDifferenceSet, ?_,
      translate_mem_iff_plane a⟩
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  · rintro ⟨B, hB, sameIncidence⟩
    rw [lines, development] at hB
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (base_units Base Cubic) (Additive.toMul s)
    have sameShift : Additive.ofMul (unit_class Base Cubic a) = s := ha
    subst s
    have samePlane : W = translated_trace_kernel Base Cubic a := by
      ext w
      by_cases hw : w = 0
      · subst w
        simp
      · let u : Cubicˣ := Units.mk0 w hw
        exact (sameIncidence u).symm.trans (translate_mem_iff_plane a u)
    rw [samePlane]
    exact translated_trace_kernel_finrank Base Cubic cubic_degree a

/-- Singer's parameters for the actual trace support over the four-element field. -/
theorem singer_parameters :
    Nat.card Point = 21 ∧ IsDifferenceSet traceDifferenceSet 5 1 := by
  constructor
  · change Nat.card (Cubicˣ ⧸ base_scalar_units Base Cubic) = 21
    exact (unit_quotient_card Base Cubic cubic_degree).2.trans (by rw [base_card]; decide)
  · unfold traceDifferenceSet
    simpa only [base_card] using quotient_trace_is_difference_set Base Cubic cubic_degree

/-- A choice of generating extension unit gives cyclic labels modulo 21 for the
actual trace support. -/
theorem cyclic_singer_parameters :
    ∃ coordinates : ZMod 21 ≃+ Point,
      IsDifferenceSet (indexed_trace_support Base Cubic coordinates) 5 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Cubicˣ)
  have order : 21 = Nat.card Base ^ 2 + Nat.card Base + 1 := by
    rw [base_card]
    decide
  let coordinates := (ZMod.ringEquivCongr order).toAddEquiv.trans
    (unit_quotient_coordinates Base Cubic cubic_degree g hg).toAdditive
  exact ⟨coordinates, is_difference_set_affine_relabel singer_parameters.2 coordinates.symm 0⟩

/-- The incidence and the five-times-four count for the concrete Singer plane
in the textbook exercise. -/
theorem exercise_2_5 :
    lines.card = 21 ∧
    (∀ ell ∈ lines, ell.card = 5) ∧
    (∀ p : Point, (lines.filter fun m => p ∈ m).card = 5) ∧
    ∀ ell ∈ lines,
      (∀ m ∈ lines.erase ell, (ell ∩ m).card = 1) ∧
      (∀ p ∈ ell, (otherLinesThrough lines ell p).card = 4) ∧
      (lines.erase ell).card = 5 * 4 ∧
      (lines.erase ell).card = lines.card - 1 := by
  exact incidence_of_difference_set singer_parameters.2
    (Fintype.card_eq_nat_card.trans singer_parameters.1)

end MathLibrary.Combinatorics.Singer.OrderFour
