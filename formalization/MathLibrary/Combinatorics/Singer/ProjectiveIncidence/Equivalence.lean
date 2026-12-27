import MathLibrary.Combinatorics.Singer.CyclicCoordinates.UnitQuotient
import MathLibrary.Combinatorics.Singer.TraceHyperplanes.Incidence
import MathLibrary.Combinatorics.Singer.PlaneAxioms.Incidence

/-!
# The incidence equivalence for Singer blocks

The points are actual unit cosets and the blocks are actual translates of the trace-zero
coset set. The comparison maps them to the one- and two-dimensional subspaces of the
extension and identifies incidence with subspace inclusion.
-/

namespace MathLibrary.Combinatorics.Singer.ProjectiveIncidence

open QuotientIntersection
open scoped Pointwise

noncomputable section

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

abbrev ProjectivePoint := {U : Submodule K L // Module.finrank K U = 1}

abbrev ProjectiveLine := {W : Submodule K L // Module.finrank K W = 2}

/-- Blocks are sets of cosets, indexed by the range of translation. -/
def singer_blocks : Set (Set (SingerQuotient K L)) :=
  Set.range (fun g : SingerQuotient K L => g • trace_zero_cosets K L)

/-- The direction of each point in the actual Singer quotient. -/
def point_direction : SingerQuotient K L ≃ ProjectivePoint K L :=
  (one_dimensional_subspaces_equiv_unit_quotient K L).symm

theorem point_direction_unit (x : Lˣ) :
    (point_direction K L (unit_class K L x) : Submodule K L) = Submodule.span K {(x : L)} := by
  let p := Projectivization.mk K (x : L) x.ne_zero
  have hp : one_dimensional_subspaces_equiv_unit_quotient K L
      ((Projectivization.equivSubmodule K L) p) = unit_class K L x := by
    simp only [one_dimensional_subspaces_equiv_unit_quotient, Equiv.trans_apply,
      Equiv.symm_apply_apply, Equiv.ofBijective_apply]
    exact (unit_quotient_eq_iff_smul K L (Units.mk0 p.rep p.rep_nonzero) x).mpr
      ((Projectivization.mk_eq_mk_iff K p.rep (x : L) p.rep_nonzero x.ne_zero).mp p.mk_rep)
  rw [point_direction, ← hp]
  have heq := (one_dimensional_subspaces_equiv_unit_quotient K L).symm_apply_apply
    ((Projectivization.equivSubmodule K L) p)
  exact (congrArg (fun U : ProjectivePoint K L => U.val) heq).trans
    (Projectivization.submodule_mk (K := K) (x : L) x.ne_zero)

/-- All quotient points whose directions lie in a fixed subspace. -/
def projective_block (W : Submodule K L) : Set (SingerQuotient K L) :=
  {p | (point_direction K L p : Submodule K L) ≤ W}

theorem projective_block_of_translate (a : Lˣ) :
    projective_block K L (translated_trace_kernel K L a) =
      unit_class K L a • trace_zero_cosets K L := by
  ext p
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (base_units K L) p
  change unit_class K L x = p at hx
  subst p
  change (point_direction K L (unit_class K L x) : Submodule K L) ≤ translated_trace_kernel K L a ↔ _
  rw [point_direction_unit, unit_class_mem_translated_kernel_block_iff]
  exact Submodule.span_singleton_le_iff_mem _ _

theorem projective_block_injective : Function.Injective (projective_block K L) := by
  intro W U h
  ext x
  by_cases hx : x = 0
  · simp [hx]
  · have ht := Set.ext_iff.mp h (unit_class K L (Units.mk0 x hx))
    change (point_direction K L (unit_class K L (Units.mk0 x hx)) : Submodule K L) ≤ W ↔
      (point_direction K L (unit_class K L (Units.mk0 x hx)) : Submodule K L) ≤ U at ht
    simpa only [point_direction_unit, Units.val_mk0, Submodule.span_singleton_le_iff_mem] using ht

variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

/-- Every actual translated block corresponds to exactly one two-dimensional subspace. -/
def line_to_singer_block (degree : Module.finrank K L = 3) :
    ProjectiveLine K L ≃ singer_blocks K L := by
  let toBlock (W : ProjectiveLine K L) : singer_blocks K L :=
    ⟨projective_block K L W.val, by
      obtain ⟨a, ha⟩ := exists_trace_kernel_translate K L degree W.val W.property
      refine ⟨unit_class K L a, ?_⟩
      rw [ha, projective_block_of_translate]⟩
  refine Equiv.ofBijective toBlock ⟨?_, ?_⟩
  · intro W U h
    exact Subtype.ext (projective_block_injective K L (congrArg Subtype.val h))
  · rintro ⟨B, ⟨g, rfl⟩⟩
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (base_units K L) g
    change unit_class K L a = g at ha
    subst g
    exact ⟨⟨translated_trace_kernel K L a, translated_trace_kernel_finrank K L degree a⟩,
      Subtype.ext (projective_block_of_translate K L a)⟩

/-- Membership of an actual point in an actual block is exactly projective incidence. -/
theorem singer_incidence_iff (degree : Module.finrank K L = 3)
    (p : SingerQuotient K L) (B : singer_blocks K L) :
    p ∈ (B : Set (SingerQuotient K L)) ↔
      (point_direction K L p : Submodule K L) ≤ ((line_to_singer_block K L degree).symm B : Submodule K L) := by
  let W := (line_to_singer_block K L degree).symm B
  have hB : B.val = projective_block K L W.val :=
    (congrArg Subtype.val ((line_to_singer_block K L degree).apply_symm_apply B)).symm
  change p ∈ B.val ↔ (point_direction K L p : Submodule K L) ≤ W.val
  rw [hB]
  rfl

/-- Two distinct actual Singer points belong to exactly one actual translated block. -/
theorem singer_points_unique_block (degree : Module.finrank K L = 3)
    (p q : SingerQuotient K L) (different : p ≠ q) :
    ∃! B : singer_blocks K L, p ∈ B.val ∧ q ∈ B.val := by
  let e := point_direction K L
  let f := line_to_singer_block K L degree
  have hne : (e p : Submodule K L) ≠ (e q : Submodule K L) :=
    fun eq => different (e.injective (Subtype.ext eq))
  obtain ⟨W, hW, unique⟩ := (distinct_lines_span_unique_plane (e p).property (e q).property hne).2
  let line : ProjectiveLine K L := ⟨W, hW.1⟩
  refine ⟨f line, ?_, ?_⟩
  · constructor
    · apply (singer_incidence_iff K L degree p _).mpr
      change (e p : Submodule K L) ≤ (f.symm (f line) : Submodule K L)
      rw [f.symm_apply_apply]
      exact hW.2.1
    · apply (singer_incidence_iff K L degree q _).mpr
      change (e q : Submodule K L) ≤ (f.symm (f line) : Submodule K L)
      rw [f.symm_apply_apply]
      exact hW.2.2
  · intro B hB
    apply f.symm.injective
    rw [f.symm_apply_apply]
    exact Subtype.ext (unique _ ⟨(f.symm B).property,
      (singer_incidence_iff K L degree p B).mp hB.1,
      (singer_incidence_iff K L degree q B).mp hB.2⟩)

/-- Two distinct actual Singer blocks meet in exactly one Singer point. -/
theorem singer_blocks_unique_point (degree : Module.finrank K L = 3)
    (B D : singer_blocks K L) (different : B ≠ D) :
    ∃! p : SingerQuotient K L, p ∈ B.val ∧ p ∈ D.val := by
  let e := point_direction K L
  let f := line_to_singer_block K L degree
  let U := f.symm B
  let W := f.symm D
  have hne : (U : Submodule K L) ≠ W := fun eq => different (f.symm.injective (Subtype.ext eq))
  have dim : Module.finrank K (U.val ⊓ W.val : Submodule K L) = 1 :=
    distinct_planes_intersect_in_line degree U.property W.property hne
  let direction : ProjectivePoint K L := ⟨U.val ⊓ W.val, dim⟩
  refine ⟨e.symm direction, ?_, ?_⟩
  · constructor
    · apply (singer_incidence_iff K L degree _ B).mpr
      change (e (e.symm direction) : Submodule K L) ≤ U.val
      rw [e.apply_symm_apply]
      exact inf_le_left
    · apply (singer_incidence_iff K L degree _ D).mpr
      change (e (e.symm direction) : Submodule K L) ≤ W.val
      rw [e.apply_symm_apply]
      exact inf_le_right
  · intro p hp
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    apply Submodule.eq_of_le_of_finrank_le
    · exact le_inf ((singer_incidence_iff K L degree p B).mp hp.1)
        ((singer_incidence_iff K L degree p D).mp hp.2)
    · change Module.finrank K direction.val ≤ Module.finrank K (e p).val
      rw [direction.property, (e p).property]

/-- Four actual quotient points, no three of which lie in a common Singer block. -/
theorem singer_quadrangle (degree : Module.finrank K L = 3) :
    ∃ points : Fin 4 → SingerQuotient K L, Function.Injective points ∧
      ∀ (indices : Fin 3 → Fin 4), Function.Injective indices →
        ∀ B : singer_blocks K L, ¬ ∀ j, points (indices j) ∈ B.val := by
  let b := Module.finBasisOfFinrankEq K L degree
  let e := point_direction K L
  let f := line_to_singer_block K L degree
  let directions (i : Fin 4) : ProjectivePoint K L :=
    ⟨Submodule.span K {coordinate_quadrangle_vectors b i}, coordinate_quadrangle_direction_finrank b i⟩
  refine ⟨fun i => e.symm (directions i), ?_, ?_⟩
  · intro i j heq
    apply coordinate_quadrangle_directions_injective b
    exact congrArg Subtype.val (e.symm.injective heq)
  · intro indices injective_indices B h
    let W := f.symm B
    apply coordinate_quadrangle_no_three_in_plane b indices injective_indices W.val W.property
    intro j
    have hj := (singer_incidence_iff K L degree _ B).mp (h j)
    change (e (e.symm (directions (indices j))) : Submodule K L) ≤ W.val at hj
    rwa [e.apply_symm_apply] at hj

/-- Every actual Singer block has precisely one more point than the base field has elements. -/
theorem singer_block_point_count [Finite K] (degree : Module.finrank K L = 3)
    (B : singer_blocks K L) : Nat.card B.val = Nat.card K + 1 := by
  let W := (line_to_singer_block K L degree).symm B
  let e := point_direction K L
  let restriction : B.val ≃ {P : Submodule K L // P ≤ W.val ∧ Module.finrank K P = 1} := {
    toFun := fun p => ⟨(e p.val).val,
      (singer_incidence_iff K L degree p.val B).mp p.property, (e p.val).property⟩
    invFun := fun P => ⟨e.symm ⟨P.val, P.property.2⟩, by
      apply (singer_incidence_iff K L degree _ B).mpr
      change (e (e.symm ⟨P.val, P.property.2⟩) : Submodule K L) ≤ W.val
      rw [e.apply_symm_apply]
      exact P.property.1⟩
    left_inv := fun p => Subtype.ext (e.symm_apply_apply p.val)
    right_inv := by
      intro P
      apply Subtype.ext
      change (e (e.symm ⟨P.val, P.property.2⟩)).val = P.val
      exact congrArg (fun U : ProjectivePoint K L => U.val) (e.apply_symm_apply ⟨P.val, P.property.2⟩)
  }
  rw [Nat.card_congr restriction]
  exact projective_line_point_count W.val W.property

end

end MathLibrary.Combinatorics.Singer.ProjectiveIncidence
