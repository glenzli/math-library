import Mathlib.Algebra.Exact
import Mathlib.LinearAlgebra.Quotient.Basic

namespace MathLibrary.LinearAlgebra.AssociatedGraded

variable {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]

/-- Math Workspace anchor: h-e63ec01dbbc8075e
The upper filtration level modulo the restriction of the lower level. -/
abbrev Piece (lower upper : Submodule K V) := upper ⧸ lower.comap upper.subtype

/-- Math Workspace anchor: h-e63ec01dbbc8075e
The map on subquotients induced by the inclusion of a subspace. -/
def grade_inclusion (U lower upper : Submodule K V) :
    Piece lower (U ⊓ upper) →ₗ[K] Piece lower upper :=
  (lower.comap (U ⊓ upper).subtype).mapQ (lower.comap upper.subtype)
    (Submodule.inclusion inf_le_right) (by intro x hx; exact hx)

/-- Math Workspace anchor: h-e63ec01dbbc8075e
The map on subquotients induced by the quotient map, with the image filtration. -/
def grade_projection (U lower upper : Submodule K V) :
    Piece lower upper →ₗ[K] Piece (lower.map U.mkQ) (upper.map U.mkQ) :=
  (lower.comap upper.subtype).mapQ ((lower.map U.mkQ).comap (upper.map U.mkQ).subtype)
    (U.mkQ.submoduleMap upper) (by
      intro x hx
      exact Submodule.mem_map_of_mem (f := U.mkQ) hx)

/-- Math Workspace anchor: h-e63ec01dbbc8075e
The inclusion and quotient maps of the induced filtrations give a short exact sequence for
any pair of nested levels, including equal levels. -/
theorem short_exact_induced_filtration (U lower upper : Submodule K V) (hle : lower ≤ upper) :
    Function.Injective (grade_inclusion U lower upper) ∧
      Function.Exact (grade_inclusion U lower upper) (grade_projection U lower upper) ∧
      Function.Surjective (grade_projection U lower upper) := by
  refine ⟨?_, ?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    unfold grade_inclusion
    rw [Submodule.ker_mapQ]
    change (lower.comap (U ⊓ upper).subtype).map (lower.comap (U ⊓ upper).subtype).mkQ = ⊥
    exact Submodule.mkQ_map_self _
  · intro y
    obtain ⟨v, rfl⟩ := (lower.comap upper.subtype).mkQ_surjective y
    constructor
    · intro hv
      change (Submodule.Quotient.mk ((U.mkQ.submoduleMap upper) v) :
        Piece (lower.map U.mkQ) (upper.map U.mkQ)) = 0 at hv
      have hv' := (Submodule.Quotient.mk_eq_zero _).mp hv
      change U.mkQ (v : V) ∈ lower.map U.mkQ at hv'
      obtain ⟨w, hw, hEq⟩ := Submodule.mem_map.mp hv'
      have hu : (v : V) - w ∈ U := (Submodule.Quotient.eq U).mp hEq.symm
      let u : ↥(U ⊓ upper) := ⟨(v : V) - w, hu, upper.sub_mem v.property (hle hw)⟩
      refine ⟨(lower.comap (U ⊓ upper).subtype).mkQ u, ?_⟩
      symm
      apply (Submodule.Quotient.eq (lower.comap upper.subtype)).mpr
      change (v : V) - (u : V) ∈ lower
      simpa only [u, sub_sub_cancel] using hw
    · rintro ⟨x, hx⟩
      obtain ⟨u, rfl⟩ := (lower.comap (U ⊓ upper).subtype).mkQ_surjective x
      rw [← hx]
      apply (Submodule.Quotient.mk_eq_zero ((lower.map U.mkQ).comap (upper.map U.mkQ).subtype)).mpr
      change U.mkQ (u : V) ∈ lower.map U.mkQ
      have hu : U.mkQ (u : V) = 0 := (Submodule.Quotient.mk_eq_zero U).mpr u.property.1
      rw [hu]
      exact (lower.map U.mkQ).zero_mem
  · intro z
    obtain ⟨w, rfl⟩ := ((lower.map U.mkQ).comap (upper.map U.mkQ).subtype).mkQ_surjective z
    obtain ⟨v, rfl⟩ := LinearMap.submoduleMap_surjective U.mkQ upper w
    exact ⟨(lower.comap upper.subtype).mkQ v, rfl⟩

end MathLibrary.LinearAlgebra.AssociatedGraded
