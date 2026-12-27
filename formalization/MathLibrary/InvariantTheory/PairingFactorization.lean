import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace MathLibrary.InvariantTheory

open Module

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Math Workspace anchor: h-683bb9a939479a05

A map factors through a prescribed intermediate space of sufficient dimension, with
both factors having the same rank as the composite. -/
theorem exists_rank_minimal_pairing_factorization
    (C : U →ₗ[K] W) (hr : finrank K C.range ≤ finrank K V) :
    ∃ (A : U →ₗ[K] V) (B : V →ₗ[K] W),
      B.comp A = C ∧
        finrank K A.range = finrank K C.range ∧ finrank K B.range = finrank K C.range := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank hr
  let basis := Module.finBasis K C.range
  let e : C.range →ₗ[K] V := (Finsupp.linearCombination K v).comp basis.repr.toLinearMap
  have he : Function.Injective e :=
    hv.finsuppLinearCombination_injective.comp basis.repr.injective
  obtain ⟨p, hp⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr he)
  have hpSurj : Function.Surjective p := fun x => ⟨e x, LinearMap.congr_fun hp x⟩
  refine ⟨e.comp C.rangeRestrict, C.range.subtype.comp p, ?_, ?_, ?_⟩
  · ext x
    change (p (e (C.rangeRestrict x)) : W) = C x
    exact congrArg Subtype.val (LinearMap.congr_fun hp (C.rangeRestrict x))
  · rw [LinearMap.range_comp_of_range_eq_top e C.range_rangeRestrict]
    exact LinearMap.finrank_range_of_inj he
  · rw [LinearMap.range_comp_of_range_eq_top C.range.subtype (LinearMap.range_eq_top.mpr hpSurj),
      Submodule.range_subtype]

end MathLibrary.InvariantTheory
