import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# Rank-minimal factorizations

The two factors of a minimal-rank factorization determine complementary subspaces of the
intermediate space. The common composite identifies the two image summands.
-/

namespace MathLibrary.InvariantTheory

open Module

variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

private theorem minimal_factorization_range_equiv
    (A : U →ₗ[K] V) (B : V →ₗ[K] W) (C : U →ₗ[K] W)
    (hC : B.comp A = C)
    (hA : finrank K A.range = finrank K C.range)
    (hB : finrank K B.range = finrank K C.range) :
    ∃ d : A.range ≃ₗ[K] C.range,
      (∀ a : A.range, (d a : W) = B a) ∧ IsCompl A.range B.ker := by
  let f : A.range →ₗ[K] C.range :=
    (B.domRestrict A.range).codRestrict C.range (fun v => by
      rcases v.property with ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [← hC]
      exact congrArg B hu)
  have hsurj : Function.Surjective f := by
    intro v
    rcases v.property with ⟨u, hu⟩
    refine ⟨⟨A u, ⟨u, rfl⟩⟩, Subtype.ext ?_⟩
    change B (A u) = (v : W)
    exact (LinearMap.congr_fun hC u).trans hu
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hA).mpr hsurj
  have hdisjoint : Disjoint A.range B.ker := by
    rw [Submodule.disjoint_def]
    intro v hv hkv
    have hv0 : f ⟨v, hv⟩ = f 0 := by
      apply Subtype.ext
      change B v = B 0
      rw [map_zero]
      exact LinearMap.mem_ker.mp hkv
    exact congrArg Subtype.val (hinj hv0)
  have hsum : finrank K V = finrank K A.range + finrank K B.ker := by
    rw [hA, ← hB]
    exact (LinearMap.finrank_range_add_finrank_ker B).symm
  exact ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩, fun _ => rfl,
    (Submodule.isCompl_iff_disjoint A.range B.ker hsum.le).mpr hdisjoint⟩

/-- Math Workspace anchor: h-0cfe50f4f574e235

Two rank-minimal factorizations of the same map through the same finite-dimensional
intermediate space lie in one change-of-basis orbit. The equations specify its action
on both factors. -/
theorem rank_minimal_pairings_same_orbit
    (A₁ A₂ : U →ₗ[K] V) (B₁ B₂ : V →ₗ[K] W) (C : U →ₗ[K] W)
    (hC₁ : B₁.comp A₁ = C) (hC₂ : B₂.comp A₂ = C)
    (hA₁ : finrank K A₁.range = finrank K C.range)
    (hA₂ : finrank K A₂.range = finrank K C.range)
    (hB₁ : finrank K B₁.range = finrank K C.range)
    (hB₂ : finrank K B₂.range = finrank K C.range) :
    ∃ g : V ≃ₗ[K] V, g.toLinearMap.comp A₁ = A₂ ∧ B₂.comp g.toLinearMap = B₁ := by
  obtain ⟨d₁, hd₁, hcompl₁⟩ := minimal_factorization_range_equiv A₁ B₁ C hC₁ hA₁ hB₁
  obtain ⟨d₂, hd₂, hcompl₂⟩ := minimal_factorization_range_equiv A₂ B₂ C hC₂ hA₂ hB₂
  have sum₁ : finrank K C.range + finrank K B₁.ker = finrank K V := by
    simpa only [hB₁] using LinearMap.finrank_range_add_finrank_ker B₁
  have sum₂ : finrank K C.range + finrank K B₂.ker = finrank K V := by
    simpa only [hB₂] using LinearMap.finrank_range_add_finrank_ker B₂
  let p₁ := Submodule.prodEquivOfIsCompl A₁.range B₁.ker hcompl₁
  let p₂ := Submodule.prodEquivOfIsCompl A₂.range B₂.ker hcompl₂
  let onRange := d₁.trans d₂.symm
  let onKernel := LinearEquiv.ofFinrankEq B₁.ker B₂.ker (Nat.add_left_cancel (sum₁.trans sum₂.symm))
  let g := p₁.symm.trans ((onRange.prodCongr onKernel).trans p₂)
  have hblock (a : A₁.range) (b : B₁.ker) :
      g (p₁ (a, b)) = p₂ (onRange a, onKernel b) := by
    simp [g]
  have onRange_commutes (a : A₁.range) : d₂ (onRange a) = d₁ a := by
    simp [onRange]
  refine ⟨g, ?_, ?_⟩
  · ext x
    let a₁ : A₁.range := ⟨A₁ x, ⟨x, rfl⟩⟩
    let a₂ : A₂.range := ⟨A₂ x, ⟨x, rfl⟩⟩
    have ha : onRange a₁ = a₂ := by
      apply d₂.injective
      rw [onRange_commutes]
      apply Subtype.ext
      rw [hd₁, hd₂]
      change B₁ (A₁ x) = B₂ (A₂ x)
      exact (LinearMap.congr_fun hC₁ x).trans (LinearMap.congr_fun hC₂ x).symm
    have hp : p₁ (a₁, 0) = A₁ x := by simp [p₁, a₁]
    change g (A₁ x) = A₂ x
    rw [← hp, hblock, ha]
    simp [p₂, a₂]
  · ext x
    obtain ⟨⟨a, b⟩, rfl⟩ := p₁.surjective x
    change B₂ (g (p₁ (a, b))) = B₁ (p₁ (a, b))
    rw [hblock]
    change B₂ ((onRange a : V) + (onKernel b : V)) = B₁ ((a : V) + (b : V))
    rw [map_add, map_add, LinearMap.mem_ker.mp (onKernel b).property,
      LinearMap.mem_ker.mp b.property, add_zero, add_zero]
    exact ((hd₂ (onRange a)).symm.trans (congrArg Subtype.val (onRange_commutes a))).trans (hd₁ a)

end MathLibrary.InvariantTheory
