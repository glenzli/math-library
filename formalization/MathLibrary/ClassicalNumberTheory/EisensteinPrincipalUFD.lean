import MathLibrary.ClassicalNumberTheory.EisensteinEuclideanDivision
import MathLibrary.ClassicalNumberTheory.EisensteinUnitsExample
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Nat.Find

namespace MathLibrary.ClassicalNumberTheory
open scoped QuadraticAlgebra

/-- The actual Eisenstein integer ring is a domain, since its multiplicative
integer norm is strictly positive at every nonzero element.
Math Workspace anchor: h-bd225e8016c78fd9 -/
theorem eisenstein_is_domain : IsDomain EisensteinInteger := by
  letI : NoZeroDivisors EisensteinInteger := ⟨by
    intro x y h
    by_cases hx : x=0
    · exact Or.inl hx
    · right
      by_contra hy
      have hxpos := (eisenstein_principal_ideal_index x hx).1
      have hypos := (eisenstein_principal_ideal_index y hy).1
      have hn := congrArg QuadraticAlgebra.norm h
      rw [map_mul,QuadraticAlgebra.norm_zero] at hn
      exact (ne_of_gt (mul_pos hxpos hypos)) hn⟩
  exact NoZeroDivisors.to_isDomain EisensteinInteger

/-- The nonzero elements of any nonzero actual ideal have a least norm.
Math Workspace anchor: h-bd225e8016c78fd9 -/
theorem eisenstein_ideal_minimal_norm (I : Ideal EisensteinInteger) (hI : I ≠ ⊥) :
    ∃ δ : EisensteinInteger, δ ∈ I ∧ δ ≠ 0 ∧
      ∀ z : EisensteinInteger, z ∈ I → z ≠ 0 →
        QuadraticAlgebra.norm δ ≤ QuadraticAlgebra.norm z := by
  classical
  obtain ⟨z,hz,hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  let P : ℕ → Prop := fun n =>
    ∃ w : EisensteinInteger, w ∈ I ∧ w ≠ 0 ∧ (QuadraticAlgebra.norm w).toNat = n
  have hP : ∃ n, P n := ⟨_,z,hz,hz0,rfl⟩
  obtain ⟨δ,hδ,hδ0,hδn⟩ := Nat.find_spec hP
  refine ⟨δ,hδ,hδ0,?_⟩
  intro w hw hw0
  have hm := Nat.find_min' hP (show P (QuadraticAlgebra.norm w).toNat from ⟨w,hw,hw0,rfl⟩)
  rw [← hδn] at hm
  have hm' : ((QuadraticAlgebra.norm δ).toNat : ℤ) ≤ ((QuadraticAlgebra.norm w).toNat : ℤ) := by
    exact_mod_cast hm
  rw [Int.toNat_of_nonneg (le_of_lt (eisenstein_principal_ideal_index δ hδ0).1),
      Int.toNat_of_nonneg (le_of_lt (eisenstein_principal_ideal_index w hw0).1)] at hm'
  exact hm'

/-- The least-norm element generates its entire ideal, by actual Euclidean
division and strict norm decrease of the remainder. Includes the zero ideal.
Math Workspace anchor: h-bd225e8016c78fd9 -/
theorem eisenstein_principal_ideal_ring : IsPrincipalIdealRing EisensteinInteger := by
  constructor
  intro I
  by_cases hI : I=⊥
  · subst I
    refine ⟨⟨0,?_⟩⟩
    change (⊥ : Ideal EisensteinInteger)=Ideal.span {0}
    exact (Ideal.span_singleton_eq_bot.mpr rfl).symm
  · obtain ⟨δ,hδ,hδ0,hmin⟩ := eisenstein_ideal_minimal_norm I hI
    refine ⟨⟨δ,?_⟩⟩
    change I=Ideal.span {δ}
    apply le_antisymm
    · intro x hx
      obtain ⟨q,r,he,_,_,hlt⟩ := eisenstein_euclidean_division x δ hδ0
      have hr : r ∈ I := by
        have hr' : x-q*δ=r := by rw [he]; ring
        rw [← hr']
        exact I.sub_mem hx (I.mul_mem_left q hδ)
      have hr0 : r=0 := by
        by_contra h
        exact (not_le_of_gt hlt) (hmin r hr h)
      exact Ideal.mem_span_singleton'.mpr ⟨q,by simpa [hr0] using he.symm⟩
    · exact (Ideal.span_singleton_le_iff_mem I).mpr hδ

/-- Nonzero nonunit factors have norm strictly greater than one, so both
norms strictly decrease when the nonzero product is decomposed.
Math Workspace anchor: h-bd225e8016c78fd9 -/
theorem eisenstein_norm_factor_drop (x y : EisensteinInteger)
    (hx : x≠0) (hy : y≠0) (hxu : ¬IsUnit x) (hyu : ¬IsUnit y) :
    QuadraticAlgebra.norm x < QuadraticAlgebra.norm (x*y) ∧
    QuadraticAlgebra.norm y < QuadraticAlgebra.norm (x*y) := by
  have hxpos := (eisenstein_principal_ideal_index x hx).1
  have hypos := (eisenstein_principal_ideal_index y hy).1
  have hxone : 1 < QuadraticAlgebra.norm x := by
    by_contra h
    exact hxu ((eisenstein_isUnit_iff_norm_one x).1.mpr (by omega))
  have hyone : 1 < QuadraticAlgebra.norm y := by
    by_contra h
    exact hyu ((eisenstein_isUnit_iff_norm_one y).1.mpr (by omega))
  rw [map_mul]
  constructor
  · calc
      QuadraticAlgebra.norm x = QuadraticAlgebra.norm x * 1 := by simp
      _ < _ := mul_lt_mul_of_pos_left hyone hxpos
  · calc
      QuadraticAlgebra.norm y = 1 * QuadraticAlgebra.norm y := by simp
      _ < _ := mul_lt_mul_of_pos_right hxone hypos

/-- In the proved principal ideal ring, an irreducible element that does
not divide a admits the textbook Bézout witnesses u and v.
Math Workspace anchor: h-bd225e8016c78fd9 -/
theorem eisenstein_irreducible_bezout (p a : EisensteinInteger)
    (hp : Irreducible p) (h : ¬p∣a) : ∃ u v : EisensteinInteger, u*p+v*a=1 := by
  letI : IsPrincipalIdealRing EisensteinInteger := eisenstein_principal_ideal_ring
  exact (hp.coprime_iff_not_dvd).mpr h

/-- The actual Eisenstein integer domain is a UFD by the Mathlib PID theorem,
applied only after the concrete principal-ideal and domain properties.
Math Workspace anchor: h-bd225e8016c78fd9 -/
theorem eisenstein_unique_factorization : UniqueFactorizationMonoid EisensteinInteger := by
  letI : IsDomain EisensteinInteger := eisenstein_is_domain
  letI : IsPrincipalIdealRing EisensteinInteger := eisenstein_principal_ideal_ring
  infer_instance

/-- Irreducible elements of the actual ring are prime, and conversely.
Math Workspace anchor: h-bd225e8016c78fd9 -/
theorem eisenstein_irreducible_iff_prime (p : EisensteinInteger) :
    Irreducible p ↔ Prime p := by
  letI : UniqueFactorizationMonoid EisensteinInteger := eisenstein_unique_factorization
  exact UniqueFactorizationMonoid.irreducible_iff_prime

/-- Finite nonempty factorization of a nonzero nonunit into actual
irreducible elements, with the exact product rather than an assumed certificate.
Math Workspace anchor: h-bd225e8016c78fd9 -/
theorem eisenstein_nonunit_factorization (z : EisensteinInteger)
    (hz : z≠0) (hu : ¬IsUnit z) :
    ∃ f : Multiset EisensteinInteger, (∀ b ∈ f, Irreducible b) ∧ f.prod=z ∧ f≠∅ := by
  letI : UniqueFactorizationMonoid EisensteinInteger := eisenstein_unique_factorization
  exact (WfDvdMonoid.not_unit_iff_exists_factors_eq z hz).mp hu

/-- The multiset relation records actual factor-by-factor association, ignoring
order and unit factors. This is the source's uniqueness assertion.
Math Workspace anchor: h-bd225e8016c78fd9 -/
theorem eisenstein_factorizations_associated (f g : Multiset EisensteinInteger)
    (hf : ∀ x ∈ f, Irreducible x) (hg : ∀ x ∈ g, Irreducible x)
    (h : Associated f.prod g.prod) : Multiset.Rel Associated f g := by
  letI : UniqueFactorizationMonoid EisensteinInteger := eisenstein_unique_factorization
  exact UniqueFactorizationMonoid.factors_unique hf hg h

end MathLibrary.ClassicalNumberTheory

#print axioms MathLibrary.ClassicalNumberTheory.eisenstein_is_domain
#print axioms MathLibrary.ClassicalNumberTheory.eisenstein_ideal_minimal_norm
#print axioms MathLibrary.ClassicalNumberTheory.eisenstein_principal_ideal_ring
#print axioms MathLibrary.ClassicalNumberTheory.eisenstein_norm_factor_drop
#print axioms MathLibrary.ClassicalNumberTheory.eisenstein_irreducible_bezout
#print axioms MathLibrary.ClassicalNumberTheory.eisenstein_unique_factorization
#print axioms MathLibrary.ClassicalNumberTheory.eisenstein_irreducible_iff_prime
#print axioms MathLibrary.ClassicalNumberTheory.eisenstein_nonunit_factorization
#print axioms MathLibrary.ClassicalNumberTheory.eisenstein_factorizations_associated
