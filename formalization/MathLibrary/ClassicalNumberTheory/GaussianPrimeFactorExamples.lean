import MathLibrary.ClassicalNumberTheory.GaussianNormUnits
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

namespace MathLibrary.ClassicalNumberTheory

private theorem gaussian_prime_if_norm_prime (z : GaussianInt) (h : z.norm.natAbs.Prime) :
    Prime z := by
  apply irreducible_iff_prime.mp
  refine ⟨fun hu => h.ne_one (Zsqrtd.norm_eq_one_iff.mpr hu),?_⟩
  intro a b hab
  have hn : z.norm.natAbs=a.norm.natAbs*b.norm.natAbs := by
    rw [hab,Zsqrtd.norm_mul,Int.natAbs_mul]
  have hir := (Nat.irreducible_iff_nat_prime _).mpr h
  rcases hir.isUnit_or_isUnit hn with ha|hb
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp (Nat.isUnit_iff.mp ha))
  · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp (Nat.isUnit_iff.mp hb))

private theorem gaussian_not_associated_if_four_ne (x y : GaussianInt)
    (h1 : x*⟨1,0⟩ ≠ y) (h2 : x*⟨-1,0⟩ ≠ y)
    (h3 : x*⟨0,1⟩ ≠ y) (h4 : x*⟨0,-1⟩ ≠ y) :
    ¬Associated x y := by
  rintro ⟨u,hu⟩
  rcases (gaussian_unit_four (u:GaussianInt)).1.mp u.isUnit with h|h|h|h
  · exact h1 (by simpa only [h] using hu)
  · exact h2 (by simpa only [h] using hu)
  · exact h3 (by simpa only [h] using hu)
  · exact h4 (by simpa only [h] using hu)

/-- The source's five actual factorizations and the primeness of all factors,
including the ramified factor and the inert integer three.
Math Workspace anchor: h-095b60d937be24cc -/
theorem gaussian_prime_factor_examples :
    (2:GaussianInt)=⟨0,-1⟩*(⟨1,1⟩:GaussianInt)^2 ∧
    IsUnit (⟨0,-1⟩:GaussianInt) ∧ Prime (⟨1,1⟩:GaussianInt) ∧
    Prime (3:GaussianInt) ∧
    (13:GaussianInt)=⟨3,2⟩*⟨3,-2⟩ ∧
    Prime (⟨3,2⟩:GaussianInt) ∧ Prime (⟨3,-2⟩:GaussianInt) ∧
    (17:GaussianInt)=⟨4,1⟩*⟨4,-1⟩ ∧
    Prime (⟨4,1⟩:GaussianInt) ∧ Prime (⟨4,-1⟩:GaussianInt) ∧
    (29:GaussianInt)=⟨5,2⟩*⟨5,-2⟩ ∧
    Prime (⟨5,2⟩:GaussianInt) ∧ Prime (⟨5,-2⟩:GaussianInt) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨by decide,(gaussian_unit_four _).1.mpr (Or.inr (Or.inr (Or.inr rfl))),
    gaussian_prime_if_norm_prime _ (by decide),
    by exact GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide),
    by decide,gaussian_prime_if_norm_prime _ (by decide),gaussian_prime_if_norm_prime _ (by decide),
    by decide,gaussian_prime_if_norm_prime _ (by decide),gaussian_prime_if_norm_prime _ (by decide),
    by decide,gaussian_prime_if_norm_prime _ (by decide),gaussian_prime_if_norm_prime _ (by decide)⟩

/-- The ramified conjugates are associated, the inert integer has a single
prime factor class, and the three split conjugate pairs are nonassociated.
Math Workspace anchor: h-095b60d937be24cc -/
theorem gaussian_prime_factor_examples_classes :
    Associated (⟨1,1⟩:GaussianInt) ⟨1,-1⟩ ∧
    (∀ z : GaussianInt, Prime z → z∣(3:GaussianInt) → Associated z 3) ∧
    ¬Associated (⟨3,2⟩:GaussianInt) ⟨3,-2⟩ ∧
    ¬Associated (⟨4,1⟩:GaussianInt) ⟨4,-1⟩ ∧
    ¬Associated (⟨5,2⟩:GaussianInt) ⟨5,-2⟩ := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hu := (gaussian_unit_four (⟨0,-1⟩:GaussianInt)).1.mpr (Or.inr (Or.inr (Or.inr rfl)))
    obtain ⟨u,hu⟩ := hu
    exact ⟨u,by rw [hu]; decide⟩
  · intro z hz hd
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hp : Prime (3:GaussianInt) := GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by decide)
    exact hz.associated_of_dvd hp hd
  · exact gaussian_not_associated_if_four_ne _ _ (by decide) (by decide) (by decide) (by decide)
  · exact gaussian_not_associated_if_four_ne _ _ (by decide) (by decide) (by decide) (by decide)
  · exact gaussian_not_associated_if_four_ne _ _ (by decide) (by decide) (by decide) (by decide)

end MathLibrary.ClassicalNumberTheory
