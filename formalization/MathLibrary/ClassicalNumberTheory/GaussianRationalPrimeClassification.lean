import MathLibrary.ClassicalNumberTheory.GaussianPrimeFactorExamples
import Mathlib.NumberTheory.SumTwoSquares

namespace MathLibrary.ClassicalNumberTheory

private theorem gaussian_prime_of_prime_norm_natAbs (z : GaussianInt) (h : z.norm.natAbs.Prime) :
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

/-- Every rational prime congruent to one mod four splits into two actual
Gaussian prime elements of norm p, and their associate classes are distinct.
The sum-of-two-squares existence is reused from the fixed Mathlib theorem.
Math Workspace anchor: h-c42e11d43ac37ac8 -/
theorem gaussian_rational_prime_split (p : ℕ) (hp : p.Prime) (hmod : p%4=1) :
    ∃ z : GaussianInt, (p:GaussianInt)=z*star z ∧
      z.norm=(p:ℤ) ∧ (star z).norm=(p:ℤ) ∧
      Prime z ∧ Prime (star z) ∧ ¬Associated z (star z) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega : p%4≠3)
  have hnon_square (n : ℕ) : n^2≠p := by
    intro hn
    have hmul : p=n*n := by simpa [pow_two] using hn.symm
    have hu := hp.isUnit_or_isUnit hmul
    have h1 : n=1 := by
      rcases hu with hu|hu <;> exact Nat.isUnit_iff.mp hu
    exact hp.ne_one (by simpa [h1] using hmul)
  have ha0 : a≠0 := by
    intro ha
    exact hnon_square b (by simpa [ha] using hab)
  have hb0 : b≠0 := by
    intro hb
    exact hnon_square a (by simpa [hb] using hab)
  have hne : a≠b := by
    intro h
    rw [h] at hab
    omega
  let z : GaussianInt := ⟨a,b⟩
  have hn : z.norm=(p:ℤ) := by
    rw [gaussian_coordinate_norm]
    change (a:ℤ)^2+(b:ℤ)^2=(p:ℤ)
    exact_mod_cast hab
  have hnst : (star z).norm=(p:ℤ) := by rw [Zsqrtd.norm_conj,hn]
  have hpn : z.norm.natAbs=p := by rw [hn]; simp
  have hpns : (star z).norm.natAbs=p := by rw [hnst]; simp
  have hprod : (p:GaussianInt)=z*star z := by
    have h := Zsqrtd.norm_eq_mul_conj z
    rw [hn] at h
    exact_mod_cast h
  refine ⟨z,hprod,hn,hnst,gaussian_prime_of_prime_norm_natAbs _ (hpn.symm ▸ hp),
      gaussian_prime_of_prime_norm_natAbs _ (hpns.symm ▸ hp),?_⟩
  rintro ⟨u,hu⟩
  have hfour := (gaussian_unit_four (u:GaussianInt)).1.mp u.isUnit
  have hau : (a:ℤ)≠0 := by exact_mod_cast ha0
  have hbu : (b:ℤ)≠0 := by exact_mod_cast hb0
  have hneu : (a:ℤ)≠(b:ℤ) := by exact_mod_cast hne
  have hap : (0:ℤ)≤a := by exact_mod_cast Nat.zero_le a
  have hbp : (0:ℤ)≤b := by exact_mod_cast Nat.zero_le b
  rcases hfour with h|h|h|h <;> rw [h] at hu <;>
    have hr := congrArg Zsqrtd.re hu <;> have hi := congrArg Zsqrtd.im hu <;>
    norm_num [z,Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.star_mk] at hr hi <;> omega

/-- Exact combined statement of all three rational-prime cases in the source
theorem, including irreducibility at two and the exact inert Mathlib case.
Math Workspace anchor: h-c42e11d43ac37ac8 -/
theorem gaussian_rational_prime_classification (p : ℕ) (hp : p.Prime) :
    (p=2 → ((p:GaussianInt)=⟨0,-1⟩*(⟨1,1⟩:GaussianInt)^2 ∧
        Irreducible (⟨1,1⟩:GaussianInt))) ∧
    (p%4=3 → Prime (p:GaussianInt)) ∧
    (p%4=1 → ∃ z : GaussianInt, (p:GaussianInt)=z*star z ∧
        z.norm=(p:ℤ) ∧ (star z).norm=(p:ℤ) ∧
        Prime z ∧ Prime (star z) ∧ ¬Associated z (star z)) := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨?_,GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p,
    gaussian_rational_prime_split p hp⟩
  intro h
  subst p
  exact ⟨gaussian_prime_factor_examples.1,gaussian_prime_factor_examples.2.2.1.irreducible⟩

end MathLibrary.ClassicalNumberTheory
