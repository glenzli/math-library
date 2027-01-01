import MathLibrary.ClassicalNumberTheory.EisensteinEvaluationSeven
import MathLibrary.ClassicalNumberTheory.EisensteinCubeRoots
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathLibrary.ClassicalNumberTheory
open scoped QuadraticAlgebra

private def eisensteinMod (p : ℕ) :
    EisensteinInteger →+* QuadraticAlgebra (ZMod p) (-1) (-1) where
  toFun z := ⟨z.re,z.im⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp
  map_mul' z w := by ext <;> simp

private theorem mod_dvd_iff (p : ℕ) (z : EisensteinInteger) :
    (p : EisensteinInteger)∣z ↔ eisensteinMod p z=0 := by
  constructor
  · rintro ⟨w,rfl⟩
    rw [map_mul,map_natCast]
    have hp : (p : QuadraticAlgebra (ZMod p) (-1) (-1))=0 := by
      ext <;> simp
    rw [hp,zero_mul]
  · intro h
    have hr := congrArg QuadraticAlgebra.re h
    have hi := congrArg QuadraticAlgebra.im h
    change (z.re : ZMod p)=0 at hr
    change (z.im : ZMod p)=0 at hi
    obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hr
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hi
    refine ⟨⟨a,b⟩,?_⟩
    ext <;> simp [ha,hb]

private theorem inert_prime (p : ℕ) (hp : p.Prime) (h : p%3=2) :
    Prime (p : EisensteinInteger) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact (∀ r : ZMod p, r^2≠(-1)+(-1)*r) := ⟨by
    intro r hr
    have h3 : p≠3 := by omega
    have hr' : r^2+r+1=0 := by rw [hr]; ring
    have hh := (eisenstein_cube_root_exists p h3).mp ⟨r,hr'⟩
    omega⟩
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨?_,?_,?_⟩
  · intro hh
    have hz := congrArg QuadraticAlgebra.re hh
    exact hp0 (by simpa using hz)
  · intro hu
    have hn := (eisenstein_isUnit_iff_norm_one (p:EisensteinInteger)).1.mp hu
    rw [QuadraticAlgebra.norm_natCast] at hn
    have hp2 : (2:ℤ)≤p := by exact_mod_cast hp.two_le
    nlinarith [sq_nonneg ((p:ℤ)-2)]
  · intro a b hab
    have he := (mod_dvd_iff p (a*b)).mp hab
    rw [map_mul] at he
    exact (mul_eq_zero.mp he).imp (mod_dvd_iff p a).mpr (mod_dvd_iff p b).mpr

private theorem norm_prime_prime (v : EisensteinInteger) (p : ℕ) (hp : p.Prime)
    (hv : QuadraticAlgebra.norm v=p) : Prime v := by
  classical
  have h0 : v≠0 := by
    intro h
    rw [h,QuadraticAlgebra.norm_zero] at hv
    exact hp.ne_zero (by exact_mod_cast hv.symm)
  let I : Ideal EisensteinInteger := Ideal.span {v}
  have hc : Nat.card (EisensteinInteger ⧸ I)=p := by
    have h := (eisenstein_principal_ideal_index v h0).2
    rw [hv] at h
    exact_mod_cast h
  letI : Finite (EisensteinInteger ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hc]; exact hp.ne_zero)
  letI := Fintype.ofFinite (EisensteinInteger ⧸ I)
  have hcard : Fintype.card (EisensteinInteger ⧸ I)=p := by rw [← Nat.card_eq_fintype_card,hc]
  letI : Fact p.Prime := ⟨hp⟩
  let e := ZMod.ringEquivOfPrime (EisensteinInteger ⧸ I) hp hcard
  letI : IsDomain (EisensteinInteger ⧸ I) := e.symm.injective.isDomain e.symm
  refine ⟨h0,?_,?_⟩
  · intro hu
    have h := (eisenstein_isUnit_iff_norm_one v).1.mp hu
    rw [hv] at h
    exact hp.ne_one (by exact_mod_cast h)
  · intro a b hab
    have h : a*b∈I := Ideal.mem_span_singleton.mpr hab
    have h' := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [map_mul] at h'
    rcases mul_eq_zero.mp h' with ha|hb
    · exact Or.inl (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp ha))
    · exact Or.inr (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hb))

private theorem split_example (a b : ℤ) (p : ℕ) (hp : p.Prime)
    (hn : a*a-a*b+b*b=p) (h1 : a≠0) (h2 : b≠0)
    (h3 : a≠b) (h4 : a+b≠0) (h5 : 2*a≠b) (h6 : a≠2*b) :
    let v : EisensteinInteger := ⟨a,b⟩;
    Prime v ∧ Prime (star v) ∧ QuadraticAlgebra.norm v=p ∧
    QuadraticAlgebra.norm (star v)=p ∧ v*star v=(p:EisensteinInteger) ∧
    ¬Associated v (star v) := by
  dsimp only
  let v : EisensteinInteger := ⟨a,b⟩
  have hv : QuadraticAlgebra.norm v=p := by
    change a*a+(-1)*a*b-(-1)*b*b=p
    linarith
  have hvs : QuadraticAlgebra.norm (star v)=p := by rw [QuadraticAlgebra.norm_star,hv]
  refine ⟨norm_prime_prime v p hp hv,norm_prime_prime (star v) p hp hvs,hv,hvs,?_,?_⟩
  · change v*star v=(p:EisensteinInteger)
    have he := QuadraticAlgebra.algebraMap_norm_eq_mul_star v
    rw [hv] at he
    simpa using he.symm
  · rintro ⟨u,hu⟩
    have hunit := (eisenstein_six_units (u:EisensteinInteger)).mp u.isUnit
    rcases hunit with h|h|h|h|h|h
    all_goals
      rw [h] at hu
      have hr := congrArg QuadraticAlgebra.re hu
      have hi := congrArg QuadraticAlgebra.im hu
      simp [eisensteinOmega,pow_two] at hr hi
      omega

/-- The actual three inert primes, the ramified prime 3, and the three
explicit split primes with actual norm-p conjugate factors and
nonassociation. Every classification is a genuine ring statement.
Math Workspace anchor: h-d7ea07a6312e5881 -/
theorem eisenstein_prime_examples :
    Prime (2:EisensteinInteger) ∧ Prime (5:EisensteinInteger) ∧ Prime (11:EisensteinInteger) ∧
    (let t : EisensteinInteger := 1-eisensteinOmega;
      Prime t ∧ QuadraticAlgebra.norm t=3 ∧ Associated (3:EisensteinInteger) (t^2) ∧
      Associated t (star t)) ∧
    (let v : EisensteinInteger := 2-eisensteinOmega;
      Prime v ∧ Prime (star v) ∧ QuadraticAlgebra.norm v=7 ∧
      QuadraticAlgebra.norm (star v)=7 ∧ v*star v=7 ∧ ¬Associated v (star v)) ∧
    (let v : EisensteinInteger := 3-eisensteinOmega;
      Prime v ∧ Prime (star v) ∧ QuadraticAlgebra.norm v=13 ∧
      QuadraticAlgebra.norm (star v)=13 ∧ v*star v=13 ∧ ¬Associated v (star v)) ∧
    (let v : EisensteinInteger := 3-2*eisensteinOmega;
      Prime v ∧ Prime (star v) ∧ QuadraticAlgebra.norm v=19 ∧
      QuadraticAlgebra.norm (star v)=19 ∧ v*star v=19 ∧ ¬Associated v (star v)) := by
  refine ⟨inert_prime 2 (by decide) (by decide),inert_prime 5 (by decide) (by decide),
    inert_prime 11 (by decide) (by decide),?_,?_,?_,?_⟩
  · dsimp only
    let t : EisensteinInteger := 1-eisensteinOmega
    have hn : QuadraticAlgebra.norm t=3 := by norm_num [t,eisensteinOmega,QuadraticAlgebra.norm_def]
    have hu : IsUnit (-eisensteinOmega) := (eisenstein_six_units _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    have hu' : IsUnit (-(eisensteinOmega^2)) := (eisenstein_six_units _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    have he : t^2=3*(-eisensteinOmega) := by ext <;> norm_num [t,eisensteinOmega,pow_two]
    have he' : star t=t*(-(eisensteinOmega^2)) := by ext <;> norm_num [t,eisensteinOmega,pow_two]
    refine ⟨norm_prime_prime t 3 (by decide) hn,hn,?_,?_⟩
    · change Associated (3:EisensteinInteger) (t^2)
      rw [he]
      exact (associated_mul_unit_left (3:EisensteinInteger) _ hu).symm
    · change Associated t (star t)
      rw [he']
      exact (associated_mul_unit_left t _ hu').symm
  · have he : (2-eisensteinOmega : EisensteinInteger)=⟨2,-1⟩ := by ext <;> norm_num [eisensteinOmega]
    simpa [he] using split_example 2 (-1) 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have he : (3-eisensteinOmega : EisensteinInteger)=⟨3,-1⟩ := by ext <;> norm_num [eisensteinOmega]
    simpa [he] using split_example 3 (-1) 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have he : (3-2*eisensteinOmega : EisensteinInteger)=⟨3,-2⟩ := by ext <;> norm_num [eisensteinOmega]
    simpa [he] using split_example 3 (-2) 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end MathLibrary.ClassicalNumberTheory

#print axioms MathLibrary.ClassicalNumberTheory.eisenstein_prime_examples
