import MathLibrary.ClassicalNumberTheory.GaussianPrimeFactorExamples
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

namespace MathLibrary.ClassicalNumberTheory

/-- Actual divisibility by the ramified Gaussian prime is equality of the
coordinate parities, using the explicit integer quotient coordinates.
Math Workspace anchor: h-1257c19d1aec6b5f -/
theorem gaussian_ramified_dvd_iff (a b : ℤ) :
    (⟨1,1⟩:GaussianInt)∣⟨a,b⟩ ↔ a%2=b%2 := by
  constructor
  · rintro ⟨⟨c,d⟩,h⟩
    have hr := congrArg Zsqrtd.re h
    have hi := congrArg Zsqrtd.im h
    norm_num [Zsqrtd.re_mul,Zsqrtd.im_mul] at hr hi
    omega
  · intro h
    refine ⟨⟨(a+b)/2,(b-a)/2⟩,?_⟩
    apply Zsqrtd.ext
    · norm_num [Zsqrtd.re_mul]
      omega
    · norm_num [Zsqrtd.im_mul]
      omega

/-- The square of the ramified prime divides if and only if both coordinates
are even; its actual square is twice the imaginary unit.
Math Workspace anchor: h-1257c19d1aec6b5f -/
theorem gaussian_ramified_square_dvd_iff (a b : ℤ) :
    (⟨1,1⟩:GaussianInt)^2∣⟨a,b⟩ ↔ 2∣a ∧ 2∣b := by
  have hsq : (⟨1,1⟩:GaussianInt)^2=⟨0,2⟩ := by decide
  rw [hsq]
  constructor
  · rintro ⟨⟨c,d⟩,h⟩
    have hr := congrArg Zsqrtd.re h
    have hi := congrArg Zsqrtd.im h
    norm_num [Zsqrtd.re_mul,Zsqrtd.im_mul] at hr hi
    exact ⟨⟨-d,by omega⟩,⟨c,by omega⟩⟩
  · rintro ⟨⟨c,hc⟩,⟨d,hd⟩⟩
    refine ⟨⟨d,-c⟩,?_⟩
    apply Zsqrtd.ext
    · norm_num [Zsqrtd.re_mul]
      omega
    · norm_num [Zsqrtd.im_mul]
      omega

private theorem gaussian_norm_not_even_of_not_ramified (z : GaussianInt)
    (hz : ¬(⟨1,1⟩:GaussianInt)∣z) : ¬(2:ℕ)∣z.norm.natAbs := by
  rcases z with ⟨a,b⟩
  have hp : a%2≠b%2 := fun h => hz ((gaussian_ramified_dvd_iff a b).mpr h)
  intro h
  have hd : (2:ℤ)∣(⟨a,b⟩:GaussianInt).norm :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)
  have hm := Int.emod_eq_zero_of_dvd hd
  rw [gaussian_coordinate_norm] at hm
  change (a^2+b^2)%2=0 at hm
  have ha : a%2=0 ∨ a%2=1 := by omega
  have hb : b%2=0 ∨ b%2=1 := by omega
  rw [pow_two,pow_two,Int.add_emod,Int.mul_emod a a 2,Int.mul_emod b b 2] at hm
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp_all

/-- The actual nonzero Gaussian integer factors with the exact multiplicity
of 1+i and a remaining odd norm. The rational norm's exponent of two equals
that multiplicity in the unique factorization.
Math Workspace anchor: h-1257c19d1aec6b5f -/
theorem gaussian_ramified_norm_multiplicity (z : GaussianInt) (hz : z≠0) :
    ∃ w : GaussianInt, z=(⟨1,1⟩:GaussianInt)^(multiplicity (⟨1,1⟩:GaussianInt) z)*w ∧
      ¬(⟨1,1⟩:GaussianInt)∣w ∧ ¬(2:ℕ)∣w.norm.natAbs ∧
      z.norm.natAbs=2^(multiplicity (⟨1,1⟩:GaussianInt) z)*w.norm.natAbs ∧
      padicValNat 2 z.norm.natAbs=multiplicity (⟨1,1⟩:GaussianInt) z := by
  have hp : Prime (⟨1,1⟩:GaussianInt) := gaussian_prime_factor_examples.2.2.1
  have hf := FiniteMultiplicity.of_prime_left hp hz
  obtain ⟨w,hzw,hnd⟩ := hf.exists_eq_pow_mul_and_not_dvd
  have hwo := gaussian_norm_not_even_of_not_ramified w hnd
  have hw0 : w≠0 := fun h => hz (by rw [hzw,h,mul_zero])
  have hwn0 : w.norm.natAbs≠0 := by
    intro h
    exact hw0 (GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp h))
  let e := multiplicity (⟨1,1⟩:GaussianInt) z
  have hnormpow : ((⟨1,1⟩:GaussianInt)^e).norm = ((⟨1,1⟩:GaussianInt).norm)^e :=
    map_pow (Zsqrtd.normMonoidHom) _ _
  have hnorm : z.norm.natAbs=2^e*w.norm.natAbs := by
    rw [hzw,Zsqrtd.norm_mul,Int.natAbs_mul]
    change (((⟨1,1⟩:GaussianInt)^e).norm).natAbs*w.norm.natAbs=2^e*w.norm.natAbs
    rw [hnormpow,Int.natAbs_pow]
    have : (⟨1,1⟩:GaussianInt).norm.natAbs=2 := by decide
    rw [this]
  refine ⟨w,hzw,hnd,hwo,hnorm,?_⟩
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [hnorm,padicValNat.mul (pow_ne_zero _ (by decide : (2:ℕ)≠0)) hwn0,
    padicValNat.pow _ (by decide : (2:ℕ)≠0),padicValNat_self,padicValNat.eq_zero_of_not_dvd hwo]
  simp [e]

end MathLibrary.ClassicalNumberTheory
