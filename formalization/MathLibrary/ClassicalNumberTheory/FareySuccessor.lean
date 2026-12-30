import MathLibrary.ClassicalNumberTheory.FareyFractions
import Mathlib.Data.Int.GCD
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.LinearCombination

/-! # Successors in the actual Farey sequence -/

namespace MathLibrary.ClassicalNumberTheory

/-- Integer quotient giving the Farey successor step for actual denominators. -/
def fareySuccessorStep (N : ℕ) (x y : ℚ) : ℤ :=
    ((N : ℤ)+x.den)/(y.den : ℤ)

/-- Candidate rational for the Farey successor. Its validity as a next point
requires the adjacency and strict upper endpoint hypotheses in the theorem. -/
def fareySuccessor (N : ℕ) (x y : ℚ) : ℚ :=
  let k := fareySuccessorStep N x y
  mkRat (k*y.num-x.num) (k*(y.den : ℤ)-x.den).toNat

/-- The integer Euclidean quotient is exactly the floor in the textbook.
Math Workspace anchor: h-727d97c313b715e5 -/
theorem farey_successor_step_eq_floor (N : ℕ) (x y : ℚ) :
    fareySuccessorStep N x y = ⌊((N : ℚ)+x.den)/y.den⌋ := by
  simpa only [fareySuccessorStep,Int.cast_add,Int.cast_natCast] using
    (Rat.floor_intCast_div_natCast ((N : ℤ)+x.den) y.den).symm

/-- The Euclidean quotient gives the exact numerator and denominator of the
next actual Farey rational, with positive bounded denominator, unit determinant,
and unique adjacency. The endpoint one is excluded.
Math Workspace anchor: h-727d97c313b715e5 -/
theorem farey_successor_formula {N : ℕ} (hN : 0 < N) {x y : ℚ}
    (hxy : FareyAdjacent N x y) (hylt : y < 1) :
    let k := fareySuccessorStep N x y
    let t := k*(y.den : ℤ)-x.den
    let d := k*y.num-x.num
    let z := fareySuccessor N x y
    (N : ℤ)-y.den < t ∧ 0 < t ∧ t ≤ (N : ℤ) ∧
      z.num = d ∧ (z.den : ℤ) = t ∧ z = (d : ℚ)/(t : ℚ) ∧
      FareyAdjacent N y z ∧
      ∀ w : ℚ, FareyAdjacent N y w → w = z := by
  let k := fareySuccessorStep N x y
  let t := k*(y.den : ℤ)-x.den
  let d := k*y.num-x.num
  let z := fareySuccessor N x y
  let m := t.toNat
  have hspos : (0 : ℤ) < y.den := by exact_mod_cast y.den_pos
  have hsle : (y.den : ℤ) ≤ N := by exact_mod_cast (mem_fareyFractions.mp hxy.2.1).2.2
  have hy0 : 0 ≤ y.num := Rat.num_nonneg.mpr (mem_fareyFractions.mp hxy.2.1).1
  have hyb : y.num < (y.den : ℤ) := by
    have h := (Rat.lt_iff y 1).mp hylt
    norm_num at h
    exact h
  let r : ℤ := ((N : ℤ)+x.den) % (y.den : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hspos.ne'
  have hrlt : r < (y.den : ℤ) := Int.emod_lt_of_pos _ hspos
  have hquot : k*(y.den : ℤ)+r = (N : ℤ)+x.den := by
    dsimp [k,fareySuccessorStep,r]
    simpa only [mul_comm] using Int.mul_ediv_add_emod ((N : ℤ)+x.den) (y.den : ℤ)
  have htr : t+r = N := by dsimp [t]; omega
  have hlow : (N : ℤ)-y.den < t := by omega
  have htpos : 0 < t := by omega
  have htup : t ≤ (N : ℤ) := by omega
  obtain ⟨hdet,_⟩ := (fareyAdjacent_iff hN hxy.1 hxy.2.1).mp hxy
  have hcross : d*(y.den : ℤ)-y.num*t = 1 := by
    dsimp [d,t]
    unfold fareyDeterminant at hdet
    linear_combination hdet
  have hdpos : 0 < d := by
    by_contra hn
    have hm1 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hspos.le
    have hm2 := mul_nonneg hy0 htpos.le
    omega
  have hdt : d ≤ t := by
    have hgap : 1 ≤ (y.den : ℤ)-y.num := by omega
    have hm := mul_le_mul_of_nonneg_right hgap htpos.le
    have hm1 : 1 ≤ ((y.den : ℤ)-y.num)*t := by
      simp only [one_mul] at hm
      omega
    have hm2 : d*(y.den : ℤ) ≤ t*(y.den : ℤ) := by nlinarith [hcross,hm1]
    exact le_of_mul_le_mul_right hm2 hspos
  have hmcast : (m : ℤ) = t := Int.toNat_of_nonneg htpos.le
  have hmpos : 0 < m := by exact_mod_cast (show 0 < (m : ℤ) by rw [hmcast]; exact htpos)
  have hmle : m ≤ N := by exact_mod_cast (show (m : ℤ) ≤ (N : ℤ) by rw [hmcast]; exact htup)
  have hcrossm : d*(y.den : ℤ)-y.num*(m : ℤ) = 1 := by rw [hmcast]; exact hcross
  have hg : ((Int.gcd d (m : ℤ) : ℕ) : ℤ) ∣ (1 : ℤ) := by
    rw [← hcrossm]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left d m) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right d m) _)
  have hg' : Int.gcd d (m : ℤ) ∣ 1 := by exact_mod_cast hg
  have hcop : d.natAbs.Coprime m := by
    simpa [Nat.Coprime,Int.gcd] using Nat.dvd_one.mp hg'
  have hzcoords : z.num = d ∧ z.den = m := by
    change (mkRat d m).num = d ∧ (mkRat d m).den = m
    rw [← Rat.mk_eq_mkRat d m hmpos.ne' hcop]
    exact ⟨rfl,rfl⟩
  obtain ⟨hznum,hzden⟩ := hzcoords
  have hzt : (z.den : ℤ) = t := by rw [hzden,hmcast]
  have hzFrac : z = (d : ℚ)/(t : ℚ) := by
    have hcast : (z.den : ℚ) = (t : ℚ) := by exact_mod_cast hzt
    rw [← Rat.num_div_den z,hznum,hcast]
  have hzm : z ∈ fareyFractions N := by
    refine mem_fareyFractions.mpr ⟨?_,?_,by rw [hzden]; exact hmle⟩
    · exact Rat.num_nonneg.mp (by rw [hznum]; exact hdpos.le)
    · rw [Rat.le_iff z 1,hznum,hzden,hmcast]
      simpa using hdt
  have hzdet : fareyDeterminant y z = 1 := by
    unfold fareyDeterminant
    rw [hznum,hzt]
    exact hcross
  have hsum : N < y.den + z.den := by
    have hh : (N : ℤ) < (y.den : ℤ)+(z.den : ℤ) := by rw [hzt]; omega
    exact_mod_cast hh
  have hNext : FareyAdjacent N y z :=
    (fareyAdjacent_iff hN hxy.2.1 hzm).mpr ⟨hzdet,hsum⟩
  change (N : ℤ)-y.den < t ∧ 0 < t ∧ t ≤ (N : ℤ) ∧
      z.num = d ∧ (z.den : ℤ) = t ∧ z = (d : ℚ)/(t : ℚ) ∧
      FareyAdjacent N y z ∧ ∀ w : ℚ, FareyAdjacent N y w → w=z
  refine ⟨hlow,htpos,htup,hznum,hzt,hzFrac,hNext,fun w hw => ?_⟩
  rcases lt_trichotomy w z with h | h | h
  · exact False.elim (hNext.2.2.2 w hw.2.1 ⟨hw.2.2.1,h⟩)
  · exact h
  · exact False.elim (hw.2.2.2 z hNext.2.1 ⟨hNext.2.2.1,h⟩)

/-- Exercise 15.2: the next two fractions in the actual order ten Farey
sequence, obtained by the formula twice, not by generation and sorting.
Math Workspace anchor: h-fde4161529026d57 -/
theorem farey_ten_successors :
    FareyAdjacent 10 (1/3 : ℚ) (3/8) ∧
    fareySuccessorStep 10 (1/3) (3/8) = 1 ∧
    fareySuccessor 10 (1/3) (3/8) = 2/5 ∧
    FareyAdjacent 10 (3/8 : ℚ) (2/5) ∧
    fareySuccessorStep 10 (3/8) (2/5) = 3 ∧
    fareySuccessor 10 (3/8) (2/5) = 3/7 ∧
    FareyAdjacent 10 (2/5 : ℚ) (3/7) ∧
    fareyDeterminant (3/8) (2/5) = 1 ∧ (3/8 : ℚ).den+(2/5 : ℚ).den = 13 ∧
    fareyDeterminant (2/5) (3/7) = 1 ∧ (2/5 : ℚ).den+(3/7 : ℚ).den = 12 := by
  have hx : (1/3 : ℚ) ∈ fareyFractions 10 := mem_fareyFractions.mpr (by decide +kernel)
  have hy : (3/8 : ℚ) ∈ fareyFractions 10 := mem_fareyFractions.mpr (by decide +kernel)
  have hxy : FareyAdjacent 10 (1/3 : ℚ) (3/8) :=
    (fareyAdjacent_iff (by decide +kernel : 0 < (10 : ℕ)) hx hy).mpr (by decide +kernel)
  have hk₁ : fareySuccessorStep 10 (1/3 : ℚ) (3/8) = 1 := by decide +kernel
  have hz₁ : fareySuccessor 10 (1/3 : ℚ) (3/8) = 2/5 := by decide +kernel
  obtain ⟨_,_,_,_,_,_,hadj₁,_⟩ :=
    farey_successor_formula (by decide +kernel : 0 < (10 : ℕ)) hxy (by decide +kernel)
  rw [hz₁] at hadj₁
  have hk₂ : fareySuccessorStep 10 (3/8 : ℚ) (2/5) = 3 := by decide +kernel
  have hz₂ : fareySuccessor 10 (3/8 : ℚ) (2/5) = 3/7 := by decide +kernel
  obtain ⟨_,_,_,_,_,_,hadj₂,_⟩ :=
    farey_successor_formula (by decide +kernel : 0 < (10 : ℕ)) hadj₁ (by decide +kernel)
  rw [hz₂] at hadj₂
  exact ⟨hxy,hk₁,hz₁,hadj₁,hk₂,hz₂,hadj₂,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

end MathLibrary.ClassicalNumberTheory
