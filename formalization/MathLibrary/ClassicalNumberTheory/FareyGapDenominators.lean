import MathLibrary.ClassicalNumberTheory.FareySuccessor
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination

/-! # Farey gaps recovered from their ordered denominator pairs -/

namespace MathLibrary.ClassicalNumberTheory

/-- The ordered denominator pairs in the textbook's integer triangle. -/
def FareyDenominatorPair (N q s : ℕ) : Prop :=
  0 < q ∧ q ≤ N ∧ 0 < s ∧ s ≤ N ∧ N < q+s ∧ q.Coprime s

/-- The representative in {1,…,s} of the Bezout inverse of q modulo s. -/
def fareyRightNumerator (q s : ℕ) : ℤ :=
  (Nat.gcdA q s-1) % (s : ℤ)+1

/-- The left numerator recovered by exact division. -/
def fareyLeftNumerator (q s : ℕ) : ℤ :=
  ((q : ℤ)*fareyRightNumerator q s-1)/(s : ℤ)

/-- A candidate gap recovered from its ordered denominator pair. Its
validity and exact denominator coordinates are proved for admissible pairs. -/
def fareyGapFromDenominators (q s : ℕ) : ℚ × ℚ :=
  (mkRat (fareyLeftNumerator q s) q,mkRat (fareyRightNumerator q s) s)

private theorem bezout_eq_one {q s : ℕ} (hc : q.Coprime s) :
    (q : ℤ)*Nat.gcdA q s+(s : ℤ)*Nat.gcdB q s = 1 := by
  have h := (Nat.gcd_eq_gcd_ab q s).symm
  have hgcd : Nat.gcd q s = 1 := hc
  rw [hgcd] at h
  exact_mod_cast h

private theorem right_numerator_unique {q s : ℕ} (hs : 0 < s) (hc : q.Coprime s)
    {b b' : ℤ} (hb : 1 ≤ b) (hbs : b ≤ (s : ℤ))
    (hb' : 1 ≤ b') (hb's : b' ≤ (s : ℤ))
    (hdiv : (s : ℤ) ∣ (q : ℤ)*b-1)
    (hdiv' : (s : ℤ) ∣ (q : ℤ)*b'-1) :
    b' = b := by
  have hsp : (0 : ℤ) < s := by exact_mod_cast hs
  obtain ⟨a,ha⟩ := hdiv
  obtain ⟨a',ha'⟩ := hdiv'
  have hcross : (q : ℤ)*(b-b') = (s : ℤ)*(a-a') := by
    linear_combination ha-ha'
  have hBez := bezout_eq_one hc
  let k : ℤ := Nat.gcdA q s*(a-a')+Nat.gcdB q s*(b-b')
  have hk : b-b' = (s : ℤ)*k := by
    dsimp [k]
    linear_combination -(b-b')*hBez+Nat.gcdA q s*hcross
  have hlo : -(s : ℤ) < b-b' := by omega
  have hhi : b-b' < (s : ℤ) := by omega
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have hh := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hsp.le
      simp only [mul_neg_one] at hh
      omega
    · exact h
    · have hh := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) hsp.le
      simp only [mul_one] at hh
      omega
  rw [hk0,mul_zero] at hk
  omega

/-- The actual Bézout inverse is selected in the representative range 1,…,s,
including s=1; the left numerator is the exact quotient.
Math Workspace anchor: h-3e7848abb2a72de6 -/
theorem farey_gap_numerator_recovery {q s : ℕ} (hq : 0 < q) (hs : 0 < s)
    (hc : q.Coprime s) :
    let b := fareyRightNumerator q s
    let a := fareyLeftNumerator q s
    1 ≤ b ∧ b ≤ (s : ℤ) ∧ (q : ℤ)*b-a*(s : ℤ) = 1 ∧
    0 ≤ a ∧ a < (q : ℤ) ∧
    ∀ b' : ℤ, 1 ≤ b' → b' ≤ (s : ℤ) → (s : ℤ) ∣ (q : ℤ)*b'-1 → b'=b := by
  let b := fareyRightNumerator q s
  let a := fareyLeftNumerator q s
  let u := Nat.gcdA q s
  let v := Nat.gcdB q s
  let k := (u-1)/(s : ℤ)
  let a' : ℤ := -v-(q : ℤ)*k
  have hsp : (0 : ℤ) < s := by exact_mod_cast hs
  have hqp : (0 : ℤ) < q := by exact_mod_cast hq
  have hr0 : 0 ≤ (u-1)%(s : ℤ) := Int.emod_nonneg _ hsp.ne'
  have hrlt : (u-1)%(s : ℤ) < (s : ℤ) := Int.emod_lt_of_pos _ hsp
  have hb : 1 ≤ b := by change 1 ≤ (u-1)%(s : ℤ)+1; omega
  have hbs : b ≤ (s : ℤ) := by change (u-1)%(s : ℤ)+1 ≤ (s : ℤ); omega
  have hmod : (s : ℤ)*k+(u-1)%(s : ℤ) = u-1 :=
    Int.mul_ediv_add_emod (u-1) (s : ℤ)
  have hbeq : b = u-(s : ℤ)*k := by
    change (u-1)%(s : ℤ)+1 = u-(s : ℤ)*k
    omega
  have hBez : (q : ℤ)*u+(s : ℤ)*v = 1 := bezout_eq_one hc
  have hdet' : (q : ℤ)*b-a'*(s : ℤ) = 1 := by
    rw [hbeq]
    dsimp [a']
    linear_combination hBez
  have heq : (q : ℤ)*b-1 = a'*(s : ℤ) := by linarith
  have haa : a = a' := by
    change ((q : ℤ)*b-1)/(s : ℤ) = a'
    rw [heq,Int.mul_ediv_cancel _ hsp.ne']
  have hdet : (q : ℤ)*b-a*(s : ℤ) = 1 := by rw [haa]; exact hdet'
  have ha0 : 0 ≤ a := by
    by_contra hn
    have han : a < 0 := lt_of_not_ge hn
    have hm := mul_neg_of_neg_of_pos han hsp
    have hqb : 1 ≤ (q : ℤ)*b := by
      have hqb' := mul_le_mul_of_nonneg_left hb hqp.le
      simp only [mul_one] at hqb'
      omega
    omega
  have haq : a < (q : ℤ) := by
    by_contra hn
    have ha' : (q : ℤ) ≤ a := le_of_not_gt hn
    have hm1 := mul_le_mul_of_nonneg_right ha' hsp.le
    have hm2 := mul_le_mul_of_nonneg_left hbs hqp.le
    omega
  have hdiv : (s : ℤ) ∣ (q : ℤ)*b-1 :=
    ⟨a,by linear_combination hdet⟩
  exact ⟨hb,hbs,hdet,ha0,haq,fun b' h1 h2 h3 =>
    right_numerator_unique hs hc hb hbs h1 h2 hdiv h3⟩

private theorem unit_cross_reduced {q s : ℕ} {a b : ℤ}
    (hdet : (q : ℤ)*b-a*(s : ℤ) = 1) :
    a.natAbs.Coprime q ∧ b.natAbs.Coprime s := by
  have hg : ((Int.gcd a (q : ℤ) : ℕ) : ℤ) ∣ (1 : ℤ) := by
    rw [← hdet]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_right a q) _)
      (dvd_mul_of_dvd_left (Int.gcd_dvd_left a q) _)
  have hg' : Int.gcd a (q : ℤ) ∣ 1 := by exact_mod_cast hg
  have hh : ((Int.gcd b (s : ℤ) : ℕ) : ℤ) ∣ (1 : ℤ) := by
    rw [← hdet]
    exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left b s) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right b s) _)
  have hh' : Int.gcd b (s : ℤ) ∣ 1 := by exact_mod_cast hh
  exact ⟨by simpa [Nat.Coprime,Int.gcd] using Nat.dvd_one.mp hg',
    by simpa [Nat.Coprime,Int.gcd] using Nat.dvd_one.mp hh'⟩

private theorem mkRat_coordinates {a : ℤ} {q : ℕ} (hq : 0 < q)
    (hcop : a.natAbs.Coprime q) :
    (mkRat a q).num = a ∧ (mkRat a q).den = q := by
  rw [← Rat.mk_eq_mkRat a q hq.ne' hcop]
  exact ⟨rfl,rfl⟩

/-- Every actual adjacent Farey gap determines an admissible ordered pair
and has the exact reciprocal-product length.
Math Workspace anchor: h-3e7848abb2a72de6 -/
theorem farey_gap_gives_denominator_pair {N : ℕ} (hN : 0 < N) {x y : ℚ}
    (h : FareyAdjacent N x y) :
    FareyDenominatorPair N x.den y.den ∧
      y-x = 1/((x.den : ℚ)*y.den) := by
  obtain ⟨hd,hs⟩ := (fareyAdjacent_iff hN h.1 h.2.1).mp h
  have hgq : ((Nat.gcd x.den y.den : ℕ) : ℤ) ∣ (x.den : ℤ) := by
    exact_mod_cast (Nat.gcd_dvd_left x.den y.den)
  have hgs : ((Nat.gcd x.den y.den : ℕ) : ℤ) ∣ (y.den : ℤ) := by
    exact_mod_cast (Nat.gcd_dvd_right x.den y.den)
  have hg : ((Nat.gcd x.den y.den : ℕ) : ℤ) ∣ (1 : ℤ) := by
    rw [← hd]
    unfold fareyDeterminant
    exact dvd_sub (dvd_mul_of_dvd_right hgq _) (dvd_mul_of_dvd_right hgs _)
  have hg' : Nat.gcd x.den y.den ∣ 1 := by exact_mod_cast hg
  exact ⟨⟨x.den_pos,(mem_fareyFractions.mp h.1).2.2,y.den_pos,
    (mem_fareyFractions.mp h.2.1).2.2,hs,Nat.dvd_one.mp hg'⟩,fareyAdjacent_gap hN h⟩

/-- The constructed gap has the actual reduced coordinates, belongs to the
actual Farey sequence, and is adjacent with exact gap length.
Math Workspace anchor: h-3e7848abb2a72de6 -/
theorem farey_gap_from_denominator_pair {N q s : ℕ} (h : FareyDenominatorPair N q s) :
    let x := (fareyGapFromDenominators q s).1
    let y := (fareyGapFromDenominators q s).2
    x.num = fareyLeftNumerator q s ∧ y.num = fareyRightNumerator q s ∧
    x.den = q ∧ y.den = s ∧ FareyAdjacent N x y ∧
    y-x = 1/((q : ℚ)*s) := by
  obtain ⟨hq,hqN,hs,hsN,hsum,hcop⟩ := h
  let a := fareyLeftNumerator q s
  let b := fareyRightNumerator q s
  let x := (fareyGapFromDenominators q s).1
  let y := (fareyGapFromDenominators q s).2
  obtain ⟨hb,hbs,hdet,ha0,haq,_⟩ := farey_gap_numerator_recovery hq hs hcop
  obtain ⟨hca,hcb⟩ := unit_cross_reduced hdet
  obtain ⟨hxn,hxd⟩ : x.num = a ∧ x.den = q := mkRat_coordinates hq hca
  obtain ⟨hyn,hyd⟩ : y.num = b ∧ y.den = s := mkRat_coordinates hs hcb
  have hx : x ∈ fareyFractions N := by
    refine mem_fareyFractions.mpr ⟨?_,?_,by rw [hxd]; exact hqN⟩
    · exact Rat.num_nonneg.mp (by rw [hxn]; exact ha0)
    · rw [Rat.le_iff x 1,hxn,hxd]
      simpa using haq.le
  have hy : y ∈ fareyFractions N := by
    refine mem_fareyFractions.mpr ⟨?_,?_,by rw [hyd]; exact hsN⟩
    · exact Rat.num_nonneg.mp (by rw [hyn]; omega)
    · rw [Rat.le_iff y 1,hyn,hyd]
      simpa using hbs
  have hd : fareyDeterminant x y = 1 := by
    unfold fareyDeterminant
    rw [hxn,hyn,hxd,hyd]
    linarith [hdet]
  have hN : 0 < N := hq.trans_le hqN
  have hadj : FareyAdjacent N x y :=
    (fareyAdjacent_iff hN hx hy).mpr ⟨hd,by rw [hxd,hyd]; exact hsum⟩
  have hlen := fareyAdjacent_gap hN hadj
  rw [hxd,hyd] at hlen
  exact ⟨hxn,hyn,hxd,hyd,hadj,hlen⟩

private theorem rat_eq_of_coords {x y : ℚ} (hn : x.num = y.num) (hd : x.den = y.den) :
    x = y := by
  calc
    x = mkRat x.num x.den := by rw [Rat.mkRat_self]
    _ = mkRat y.num y.den := by rw [hn,hd]
    _ = y := by rw [Rat.mkRat_self]

/-- Two actual Farey gaps with the same ordered denominators coincide.
Math Workspace anchor: h-3e7848abb2a72de6 -/
theorem farey_gap_unique_denominators {N q s : ℕ} (hN : 0 < N)
    {x y : ℚ} (hAdj : FareyAdjacent N x y) (hq : x.den=q) (hs : y.den=s) :
    (x,y) = fareyGapFromDenominators q s := by
  have hPair := (farey_gap_gives_denominator_pair hN hAdj).1
  rw [hq,hs] at hPair
  have hPairCopy := hPair
  obtain ⟨hq0,_,hs0,_,_,hcop⟩ := hPairCopy
  let a := fareyLeftNumerator q s
  let b := fareyRightNumerator q s
  obtain ⟨_,_,hdet,_,_,hunique⟩ := farey_gap_numerator_recovery hq0 hs0 hcop
  let x₀ := (fareyGapFromDenominators q s).1
  let y₀ := (fareyGapFromDenominators q s).2
  obtain ⟨hxa,hyb,hxq,hys,_,_⟩ := farey_gap_from_denominator_pair hPair
  have hy0 : 0 < y :=
    lt_of_le_of_lt (mem_fareyFractions.mp hAdj.1).1 hAdj.2.2.1
  have hb1 : 1 ≤ y.num := by have hp := Rat.num_pos.mpr hy0; omega
  have hbs : y.num ≤ (s : ℤ) := by
    have h := (Rat.le_iff y 1).mp (mem_fareyFractions.mp hAdj.2.1).2.1
    rw [hs] at h
    simpa using h
  have hd := ((fareyAdjacent_iff hN hAdj.1 hAdj.2.1).mp hAdj).1
  unfold fareyDeterminant at hd
  rw [hq,hs] at hd
  have hbdiv : (s : ℤ) ∣ (q : ℤ)*y.num-1 :=
    ⟨x.num,by linear_combination hd⟩
  have hny : y.num = b := hunique y.num hb1 hbs hbdiv
  have hnx : x.num = a := by
    rw [hny] at hd
    have hz : (x.num-a)*(s : ℤ) = 0 := by linear_combination hdet-hd
    have hsp : (0 : ℤ) < s := by exact_mod_cast hs0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hsp.ne')
  apply Prod.ext
  · exact rat_eq_of_coords (hnx.trans hxa.symm) (hq.trans hxq.symm)
  · exact rat_eq_of_coords (hny.trans hyb.symm) (hs.trans hys.symm)

/-- The denominator correspondence is a bijection in the existence-and-uniqueness
form: every admissible ordered pair has exactly one actual gap, and no other
pair has such a gap.
Math Workspace anchor: h-3e7848abb2a72de6 -/
theorem farey_denominator_pair_bijection {N q s : ℕ} (hN : 0 < N) :
    FareyDenominatorPair N q s ↔
      ∃! xy : ℚ × ℚ, FareyAdjacent N xy.1 xy.2 ∧ xy.1.den=q ∧ xy.2.den=s := by
  constructor
  · intro h
    obtain ⟨_,_,hq,hs,ha,_⟩ := farey_gap_from_denominator_pair h
    refine ⟨fareyGapFromDenominators q s,⟨ha,hq,hs⟩,?_⟩
    rintro ⟨x,y⟩ ⟨hadj,hx,hy⟩
    exact farey_gap_unique_denominators hN hadj hx hy
  · rintro ⟨⟨x,y⟩,⟨hadj,hx,hy⟩,_⟩
    have hh := (farey_gap_gives_denominator_pair hN hadj).1
    rw [hx,hy] at hh
    exact hh

/-- Exercise 15.5: uniquely recover the actual gap with denominators seven
and nine, and characterize the unique intermediate fraction with minimum
reduced denominator.
Math Workspace anchor: h-8658bd0bba73b6e6 -/
theorem farey_twelve_gap_seven_nine :
    fareyRightNumerator 7 9 = 4 ∧ fareyLeftNumerator 7 9 = 3 ∧
    fareyGapFromDenominators 7 9 = (3/7,4/9) ∧
    FareyAdjacent 12 (3/7 : ℚ) (4/9) ∧
    (3/7 : ℚ) < 7/16 ∧ (7/16 : ℚ) < 4/9 ∧ (7/16 : ℚ).den = 16 ∧
    ∀ r : ℚ, (3/7 : ℚ) < r → r < 4/9 →
      16 ≤ r.den ∧ (r.den = 16 ↔ r = 7/16) := by
  have hpair : FareyDenominatorPair 12 7 9 := ⟨by decide,by decide,by decide,by decide,by decide,by decide +kernel⟩
  have hx : (3/7 : ℚ) ∈ fareyFractions 12 := mem_fareyFractions.mpr (by decide +kernel)
  have hy : (4/9 : ℚ) ∈ fareyFractions 12 := mem_fareyFractions.mpr (by decide +kernel)
  have hd : fareyDeterminant (3/7 : ℚ) (4/9) = 1 := by decide +kernel
  have hadj : FareyAdjacent 12 (3/7 : ℚ) (4/9) :=
    (fareyAdjacent_iff (by decide) hx hy).mpr ⟨hd,by decide +kernel⟩
  have heq : fareyGapFromDenominators 7 9 = (3/7,4/9) :=
    (farey_gap_unique_denominators (by decide) hadj (by decide +kernel) (by decide +kernel)).symm
  obtain ⟨ha,hb,_,_,_,_⟩ := farey_gap_from_denominator_pair hpair
  rw [heq] at ha hb
  have ha' : fareyLeftNumerator 7 9 = 3 := ha.symm.trans (by decide +kernel)
  have hb' : fareyRightNumerator 7 9 = 4 := hb.symm.trans (by decide +kernel)
  have hmed : fareyMediant (3/7 : ℚ) (4/9) = 7/16 := by decide +kernel
  have hmid := fareyMediant_between hd
  rw [hmed] at hmid
  refine ⟨hb',ha',heq,hadj,hmid.1,hmid.2,by decide +kernel,?_⟩
  intro r hr1 hr2
  have hh := farey_between_denominator hd hr1 hr2
  rw [hmed] at hh
  have hsum : (3/7 : ℚ).den+(4/9 : ℚ).den = 16 := by decide +kernel
  simpa only [hsum] using hh

end MathLibrary.ClassicalNumberTheory
