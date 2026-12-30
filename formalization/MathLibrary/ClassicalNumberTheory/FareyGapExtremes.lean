import MathLibrary.ClassicalNumberTheory.FareyGapDenominators
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Dedup
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Extremal actual Farey gaps and the finite order-five denominator cycle -/

namespace MathLibrary.ClassicalNumberTheory

open Finset

private theorem nat_rectangle_product {q s U V : ℕ}
    (hq0 : 0 < q) (hs0 : 0 < s) (hq : q ≤ U) (hs : s ≤ V) :
    q*s ≤ U*V ∧ (q*s = U*V ↔ q=U ∧ s=V) := by
  refine ⟨Nat.mul_le_mul hq hs,?_⟩
  constructor
  · intro he
    have hqeq : q=U := by
      by_contra hne
      have hh : q < U := lt_of_le_of_ne hq hne
      have hl := Nat.mul_lt_mul_of_pos_right hh hs0
      have hm := Nat.mul_le_mul_left U hs
      exact (ne_of_lt (hl.trans_le hm)) he
    have hseq : s=V := by
      by_contra hne
      have hh : s < V := lt_of_le_of_ne hs hne
      have hl := Nat.mul_lt_mul_of_pos_left hh hq0
      have hm := Nat.mul_le_mul_right V hq
      exact (ne_of_lt (hl.trans_le hm)) he
    exact ⟨hqeq,hseq⟩
  · rintro ⟨rfl,rfl⟩
    rfl

/-- The products of admissible ordered denominators satisfy both sharp bounds;
each equality is attained exactly by the specified ordered pairs.
Math Workspace anchor: h-aef58e5ae37582c5 -/
theorem farey_denominator_product_extremes {N q s : ℕ} (hN : 2 ≤ N)
    (h : FareyDenominatorPair N q s) :
    N ≤ q*s ∧ q*s ≤ N*(N-1) ∧
    (q*s=N ↔ (q=1 ∧ s=N) ∨ (q=N ∧ s=1)) ∧
    (q*s=N*(N-1) ↔ (q=N-1 ∧ s=N) ∨ (q=N ∧ s=N-1)) := by
  obtain ⟨hq,hqN,hs,hsN,hsum,hcop⟩ := h
  have hqZ : (1 : ℤ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hsZ : (1 : ℤ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hsumZ : (N : ℤ)+1 ≤ (q : ℤ)+s := by exact_mod_cast (show N+1 ≤ q+s by omega)
  have hnon : 0 ≤ ((q : ℤ)-1)*((s : ℤ)-1) :=
    mul_nonneg (by omega) (by omega)
  have hiden : (q : ℤ)*(s : ℤ) =
    (q : ℤ)+s-1+((q : ℤ)-1)*((s : ℤ)-1) := by ring
  have hlowZ : (N : ℤ) ≤ (q : ℤ)*s := by linarith
  have hlow : N ≤ q*s := by exact_mod_cast hlowZ
  have hloweq : q*s=N ↔ (q=1 ∧ s=N) ∨ (q=N ∧ s=1) := by
    constructor
    · intro he
      have heZ : (q : ℤ)*s = N := by exact_mod_cast he
      have hzero : ((q : ℤ)-1)*((s : ℤ)-1)=0 := by linarith
      rcases mul_eq_zero.mp hzero with hq1 | hs1
      · have hq' : q=1 := by omega
        rw [hq',one_mul] at he
        exact Or.inl ⟨hq',he⟩
      · have hs' : s=1 := by omega
        rw [hs',mul_one] at he
        exact Or.inr ⟨he,hs'⟩
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp
  have hnot : ¬(q=N ∧ s=N) := by
    rintro ⟨hqe,hse⟩
    have hgg : Nat.gcd q s = 1 := hcop
    rw [hqe,hse,Nat.gcd_self] at hgg
    omega
  have haltern : q<N ∨ s<N := by omega
  have hu : q*s ≤ N*(N-1) ∧
      (q*s=N*(N-1) → (q=N-1 ∧ s=N) ∨ (q=N ∧ s=N-1)) := by
    rcases haltern with hq' | hs'
    · obtain ⟨hup,he⟩ := nat_rectangle_product hq hs (show q≤N-1 by omega) hsN
      refine ⟨by simpa only [Nat.mul_comm (N-1) N] using hup,fun hh => Or.inl ?_⟩
      exact he.mp (by simpa only [Nat.mul_comm (N-1) N] using hh)
    · obtain ⟨hup,he⟩ := nat_rectangle_product hq hs hqN (show s≤N-1 by omega)
      exact ⟨hup,fun hh => Or.inr (he.mp hh)⟩
  refine ⟨hlow,hu.1,hloweq,⟨hu.2,?_⟩⟩
  rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp [Nat.mul_comm]

/-- Every actual adjacent Farey gap has the stated sharp length bounds,
with equality precisely at the specified ordered denominator pairs.
Math Workspace anchor: h-aef58e5ae37582c5 -/
theorem farey_gap_extremal_lengths {N : ℕ} (hN : 2 ≤ N) {x y : ℚ}
    (h : FareyAdjacent N x y) :
    1/((N : ℚ)*((N-1 : ℕ) : ℚ)) ≤ y-x ∧ y-x ≤ 1/(N : ℚ) ∧
    (y-x=1/(N : ℚ) ↔ (x.den=1 ∧ y.den=N) ∨ (x.den=N ∧ y.den=1)) ∧
    (y-x=1/((N : ℚ)*((N-1 : ℕ) : ℚ)) ↔
      (x.den=N-1 ∧ y.den=N) ∨ (x.den=N ∧ y.den=N-1)) := by
  obtain ⟨hp,hlen⟩ := farey_gap_gives_denominator_pair (by omega : 0 < N) h
  obtain ⟨hlo,hhi,hmin,hmax⟩ := farey_denominator_product_extremes hN hp
  have hNpos : (0 : ℚ) < N := by exact_mod_cast (show 0 < N by omega)
  have hprodpos : (0 : ℚ) < (x.den : ℚ)*y.den := by positivity
  have hLo : (N : ℚ) ≤ (x.den : ℚ)*y.den := by exact_mod_cast hlo
  have hHi : (x.den : ℚ)*y.den ≤ (N : ℚ)*((N-1 : ℕ) : ℚ) := by exact_mod_cast hhi
  refine ⟨by rw [hlen]; exact one_div_le_one_div_of_le hprodpos hHi,
    by rw [hlen]; exact one_div_le_one_div_of_le hNpos hLo,?_,?_⟩
  · constructor
    · intro hh
      rw [hlen] at hh
      exact hmin.mp (by exact_mod_cast eq_of_one_div_eq_one_div hh)
    · intro hh
      have hprod : (x.den : ℚ)*y.den = (N : ℚ) := by exact_mod_cast hmin.mpr hh
      rw [hlen,hprod]
  · constructor
    · intro hh
      rw [hlen] at hh
      exact hmax.mp (by exact_mod_cast eq_of_one_div_eq_one_div hh)
    · intro hh
      have hprod : (x.den : ℚ)*y.den = (N : ℚ)*((N-1 : ℕ) : ℚ) := by
        exact_mod_cast hmax.mpr hh
      rw [hlen,hprod]

/-- The four equality denominator pairs are genuinely admissible.
Math Workspace anchor: h-aef58e5ae37582c5 -/
theorem farey_extreme_pairs_admissible {N : ℕ} (hN : 2 ≤ N) :
    FareyDenominatorPair N 1 N ∧ FareyDenominatorPair N N 1 ∧
    FareyDenominatorPair N (N-1) N ∧ FareyDenominatorPair N N (N-1) := by
  have hcp : Nat.Coprime (N-1) N :=
    (Nat.coprime_self_sub_left (m := 1) (n := N) (by omega)).mpr (by simp)
  exact ⟨⟨by omega,by omega,by omega,le_rfl,by omega,by simp⟩,
    ⟨by omega,le_rfl,by omega,by omega,by omega,by simp⟩,
    ⟨by omega,by omega,by omega,le_rfl,by omega,hcp⟩,
    ⟨by omega,le_rfl,by omega,by omega,by omega,hcp.symm⟩⟩

/-- Both largest-gap denominator pairs and both smallest-gap denominator
pairs have actual gaps attaining the corresponding extremal length.
Math Workspace anchor: h-aef58e5ae37582c5 -/
theorem farey_extreme_pairs_attained {N : ℕ} (hN : 2 ≤ N) :
    (∀ q s : ℕ, ((q=1 ∧ s=N) ∨ (q=N ∧ s=1)) →
      ∃ x y : ℚ, FareyAdjacent N x y ∧ x.den=q ∧ y.den=s ∧ y-x=1/(N : ℚ)) ∧
    (∀ q s : ℕ, ((q=N-1 ∧ s=N) ∨ (q=N ∧ s=N-1)) →
      ∃ x y : ℚ, FareyAdjacent N x y ∧ x.den=q ∧ y.den=s ∧
        y-x=1/((N : ℚ)*((N-1 : ℕ) : ℚ))) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := farey_extreme_pairs_admissible hN
  constructor
  · intro q s hp
    have hD : FareyDenominatorPair N q s := by
      rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h₁
      · exact h₂
    obtain ⟨_,_,hx,hy,ha,_⟩ := farey_gap_from_denominator_pair hD
    have heq := (farey_gap_extremal_lengths hN ha).2.2.1.mpr
      (by rw [hx,hy]; exact hp)
    exact ⟨_,_,ha,hx,hy,heq⟩
  · intro q s hp
    have hD : FareyDenominatorPair N q s := by
      rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h₃
      · exact h₄
    obtain ⟨_,_,hx,hy,ha,_⟩ := farey_gap_from_denominator_pair hD
    have heq := (farey_gap_extremal_lengths hN ha).2.2.2.mpr
      (by rw [hx,hy]; exact hp)
    exact ⟨_,_,ha,hx,hy,heq⟩

private theorem farey_rat_eq_of_coords {x y : ℚ} (hn : x.num=y.num)
    (hd : x.den=y.den) : x=y := by
  calc
    x = mkRat x.num x.den := by rw [Rat.mkRat_self]
    _ = mkRat y.num y.den := by rw [hn,hd]
    _ = y := by rw [Rat.mkRat_self]

/-- A largest gap actually occurs at the first or last interval:
one of its endpoints must be zero or one, and conversely.
Math Workspace anchor: h-aef58e5ae37582c5 -/
theorem farey_maximum_gap_at_ends {N : ℕ} (hN : 2 ≤ N) {x y : ℚ}
    (h : FareyAdjacent N x y) :
    y-x=1/(N : ℚ) ↔ x=0 ∨ y=1 := by
  obtain ⟨hp,_⟩ := farey_gap_gives_denominator_pair (by omega : 0 < N) h
  obtain ⟨hx0,hx1,_⟩ := mem_fareyFractions.mp h.1
  obtain ⟨hy0,hy1,_⟩ := mem_fareyFractions.mp h.2.1
  have hxlt : x < 1 := h.2.2.1.trans_le hy1
  have hygt : 0 < y := hx0.trans_lt h.2.2.1
  have hPair := (farey_gap_extremal_lengths hN h).2.2.1
  constructor
  · intro he
    rcases hPair.mp he with ⟨hx,_⟩ | ⟨_,hy⟩
    · left
      have hh : x.num < 1 := by
        have hh := (Rat.lt_iff x 1).mp hxlt
        rw [hx] at hh
        simpa using hh
      have hnum : x.num = 0 := by have hnn := Rat.num_nonneg.mpr hx0; omega
      exact farey_rat_eq_of_coords (by simpa using hnum) (by simpa using hx)
    · right
      have hh : y.num ≤ 1 := by
        have hh := (Rat.le_iff y 1).mp hy1
        rw [hy] at hh
        simpa using hh
      have hnum : y.num=1 := by have hp := Rat.num_pos.mpr hygt; omega
      exact farey_rat_eq_of_coords (by simpa using hnum) (by simpa using hy)
  · intro he
    rcases he with hx | hy
    · have hd : x.den=1 := by rw [hx]; decide
      obtain ⟨_,_,_,hs,hsum,_⟩ := hp
      exact hPair.mpr (Or.inl ⟨hd,by omega⟩)
    · have hd : y.den=1 := by rw [hy]; decide
      obtain ⟨_,hq,_,_,hsum,_⟩ := hp
      exact hPair.mpr (Or.inr ⟨by omega,hd⟩)

/-- At order two both extremal classes coincide and there are exactly the
two stated actual gaps, each of length one half.
Math Workspace anchor: h-aef58e5ae37582c5 -/
theorem farey_two_gap_extremes :
    FareyAdjacent 2 0 (1/2 : ℚ) ∧ FareyAdjacent 2 (1/2 : ℚ) 1 ∧
    ∀ x y : ℚ, FareyAdjacent 2 x y →
      ((x=0 ∧ y=1/2) ∨ (x=1/2 ∧ y=1)) ∧ y-x=1/2 := by
  have hm : ∀ r : ℚ, 0 ≤ r → r ≤ 1 → r.den ≤ 2 → r ∈ fareyFractions 2 :=
    fun r h0 h1 h2 => mem_fareyFractions.mpr ⟨h0,h1,h2⟩
  have hx := hm 0 (by norm_num) (by norm_num) (by decide +kernel)
  have hy := hm (1/2) (by norm_num) (by norm_num) (by decide +kernel)
  have hz := hm 1 (by norm_num) (by norm_num) (by decide +kernel)
  have h₁ : FareyAdjacent 2 0 (1/2 : ℚ) :=
    (fareyAdjacent_iff (by decide) hx hy).mpr (by decide +kernel)
  have h₂ : FareyAdjacent 2 (1/2 : ℚ) 1 :=
    (fareyAdjacent_iff (by decide) hy hz).mpr (by decide +kernel)
  refine ⟨h₁,h₂,fun x y h => ?_⟩
  obtain ⟨hlo,hhi,hmax,_⟩ := farey_gap_extremal_lengths (by decide : 2 ≤ 2) h
  have he : y-x=1/2 := by
    have hlo' : (1/2 : ℚ) ≤ y-x := by norm_num at hlo ⊢; exact hlo
    exact le_antisymm hhi hlo'
  refine ⟨?_,he⟩
  rcases hmax.mp he with ⟨hxden,hyden⟩ | ⟨hxden,hyden⟩
  · left
    have hh := farey_gap_unique_denominators (by decide) h hxden hyden
    have hh' := farey_gap_unique_denominators (by decide) h₁ (by decide +kernel : (0 : ℚ).den=1)
      (by decide +kernel : (1/2 : ℚ).den=2)
    have heq := hh.trans hh'.symm
    exact ⟨congrArg Prod.fst heq,congrArg Prod.snd heq⟩
  · right
    have hh := farey_gap_unique_denominators (by decide) h hxden hyden
    have hh' := farey_gap_unique_denominators (by decide) h₂ (by decide +kernel : (1/2 : ℚ).den=2)
      (by decide +kernel : (1 : ℚ).den=1)
    have heq := hh.trans hh'.symm
    exact ⟨congrArg Prod.fst heq,congrArg Prod.snd heq⟩

/-- Finite set of actual admissible ordered denominator pairs. -/
def fareyDenominatorPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 N ×ˢ Icc 1 N).filter fun p => N < p.1+p.2 ∧ p.1.Coprime p.2

/-- The finite pair representation has exactly the mathematical admissibility
predicate used in the real Farey-gap correspondence.
Math Workspace anchor: h-5daeb0d9f60fb2a1 -/
theorem mem_fareyDenominatorPairs {N q s : ℕ} :
    (q,s) ∈ fareyDenominatorPairs N ↔ FareyDenominatorPair N q s := by
  simp only [fareyDenominatorPairs,mem_filter,mem_product,mem_Icc,FareyDenominatorPair]
  constructor
  · rintro ⟨⟨⟨hq,hqN⟩,⟨hs,hsN⟩⟩,hsum,hcop⟩
    exact ⟨by omega,hqN,by omega,hsN,hsum,hcop⟩
  · rintro ⟨hq,hqN,hs,hsN,hsum,hcop⟩
    exact ⟨⟨⟨by omega,hqN⟩,⟨by omega,hsN⟩⟩,hsum,hcop⟩

/-- A denominator-only update. This definition can be evaluated on the
last pair for cyclic bookkeeping, but the actual rational-successor theorem
still requires a strict upper endpoint below one. -/
def fareyDenominatorNext (N : ℕ) (p : ℕ×ℕ) : ℕ×ℕ :=
  let k : ℤ := ((N : ℤ)+p.1)/(p.2 : ℤ)
  (p.2,(k*(p.2 : ℤ)-p.1).toNat)

/-- On an actual nonterminal gap, the denominator-only map is exactly the
new pair of the actual rational successor.
Math Workspace anchor: h-5daeb0d9f60fb2a1 -/
theorem farey_denominator_next_actual {N : ℕ} (hN : 0 < N) {x y : ℚ}
    (h : FareyAdjacent N x y) (hy : y < 1) :
    fareyDenominatorNext N (x.den,y.den) = (y.den,(fareySuccessor N x y).den) ∧
    FareyAdjacent N y (fareySuccessor N x y) := by
  obtain ⟨_,_,_,_,ht,_,ha,_⟩ := farey_successor_formula hN h hy
  refine ⟨Prod.ext rfl ?_,ha⟩
  change (fareySuccessorStep N x y*(y.den : ℤ)-x.den).toNat = (fareySuccessor N x y).den
  rw [← ht,Int.toNat_natCast]

/-- Explicit list of the ten ordered denominator pairs in the order-five
cycle, starting at the first actual gap. -/
def fareyFiveCycle : List (ℕ×ℕ) :=
  [(1,5),(5,4),(4,3),(3,5),(5,2),(2,5),(5,3),(3,4),(4,5),(5,1)]

/-- Exact finite pair updates, no repetitions, no omissions, the complete
admissible pair count and the separate counts for each left denominator.
Math Workspace anchor: h-5daeb0d9f60fb2a1 -/
theorem farey_five_denominator_cycle :
    fareyFiveCycle.head? = some (1,5) ∧
    fareyFiveCycle.map (fareyDenominatorNext 5) = fareyFiveCycle.drop 1 ++ [(1,5)] ∧
    fareyDenominatorNext 5 (5,1) = (1,5) ∧
    fareyFiveCycle.Nodup ∧ fareyFiveCycle.length=10 ∧
    fareyFiveCycle.toFinset = fareyDenominatorPairs 5 ∧
    (fareyDenominatorPairs 5).card=10 ∧
    ((fareyDenominatorPairs 5).filter (fun p => p.1=1)).card=1 ∧
    ((fareyDenominatorPairs 5).filter (fun p => p.1=2)).card=1 ∧
    ((fareyDenominatorPairs 5).filter (fun p => p.1=3)).card=2 ∧
    ((fareyDenominatorPairs 5).filter (fun p => p.1=4)).card=2 ∧
    ((fareyDenominatorPairs 5).filter (fun p => p.1=5)).card=4 := by
  decide +kernel

/-- Every item of the finite cycle corresponds to exactly one actual order-five
Farey gap, and every actual gap has a pair in the cycle.
Math Workspace anchor: h-5daeb0d9f60fb2a1 -/
theorem farey_five_cycle_actual_complete :
    (∀ q s : ℕ, (q,s) ∈ fareyFiveCycle ↔
      ∃! xy : ℚ×ℚ, FareyAdjacent 5 xy.1 xy.2 ∧ xy.1.den=q ∧ xy.2.den=s) ∧
    FareyAdjacent 5 0 (1/5 : ℚ) ∧
    (0 : ℚ).den=1 ∧ (1/5 : ℚ).den=5 ∧
    FareyAdjacent 5 (4/5 : ℚ) 1 ∧ (4/5 : ℚ).den=5 ∧ (1 : ℚ).den=1 := by
  have hset : fareyFiveCycle.toFinset = fareyDenominatorPairs 5 := by decide +kernel
  have hcomp : ∀ q s : ℕ, (q,s) ∈ fareyFiveCycle ↔
      ∃! xy : ℚ×ℚ, FareyAdjacent 5 xy.1 xy.2 ∧ xy.1.den=q ∧ xy.2.den=s := by
    intro q s
    calc
      (q,s) ∈ fareyFiveCycle ↔ (q,s) ∈ fareyFiveCycle.toFinset := by simp
      _ ↔ (q,s) ∈ fareyDenominatorPairs 5 := by rw [hset]
      _ ↔ FareyDenominatorPair 5 q s := mem_fareyDenominatorPairs
      _ ↔ _ := farey_denominator_pair_bijection (by decide : 0 < 5)
  have ha : (0 : ℚ) ∈ fareyFractions 5 := mem_fareyFractions.mpr (by decide +kernel)
  have hb : (1/5 : ℚ) ∈ fareyFractions 5 := mem_fareyFractions.mpr (by decide +kernel)
  have hc : (4/5 : ℚ) ∈ fareyFractions 5 := mem_fareyFractions.mpr (by decide +kernel)
  have hd : (1 : ℚ) ∈ fareyFractions 5 := mem_fareyFractions.mpr (by decide +kernel)
  exact ⟨hcomp,
    (fareyAdjacent_iff (by decide) ha hb).mpr (by decide +kernel),
    by decide +kernel,by decide +kernel,
    (fareyAdjacent_iff (by decide) hc hd).mpr (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

end MathLibrary.ClassicalNumberTheory
