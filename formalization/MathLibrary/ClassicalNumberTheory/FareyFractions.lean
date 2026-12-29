import MathLibrary.ClassicalNumberTheory.CoprimeLattice
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas

/-! # Farey sequences, consecutive fractions and distribution -/

namespace MathLibrary.ClassicalNumberTheory

open ArithmeticFunction Filter Finset
open scoped ArithmeticFunction.Moebius BigOperators Topology

/-! ## The reduced fractions of bounded denominator -/

private def fareyPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (range (N + 1) ×ˢ Ioc 0 N).filter (fun p => p.1 ≤ p.2 ∧ p.1.Coprime p.2)

private def pairFraction (p : ℕ × ℕ) : ℚ := mkRat (p.1 : ℤ) p.2

/-- The finite set of reduced fractions in the unit interval with denominator at most `N`.
Math Workspace anchor: h-d724cc11ae339a83 -/
def fareyFractions (N : ℕ) : Finset ℚ := (fareyPairs N).image pairFraction

/-- The Farey sequence in increasing rational order.
Math Workspace anchor: h-d724cc11ae339a83 -/
def fareySequence (N : ℕ) : List ℚ := (fareyFractions N).sort (· ≤ ·)

private theorem mkRat_reduced_coordinates {a : ℤ} {b : ℕ} (hb : 0 < b)
    (hc : a.natAbs.Coprime b) : (mkRat a b).num = a ∧ (mkRat a b).den = b := by
  rw [← Rat.mk_eq_mkRat a b hb.ne' hc]
  exact ⟨rfl, rfl⟩

private theorem pairFraction_coordinates {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ fareyPairs N) :
    (pairFraction p).num = p.1 ∧ (pairFraction p).den = p.2 := by
  have h := mem_filter.mp hp
  exact mkRat_reduced_coordinates (a := (p.1 : ℤ))
    (mem_Ioc.mp (mem_product.mp h.1).2).1 (by simpa using h.2.2)

private theorem pairFraction_injOn (N : ℕ) : Set.InjOn pairFraction (fareyPairs N : Set (ℕ × ℕ)) := by
  intro p hp q hq h
  obtain ⟨ha, hb⟩ := pairFraction_coordinates hp
  obtain ⟨hc, hd⟩ := pairFraction_coordinates hq
  rw [h] at ha hb
  exact Prod.ext (by exact_mod_cast ha.symm.trans hc) (hb.symm.trans hd)

/-- The finite set is exactly the reduced rational points specified by the interval and denominator.
Math Workspace anchor: h-d724cc11ae339a83 -/
theorem mem_fareyFractions {N : ℕ} {q : ℚ} :
    q ∈ fareyFractions N ↔ 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ N := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    obtain ⟨hn, hd⟩ := pairFraction_coordinates hp
    refine ⟨Rat.num_nonneg.mp (by rw [hn]; positivity), ?_, ?_⟩
    · rw [Rat.le_iff, hn, hd]
      simpa using (show (p.1 : ℤ) ≤ p.2 by exact_mod_cast (mem_filter.mp hp).2.1)
    · exact hd ▸ (mem_Ioc.mp (mem_product.mp (mem_filter.mp hp).1).2).2
  · rintro ⟨h0, h1, hN⟩
    have hnum : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h0)
    have hnd : q.num.natAbs ≤ q.den := by
      have h := (Rat.le_iff q 1).mp h1
      have hh : (q.num.natAbs : ℤ) ≤ q.den := by rw [hnum]; simpa using h
      exact_mod_cast hh
    refine mem_image.mpr ⟨⟨q.num.natAbs, q.den⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_range_succ_iff.mpr (hnd.trans hN),
        mem_Ioc.mpr ⟨q.den_pos, hN⟩⟩, hnd, q.reduced⟩, ?_⟩
    change mkRat (q.num.natAbs : ℤ) q.den = q
    rw [hnum, Rat.mkRat_self]

private theorem zero_mem_farey {N : ℕ} (hN : 0 < N) : (0 : ℚ) ∈ fareyFractions N :=
  mem_fareyFractions.mpr ⟨le_rfl, zero_le_one, by simpa using hN⟩

private theorem one_mem_farey {N : ℕ} (hN : 0 < N) : (1 : ℚ) ∈ fareyFractions N :=
  mem_fareyFractions.mpr ⟨zero_le_one, le_rfl, by simpa using hN⟩

private theorem fareyPairs_eq_insert_triangle {N : ℕ} (hN : 0 < N) :
    fareyPairs N = insert (0, 1) (coprimeTriangle N) := by
  ext p
  rcases p with ⟨a, b⟩
  by_cases ha : a = 0
  · subst a
    simp [fareyPairs, coprimeTriangle, coprimeLatticePoints]
    rintro rfl
    exact ⟨by decide, hN⟩
  · have ha0 := Nat.pos_of_ne_zero ha
    simp only [fareyPairs, coprimeTriangle, coprimeLatticePoints, mem_filter, mem_product,
      mem_range_succ_iff, mem_Ioc, mem_insert, Prod.mk.injEq, ha, false_and, false_or]
    tauto

/-- The Farey sequence includes the positive reduced fractions counted by the totient prefix,
and one additional zero. Math Workspace anchor: h-d724cc11ae339a83 -/
theorem fareySequence_length {N : ℕ} (hN : 0 < N) :
    (fareySequence N).length = 1 + totientPrefix N := by
  rw [fareySequence, length_sort, fareyFractions, card_image_of_injOn (pairFraction_injOn N),
    fareyPairs_eq_insert_triangle hN, card_insert_of_notMem, coprimeTriangle_card, add_comm]
  simp [coprimeTriangle, coprimeLatticePoints]

/-! ## Determinants and mediants -/

/-- Consecutive points in the Farey order.
Math Workspace anchor: h-e74273bfe8e97097 -/
def FareyAdjacent (N : ℕ) (x y : ℚ) : Prop :=
  x ∈ fareyFractions N ∧ y ∈ fareyFractions N ∧ x < y ∧
    ∀ q ∈ fareyFractions N, ¬ (x < q ∧ q < y)

/-- For fractions `a/b` and `c/d`, this integer is `bc - ad`.
Math Workspace anchor: h-0e1b02720051b771 -/
def fareyDeterminant (x y : ℚ) : ℤ := y.num * x.den - x.num * y.den

/-- Add the numerators and add the denominators.
Math Workspace anchor: h-0e1b02720051b771 -/
def fareyMediant (x y : ℚ) : ℚ := mkRat (x.num + y.num) (x.den + y.den)

/-- A unit determinant makes the displayed mediant already reduced.
Math Workspace anchor: h-0e1b02720051b771 -/
theorem fareyMediant_coordinates {x y : ℚ} (h : fareyDeterminant x y = 1) :
    (fareyMediant x y).num = x.num + y.num ∧ (fareyMediant x y).den = x.den + y.den := by
  let a := x.num + y.num
  let b := x.den + y.den
  have hb : 0 < b := Nat.add_pos_left x.den_pos _
  have hg : ((Int.gcd a (b : ℤ) : ℕ) : ℤ) ∣ (1 : ℤ) := by
    have hEq : a * (x.den : ℤ) - x.num * b = 1 := by
      dsimp [a, b]
      unfold fareyDeterminant at h
      linear_combination h
    rw [← hEq]
    exact dvd_sub (dvd_mul_of_dvd_left (Int.gcd_dvd_left a b) _)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right a b) _)
  have hg' : Int.gcd a (b : ℤ) ∣ 1 := by exact_mod_cast hg
  have hc : a.natAbs.Coprime b := by simpa [Nat.Coprime, Int.gcd] using Nat.dvd_one.mp hg'
  exact mkRat_reduced_coordinates hb hc

/-- A unit determinant mediant lies strictly between its two endpoints.
Math Workspace anchor: h-0e1b02720051b771 -/
theorem fareyMediant_between {x y : ℚ} (h : fareyDeterminant x y = 1) :
    x < fareyMediant x y ∧ fareyMediant x y < y := by
  obtain ⟨hn, hd⟩ := fareyMediant_coordinates h
  simp only [Rat.lt_iff, hn, hd, Nat.cast_add]
  unfold fareyDeterminant at h
  constructor <;> nlinarith

private theorem fareyMediant_determinants {x y : ℚ} (h : fareyDeterminant x y = 1) :
    fareyDeterminant x (fareyMediant x y) = 1 ∧ fareyDeterminant (fareyMediant x y) y = 1 := by
  obtain ⟨hn, hd⟩ := fareyMediant_coordinates h
  simp only [fareyDeterminant, hn, hd, Nat.cast_add]
  unfold fareyDeterminant at h
  exact ⟨by linear_combination h, by linear_combination h⟩

/-- Any intermediate reduced rational has denominator at least the sum of the two denominators.
At equality it is the mediant. Math Workspace anchor: h-0e1b02720051b771 -/
theorem farey_between_denominator {x y q : ℚ} (h : fareyDeterminant x y = 1)
    (hx : x < q) (hy : q < y) :
    x.den + y.den ≤ q.den ∧ (q.den = x.den + y.den ↔ q = fareyMediant x y) := by
  let α := y.num * (q.den : ℤ) - q.num * y.den
  let β := q.num * (x.den : ℤ) - x.num * q.den
  have ha : 0 < α := sub_pos.mpr ((Rat.lt_iff q y).mp hy)
  have hb : 0 < β := sub_pos.mpr ((Rat.lt_iff x q).mp hx)
  have hxd : 0 < (x.den : ℤ) := by exact_mod_cast x.den_pos
  have hyd : 0 < (y.den : ℤ) := by exact_mod_cast y.den_pos
  have hden : (q.den : ℤ) = α * x.den + β * y.den := by
    dsimp [α, β]
    unfold fareyDeterminant at h
    linear_combination -(q.den : ℤ) * h
  have hnum : q.num = α * x.num + β * y.num := by
    dsimp [α, β]
    unfold fareyDeterminant at h
    linear_combination -q.num * h
  have hlow : (x.den : ℤ) + y.den ≤ (q.den : ℤ) := by
    rw [hden]
    nlinarith [mul_nonneg (show 0 ≤ α - 1 by omega) hxd.le, mul_nonneg (show 0 ≤ β - 1 by omega) hyd.le]
  refine ⟨by exact_mod_cast hlow, ?_⟩
  constructor
  · intro he
    have he' : (q.den : ℤ) = x.den + y.den := by exact_mod_cast he
    have ha1 : α = 1 := by
      by_contra hne
      nlinarith [mul_pos (show 0 < α - 1 by omega) hxd,
        mul_nonneg (show 0 ≤ β - 1 by omega) hyd.le]
    have hb1 : β = 1 := by
      by_contra hne
      nlinarith [mul_nonneg (show 0 ≤ α - 1 by omega) hxd.le,
        mul_pos (show 0 < β - 1 by omega) hyd]
    have hn : q.num = x.num + y.num := by simpa [ha1, hb1] using hnum
    calc
      q = mkRat q.num q.den := (Rat.mkRat_self q).symm
      _ = fareyMediant x y := by rw [hn, he]; rfl
  · intro he
    simpa only [he] using (fareyMediant_coordinates h).2

private theorem fareyDeterminant_gap {x y : ℚ} (h : fareyDeterminant x y = 1) :
    y - x = 1 / ((x.den : ℚ) * (y.den : ℚ)) := by
  conv_lhs => rw [← Rat.num_div_den y, ← Rat.num_div_den x]
  have hx : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hy : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  field_simp
  unfold fareyDeterminant at h
  have hq : (y.num : ℚ) * (x.den : ℚ) - (x.num : ℚ) * (y.den : ℚ) = 1 := by exact_mod_cast h
  linarith

private theorem fareyFractions_one : fareyFractions 1 = {0, 1} := by
  ext q
  rw [mem_fareyFractions, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hq0, hq1, hden⟩
    have hd : q.den = 1 := by have := q.den_pos; omega
    have hl : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
    have hu : q.num ≤ 1 := by simpa [hd] using (Rat.le_iff q 1).mp hq1
    have hnum : q.num = 0 ∨ q.num = 1 := by omega
    rcases hnum with hn | hn
    · exact Or.inl (by simpa [hn, hd] using (Rat.num_div_den q).symm)
    · exact Or.inr (by simpa [hn, hd] using (Rat.num_div_den q).symm)
  · rintro (rfl | rfl) <;> norm_num

private theorem farey_mem_mono {N K : ℕ} (h : N ≤ K) :
    fareyFractions N ⊆ fareyFractions K := by
  intro q hq
  obtain ⟨h0, h1, hqN⟩ := mem_fareyFractions.mp hq
  exact mem_fareyFractions.mpr ⟨h0, h1, hqN.trans h⟩

private theorem farey_den_of_new {N : ℕ} {q : ℚ} (hq : q ∈ fareyFractions (N + 1))
    (hnot : q ∉ fareyFractions N) : q.den = N + 1 := by
  obtain ⟨h0, h1, hd⟩ := mem_fareyFractions.mp hq
  have hn : ¬ q.den ≤ N := fun h => hnot (mem_fareyFractions.mpr ⟨h0, h1, h⟩)
  omega

private theorem farey_old_neighbors_of_new {N : ℕ} (hN : 0 < N) {q : ℚ}
    (hq : q ∈ fareyFractions (N + 1)) (hnot : q ∉ fareyFractions N) :
    ∃ x y : ℚ, FareyAdjacent N x y ∧ x < q ∧ q < y := by
  obtain ⟨h0, h1, _⟩ := mem_fareyFractions.mp hq
  have hq0 : 0 < q := lt_of_le_of_ne h0 (fun he => hnot (he ▸ zero_mem_farey hN))
  have hq1 : q < 1 := lt_of_le_of_ne h1 (fun he => hnot (he.symm ▸ one_mem_farey hN))
  let L := (fareyFractions N).filter fun a => a < q
  let R := (fareyFractions N).filter fun a => q < a
  have hL : L.Nonempty := ⟨0, mem_filter.mpr ⟨zero_mem_farey hN, hq0⟩⟩
  have hR : R.Nonempty := ⟨1, mem_filter.mpr ⟨one_mem_farey hN, hq1⟩⟩
  let x := L.max' hL
  let y := R.min' hR
  have hx := mem_filter.mp (max'_mem L hL)
  have hy := mem_filter.mp (min'_mem R hR)
  refine ⟨x, y, ⟨hx.1, hy.1, hx.2.trans hy.2, ?_⟩, hx.2, hy.2⟩
  intro w hw hwxy
  rcases lt_trichotomy w q with hlt | he | hgt
  · exact hwxy.1.not_ge (le_max' L w (mem_filter.mpr ⟨hw, hlt⟩))
  · exact hnot (he ▸ hw)
  · exact hwxy.2.not_ge (min'_le R w (mem_filter.mpr ⟨hw, hgt⟩))

private theorem farey_adjacent_of_det {N : ℕ} {x y : ℚ} (hx : x ∈ fareyFractions N)
    (hy : y ∈ fareyFractions N) (hd : fareyDeterminant x y = 1)
    (hs : N < x.den + y.den) : FareyAdjacent N x y := by
  have hxy := fareyMediant_between hd
  refine ⟨hx, hy, hxy.1.trans hxy.2, fun q hq hqxy => ?_⟩
  exact hs.not_ge ((farey_between_denominator hd hqxy.1 hqxy.2).1.trans (mem_fareyFractions.mp hq).2.2)

private theorem farey_next_unique {N : ℕ} {x y z : ℚ}
    (hy : FareyAdjacent N x y) (hz : FareyAdjacent N x z) : y = z := by
  rcases lt_trichotomy y z with h | h | h
  · exact False.elim (hz.2.2.2 y hy.2.1 ⟨hy.2.2.1, h⟩)
  · exact h
  · exact False.elim (hy.2.2.2 z hz.2.1 ⟨hz.2.2.1, h⟩)

private theorem farey_prev_unique {N : ℕ} {x y z : ℚ}
    (hy : FareyAdjacent N y x) (hz : FareyAdjacent N z x) : y = z := by
  rcases lt_trichotomy y z with h | h | h
  · exact False.elim (hy.2.2.2 z hz.1 ⟨h, hz.2.2.1⟩)
  · exact h
  · exact False.elim (hz.2.2.2 y hy.1 ⟨h, hy.2.2.1⟩)

private theorem fareyAdjacent_conditions (N : ℕ) (hN : 1 ≤ N) :
    ∀ {x y : ℚ}, FareyAdjacent N x y → fareyDeterminant x y = 1 ∧ N < x.den + y.den := by
  induction N, hN using Nat.le_induction with
  | base =>
    intro x y h
    have hx : x = 0 ∨ x = 1 := by simpa [fareyFractions_one] using h.1
    have hy : y = 0 ∨ y = 1 := by simpa [fareyFractions_one] using h.2.1
    have hlt := h.2.2.1
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num at hlt
    norm_num [fareyDeterminant]
  | succ N hN ih =>
    have hnew (q : ℚ) (hq : q ∈ fareyFractions (N + 1)) (hn : q ∉ fareyFractions N) :
        ∃ a b : ℚ, FareyAdjacent (N + 1) a q ∧ FareyAdjacent (N + 1) q b ∧
          (fareyDeterminant a q = 1 ∧ N + 1 < a.den + q.den) ∧
          (fareyDeterminant q b = 1 ∧ N + 1 < q.den + b.den) := by
      obtain ⟨a, b, hab, haq, hqb⟩ := farey_old_neighbors_of_new hN hq hn
      obtain ⟨hdet, hsum⟩ := ih hab
      have hden := farey_den_of_new hq hn
      obtain ⟨hlo, heq⟩ := farey_between_denominator hdet haq hqb
      have hmed : q = fareyMediant a b := heq.mp (by omega)
      obtain ⟨hdl, hdr⟩ := fareyMediant_determinants hdet
      rw [← hmed] at hdl hdr
      have hsl : N + 1 < a.den + q.den := by have := a.den_pos; omega
      have hsr : N + 1 < q.den + b.den := by have := b.den_pos; omega
      exact ⟨a, b, farey_adjacent_of_det (farey_mem_mono (Nat.le_succ N) hab.1) hq hdl hsl,
        farey_adjacent_of_det hq (farey_mem_mono (Nat.le_succ N) hab.2.1) hdr hsr,
        ⟨hdl, hsl⟩, hdr, hsr⟩
    intro x y h
    by_cases hx : x ∈ fareyFractions N
    · by_cases hy : y ∈ fareyFractions N
      · have hOld : FareyAdjacent N x y :=
          ⟨hx, hy, h.2.2.1, fun q hq => h.2.2.2 q (farey_mem_mono (Nat.le_succ N) hq)⟩
        obtain ⟨hdet, hsum⟩ := ih hOld
        refine ⟨hdet, ?_⟩
        by_contra! hbad
        let z := fareyMediant x y
        have hz := fareyMediant_between hdet
        obtain ⟨hx0, _, _⟩ := mem_fareyFractions.mp hx
        obtain ⟨_, hy1, _⟩ := mem_fareyFractions.mp hy
        have hzMem : z ∈ fareyFractions (N + 1) := mem_fareyFractions.mpr
          ⟨hx0.trans hz.1.le, hz.2.le.trans hy1, by
            change (fareyMediant x y).den ≤ N + 1
            rw [(fareyMediant_coordinates hdet).2]
            exact hbad⟩
        exact h.2.2.2 z hzMem hz
      · obtain ⟨a, _, hLeft, _, hcond, _⟩ := hnew y h.2.1 hy
        simpa only [farey_prev_unique h hLeft] using hcond
    · obtain ⟨_, b, _, hRight, _, hcond⟩ := hnew x h.1 hx
      simpa only [farey_next_unique h hRight] using hcond

/-- The determinant and denominator-sum characterization of Farey neighbors.
Math Workspace anchor: h-e74273bfe8e97097 -/
theorem fareyAdjacent_iff {N : ℕ} (hN : 0 < N) {x y : ℚ}
    (hx : x ∈ fareyFractions N) (hy : y ∈ fareyFractions N) :
    FareyAdjacent N x y ↔ fareyDeterminant x y = 1 ∧ N < x.den + y.den :=
  ⟨fareyAdjacent_conditions N hN, fun h => farey_adjacent_of_det hx hy h.1 h.2⟩

/-- At the next level the old gap contains a new fraction exactly at the mediant's denominator.
Math Workspace anchor: h-e74273bfe8e97097 -/
theorem farey_new_iff_mediant {N : ℕ} (hN : 0 < N) {x y : ℚ}
    (h : FareyAdjacent N x y) (q : ℚ) :
    (q ∈ fareyFractions (N + 1) ∧ q ∉ fareyFractions N ∧ x < q ∧ q < y) ↔
      x.den + y.den = N + 1 ∧ q = fareyMediant x y := by
  obtain ⟨hdet, hsum⟩ := fareyAdjacent_conditions N hN h
  constructor
  · rintro ⟨hq, hnot, hxq, hqy⟩
    have hden := farey_den_of_new hq hnot
    obtain ⟨hlo, heq⟩ := farey_between_denominator hdet hxq hqy
    exact ⟨by omega, heq.mp (by omega)⟩
  · rintro ⟨he, rfl⟩
    have hxy := fareyMediant_between hdet
    have hden := (fareyMediant_coordinates hdet).2.trans he
    refine ⟨mem_fareyFractions.mpr ⟨(mem_fareyFractions.mp h.1).1.trans hxy.1.le,
      hxy.2.le.trans (mem_fareyFractions.mp h.2.1).2.1, hden.le⟩, ?_, hxy⟩
    intro hp
    have hle := (mem_fareyFractions.mp hp).2.2
    rw [hden] at hle
    omega

/-- Neighboring gaps have reciprocal product of denominators as their length.
Math Workspace anchor: h-e74273bfe8e97097 -/
theorem fareyAdjacent_gap {N : ℕ} (hN : 0 < N) {x y : ℚ} (h : FareyAdjacent N x y) :
    y - x = 1 / ((x.den : ℚ) * y.den) :=
  fareyDeterminant_gap (fareyAdjacent_conditions N hN h).1

/-! ## Uniform distribution in intervals -/

private noncomputable def fareyPrefixSet (N : ℕ) (t : ℝ) : Finset ℚ := by
  classical
  exact (fareyFractions N).filter (fun q : ℚ => 0 < q ∧ (q : ℝ) ≤ t)

/-- The number of Farey fractions in the real interval `(0,t]`.
Math Workspace anchor: h-08ba2034dca35d6c -/
noncomputable def fareyPrefixCount (N : ℕ) (t : ℝ) : ℕ := (fareyPrefixSet N t).card

private noncomputable def fareyWedge (N : ℕ) (t : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (Ioc 0 N ×ˢ Ioc 0 N).filter (fun p => (p.1 : ℝ) ≤ t * p.2)

private theorem mem_fareyWedge {N : ℕ} {t : ℝ} {p : ℕ × ℕ} :
    p ∈ fareyWedge N t ↔ (0 < p.1 ∧ p.1 ≤ N) ∧ (0 < p.2 ∧ p.2 ≤ N) ∧ (p.1 : ℝ) ≤ t * p.2 := by
  classical
  simp only [fareyWedge, mem_filter, mem_product, mem_Ioc, and_assoc]

private theorem pairFraction_cast (p : ℕ × ℕ) : (pairFraction p : ℝ) = (p.1 : ℝ) / p.2 := by
  simp only [pairFraction, Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_natCast, Int.cast_natCast]

private theorem fareyWedge_coprime_subset {N : ℕ} {t : ℝ} (ht : t ≤ 1) :
    (fareyWedge N t).filter (fun p => p.1.Coprime p.2) ⊆ fareyPairs N := by
  intro p hp
  obtain ⟨hp, hc⟩ := mem_filter.mp hp
  obtain ⟨ha, hb, hab⟩ := mem_fareyWedge.mp hp
  have hl : (p.1 : ℝ) ≤ p.2 := hab.trans (mul_le_of_le_one_left (by positivity) ht)
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range_succ_iff.mpr ha.2, mem_Ioc.mpr hb⟩,
    by exact_mod_cast hl, hc⟩

private theorem fareyPrefixCount_eq_wedge {N : ℕ} {t : ℝ} (ht : t ≤ 1) :
    fareyPrefixCount N t = ((fareyWedge N t).filter (fun p => p.1.Coprime p.2)).card := by
  classical
  have himage : (fareyFractions N).filter (fun q : ℚ => 0 < q ∧ (q : ℝ) ≤ t) =
      ((fareyWedge N t).filter (fun p => p.1.Coprime p.2)).image pairFraction := by
    ext q
    simp only [mem_filter, fareyFractions, mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hpos, hle⟩
      obtain ⟨ha, hb⟩ := mem_product.mp (mem_filter.mp hp).1
      have hb0 : 0 < (p.2 : ℝ) := by exact_mod_cast (mem_Ioc.mp hb).1
      have hposR : 0 < (pairFraction p : ℝ) := by exact_mod_cast hpos
      rw [pairFraction_cast, div_pos_iff_of_pos_right hb0] at hposR
      rw [pairFraction_cast, div_le_iff₀ hb0] at hle
      exact ⟨p, ⟨mem_fareyWedge.mpr ⟨⟨by exact_mod_cast hposR, mem_range_succ_iff.mp ha⟩,
        mem_Ioc.mp hb, hle⟩, (mem_filter.mp hp).2.2⟩, rfl⟩
    · rintro ⟨p, ⟨hp, hc⟩, rfl⟩
      obtain ⟨ha, hb, hab⟩ := mem_fareyWedge.mp hp
      have hb0 : 0 < (p.2 : ℝ) := by exact_mod_cast hb.1
      have hposR : 0 < (pairFraction p : ℝ) := by rw [pairFraction_cast]; exact div_pos (by exact_mod_cast ha.1) hb0
      exact ⟨⟨p, fareyWedge_coprime_subset ht (mem_filter.mpr ⟨hp, hc⟩), rfl⟩,
        by exact_mod_cast hposR, by rw [pairFraction_cast, div_le_iff₀ hb0]; exact hab⟩
  rw [fareyPrefixCount, fareyPrefixSet, himage, card_image_of_injOn]
  exact (pairFraction_injOn N).mono (fareyWedge_coprime_subset ht)

private theorem fareyWedge_card {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fareyWedge N t).card = ∑ b ∈ Ioc 0 N, ⌊t * (b : ℝ)⌋₊ := by
  classical
  have hm : (fareyWedge N t : Set (ℕ × ℕ)).MapsTo Prod.snd (Ioc 0 N : Finset ℕ) :=
    fun _ hp => mem_Ioc.mpr (mem_fareyWedge.mp hp).2.1
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun b hb => ?_
  have hfloor : ⌊t * (b : ℝ)⌋₊ ≤ N := by
    have hbN : (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_Ioc.mp hb).2
    have hl := (Nat.floor_le (mul_nonneg ht0 (Nat.cast_nonneg b))).trans
      ((mul_le_of_le_one_left (Nat.cast_nonneg b) ht1).trans hbN)
    exact_mod_cast hl
  have hfiber : (fareyWedge N t).filter (fun p => p.2 = b) =
      Ioc 0 ⌊t * (b : ℝ)⌋₊ ×ˢ ({b} : Finset ℕ) := by
    ext p
    rcases p with ⟨a, c⟩
    simp only [mem_filter, mem_fareyWedge, mem_product, mem_Ioc, mem_singleton]
    constructor
    · rintro ⟨⟨ha, _, hab⟩, hc⟩
      subst c
      exact ⟨⟨ha.1, (Nat.le_floor_iff (mul_nonneg ht0 (Nat.cast_nonneg b))).mpr hab⟩, rfl⟩
    · rintro ⟨⟨ha, hab⟩, hc⟩
      subst c
      exact ⟨⟨⟨ha, hab.trans hfloor⟩, mem_Ioc.mp hb,
        (Nat.le_floor_iff (mul_nonneg ht0 (Nat.cast_nonneg b))).mp hab⟩, rfl⟩
  rw [hfiber, card_product, card_singleton, mul_one, Nat.card_Ioc, Nat.sub_zero]

private theorem fareyWedge_multiples_card {N d : ℕ} {t : ℝ} (hd : 0 < d) :
    ((fareyWedge N t).filter (fun p => d ∣ p.1 ∧ d ∣ p.2)).card = (fareyWedge (N / d) t).card := by
  have hD : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs (a b : ℕ) : ((d * a : ℕ) : ℝ) ≤ t * ((d * b : ℕ) : ℝ) ↔ (a : ℝ) ≤ t * b := by
    simp only [Nat.cast_mul, mul_left_comm t (d : ℝ), mul_le_mul_iff_of_pos_left hD]
  symm
  refine card_nbij' (fun p : ℕ × ℕ => (d * p.1, d * p.2)) (fun p => (p.1 / d, p.2 / d)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨ha, hb, hl⟩ := mem_fareyWedge.mp hp
    have hmul {a : ℕ} (h : a ≤ N / d) : d * a ≤ N := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h
    exact mem_filter.mpr ⟨mem_fareyWedge.mpr
      ⟨⟨Nat.mul_pos hd ha.1, hmul ha.2⟩, ⟨Nat.mul_pos hd hb.1, hmul hb.2⟩, (hs p.1 p.2).mpr hl⟩,
      dvd_mul_right _ _, dvd_mul_right _ _⟩
  · intro p hp
    obtain ⟨hp, da, db⟩ := mem_filter.mp hp
    obtain ⟨ha, hb, hl⟩ := mem_fareyWedge.mp hp
    have ra : d * (p.1 / d) = p.1 := Nat.mul_div_cancel' da
    have rb : d * (p.2 / d) = p.2 := Nat.mul_div_cancel' db
    have ha0 : 0 < p.1 / d := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, mul_zero] at ra; omega
    have hb0 : 0 < p.2 / d := by by_contra! h; rw [Nat.eq_zero_of_le_zero h, mul_zero] at rb; omega
    refine mem_fareyWedge.mpr ⟨⟨ha0, Nat.div_le_div_right ha.2⟩, ⟨hb0, Nat.div_le_div_right hb.2⟩,
      (hs _ _).mp ?_⟩
    simpa only [ra, rb] using hl
  · intro p _
    exact Prod.ext (Nat.mul_div_cancel_left _ hd) (Nat.mul_div_cancel_left _ hd)
  · intro p hp
    obtain ⟨_, da, db⟩ := mem_filter.mp hp
    exact Prod.ext (Nat.mul_div_cancel' da) (Nat.mul_div_cancel' db)

/-- The exact inner-floor sum obtained by applying Möbius inversion to the wedge.
Math Workspace anchor: h-08ba2034dca35d6c -/
theorem fareyPrefixCount_formula {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fareyPrefixCount N t : ℤ) =
      ∑ d ∈ Ioc 0 N, μ d * ∑ b ∈ Ioc 0 (N / d), (⌊t * (b : ℝ)⌋₊ : ℤ) := by
  rw [fareyPrefixCount_eq_wedge ht1, coprime_count_moebius (fareyWedge N t) N]
  · refine sum_congr rfl fun d hd => ?_
    rw [fareyWedge_multiples_card (mem_Ioc.mp hd).1, fareyWedge_card ht0 ht1, Nat.cast_sum]
  · intro p hp
    obtain ⟨ha, _, _⟩ := mem_fareyWedge.mp hp
    exact ⟨ha.1, (Nat.gcd_le_left _ ha.1).trans ha.2⟩

private theorem sum_real_Ioc_id (L : ℕ) : (∑ i ∈ Ioc 0 L, (i : ℝ)) = (L : ℝ) * (L + 1) / 2 := by
  have hs : (∑ i ∈ Ioc 0 L, i) = ∑ i ∈ range (L + 1), i := by
    refine sum_subset (fun i hi => mem_range_succ_iff.mpr (mem_Ioc.mp hi).2) ?_
    intro i hi hnot
    by_contra hn
    exact hnot (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn, mem_range_succ_iff.mp hi⟩)
  have h := congrArg (fun n : ℕ => (n : ℝ)) (sum_range_id_mul_two (L + 1))
  rw [← hs] at h
  simp at h
  linarith

private theorem farey_inner_floor_approx {t u : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) :
    |(∑ b ∈ Ioc 0 ⌊u⌋₊, (⌊t * (b : ℝ)⌋₊ : ℝ)) - t * u ^ 2 / 2| ≤ 3 * u := by
  let L := ⌊u⌋₊
  let w := (L : ℝ)
  let S := ∑ b ∈ Ioc 0 L, (⌊t * (b : ℝ)⌋₊ : ℝ)
  have hw0 : 0 ≤ w := Nat.cast_nonneg L
  have hwu : w ≤ u := Nat.floor_le hu
  have hul : u < w + 1 := Nat.lt_floor_add_one u
  have hsum : (∑ b ∈ Ioc 0 L, t * (b : ℝ)) = t * w * (w + 1) / 2 := by
    rw [← mul_sum, sum_real_Ioc_id]
    dsimp only [w]
    ring
  have hround : |S - t * w * (w + 1) / 2| ≤ w := by
    rw [← hsum, show S = ∑ b ∈ Ioc 0 L, (⌊t * (b : ℝ)⌋₊ : ℝ) from rfl, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hcard : (∑ _ ∈ Ioc 0 L, (1 : ℝ)) = w := by simp [w]
    rw [← hcard]
    refine sum_le_sum fun b _ => ?_
    rw [abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le (by positivity)))]
    linarith [Nat.lt_floor_add_one (t * (b : ℝ))]
  have hquad : |w ^ 2 - u ^ 2| ≤ 2 * u := by
    have hs : w ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hw0 hwu 2
    rw [abs_of_nonpos (sub_nonpos.mpr hs)]
    have hmul : (u - w) * (u + w) ≤ 1 * (2 * u) :=
      mul_le_mul (by linarith) (by linarith) (add_nonneg hu hw0) (by norm_num)
    nlinarith
  have hsmooth : |t * w * (w + 1) / 2 - t * u ^ 2 / 2| ≤ (3 / 2 : ℝ) * u := by
    rw [show t * w * (w + 1) / 2 - t * u ^ 2 / 2 = (t / 2) * ((w ^ 2 - u ^ 2) + w) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ t / 2)]
    have htri := (abs_add_le (w ^ 2 - u ^ 2) w).trans
      (add_le_add hquad (by simpa only [abs_of_nonneg hw0] using hwu))
    calc
      _ ≤ (t / 2) * (2 * u + u) := mul_le_mul_of_nonneg_left htri (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hu]
  change |S - t * u ^ 2 / 2| ≤ _
  calc
    _ = |(S - t * w * (w + 1) / 2) + (t * w * (w + 1) / 2 - t * u ^ 2 / 2)| := by ring_nf
    _ ≤ |S - t * w * (w + 1) / 2| + |t * w * (w + 1) / 2 - t * u ^ 2 / 2| := abs_add_le _ _
    _ ≤ _ := (add_le_add hround hsmooth).trans (by linarith)

/-- An explicit bound that separates the summed floor errors and the truncated series tail.
Math Workspace anchor: h-08ba2034dca35d6c -/
theorem fareyPrefixCount_harmonic_error {N : ℕ} {t : ℝ} (hN : 0 < N) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(fareyPrefixCount N t : ℝ) - (3 * t / Real.pi ^ 2) * (N : ℝ) ^ 2| ≤
      (N : ℝ) * (3 * (harmonic N : ℝ) + 1 / 2) := by
  let A := t * (N : ℝ) ^ 2 / 2
  let P := ∑ d ∈ Ioc 0 N, moebiusSquareTerm d
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h := congrArg (fun v : ℤ => (v : ℝ)) (fareyPrefixCount_formula (N := N) ht0 ht1)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
  have hP : A * P = ∑ d ∈ Ioc 0 N, (μ d : ℝ) * (t * ((N : ℝ) / d) ^ 2 / 2) := by
    dsimp only [A, P]
    rw [mul_sum]
    exact sum_congr rfl fun d _ => by rw [moebiusSquareTerm]; ring
  have hr : |(fareyPrefixCount N t : ℝ) - A * P| ≤ 3 * (N : ℝ) * (harmonic N : ℝ) := by
    rw [h, hP, ← sum_reciprocal_Ioc, mul_sum]
    refine (moebius_sum_difference_le _ _ _).trans (sum_le_sum fun d _ => ?_)
    have hd : N / d = ⌊(N : ℝ) / (d : ℝ)⌋₊ := by simp [Nat.floor_div_natCast]
    rw [hd]
    exact (farey_inner_floor_approx ht0 ht1 (by positivity)).trans_eq (by ring)
  have htail : |A * (P - squarefreeDensity)| ≤ (N : ℝ) / 2 := by
    rw [abs_mul, abs_of_nonneg hA]
    refine (mul_le_mul_of_nonneg_left (moebiusSquareTerm_prefix_error hN) hA).trans ?_
    have he : A * (1 / (N : ℝ)) = t * ((N : ℝ) / 2) := by
      dsimp [A]
      field_simp
    rw [he]
    exact mul_le_of_le_one_left (by positivity) ht1
  have hmain : A * squarefreeDensity = (3 * t / Real.pi ^ 2) * (N : ℝ) ^ 2 := by
    rw [squarefreeDensity_eq]
    dsimp [A]
    ring
  rw [← hmain]
  calc
    _ = |((fareyPrefixCount N t : ℝ) - A * P) + A * (P - squarefreeDensity)| := by ring_nf
    _ ≤ |(fareyPrefixCount N t : ℝ) - A * P| + |A * (P - squarefreeDensity)| := abs_add_le _ _
    _ ≤ _ := (add_le_add hr htail).trans_eq (by ring)

/-- The same constant bounds the error for every slope in the unit interval.
Math Workspace anchor: h-08ba2034dca35d6c -/
theorem fareyPrefixCount_error {N : ℕ} {t : ℝ} (hN : 0 < N) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(fareyPrefixCount N t : ℝ) - (3 * t / Real.pi ^ 2) * (N : ℝ) ^ 2| ≤
      7 * (N : ℝ) * Real.log (2 * (N : ℝ)) := by
  have hH := harmonic_le_two_log_twice hN
  have hlog := half_le_log_twice hN
  refine (fareyPrefixCount_harmonic_error hN ht0 ht1).trans ?_
  rw [mul_comm (7 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)

/-- The number of Farey fractions in a real interval `(s,t]`.
Math Workspace anchor: h-08ba2034dca35d6c -/
noncomputable def fareyIntervalCount (N : ℕ) (s t : ℝ) : ℕ := by
  classical
  exact ((fareyFractions N).filter (fun q : ℚ => s < (q : ℝ) ∧ (q : ℝ) ≤ t)).card

private theorem fareyIntervalCount_add_prefix {N : ℕ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    fareyIntervalCount N s t + fareyPrefixCount N s = fareyPrefixCount N t := by
  classical
  have hsubset : fareyPrefixSet N s ⊆ fareyPrefixSet N t := by
    intro q hq
    obtain ⟨hmem, hpos, hle⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨hmem, hpos, hle.trans hst⟩
  have hdiff : fareyPrefixSet N t \ fareyPrefixSet N s =
      (fareyFractions N).filter (fun q : ℚ => s < (q : ℝ) ∧ (q : ℝ) ≤ t) := by
    ext q
    simp only [Finset.mem_sdiff, fareyPrefixSet, mem_filter]
    constructor
    · rintro ⟨⟨hm, hpos, ht⟩, hnot⟩
      exact ⟨hm, lt_of_not_ge (fun hle => hnot ⟨hm, hpos, hle⟩), ht⟩
    · rintro ⟨hm, hlt, hle⟩
      have hpos : (0 : ℝ) < (q : ℝ) := hs.trans_lt hlt
      exact ⟨⟨hm, by exact_mod_cast hpos, hle⟩, fun hnot => (not_le_of_gt hlt) hnot.2.2⟩
  simpa only [fareyIntervalCount, fareyPrefixCount, hdiff] using card_sdiff_add_card_eq_card hsubset

/-- Subtracting the endpoint counts gives a uniform remainder for the interval.
Math Workspace anchor: h-08ba2034dca35d6c -/
theorem fareyIntervalCount_error {N : ℕ} {s t : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    |(fareyIntervalCount N s t : ℝ) - (3 * (t - s) / Real.pi ^ 2) * (N : ℝ) ^ 2| ≤
      14 * (N : ℝ) * Real.log (2 * (N : ℝ)) := by
  have hcount : (fareyIntervalCount N s t : ℝ) + (fareyPrefixCount N s : ℝ) = (fareyPrefixCount N t : ℝ) :=
    by exact_mod_cast fareyIntervalCount_add_prefix (N := N) hs hst
  let A := (fareyPrefixCount N t : ℝ) - (3 * t / Real.pi ^ 2) * (N : ℝ) ^ 2
  let B := (fareyPrefixCount N s : ℝ) - (3 * s / Real.pi ^ 2) * (N : ℝ) ^ 2
  have he : (fareyIntervalCount N s t : ℝ) - (3 * (t - s) / Real.pi ^ 2) * (N : ℝ) ^ 2 = A - B := by
    dsimp [A, B]
    linear_combination hcount
  rw [he]
  have htri : |A - B| ≤ |A| + |B| := by
    simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le A 0 B
  exact htri.trans
    ((add_le_add (fareyPrefixCount_error hN (hs.trans hst) ht) (fareyPrefixCount_error hN hs (hst.trans ht))).trans_eq
      (by ring))

private theorem count_div_square_tendsto (F : ℕ → ℕ) (c K : ℝ)
    (hF : ∀ N : ℕ, 0 < N → |(F N : ℝ) - c * (N : ℝ) ^ 2| ≤ K * (N : ℝ) * Real.log (2 * (N : ℝ))) :
    Tendsto (fun N : ℕ => (F N : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 c) := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ) / N) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlog₂ : Tendsto (fun N : ℕ => K * (Real.log (2 * (N : ℝ)) / N)) atTop (𝓝 0) := by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add hlog).const_mul K
    simp only [add_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
    have hN0 : 0 < (N : ℝ) := by exact_mod_cast hn
    rw [Real.log_mul (by norm_num) hN0.ne', add_div]
  let e (N : ℕ) := (F N : ℝ) / (N : ℝ) ^ 2 - c
  have he : Tendsto e atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_const_nhds.squeeze' hlog₂ (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
    have hN0 : 0 < (N : ℝ) := by exact_mod_cast hn
    have hEq : e N = ((F N : ℝ) - c * (N : ℝ) ^ 2) / (N : ℝ) ^ 2 := by
      dsimp only [e]
      rw [sub_div, mul_div_cancel_right₀ _ (by positivity : (N : ℝ) ^ 2 ≠ 0)]
    change |e N| ≤ _
    rw [hEq, abs_div, abs_of_pos (by positivity : 0 < (N : ℝ) ^ 2)]
    exact (div_le_div_of_nonneg_right (hF N hn) (by positivity)).trans_eq (by field_simp)
  simpa only [e, sub_add_cancel, zero_add] using he.add_const c

/-- Among all Farey terms the proportion in a fixed interval tends to its length.
Math Workspace anchor: h-08ba2034dca35d6c -/
theorem fareyInterval_proportion_tendsto {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    Tendsto (fun N : ℕ => (fareyIntervalCount N s t : ℝ) / (fareySequence N).length)
      atTop (𝓝 (t - s)) := by
  have hnum := count_div_square_tendsto (fun N => fareyIntervalCount N s t)
    (3 * (t - s) / Real.pi ^ 2) 14 (fun _ hn => fareyIntervalCount_error hn hs hst ht)
  have hden := count_div_square_tendsto (fun N => (fareySequence N).length) (3 / Real.pi ^ 2) 6 (by
    intro N hn
    have hlog := half_le_log_twice hn
    have hH := harmonic_le_two_log_twice hn
    have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hn
    change |((fareySequence N).length : ℝ) - (3 / Real.pi ^ 2) * (N : ℝ) ^ 2| ≤ _
    rw [fareySequence_length hn, Nat.cast_add, Nat.cast_one, add_sub_assoc]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    refine (add_le_add_right (totientPrefix_error hn) _).trans ?_
    nlinarith [mul_nonneg (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
      (show 0 ≤ 6 * Real.log (2 * (N : ℝ)) - ((harmonic N : ℝ) + 2) by linarith)])
  have hc : (3 / Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have h := hnum.div hden hc
  have he : (3 * (t - s) / Real.pi ^ 2) / (3 / Real.pi ^ 2) = t - s := by
    field_simp
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hn
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hn
  exact div_div_div_cancel_right₀ (by positivity) _ _

/-! ## Exercises 7.4 and 7.5 -/

/-- The two neighbors of `2/5` at each of the three stated orders.
Math Workspace anchor: h-e272026df1ab8de3 -/
theorem farey_two_fifths_neighbors :
    FareyAdjacent 6 (1 / 3) (2 / 5) ∧ FareyAdjacent 6 (2 / 5) (1 / 2) ∧
      FareyAdjacent 7 (1 / 3) (2 / 5) ∧ FareyAdjacent 7 (2 / 5) (3 / 7) ∧
      FareyAdjacent 8 (3 / 8) (2 / 5) ∧ FareyAdjacent 8 (2 / 5) (3 / 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact (fareyAdjacent_iff (by decide) (mem_fareyFractions.mpr (by decide +kernel))
      (mem_fareyFractions.mpr (by decide +kernel))).mpr (by decide +kernel)

private def newFareyPointBetween (N : ℕ) (x y q : ℚ) : Prop :=
  q ∈ fareyFractions (N + 1) ∧ q ∉ fareyFractions N ∧ x < q ∧ q < y

/-- There is a new right neighbor at seven and a new left neighbor at eight.
Math Workspace anchor: h-e272026df1ab8de3 -/
theorem farey_two_fifths_insertions :
    newFareyPointBetween 6 (2 / 5) (1 / 2) (3 / 7) ∧
      (∀ q, ¬ newFareyPointBetween 6 (1 / 3) (2 / 5) q) ∧
      newFareyPointBetween 7 (1 / 3) (2 / 5) (3 / 8) ∧
      (∀ q, ¬ newFareyPointBetween 7 (2 / 5) (3 / 7) q) := by
  obtain ⟨hl6, hr6, hl7, hr7, _, _⟩ := farey_two_fifths_neighbors
  refine ⟨(farey_new_iff_mediant (by decide) hr6 _).mpr (by decide +kernel), ?_,
    (farey_new_iff_mediant (by decide) hl7 _).mpr (by decide +kernel), ?_⟩
  · intro q hq
    exact (show (1 / 3 : ℚ).den + (2 / 5 : ℚ).den ≠ 6 + 1 by decide +kernel)
      ((farey_new_iff_mediant (by decide) hl6 q).mp hq).1
  · intro q hq
    exact (show (2 / 5 : ℚ).den + (3 / 7 : ℚ).den ≠ 7 + 1 by decide +kernel)
      ((farey_new_iff_mediant (by decide) hr7 q).mp hq).1

/-- The value at a valid index of the sorted sequence, with zero as a default outside it.
Math Workspace anchor: h-e272026df1ab8de3 -/
def fareyValueAt (N i : ℕ) : ℚ := (fareySequence N)[i]?.getD 0

private theorem fareyValueAt_eq {N i : ℕ} (hi : i < (fareySequence N).length) :
    fareyValueAt N i = (fareySequence N)[i] := by
  simp only [fareyValueAt, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem fareyValueAt_mem {N i : ℕ} (hi : i < (fareySequence N).length) :
    fareyValueAt N i ∈ fareyFractions N := by
  rw [fareyValueAt_eq hi, ← Finset.mem_sort (· ≤ ·)]
  exact List.getElem_mem hi

private theorem fareyValueAt_adjacent {N i : ℕ} (hi : i + 1 < (fareySequence N).length) :
    FareyAdjacent N (fareyValueAt N i) (fareyValueAt N (i + 1)) := by
  have h0 : i < (fareySequence N).length := Nat.lt_of_succ_lt hi
  have hsorted : (fareySequence N).SortedLT := (fareyFractions N).sortedLT_sort
  refine ⟨fareyValueAt_mem h0, fareyValueAt_mem hi, ?_, ?_⟩
  · rw [fareyValueAt_eq h0, fareyValueAt_eq hi, hsorted.getElem_lt_getElem_iff]
    exact Nat.lt_succ_self i
  · intro q hq hbetween
    have hqList : q ∈ fareySequence N := (Finset.mem_sort (· ≤ ·)).mpr hq
    obtain ⟨j, hj, hval⟩ := List.mem_iff_getElem.mp hqList
    rw [fareyValueAt_eq h0, fareyValueAt_eq hi, ← hval, hsorted.getElem_lt_getElem_iff,
      hsorted.getElem_lt_getElem_iff] at hbetween
    omega

/-- The reciprocal products across consecutive terms telescope to the length of `[0,1]`.
Math Workspace anchor: h-e272026df1ab8de3 -/
theorem farey_gap_sum {N : ℕ} (hN : 0 < N) :
    (∑ i ∈ range ((fareySequence N).length - 1),
      1 / (((fareyValueAt N i).den : ℚ) * (fareyValueAt N (i + 1)).den)) = 1 := by
  have hlength : 0 < (fareySequence N).length := by rw [fareySequence_length hN]; omega
  have hlast : (fareySequence N).length - 1 < (fareySequence N).length := by omega
  have hzero : fareyValueAt N 0 = 0 := by
    refine le_antisymm ?_ (mem_fareyFractions.mp (fareyValueAt_mem hlength)).1
    rw [fareyValueAt_eq hlength]
    have h : 0 < (fareyFractions N).sort.length := hlength
    have hmin : (fareyFractions N).sort[0]'h ≤ 0 := by
      rw [sorted_zero_eq_min']
      exact min'_le _ _ (zero_mem_farey hN)
    exact hmin
  have hone : fareyValueAt N ((fareySequence N).length - 1) = 1 := by
    refine le_antisymm (mem_fareyFractions.mp (fareyValueAt_mem hlast)).2.1 ?_
    rw [fareyValueAt_eq hlast]
    have h : (fareyFractions N).sort.length - 1 < (fareyFractions N).sort.length := hlast
    have hmax : 1 ≤ (fareyFractions N).sort[(fareyFractions N).sort.length - 1]'h := by
      rw [sorted_last_eq_max']
      exact le_max' _ _ (one_mem_farey hN)
    exact hmax
  calc
    _ = ∑ i ∈ range ((fareySequence N).length - 1), (fareyValueAt N (i + 1) - fareyValueAt N i) := by
      refine sum_congr rfl fun i hi => ?_
      have h : i + 1 < (fareySequence N).length := by have := mem_range.mp hi; omega
      exact (fareyAdjacent_gap hN (fareyValueAt_adjacent h)).symm
    _ = _ := by rw [sum_range_sub (fareyValueAt N), hone, hzero, sub_zero]

private def fareyHalfColumn (b : ℕ) : Finset ℕ :=
  (Ioc 0 b).filter (fun a => a.Coprime b ∧ 2 * a ≤ b)

private theorem fareyHalfColumn_one : (fareyHalfColumn 1).card = 0 := by decide

private theorem fareyHalfColumn_two : (fareyHalfColumn 2).card = 1 := by decide

private theorem fareyHalfColumn_card {b : ℕ} (hb : 3 ≤ b) : 2 * (fareyHalfColumn b).card = b.totient := by
  let R := (Ioc 0 b).filter (fun a => a.Coprime b)
  let L := R.filter (fun a => 2 * a ≤ b)
  let U := R.filter (fun a => ¬ (2 * a ≤ b))
  have hL : L = fareyHalfColumn b := by
    ext a
    simp only [L, R, fareyHalfColumn, mem_filter, and_assoc]
  have hflip (a : ℕ) (ha : a ∈ R) :
      b - a ∈ R ∧ (2 * a ≤ b ↔ ¬ 2 * (b - a) ≤ b) ∧ b - (b - a) = a := by
    obtain ⟨ham, hac⟩ := mem_filter.mp ha
    obtain ⟨ha0, haB⟩ := mem_Ioc.mp ham
    have halt : a < b := by
      refine lt_of_le_of_ne haB ?_
      intro he
      have h : b = 1 := by simpa [he] using hac
      omega
    have hmid : 2 * a ≠ b := by
      intro h
      have hd : a ∣ b := ⟨2, by omega⟩
      have hg : a.gcd b = a := Nat.gcd_eq_left_iff_dvd.mpr hd
      have h1 : a.gcd b = 1 := hac
      omega
    have hback : b - (b - a) = a := Nat.sub_sub_self haB
    have hcop : (b - a).Coprime b := by
      have hs := Nat.coprime_sub_self_right (Nat.sub_le b a)
      rw [hback] at hs
      exact hs.mp ((Nat.coprime_sub_self_left haB).mpr hac.symm)
    exact ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, Nat.sub_le _ _⟩, hcop⟩, by omega, hback⟩
  have hLU : L.card = U.card := by
    refine card_nbij' (fun a => b - a) (fun a => b - a) ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨hR, hLe⟩ := mem_filter.mp ha
      have hf := hflip a hR
      exact mem_filter.mpr ⟨hf.1, hf.2.1.mp hLe⟩
    · intro a ha
      obtain ⟨hR, hGt⟩ := mem_filter.mp ha
      have hf := hflip a hR
      exact mem_filter.mpr ⟨hf.1, by by_contra h; exact hGt (hf.2.1.mpr h)⟩
    · intro a ha
      exact (hflip a (mem_filter.mp ha).1).2.2
    · intro a ha
      exact (hflip a (mem_filter.mp ha).1).2.2
  have hcount : L.card + U.card = R.card := card_filter_add_card_filter_not (fun a => 2 * a ≤ b)
  rw [← hLU, hL] at hcount
  simpa only [two_mul, totient_eq_card_positive_coprime (by omega : 0 < b)] using hcount

private theorem half_slope_iff {a b : ℕ} : (a : ℝ) ≤ (1 / 2 : ℝ) * b ↔ 2 * a ≤ b := by
  constructor
  · intro h
    have h' : (2 : ℝ) * a ≤ b := by linarith
    exact_mod_cast h'
  · intro h
    have h' : (2 : ℝ) * a ≤ b := by exact_mod_cast h
    linarith

private theorem fareyPrefixCount_half_columns (N : ℕ) :
    fareyPrefixCount N (1 / 2) = ∑ b ∈ Ioc 0 N, (fareyHalfColumn b).card := by
  rw [fareyPrefixCount_eq_wedge (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  let C := (fareyWedge N (1 / 2)).filter (fun p => p.1.Coprime p.2)
  have hm : (C : Set (ℕ × ℕ)).MapsTo Prod.snd (Ioc 0 N : Finset ℕ) := fun _ hp =>
    mem_Ioc.mpr (mem_fareyWedge.mp (mem_filter.mp hp).1).2.1
  change C.card = _
  rw [card_eq_sum_card_fiberwise hm]
  refine sum_congr rfl fun b hb => ?_
  have hfiber : C.filter (fun p => p.2 = b) = fareyHalfColumn b ×ˢ ({b} : Finset ℕ) := by
    ext p
    rcases p with ⟨a, c⟩
    simp only [C, fareyHalfColumn, mem_filter, mem_fareyWedge, mem_product, mem_Ioc, mem_singleton, half_slope_iff]
    constructor
    · rintro ⟨⟨⟨ha, _, hle⟩, hcop⟩, he⟩
      subst c
      exact ⟨⟨⟨ha.1, by omega⟩, hcop, hle⟩, rfl⟩
    · rintro ⟨⟨ha, hcop, hle⟩, he⟩
      subst c
      exact ⟨⟨⟨⟨ha.1, ha.2.trans (mem_Ioc.mp hb).2⟩, mem_Ioc.mp hb, hle⟩, hcop⟩, rfl⟩
  rw [hfiber, card_product, card_singleton, mul_one]

/-- The endpoint contributions at one and two cancel, and every larger denominator is paired.
Math Workspace anchor: h-34f2ce3d94fa731e -/
theorem fareyPrefixCount_half {N : ℕ} (hN : 2 ≤ N) :
    2 * fareyPrefixCount N (1 / 2) = totientPrefix N := by
  let S := Ioc (0 : ℕ) N
  let f (b : ℕ) := (2 : ℤ) * ((fareyHalfColumn b).card : ℤ) - (b.totient : ℤ)
  have h1 : 1 ∈ S := mem_Ioc.mpr ⟨by decide, by omega⟩
  have h2 : 2 ∈ S.erase 1 := mem_erase.mpr ⟨by decide, mem_Ioc.mpr ⟨by decide, hN⟩⟩
  have htail : ∑ b ∈ (S.erase 1).erase 2, f b = 0 := by
    refine sum_eq_zero fun b hb => ?_
    obtain ⟨hn2, hb⟩ := mem_erase.mp hb
    obtain ⟨hn1, hb⟩ := mem_erase.mp hb
    have hb0 : 0 < b := (mem_Ioc.mp hb).1
    have hc : (2 : ℤ) * ((fareyHalfColumn b).card : ℤ) = (b.totient : ℤ) := by
      exact_mod_cast fareyHalfColumn_card (by omega : 3 ≤ b)
    exact sub_eq_zero.mpr hc
  have hsmall : f 2 + f 1 = 0 := by
    norm_num [f, fareyHalfColumn_one, fareyHalfColumn_two, Nat.totient_one, show Nat.totient 2 = 1 by decide]
  have hs : ∑ b ∈ S, f b = 0 := by
    calc
      _ = (∑ b ∈ S.erase 1, f b) + f 1 := (sum_erase_add _ _ h1).symm
      _ = ((∑ b ∈ (S.erase 1).erase 2, f b) + f 2) + f 1 := by rw [sum_erase_add _ _ h2]
      _ = 0 := by rw [htail, zero_add, hsmall]
  rw [fareyPrefixCount_half_columns, totientPrefix]
  dsimp only [f, S] at hs
  rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum, sub_eq_zero] at hs
  exact_mod_cast hs

/-- The uniform distribution estimate at one half gives the same leading term as half the totient prefix.
Math Workspace anchor: h-34f2ce3d94fa731e -/
theorem fareyPrefixCount_half_main_term {N : ℕ} (hN : 2 ≤ N) :
    (fareyPrefixCount N (1 / 2) : ℝ) = (totientPrefix N : ℝ) / 2 ∧
      |(fareyPrefixCount N (1 / 2) : ℝ) - (3 / (2 * Real.pi ^ 2)) * (N : ℝ) ^ 2| ≤
        7 * (N : ℝ) * Real.log (2 * (N : ℝ)) := by
  have hc : 2 * (fareyPrefixCount N (1 / 2) : ℝ) = (totientPrefix N : ℝ) := by
    exact_mod_cast fareyPrefixCount_half hN
  refine ⟨by linarith, ?_⟩
  have he : (3 * (1 / 2 : ℝ) / Real.pi ^ 2) = 3 / (2 * Real.pi ^ 2) := by ring
  simpa only [he] using fareyPrefixCount_error (by omega : 0 < N)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)

end MathLibrary.ClassicalNumberTheory
