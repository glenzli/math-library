import MathLibrary.ClassicalNumberTheory.ContinuedFractionError
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Second-kind best approximation from adjacent convergents. -/

namespace MathLibrary.ClassicalNumberTheory

open GenContFract

private theorem integer_basis (a b c d p q : ℤ)
    (hd : a*d-b*c = 1 ∨ a*d-b*c = -1) :
    ∃ A B : ℤ, p = A*a+B*b ∧ q = A*c+B*d := by
  rcases hd with hd | hd
  · refine ⟨p*d-b*q, a*q-p*c, ?_, ?_⟩
    · linear_combination -p*hd
    · linear_combination -q*hd
  · refine ⟨b*q-p*d, p*c-a*q, ?_, ?_⟩
    · linear_combination p*hd
    · linear_combination q*hd

private theorem signed_basis_bound (A B c d : ℤ) (E F : ℝ)
    (hc : 0 < c) (hd : 0 < d) (hq : 0 < A*c+B*d)
    (hq' : A*c+B*d < d) (hE : 0 < E) (hF : F < 0) :
    |E| ≤ |(A : ℝ)*E+(B : ℝ)*F| ∧
      (|(A : ℝ)*E+(B : ℝ)*F| = |E| → A = 1 ∧ B = 0) := by
  rcases lt_trichotomy B 0 with hB | hB | hB
  · have hA : 0 < A := by
      by_contra hn
      have ha : A ≤ 0 := le_of_not_gt hn
      have h1 := mul_nonpos_of_nonpos_of_nonneg ha hc.le
      have h2 := mul_neg_of_neg_of_pos hB hd
      omega
    have ha : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
    have hb : (B : ℝ) < 0 := by exact_mod_cast hB
    have h1 : E ≤ (A : ℝ)*E := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hE.le
    have h2 := mul_pos_of_neg_of_neg hb hF
    have hlt : E < (A : ℝ)*E+(B : ℝ)*F := by linarith
    rw [abs_of_pos hE, abs_of_pos (hE.trans hlt)]
    exact ⟨hlt.le, fun he => False.elim (ne_of_gt hlt he)⟩
  · subst B
    simp only [zero_mul, add_zero, Int.cast_zero, eq_self, and_true] at hq hq' ⊢
    have hA : 0 < A := by
      by_contra hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hc.le)) hq
    have ha : (1 : ℝ) ≤ A := by exact_mod_cast (show 1 ≤ A by omega)
    have ha' : (0 : ℝ) < A := by exact_mod_cast hA
    have hle : E ≤ (A : ℝ)*E := by simpa only [one_mul] using mul_le_mul_of_nonneg_right ha hE.le
    rw [abs_of_pos hE, abs_of_pos (mul_pos ha' hE)]
    refine ⟨hle, fun he => ?_⟩
    have hh : (A : ℝ) = 1 := by
      have hh' : ((A : ℝ)-1)*E = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh').resolve_right hE.ne')
    exact_mod_cast hh
  · have hA : A < 0 := by
      by_contra hn
      have ha : 0 ≤ A := le_of_not_gt hn
      have hb : 1 ≤ B := by omega
      have h1 := mul_nonneg ha hc.le
      have h2 := mul_le_mul_of_nonneg_right hb hd.le
      simp only [one_mul] at h2
      omega
    have ha : (A : ℝ) ≤ -1 := by exact_mod_cast (show A ≤ -1 by omega)
    have hb : (0 : ℝ) < B := by exact_mod_cast hB
    have h1 : (A : ℝ)*E ≤ -E := by simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right ha hE.le
    have h2 := mul_neg_of_pos_of_neg hb hF
    have hlt : (A : ℝ)*E+(B : ℝ)*F < -E := by linarith
    have hneg : (A : ℝ)*E+(B : ℝ)*F < 0 := by linarith
    rw [abs_of_pos hE, abs_of_neg hneg]
    constructor
    · linarith
    · intro he; linarith

/-- The integer-basis argument for second-kind best approximation; two integer
columns with determinant ±1 and strictly opposite errors suffice.
Math Workspace anchor: h-6856c6567772d20c -/
theorem adjacent_basis_best (x : ℝ) (a b c d p q : ℤ)
    (hc : 0 < c) (hd : 0 < d) (hq : 0 < q) (hq' : q < d)
    (hdet : a*d-b*c = 1 ∨ a*d-b*c = -1)
    (hopp : ((c : ℝ)*x-a)*((d : ℝ)*x-b) < 0) :
    |(c : ℝ)*x-a| ≤ |(q : ℝ)*x-p| ∧
      (|(q : ℝ)*x-p| = |(c : ℝ)*x-a| → p = a ∧ q = c) := by
  obtain ⟨A, B, hp, hqeq⟩ := integer_basis a b c d p q hdet
  let E : ℝ := (c : ℝ)*x-a
  let F : ℝ := (d : ℝ)*x-b
  have herr : (q : ℝ)*x-p = (A : ℝ)*E+(B : ℝ)*F := by
    rw [hp, hqeq]
    push_cast
    dsimp [E, F]
    ring
  change E*F < 0 at hopp
  have hq₀ : 0 < A*c+B*d := hqeq ▸ hq
  have hq₁ : A*c+B*d < d := hqeq ▸ hq'
  have hh : |E| ≤ |(A : ℝ)*E+(B : ℝ)*F| ∧
      (|(A : ℝ)*E+(B : ℝ)*F| = |E| → A = 1 ∧ B = 0) := by
    rcases mul_neg_iff.mp hopp with h | h
    · exact signed_basis_bound A B c d E F hc hd hq₀ hq₁ h.1 h.2
    · have h' := signed_basis_bound A B c d (-E) (-F) hc hd hq₀ hq₁
        (neg_pos.mpr h.1) (neg_lt_zero.mpr h.2)
      have he : (A : ℝ)*(-E)+(B : ℝ)*(-F) = -((A : ℝ)*E+(B : ℝ)*F) := by ring
      simpa only [he, abs_neg] using h'
  change |E| ≤ |(q : ℝ)*x-p| ∧ (|(q : ℝ)*x-p| = |E| → _)
  rw [herr]
  refine ⟨hh.1, fun he => ?_⟩
  obtain ⟨hA,hB⟩ := hh.2 he
  simp [hp, hqeq, hA, hB]

/-- Adjacent actual convergents have strictly opposite errors, from the signed
tail formula.
Math Workspace anchor: h-6856c6567772d20c -/
theorem cf_adjacent_errors_opposite {x : ℝ} (hx : Irrational x) (n : ℕ) :
    let g := GenContFract.of x
    (g.dens n*x-g.nums n)*(g.dens (n+1)*x-g.nums (n+1)) < 0 := by
  let g := GenContFract.of x
  have hd (k : ℕ) : 0 < g.dens k := lt_of_lt_of_le
    (by exact_mod_cast Nat.fib_pos.mpr k.succ_pos) (irrational_cf_fib_le_den hx k)
  let D (k : ℕ) := g.dens k * cfCompleteQuotient x (k+1) + (g.contsAux k).b
  have hD (k : ℕ) : 0 < D k := add_pos_of_pos_of_nonneg
    (mul_pos (hd k) (zero_lt_one.trans (cfCompleteQuotient_succ_gt_one hx k)))
    zero_le_of_contsAux_b
  have hs (k : ℕ) : g.dens k*x-g.nums k = (-1 : ℝ)^k / D k := by
    have h := cf_signed_convergent_error hx k
    change x - g.nums k / g.dens k = (-1 : ℝ)^k / (g.dens k * D k) at h
    calc
      _ = g.dens k * (x-g.nums k/g.dens k) := by field_simp [(hd k).ne']
      _ = _ := by rw [h]; field_simp [(hd k).ne', (hD k).ne']
  change (g.dens n*x-g.nums n)*(g.dens (n+1)*x-g.nums (n+1)) < 0
  rw [hs n, hs (n+1), pow_succ, ← mul_div_mul_comm]
  have hnum : (-1 : ℝ)^n * ((-1 : ℝ)^n * -1) = -1 := by
    rw [← mul_assoc, ← pow_add, show n+n = 2*n by omega, pow_mul]; norm_num
  rw [hnum]
  exact div_neg_of_neg_of_pos (by norm_num) (mul_pos (hD n) (hD (n+1)))

/-- The full second-kind theorem for the actual Mathlib continued fraction
of an irrational input, including uniqueness at equality.
Math Workspace anchor: h-6856c6567772d20c -/
theorem cf_second_kind_best {x : ℝ} (hx : Irrational x) (n : ℕ) (p q : ℤ)
    (hq : 0 < q) (hq' : (q : ℝ) < (GenContFract.of x).dens (n+1)) :
    let g := GenContFract.of x
    |g.dens n*x-g.nums n| ≤ |(q : ℝ)*x-p| ∧
    (|(q : ℝ)*x-p| = |g.dens n*x-g.nums n| →
        (p : ℝ) = g.nums n ∧ (q : ℝ) = g.dens n) := by
  let g := GenContFract.of x
  obtain ⟨a,c,ha,hc,_,hcpos,_⟩ := cf_convergent_in_lowest_terms hx n
  obtain ⟨b,d,hb,hd,_,hdpos,_⟩ := cf_convergent_in_lowest_terms hx (n+1)
  have hdet := cf_current_previous_determinant hx (n+1)
  dsimp only at hdet
  rw [← nth_cont_eq_succ_nth_contAux, ← num_eq_conts_a, ← den_eq_conts_b] at hdet
  rw [ha,hb,hc,hd] at hdet
  have hdet' : b*c-a*d = (-1 : ℤ)^(n+1+1) := by exact_mod_cast hdet
  have hdet'' : a*d-b*c = 1 ∨ a*d-b*c = -1 := by
    rcases neg_one_pow_eq_or ℤ (n+1+1) with h | h
    · right; linarith
    · left; linarith
  have herr := cf_adjacent_errors_opposite hx n
  dsimp only at herr
  rw [ha,hb,hc,hd] at herr
  have hq'' : q < d := by rw [hd] at hq'; exact_mod_cast hq'
  have h := adjacent_basis_best x a b c d p q hcpos hdpos hq hq'' hdet'' herr
  change |g.dens n*x-g.nums n| ≤ |(q : ℝ)*x-p| ∧ _
  rw [ha,hc]
  refine ⟨h.1, fun he => ?_⟩
  obtain ⟨hp,hq⟩ := h.2 he
  exact ⟨by exact_mod_cast hp, by exact_mod_cast hq⟩

/-- The actual numerator and denominator of each of the two adjacent
convergents used in the concrete exercise.
Math Workspace anchor: h-5f2bdce8bffbe390 -/
theorem sqrtTwo_continuants_two_three :
    let g := GenContFract.of (√(2 : ℝ))
    g.conts 2 = ⟨7,5⟩ ∧ g.conts 3 = ⟨17,12⟩ := by
  let g := GenContFract.of (√(2 : ℝ))
  obtain ⟨hh, hs⟩ := sqrtTwo_continuedFraction
  have c₀ : g.conts 0 = ⟨1,1⟩ := by rw [zeroth_cont_eq_h_one, hh]
  have c₁ : g.conts 1 = ⟨3,2⟩ := by rw [first_cont_eq (hs 0), hh]; norm_num
  have c₂ : g.conts 2 = ⟨7,5⟩ := by
    have h := conts_recurrence (n := 0) (hs 1) c₀ c₁
    norm_num at h
    exact h
  have c₃ : g.conts 3 = ⟨17,12⟩ := by
    have h := conts_recurrence (n := 1) (hs 2) c₁ c₂
    norm_num at h
    exact h
  exact ⟨c₂,c₃⟩

/-- The uniform minimum over the entire positive-denominator range below
twelve, achieved uniquely at the convergent seven fifths.
Math Workspace anchor: h-5f2bdce8bffbe390 -/
theorem sqrtTwo_best_below_twelve (p q : ℤ) (hq : 0 < q) (hq' : q < 12) :
    (5*√(2 : ℝ)-7) ≤ |(q : ℝ)*√2-p| ∧
    (|(q : ℝ)*√2-p| = 5*√2-7 ↔ p = 7 ∧ q = 5) := by
  have hlo : (7/5 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hE : 0 < 5*√(2 : ℝ)-7 := by linarith
  obtain ⟨c₂,c₃⟩ := sqrtTwo_continuants_two_three
  have hq₀ : (q : ℝ) < (GenContFract.of (√(2 : ℝ))).dens (2+1) := by
    rw [den_eq_conts_b, show 2+1 = (3 : ℕ) by decide, c₃]
    change (q : ℝ) < 12
    exact_mod_cast hq'
  have h := cf_second_kind_best irrational_sqrt_two 2 p q hq hq₀
  dsimp only at h
  rw [num_eq_conts_a, den_eq_conts_b, c₂] at h
  change |5*√(2 : ℝ)-7| ≤ |(q : ℝ)*√2-p| ∧
    (|(q : ℝ)*√2-p| = |5*√2-7| → (p : ℝ) = 7 ∧ (q : ℝ) = 5) at h
  rw [abs_of_pos hE] at h
  refine ⟨h.1, ⟨fun he => ?_, fun ⟨hp,hq⟩ => ?_⟩⟩
  · obtain ⟨hp,hq⟩ := h.2 he
    exact ⟨by exact_mod_cast hp, by exact_mod_cast hq⟩
  · rw [hp,hq]
    norm_num
    linarith [hE]

end MathLibrary.ClassicalNumberTheory
