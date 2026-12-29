import MathLibrary.GeometricMeasureTheory.FourCornerCantor.FourCornerCantorCode

/-! # The four-corner Cantor sum at a rational slope -/

noncomputable section

open Set
open scoped Pointwise

namespace MathLibrary.GeometricMeasureTheory

/-- The allowed integer digits for slope `p / q`. -/
def fourCornerRationalDigits (p q : ℕ) : Set ℕ := {0, p, q, p + q}

/-- The real set of all base-four series with digits in `{0,p,q,p+q}`.
The digits are integer coefficients and need not be less than four. -/
def fourCornerRationalDigitSet (p q : ℕ) : Set ℝ :=
  {x | ∃ d : ℕ → ℕ, (∀ j, d j ∈ fourCornerRationalDigits p q) ∧
    (∑' j, (d j : ℝ) * (1 / 4 : ℝ) ^ (j + 1)) = x}

private def weightedDigit (p q : ℕ) (a b : Bool) : ℕ :=
  (if a then q else 0) + (if b then p else 0)

private theorem weightedDigit_mem (p q : ℕ) (a b : Bool) :
    weightedDigit p q a b ∈ fourCornerRationalDigits p q := by
  cases a <;> cases b <;> simp [weightedDigit, fourCornerRationalDigits, Nat.add_comm]

private theorem exists_weightedDigit {p q d : ℕ} (hd : d ∈ fourCornerRationalDigits p q) :
    ∃ a b : Bool, weightedDigit p q a b = d := by
  simp only [fourCornerRationalDigits, mem_insert_iff, mem_singleton_iff] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨false, false, by simp [weightedDigit]⟩
  · exact ⟨false, true, by simp [weightedDigit]⟩
  · exact ⟨true, false, by simp [weightedDigit]⟩
  · exact ⟨true, true, by simp [weightedDigit, Nat.add_comm]⟩

private theorem summable_bounded_digits {f : ℕ → ℝ} {M : ℝ}
    (hNonneg : ∀ j, 0 ≤ f j) (hBound : ∀ j, f j ≤ M) :
    Summable (fun j => f j * (1 / 4 : ℝ) ^ (j + 1)) := by
  have hQuarter : Summable (fun j : ℕ => (1 / 4 : ℝ) ^ (j + 1)) := by
    simpa only [pow_succ] using
      (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ)) (by norm_num)).mul_right
        (1 / 4 : ℝ)
  exact Summable.of_nonneg_of_le
    (fun j => mul_nonneg (hNonneg j) (by positivity))
    (fun j => mul_le_mul_of_nonneg_right (hBound j) (by positivity)) (hQuarter.mul_left M)

/-- All sequences allowed in the real digit set have convergent series. -/
theorem four_corner_rational_digits_summable {p q : ℕ} {d : ℕ → ℕ}
    (hd : ∀ j, d j ∈ fourCornerRationalDigits p q) :
    Summable (fun j => (d j : ℝ) * (1 / 4 : ℝ) ^ (j + 1)) := by
  apply summable_bounded_digits (M := ((p + q : ℕ) : ℝ)) (fun _ => Nat.cast_nonneg _)
  intro j
  have hj : d j ≤ p + q := by
    have h := hd j
    simp only [fourCornerRationalDigits, mem_insert_iff, mem_singleton_iff] at h
    rcases h with h | h | h | h <;> omega
  exact_mod_cast hj

private def bookCode (a : ℕ → Bool) : ℝ :=
  ∑' j, (if a j then (3 : ℝ) else 0) * (1 / 4 : ℝ) ^ (j + 1)

private theorem weighted_code_eq (p q : ℕ) (a b : ℕ → Bool) :
    (q : ℝ) • bookCode a + (p : ℝ) • bookCode b =
      (3 : ℝ) • (∑' j, (weightedDigit p q (a j) (b j) : ℝ) * (1 / 4 : ℝ) ^ (j + 1)) := by
  have hBook (bits : ℕ → Bool) :
      Summable (fun j => (if bits j then (3 : ℝ) else 0) * (1 / 4 : ℝ) ^ (j + 1)) :=
    summable_bounded_digits (M := 3) (fun j => by cases bits j <;> norm_num)
      (fun j => by cases bits j <;> norm_num)
  have hDigits := four_corner_rational_digits_summable (p := p) (q := q)
    (d := fun j => weightedDigit p q (a j) (b j)) (fun j => weightedDigit_mem p q (a j) (b j))
  simp only [bookCode, smul_eq_mul]
  rw [← Summable.tsum_mul_left (q : ℝ) (hBook a),
    ← Summable.tsum_mul_left (p : ℝ) (hBook b), ← Summable.tsum_mul_left 3 hDigits,
    ← ((hBook a).mul_left (q : ℝ)).tsum_add ((hBook b).mul_left (p : ℝ))]
  apply tsum_congr
  intro j
  cases ha : a j <;> cases hb : b j <;> norm_num [ha, hb, weightedDigit]
  all_goals ring

/-- Formula (39.1): the actual weighted Cantor sum is three times the real
digit set, including when the allowed integer digits repeat. -/
theorem four_corner_cantor_rational_digit_sum (p q : ℕ) :
    (q : ℝ) • fourCornerCantorSet + (p : ℝ) • fourCornerCantorSet =
      (3 : ℝ) • fourCornerRationalDigitSet p q := by
  apply Subset.antisymm
  · rintro z ⟨x, ⟨u, ⟨a, rfl⟩, rfl⟩, y, ⟨v, ⟨b, rfl⟩, rfl⟩, rfl⟩
    let d (j : ℕ) := weightedDigit p q (a j) (b j)
    refine ⟨(∑' j, (d j : ℝ) * (1 / 4 : ℝ) ^ (j + 1)),
      ⟨d, fun j => weightedDigit_mem p q (a j) (b j), rfl⟩, ?_⟩
    exact (weighted_code_eq p q a b).symm
  · rintro z ⟨x, ⟨d, hd, rfl⟩, rfl⟩
    choose a b hab using fun j : ℕ => exists_weightedDigit (hd j)
    refine ⟨(q : ℝ) • bookCode a, ⟨bookCode a, ⟨a, rfl⟩, rfl⟩,
      (p : ℝ) • bookCode b, ⟨bookCode b, ⟨b, rfl⟩, rfl⟩, ?_⟩
    simpa only [hab] using weighted_code_eq p q a b

end MathLibrary.GeometricMeasureTheory
