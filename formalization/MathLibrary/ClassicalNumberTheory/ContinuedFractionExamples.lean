import Mathlib.Algebra.ContinuedFractions.Computation.Translations
import Mathlib.Algebra.ContinuedFractions.ContinuantsRecurrence
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Continued fractions of square root of two and seventeen twelfths -/

namespace MathLibrary.ClassicalNumberTheory

open GenContFract Real

noncomputable section

private theorem one_lt_sqrtTwo : (1 : ℝ) < √2 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

private theorem sqrtTwo_floor : ⌊√(2 : ℝ)⌋ = 1 := by
  apply Int.floor_eq_iff.mpr
  push_cast
  exact ⟨one_lt_sqrtTwo.le, (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)⟩

private theorem sqrtTwoTail_floor : ⌊√(2 : ℝ) + 1⌋ = 2 := by
  rw [Int.floor_add_one, sqrtTwo_floor]
  norm_num

/-- The first reciprocal step from square root of two gives a fixed complete quotient.
Math Workspace anchor: h-0fc927eaa0e81b5c -/
theorem sqrtTwo_completeQuotients :
    (Int.fract (√(2 : ℝ)))⁻¹ = √2 + 1 ∧ (Int.fract (√(2 : ℝ) + 1))⁻¹ = √2 + 1 := by
  have hstep : (Int.fract (√(2 : ℝ)))⁻¹ = √2 + 1 := by
    rw [Int.fract, sqrtTwo_floor, Int.cast_one]
    have hne : √(2 : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr one_lt_sqrtTwo.ne'
    field_simp [hne]
    linear_combination - Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  exact ⟨hstep, by simpa only [Int.fract_add_one] using hstep⟩

private theorem sqrtTwoTail_cf_get (n : ℕ) :
    (GenContFract.of (√(2 : ℝ) + 1)).s.get? n = some ⟨1, 2⟩ := by
  induction n with
  | zero =>
    change (GenContFract.of (√(2 : ℝ) + 1)).s.head = some ⟨1, 2⟩
    have hfr : Int.fract (√(2 : ℝ) + 1) ≠ 0 := by
      intro h
      have hn := sqrtTwo_completeQuotients.2
      rw [h, inv_zero] at hn
      have hpos := Real.sqrt_nonneg (2 : ℝ)
      linarith
    rw [of_s_head hfr, sqrtTwo_completeQuotients.2, sqrtTwoTail_floor]
    rfl
  | succ n ih =>
    rw [of_s_succ, sqrtTwo_completeQuotients.2, ih]

/-- Exercise 13.1. The continued fraction of square root of two is `[1; 2, 2, …]`.
Math Workspace anchor: h-0fc927eaa0e81b5c -/
theorem sqrtTwo_continuedFraction :
    (GenContFract.of (√(2 : ℝ))).h = 1 ∧
      ∀ n, (GenContFract.of (√(2 : ℝ))).s.get? n = some ⟨1, 2⟩ := by
  refine ⟨?_, ?_⟩
  · rw [of_h_eq_floor, sqrtTwo_floor, Int.cast_one]
  · intro n
    cases n with
    | zero =>
      change (GenContFract.of (√(2 : ℝ))).s.head = some ⟨1, 2⟩
      have hfr : Int.fract (√(2 : ℝ)) ≠ 0 := by
        rw [Int.fract, sqrtTwo_floor, Int.cast_one]
        exact sub_ne_zero.mpr one_lt_sqrtTwo.ne'
      rw [of_s_head hfr, sqrtTwo_completeQuotients.1, sqrtTwoTail_floor]
      rfl
    | succ n =>
      rw [of_s_succ, sqrtTwo_completeQuotients.1, sqrtTwoTail_cf_get]

private theorem prefixOneTwoTwo_continuants {K : Type*} [DivisionRing K]
    (g : GenContFract K) (hh : g.h = 1)
    (h₀ : g.s.get? 0 = some ⟨1, 2⟩) (h₁ : g.s.get? 1 = some ⟨1, 2⟩) :
    g.conts 0 = ⟨1, 1⟩ ∧ g.conts 1 = ⟨3, 2⟩ ∧ g.conts 2 = ⟨7, 5⟩ := by
  have c₀ : g.conts 0 = ⟨1, 1⟩ := by rw [zeroth_cont_eq_h_one, hh]
  have c₁ : g.conts 1 = ⟨3, 2⟩ := by
    rw [first_cont_eq h₀, hh]
    norm_num
  have c₂ : g.conts 2 = ⟨7, 5⟩ := by
    have hc := conts_recurrence (n := 0) h₁ c₀ c₁
    norm_num at hc
    exact hc
  exact ⟨c₀, c₁, c₂⟩

private theorem prefixOneTwoTwoTwo_continuants {K : Type*} [DivisionRing K]
    (g : GenContFract K) (hh : g.h = 1)
    (h₀ : g.s.get? 0 = some ⟨1, 2⟩) (h₁ : g.s.get? 1 = some ⟨1, 2⟩)
    (h₂ : g.s.get? 2 = some ⟨1, 2⟩) :
    g.conts 0 = ⟨1, 1⟩ ∧ g.conts 1 = ⟨3, 2⟩ ∧
      g.conts 2 = ⟨7, 5⟩ ∧ g.conts 3 = ⟨17, 12⟩ := by
  obtain ⟨c₀, c₁, c₂⟩ := prefixOneTwoTwo_continuants g hh h₀ h₁
  have c₃ : g.conts 3 = ⟨17, 12⟩ := by
    have hc := conts_recurrence (n := 1) h₂ c₁ c₂
    norm_num at hc
    exact hc
  exact ⟨c₀, c₁, c₂, c₃⟩

/-- The first four convergents of square root of two, starting with index zero.
Math Workspace anchor: h-0fc927eaa0e81b5c -/
theorem sqrtTwo_firstFour_convergents :
    (GenContFract.of (√(2 : ℝ))).convs 0 = 1 ∧
      (GenContFract.of (√(2 : ℝ))).convs 1 = 3 / 2 ∧
      (GenContFract.of (√(2 : ℝ))).convs 2 = 7 / 5 ∧
      (GenContFract.of (√(2 : ℝ))).convs 3 = 17 / 12 := by
  obtain ⟨hh, hs⟩ := sqrtTwo_continuedFraction
  obtain ⟨c₀, c₁, c₂, c₃⟩ := prefixOneTwoTwoTwo_continuants _ hh (hs 0) (hs 1) (hs 2)
  norm_num [GenContFract.convs, num_eq_conts_a, den_eq_conts_b, c₀, c₁, c₂, c₃]

/-- The first four convergents lie alternately below and above square root of two.
Math Workspace anchor: h-0fc927eaa0e81b5c -/
theorem sqrtTwo_firstFour_alternate :
    (GenContFract.of (√(2 : ℝ))).convs 0 < √2 ∧
      √2 < (GenContFract.of (√(2 : ℝ))).convs 1 ∧
      (GenContFract.of (√(2 : ℝ))).convs 2 < √2 ∧
      √2 < (GenContFract.of (√(2 : ℝ))).convs 3 := by
  obtain ⟨c₀, c₁, c₂, c₃⟩ := sqrtTwo_firstFour_convergents
  rw [c₀, c₁, c₂, c₃]
  exact ⟨(Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num),
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num),
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)⟩

/-- Exercise 13.2. The successive floor and reciprocal steps for seventeen twelfths.
Math Workspace anchor: h-a4821a9ea770c188 -/
theorem seventeenTwelfths_completeQuotients :
    ⌊(17 / 12 : ℚ)⌋ = 1 ∧ (Int.fract (17 / 12 : ℚ))⁻¹ = 12 / 5 ∧
      ⌊(12 / 5 : ℚ)⌋ = 2 ∧ (Int.fract (12 / 5 : ℚ))⁻¹ = 5 / 2 ∧
      ⌊(5 / 2 : ℚ)⌋ = 2 ∧ (Int.fract (5 / 2 : ℚ))⁻¹ = 2 ∧
      ⌊(2 : ℚ)⌋ = 2 ∧ Int.fract (2 : ℚ) = 0 := by norm_num [Int.fract]

/-- The canonical continued fraction of seventeen twelfths is `[1; 2, 2, 2]`.
Math Workspace anchor: h-a4821a9ea770c188 -/
theorem seventeenTwelfths_continuedFraction :
    (GenContFract.of (17 / 12 : ℚ)).h = 1 ∧
      (GenContFract.of (17 / 12 : ℚ)).s.get? 0 = some ⟨1, 2⟩ ∧
      (GenContFract.of (17 / 12 : ℚ)).s.get? 1 = some ⟨1, 2⟩ ∧
      (GenContFract.of (17 / 12 : ℚ)).s.get? 2 = some ⟨1, 2⟩ ∧
      (GenContFract.of (17 / 12 : ℚ)).s.get? 3 = none := by
  obtain ⟨hh, hq₁, hf₁, hq₂, hf₂, hq₃, hf₃, _⟩ := seventeenTwelfths_completeQuotients
  have hpart {v q : ℚ} (hv : (Int.fract v)⁻¹ = q) (hf : ⌊q⌋ = 2) (hq : q ≠ 0) :
      (GenContFract.of v).s.get? 0 = some ⟨1, 2⟩ := by
    change (GenContFract.of v).s.head = _
    have hfr : Int.fract v ≠ 0 := fun hz => hq (by simpa only [hz, inv_zero] using hv.symm)
    rw [of_s_head hfr, hv, hf]
    rfl
  refine ⟨?_, hpart hq₁ hf₁ (by norm_num), ?_, ?_, ?_⟩
  · rw [of_h_eq_floor, hh, Int.cast_one]
  · rw [of_s_succ (17 / 12 : ℚ) 0, hq₁]
    exact hpart hq₂ hf₂ (by norm_num)
  · rw [of_s_succ (17 / 12 : ℚ) 1, hq₁, of_s_succ (12 / 5 : ℚ) 0, hq₂]
    exact hpart hq₃ hf₃ (by norm_num)
  · rw [of_s_succ (17 / 12 : ℚ) 2, hq₁, of_s_succ (12 / 5 : ℚ) 1, hq₂,
      of_s_succ (5 / 2 : ℚ) 0, hq₃]
    have hcast : ((2 : ℤ) : ℚ) = 2 := by norm_num
    rw [← hcast, of_s_of_int, Stream'.Seq.get?_nil]

/-- The continuants of the canonical expansion through its final coefficient.
Math Workspace anchor: h-a4821a9ea770c188 -/
theorem seventeenTwelfths_continuants :
    (GenContFract.of (17 / 12 : ℚ)).conts 0 = ⟨1, 1⟩ ∧
      (GenContFract.of (17 / 12 : ℚ)).conts 1 = ⟨3, 2⟩ ∧
      (GenContFract.of (17 / 12 : ℚ)).conts 2 = ⟨7, 5⟩ ∧
      (GenContFract.of (17 / 12 : ℚ)).conts 3 = ⟨17, 12⟩ := by
  obtain ⟨hh, h₀, h₁, h₂, _⟩ := seventeenTwelfths_continuedFraction
  exact prefixOneTwoTwoTwo_continuants _ hh h₀ h₁ h₂

/-- The alternate finite expansion `[1; 2, 2, 1, 1]`.
Math Workspace anchor: h-a4821a9ea770c188 -/
def seventeenTwelfths_alternate : GenContFract ℚ :=
  ⟨1, Stream'.Seq.ofList [⟨1, 2⟩, ⟨1, 2⟩, ⟨1, 1⟩, ⟨1, 1⟩]⟩

/-- After their common convergent, the two final ones give ten sevenths and seventeen twelfths.
Math Workspace anchor: h-a4821a9ea770c188 -/
theorem seventeenTwelfths_alternate_continuants :
    seventeenTwelfths_alternate.conts 2 = ⟨7, 5⟩ ∧
      seventeenTwelfths_alternate.conts 3 = ⟨10, 7⟩ ∧
      seventeenTwelfths_alternate.conts 4 = ⟨17, 12⟩ := by
  let g := seventeenTwelfths_alternate
  have h₀ : g.s.get? 0 = some ⟨1, 2⟩ := rfl
  have h₁ : g.s.get? 1 = some ⟨1, 2⟩ := rfl
  have h₂ : g.s.get? 2 = some ⟨1, 1⟩ := rfl
  have h₃ : g.s.get? 3 = some ⟨1, 1⟩ := rfl
  obtain ⟨_, c₁, c₂⟩ := prefixOneTwoTwo_continuants g rfl h₀ h₁
  have c₃ : g.conts 3 = ⟨10, 7⟩ := by
    have hc := conts_recurrence (n := 1) h₂ c₁ c₂
    norm_num at hc
    exact hc
  have c₄ : g.conts 4 = ⟨17, 12⟩ := by
    have hc := conts_recurrence (n := 2) h₃ c₂ c₃
    norm_num at hc
    exact hc
  exact ⟨c₂, c₃, c₄⟩

/-- The canonical and alternate expansions have the same value.
Math Workspace anchor: h-a4821a9ea770c188 -/
theorem seventeenTwelfths_expansions_agree :
    (GenContFract.of (17 / 12 : ℚ)).convs 3 = (17 / 12 : ℚ) ∧
      seventeenTwelfths_alternate.convs 4 = (17 / 12 : ℚ) := by
  have h₁ := seventeenTwelfths_continuants.2.2.2
  have h₂ := seventeenTwelfths_alternate_continuants.2.2
  simp [GenContFract.convs, num_eq_conts_a, den_eq_conts_b, h₁, h₂]

end

end MathLibrary.ClassicalNumberTheory
