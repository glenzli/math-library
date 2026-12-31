import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.KineticTheoryOfGases.TwoStateDiffusion

noncomputable section

/-- Generator acting on the two values of a real state function. -/
def generator (a b : ℝ) (f : ℝ × ℝ) : ℝ × ℝ :=
  (a * (f.2 - f.1), b * (f.1 - f.2))

/-- Weighted inner product of two real state functions. -/
def weightedInner (p f g : ℝ × ℝ) : ℝ := p.1 * f.1 * g.1 + p.2 * f.2 * g.2

/-- The two stationary weights, in state order. -/
def stationaryWeights (a b : ℝ) : ℝ × ℝ := (b / (a + b), a / (a + b))

/-- The zero-mean cell solution for the velocities `(a, -b)`. -/
def cellSolution (a b : ℝ) : ℝ × ℝ := (a / (a + b), -b / (a + b))

/-- Math Workspace anchor: h-087fc0c252a09609
The weights in Exercise 8.1 are the unique probability weights that annihilate the generator. -/
theorem stationary_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ × ℝ) :
    (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1 ∧
      ∀ f : ℝ × ℝ, weightedInner p (1, 1) (generator a b f) = 0) ↔ p = stationaryWeights a b := by
  have hs : 0 < a + b := add_pos ha hb
  constructor
  · rintro ⟨_, _, hsum, h⟩
    have hbalance : p.1 * a = p.2 * b := by
      have hg := h (1, 0)
      norm_num [weightedInner, generator] at hg
      linear_combination -hg
    apply Prod.ext
    · change p.1 = b / (a + b)
      apply (eq_div_iff hs.ne').mpr
      linear_combination hbalance + b * hsum
    · change p.2 = a / (a + b)
      apply (eq_div_iff hs.ne').mpr
      linear_combination -hbalance + a * hsum
  · rintro rfl
    refine ⟨div_nonneg hb.le hs.le, div_nonneg ha.le hs.le, ?_, ?_⟩
    · change b / (a + b) + a / (a + b) = 1
      field_simp [hs.ne']
      ring
    · intro f
      simp only [weightedInner, stationaryWeights, generator, mul_one]
      field_simp [hs.ne']
      ring

/-- Math Workspace anchor: h-087fc0c252a09609
The generator has a constant zero mode and exactly one nonzero eigenvalue. -/
theorem generator_eigenvalue_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (rate : ℝ) :
    (∃ f : ℝ × ℝ, f ≠ (0, 0) ∧ generator a b f = (rate * f.1, rate * f.2)) ↔
      rate = 0 ∨ (rate = -(a + b) ∧ rate ≠ 0) := by
  constructor
  · rintro ⟨f, hf, he⟩
    have h₁ : a * (f.2 - f.1) = rate * f.1 := congrArg Prod.fst he
    have h₂ : b * (f.1 - f.2) = rate * f.2 := congrArg Prod.snd he
    have hz : (rate + (a + b)) * (f.1 - f.2) = 0 := by linear_combination h₂ - h₁
    rcases mul_eq_zero.mp hz with h | h
    · have heq := eq_neg_of_add_eq_zero_left h
      exact Or.inr ⟨heq, by rw [heq]; exact neg_ne_zero.mpr (add_pos ha hb).ne'⟩
    · have hsame := sub_eq_zero.mp h
      have hnonzero : f.1 ≠ 0 := fun h0 => hf (Prod.ext h0 (hsame.symm.trans h0))
      have hmul : rate * f.1 = 0 := by simpa only [← hsame, sub_self, mul_zero] using h₁.symm
      exact Or.inl ((mul_eq_zero.mp hmul).resolve_right hnonzero)
  · rintro (rfl | ⟨rfl, _⟩)
    · refine ⟨(1, 1), ?_, by simp [generator]⟩
      intro h
      exact one_ne_zero (congrArg Prod.fst h)
    · refine ⟨(a, -b), ?_, ?_⟩
      · intro h
        exact ha.ne' (congrArg Prod.fst h)
      · apply Prod.ext <;> (simp only [generator]; ring)

/-- Math Workspace anchor: h-087fc0c252a09609
The displayed cell solution uniquely solves the centered equation with velocities `(a, -b)`. -/
theorem cell_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℝ × ℝ) :
    (weightedInner (stationaryWeights a b) (1, 1) w = 0 ∧ generator a b w = (-a, b)) ↔
      w = cellSolution a b := by
  have hs : 0 < a + b := add_pos ha hb
  constructor
  · rintro ⟨hm, hg⟩
    have hbal : b * w.1 + a * w.2 = 0 := by
      simp only [weightedInner, stationaryWeights, mul_one] at hm
      field_simp [hs.ne'] at hm
      linear_combination hm
    have hdiff : w.2 - w.1 = -1 := by
      apply (mul_right_inj' ha.ne').mp
      have h₁ : a * (w.2 - w.1) = -a := congrArg Prod.fst hg
      simpa only [mul_neg, mul_one] using h₁
    apply Prod.ext
    · change w.1 = a / (a + b)
      apply (eq_div_iff hs.ne').mpr
      linear_combination hbal - a * hdiff
    · change w.2 = -b / (a + b)
      apply (eq_div_iff hs.ne').mpr
      linear_combination hbal + b * hdiff
  · rintro rfl
    constructor
    · simp only [weightedInner, stationaryWeights, cellSolution, mul_one]
      field_simp [hs.ne']
      ring
    · apply Prod.ext
      · simp only [generator, cellSolution]
        field_simp [hs.ne']
        ring
      · simp only [generator, cellSolution]
        field_simp [hs.ne']
        ring

/-- Math Workspace anchor: h-087fc0c252a09609
The velocity is a centered eigenfunction with variance `a * b` and diffusion coefficient
`a * b / (a + b)`. -/
theorem velocity_moments {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    weightedInner (stationaryWeights a b) (1, 1) (a, -b) = 0 ∧
    generator a b (a, -b) = (-(a + b) * a, -(a + b) * (-b)) ∧
    weightedInner (stationaryWeights a b) (a, -b) (a, -b) = a * b ∧
    weightedInner (stationaryWeights a b) (a, -b) (cellSolution a b) = a * b / (a + b) := by
  have hs : 0 < a + b := add_pos ha hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [weightedInner, stationaryWeights, mul_one]
    field_simp [hs.ne']
    ring
  · apply Prod.ext <;> (simp only [generator]; ring)
  · simp only [weightedInner, stationaryWeights]
    field_simp [hs.ne']
  · simp only [weightedInner, stationaryWeights, cellSolution]
    field_simp [hs.ne']

end

end MathLibrary.KineticTheoryOfGases.TwoStateDiffusion
