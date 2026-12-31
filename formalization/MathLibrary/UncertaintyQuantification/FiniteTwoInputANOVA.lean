import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.UncertaintyQuantification

open scoped BigOperators

noncomputable section

/-- The mass function on the positive-probability support of a finite input. -/
structure FiniteInputLaw (ι : Type*) [Fintype ι] where
  mass : ι → ℝ
  positive : ∀ i, 0 < mass i
  total : ∑ i, mass i = 1

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace FiniteInputLaw

/-- The expectation of a response under a finite input law. -/
def mean (p : FiniteInputLaw ι) (f : ι → ℝ) : ℝ := ∑ i, p.mass i * f i

/-- The expectation of the squared deviation from the mean. -/
def variance (p : FiniteInputLaw ι) (f : ι → ℝ) : ℝ :=
  p.mean fun i => (f i - p.mean f) ^ 2

@[simp] theorem mean_const (p : FiniteInputLaw ι) (c : ℝ) :
    p.mean (fun _ => c) = c := by
  rw [mean, ← Finset.sum_mul, p.total, one_mul]

theorem mean_add (p : FiniteInputLaw ι) (f g : ι → ℝ) :
    p.mean (fun i => f i + g i) = p.mean f + p.mean g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

theorem mean_sub (p : FiniteInputLaw ι) (f g : ι → ℝ) :
    p.mean (fun i => f i - g i) = p.mean f - p.mean g := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib]

theorem mean_const_mul (p : FiniteInputLaw ι) (c : ℝ) (f : ι → ℝ) :
    p.mean (fun i => c * f i) = c * p.mean f := by
  simp only [mean, Finset.mul_sum, mul_left_comm c]

theorem mean_nonneg (p : FiniteInputLaw ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ p.mean f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (p.positive i).le (hf i)

theorem mean_eq_zero_iff_of_nonneg (p : FiniteInputLaw ι) {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) : p.mean f = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro h i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => mul_nonneg (p.positive x).le (hf x))).mp h i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hi).resolve_left (p.positive i).ne'
  · intro h
    simp [mean, h]

end FiniteInputLaw

variable (p : FiniteInputLaw ι) (q : FiniteInputLaw κ)

/-- Expectation under independence, with joint mass `p.mass x * q.mass z`. -/
def productMean (f : ι → κ → ℝ) : ℝ := p.mean fun x => q.mean (f x)

theorem productMean_eq_sum (f : ι → κ → ℝ) :
    productMean p q f = ∑ x, ∑ z, (p.mass x * q.mass z) * f x z := by
  simp only [productMean, FiniteInputLaw.mean, Finset.mul_sum, mul_assoc]

/-- The total variance of the response in the joint product law. -/
def productVariance (f : ι → κ → ℝ) : ℝ :=
  productMean p q fun x z => (f x z - productMean p q f) ^ 2

/-- The conditional mean given the first input, centered at the joint mean. -/
def mainEffectX (f : ι → κ → ℝ) (x : ι) : ℝ :=
  q.mean (f x) - productMean p q f

/-- The conditional mean given the second input, centered at the joint mean. -/
def mainEffectZ (f : ι → κ → ℝ) (z : κ) : ℝ :=
  (p.mean fun x => f x z) - productMean p q f

/-- Subtracting the joint mean and the two main effects leaves the interaction. -/
def interaction (f : ι → κ → ℝ) (x : ι) (z : κ) : ℝ :=
  f x z - productMean p q f - mainEffectX p q f x - mainEffectZ p q f z

theorem productMean_swap (f : ι → κ → ℝ) :
    (q.mean fun z => p.mean (fun x => f x z)) = productMean p q f := by
  change productMean q p (fun z x => f x z) = productMean p q f
  simp only [productMean_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_comm (q.mass z) (p.mass x)]

theorem productMean_add (f g : ι → κ → ℝ) :
    productMean p q (fun x z => f x z + g x z) =
      productMean p q f + productMean p q g := by
  simp only [productMean, FiniteInputLaw.mean_add]

theorem productMean_const_mul (c : ℝ) (f : ι → κ → ℝ) :
    productMean p q (fun x z => c * f x z) = c * productMean p q f := by
  simp only [productMean, FiniteInputLaw.mean_const_mul]

theorem productMean_first (f : ι → ℝ) :
    productMean p q (fun x _ => f x) = p.mean f := by
  simp [productMean]

theorem productMean_second (f : κ → ℝ) :
    productMean p q (fun _ z => f z) = q.mean f := by
  simp [productMean]

/-- Math Workspace anchor: h-00ee120246d4526c

Proposition 1.2. The three effects are centered and pairwise orthogonal.
The interaction also averages to zero in each row and each column. -/
theorem finite_anova_centered_orthogonal (f : ι → κ → ℝ) :
    let A := mainEffectX p q f
    let B := mainEffectZ p q f
    let R := interaction p q f
    p.mean A = 0 ∧ q.mean B = 0 ∧ productMean p q R = 0 ∧
      (∀ x, q.mean (R x) = 0) ∧ (∀ z, (p.mean fun x => R x z) = 0) ∧
      productMean p q (fun x z => A x * B z) = 0 ∧
      productMean p q (fun x z => A x * R x z) = 0 ∧
      productMean p q (fun x z => B z * R x z) = 0 := by
  let A := mainEffectX p q f
  let B := mainEffectZ p q f
  let R := interaction p q f
  have hA : p.mean A = 0 := by
    change (p.mean fun x => q.mean (f x) - productMean p q f) = 0
    rw [FiniteInputLaw.mean_sub, FiniteInputLaw.mean_const]
    exact sub_self (productMean p q f)
  have hB : q.mean B = 0 := by
    change (q.mean fun z => (p.mean fun x => f x z) - productMean p q f) = 0
    simp only [FiniteInputLaw.mean_sub, FiniteInputLaw.mean_const,
      productMean_swap, sub_self]
  have hRow (x : ι) : q.mean (R x) = 0 := by
    change (q.mean fun z => f x z - productMean p q f - A x - B z) = 0
    simp only [FiniteInputLaw.mean_sub, FiniteInputLaw.mean_const, hB, sub_zero]
    exact sub_self (A x)
  have hCol (z : κ) : (p.mean fun x => R x z) = 0 := by
    change (p.mean fun x => f x z - productMean p q f - A x - B z) = 0
    simp only [FiniteInputLaw.mean_sub, FiniteInputLaw.mean_const, hA, sub_zero]
    exact sub_self (B z)
  refine ⟨hA, hB, ?_, hRow, hCol, ?_, ?_, ?_⟩
  · change (p.mean fun x => q.mean (R x)) = 0
    simp only [hRow, FiniteInputLaw.mean_const]
  · change productMean p q (fun x z => A x * B z) = 0
    simp only [productMean, FiniteInputLaw.mean_const_mul, hB, mul_zero,
      FiniteInputLaw.mean_const]
  · change productMean p q (fun x z => A x * R x z) = 0
    simp only [productMean, FiniteInputLaw.mean_const_mul, hRow, mul_zero,
      FiniteInputLaw.mean_const]
  · change productMean p q (fun x z => B z * R x z) = 0
    rw [← productMean_swap]
    simp only [FiniteInputLaw.mean_const_mul, hCol, mul_zero, FiniteInputLaw.mean_const]

/-- Math Workspace anchor: h-0476e1cb5ec8fa22

Proposition 1.3. The variances add, and zero total variance characterizes a constant
response on the full positive-mass product support. -/
theorem finite_anova_variance (f : ι → κ → ℝ) :
    let A := mainEffectX p q f
    let B := mainEffectZ p q f
    let R := interaction p q f
    let V := productVariance p q f
    V = p.variance A + q.variance B + productVariance p q R ∧
      (V = 0 ↔ ∃ c : ℝ, ∀ x z, f x z = c) ∧
      (V = 0 → p.variance A = 0 ∧ q.variance B = 0 ∧ productVariance p q R = 0) := by
  let A := mainEffectX p q f
  let B := mainEffectZ p q f
  let R := interaction p q f
  obtain ⟨hA, hB, hR, _, _, hAB, hAR, hBR⟩ := finite_anova_centered_orthogonal p q f
  change p.mean A = 0 at hA
  change q.mean B = 0 at hB
  change productMean p q R = 0 at hR
  change productMean p q (fun x z => A x * B z) = 0 at hAB
  change productMean p q (fun x z => A x * R x z) = 0 at hAR
  change productMean p q (fun x z => B z * R x z) = 0 at hBR
  have hSplit : productVariance p q f =
      p.variance A + q.variance B + productVariance p q R := by
    calc
      productVariance p q f = productMean p q (fun x z =>
          A x ^ 2 + B z ^ 2 + R x z ^ 2 +
            (2 * (A x * B z) + 2 * (A x * R x z) + 2 * (B z * R x z))) := by
        unfold productVariance
        apply congrArg (productMean p q)
        funext x z
        have hCenter : f x z - productMean p q f = A x + B z + R x z := by
          change f x z - productMean p q f =
            A x + B z + (f x z - productMean p q f - A x - B z)
          ring
        rw [hCenter]
        ring
      _ = p.variance A + q.variance B + productVariance p q R := by
        simp only [productMean_add, productMean_const_mul, productMean_first,
          productMean_second, hAB, hAR, hBR, mul_zero, add_zero, FiniteInputLaw.variance,
          productVariance, hA, hB, hR, sub_zero]
  refine ⟨hSplit, ?_, ?_⟩
  · change productVariance p q f = 0 ↔ ∃ c : ℝ, ∀ x z, f x z = c
    constructor
    · intro h
      refine ⟨productMean p q f, fun x z => ?_⟩
      have rowZero : (q.mean fun z => (f x z - productMean p q f) ^ 2) = 0 :=
        (p.mean_eq_zero_iff_of_nonneg (fun x => q.mean_nonneg (fun z => sq_nonneg
          (f x z - productMean p q f)))).mp h x
      have cellZero : (f x z - productMean p q f) ^ 2 = 0 :=
        (q.mean_eq_zero_iff_of_nonneg (fun z => sq_nonneg (f x z - productMean p q f))).mp
          rowZero z
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp cellZero)
    · rintro ⟨c, hc⟩
      have hConst : f = fun _ _ => c := funext fun x => funext (hc x)
      rw [hConst]
      simp [productVariance, productMean]
  · intro hZero
    have hX : 0 ≤ p.variance A := p.mean_nonneg fun x => sq_nonneg _
    have hZ : 0 ≤ q.variance B := q.mean_nonneg fun z => sq_nonneg _
    have hInteraction : 0 ≤ productVariance p q R :=
      p.mean_nonneg fun x => q.mean_nonneg fun z => sq_nonneg _
    have hTotal := hSplit.symm.trans hZero
    obtain ⟨hMain, hInteractionZero⟩ :=
      (add_eq_zero_iff_of_nonneg (add_nonneg hX hZ) hInteraction).mp hTotal
    obtain ⟨hXZero, hZZero⟩ := (add_eq_zero_iff_of_nonneg hX hZ).mp hMain
    exact ⟨hXZero, hZZero, hInteractionZero⟩

/-- A Bernoulli law on the two-point positive support, ordered as 0 and 1. -/
def binaryLaw (r : ℝ) (h0 : 0 < r) (h1 : r < 1) : FiniteInputLaw (Fin 2) where
  mass i := if i = 0 then 1 - r else r
  positive i := by
    split
    · exact sub_pos.mpr h1
    · exact h0
  total := by simp [Fin.sum_univ_two]

/-- Math Workspace anchor: h-019c9a08b7f009f2

Exercise 1.1. The numerical values use the actual independent input laws and response. -/
theorem unequal_bernoulli_anova :
    let p := binaryLaw (1 / 4) (by norm_num) (by norm_num)
    let q := binaryLaw (1 / 3) (by norm_num) (by norm_num)
    let value := fun i : Fin 2 => (i.val : ℝ)
    let f := fun x z => 1 + 4 * value x * value z
    let A := mainEffectX p q f
    let B := mainEffectZ p q f
    let R := interaction p q f
    let V := productVariance p q f
    let VX := p.variance A
    let VZ := q.variance B
    let VR := productVariance p q R
    productMean p q f = 4 / 3 ∧
      (∀ x, q.mean (f x) = 1 + (4 / 3) * value x) ∧
      (∀ z, (p.mean fun x => f x z) = 1 + value z) ∧
      (∀ x, A x = (4 / 3) * (value x - 1 / 4)) ∧
      (∀ z, B z = value z - 1 / 3) ∧
      (∀ x z, R x z = 4 * (value x - 1 / 4) * (value z - 1 / 3)) ∧
      (p.variance value, q.variance value) = (3 / 16, 2 / 9) ∧
      (V, VX, VZ, VR) = (11 / 9, 1 / 3, 2 / 9, 2 / 3) ∧
      (VX / V, VZ / V, VR / V) = (3 / 11, 2 / 11, 6 / 11) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try intro x
    try intro z
    (try fin_cases x) <;> (try fin_cases z) <;>
      norm_num [productMean, productVariance, FiniteInputLaw.mean, FiniteInputLaw.variance,
        mainEffectX, mainEffectZ, interaction, binaryLaw, Fin.sum_univ_two]

end

end MathLibrary.UncertaintyQuantification
