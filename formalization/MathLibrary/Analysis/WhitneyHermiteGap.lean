import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Cubic Hermite interpolation across one interval

The value and slope corrections use two cubic basis functions on the unit
interval. The derivative bound keeps the endpoint remainder divided by
the gap length, which allows the bound to be expressed by the two moduli.
-/

namespace MathLibrary.Analysis.Whitney

open Set Filter
open scoped ENNReal Topology

noncomputable section

def hermiteValueBasis (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3

def hermiteSlopeBasis (t : ℝ) : ℝ := t ^ 3 - t ^ 2

theorem hasDerivAt_hermite_value_basis (t : ℝ) :
    HasDerivAt hermiteValueBasis (6 * t * (1 - t)) t := by
  have ht := hasDerivAt_id t
  convert ((ht.pow 2).const_mul (3 : ℝ)).sub ((ht.pow 3).const_mul (2 : ℝ)) using 1
  simp only [id_eq]
  ring

theorem hasDerivAt_hermite_slope_basis (t : ℝ) :
    HasDerivAt hermiteSlopeBasis (3 * t ^ 2 - 2 * t) t := by
  have ht := hasDerivAt_id t
  convert (ht.pow 3).sub (ht.pow 2) using 1
  simp only [id_eq]
  ring

theorem hermite_basis_endpoint_data :
    hermiteValueBasis 0 = 0 ∧ hermiteValueBasis 1 = 1 ∧
      HasDerivAt hermiteValueBasis 0 0 ∧ HasDerivAt hermiteValueBasis 0 1 ∧
    hermiteSlopeBasis 0 = 0 ∧ hermiteSlopeBasis 1 = 0 ∧
      HasDerivAt hermiteSlopeBasis 0 0 ∧ HasDerivAt hermiteSlopeBasis 1 1 := by
  refine ⟨by norm_num [hermiteValueBasis], by norm_num [hermiteValueBasis], ?_, ?_,
    by norm_num [hermiteSlopeBasis], by norm_num [hermiteSlopeBasis], ?_, ?_⟩
  · simpa using hasDerivAt_hermite_value_basis 0
  · simpa using hasDerivAt_hermite_value_basis 1
  · simpa using hasDerivAt_hermite_slope_basis 0
  · convert hasDerivAt_hermite_slope_basis 1 using 1
    norm_num

def hermiteGapA (a b f₀ f₁ g₀ : ℝ) : ℝ := f₁ - f₀ - (b - a) * g₀

def hermiteGapB (g₀ g₁ : ℝ) : ℝ := g₁ - g₀

def hermiteGapCoordinate (a b x : ℝ) : ℝ := (x - a) / (b - a)

/-- The left tangent corrected by the missing value and slope at the right endpoint. -/
def hermiteGap (a b f₀ f₁ g₀ g₁ x : ℝ) : ℝ :=
  let t := hermiteGapCoordinate a b x
  f₀ + g₀ * (x - a) + hermiteGapA a b f₀ f₁ g₀ * hermiteValueBasis t +
    (b - a) * hermiteGapB g₀ g₁ * hermiteSlopeBasis t

def hermiteGapDerivative (a b f₀ f₁ g₀ g₁ x : ℝ) : ℝ :=
  let t := hermiteGapCoordinate a b x
  g₀ + (hermiteGapA a b f₀ f₁ g₀ / (b - a)) * (6 * t * (1 - t)) +
    hermiteGapB g₀ g₁ * (3 * t ^ 2 - 2 * t)

variable {a b f₀ f₁ g₀ g₁ x : ℝ}

theorem hasDerivAt_hermiteGap (hab : a < b) :
    HasDerivAt (hermiteGap a b f₀ f₁ g₀ g₁) (hermiteGapDerivative a b f₀ f₁ g₀ g₁ x) x := by
  let t := hermiteGapCoordinate a b x
  have ht : HasDerivAt (hermiteGapCoordinate a b) (1 / (b - a)) x :=
    ((hasDerivAt_id x).sub_const a).div_const (b - a)
  have hLine := (((hasDerivAt_id x).sub_const a).const_mul g₀).const_add f₀
  have hValue := ((hasDerivAt_hermite_value_basis t).comp x ht).const_mul (hermiteGapA a b f₀ f₁ g₀)
  have hSlope := ((hasDerivAt_hermite_slope_basis t).comp x ht).const_mul ((b - a) * hermiteGapB g₀ g₁)
  convert (hLine.add hValue).add hSlope using 1
  dsimp only [hermiteGapDerivative, t, id_eq]
  field_simp [(sub_pos.mpr hab).ne']

theorem hermiteGap_endpoint_data (hab : a < b) :
    hermiteGap a b f₀ f₁ g₀ g₁ a = f₀ ∧ hermiteGap a b f₀ f₁ g₀ g₁ b = f₁ ∧
      HasDerivAt (hermiteGap a b f₀ f₁ g₀ g₁) g₀ a ∧
      HasDerivAt (hermiteGap a b f₀ f₁ g₀ g₁) g₁ b := by
  have h₀ : hermiteGapCoordinate a b a = 0 := by simp [hermiteGapCoordinate]
  have h₁ : hermiteGapCoordinate a b b = 1 := by
    simp [hermiteGapCoordinate, (sub_pos.mpr hab).ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hermiteGap, h₀, hermiteValueBasis, hermiteSlopeBasis]
  · norm_num [hermiteGap, h₁, hermiteValueBasis, hermiteSlopeBasis, hermiteGapA]
    ring
  · simpa [hermiteGapDerivative, h₀] using
      (hasDerivAt_hermiteGap (x := a) (f₀ := f₀) (f₁ := f₁) (g₀ := g₀) (g₁ := g₁) hab)
  · convert (hasDerivAt_hermiteGap (x := b) (f₀ := f₀) (f₁ := f₁) (g₀ := g₀) (g₁ := g₁) hab) using 1
    norm_num [hermiteGapDerivative, h₁, hermiteGapB]

/-- The two actual derivatives have the bounds used in the gap estimate. -/
theorem hermite_basis_deriv_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ deriv hermiteValueBasis t ∧ deriv hermiteValueBasis t ≤ 3 / 2 ∧
      |deriv hermiteSlopeBasis t| ≤ 1 := by
  rw [(hasDerivAt_hermite_value_basis t).deriv, (hasDerivAt_hermite_slope_basis t).deriv]
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) ht.1) (sub_nonneg.mpr ht.2), ?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith [sq_nonneg (t - 1 / 2)]
  · nlinarith [sq_nonneg (t - 1 / 3)]
  · have h := mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 3 * t + 1 by linarith [ht.1])
    nlinarith

/-- On the closed gap the derivative error is bounded by the normalized
value defect with coefficient 3/2 and the slope defect with coefficient 1. -/
theorem hermiteGap_deriv_bound (hab : a < b) (hx : x ∈ Icc a b) :
    |deriv (hermiteGap a b f₀ f₁ g₀ g₁) x - g₀| ≤
      (3 / 2) * (|hermiteGapA a b f₀ f₁ g₀| / (b - a)) + |hermiteGapB g₀ g₁| := by
  have h := sub_pos.mpr hab
  let t := hermiteGapCoordinate a b x
  let A := hermiteGapA a b f₀ f₁ g₀
  let B := hermiteGapB g₀ g₁
  have ht : t ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hx.1) h.le, (div_le_iff₀ h).mpr ?_⟩
    rw [one_mul]
    exact sub_le_sub_right hx.2 a
  obtain ⟨hP₀, hP, hQ⟩ := hermite_basis_deriv_bounds ht
  rw [(hasDerivAt_hermite_value_basis t).deriv] at hP₀ hP
  rw [(hasDerivAt_hermite_slope_basis t).deriv] at hQ
  rw [(hasDerivAt_hermiteGap hab).deriv]
  change |g₀ + (A / (b - a)) * (6 * t * (1 - t)) + B * (3 * t ^ 2 - 2 * t) - g₀| ≤ _
  calc
    _ = |(A / (b - a)) * (6 * t * (1 - t)) + B * (3 * t ^ 2 - 2 * t)| := by congr 1; ring
    _ ≤ |(A / (b - a)) * (6 * t * (1 - t))| + |B * (3 * t ^ 2 - 2 * t)| := abs_add_le _ _
    _ = (|A| / (b - a)) * (6 * t * (1 - t)) + |B| * |3 * t ^ 2 - 2 * t| := by
      rw [abs_mul (A / (b - a)), abs_mul B, abs_div, abs_of_pos h, abs_of_nonneg hP₀]
    _ ≤ _ := by
      have hL := mul_le_mul_of_nonneg_left hP (div_nonneg (abs_nonneg A) h.le)
      have hR := mul_le_mul_of_nonneg_left hQ (abs_nonneg B)
      simpa only [mul_comm (|A| / (b - a)), mul_one] using add_le_add hL hR

/-- The sup of the normalized Whitney remainders over positive distances
at most the prescribed scale. The empty sup is zero. -/
def whitneyRemainderModulus (E : Set ℝ) (f g : ℝ → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  sSup {u | ∃ p ∈ E, ∃ q ∈ E, 0 < |q - p| ∧ |q - p| ≤ δ ∧
    u = ENNReal.ofReal (|f q - f p - g p * (q - p)| / |q - p|)}

/-- The sup of the slope changes over distances at most the prescribed scale. -/
def whitneySlopeModulus (E : Set ℝ) (g : ℝ → ℝ) (δ : ℝ) : ℝ≥0∞ :=
  sSup {u | ∃ p ∈ E, ∃ q ∈ E, |q - p| ≤ δ ∧ u = ENNReal.ofReal |g q - g p|}

private theorem hermiteGap_defects_le_moduli {E : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (ha : a ∈ E) (hb : b ∈ E) :
    ENNReal.ofReal (|hermiteGapA a b (f a) (f b) (g a)| / (b - a)) ≤
        whitneyRemainderModulus E f g (b - a) ∧
      ENNReal.ofReal |hermiteGapB (g a) (g b)| ≤ whitneySlopeModulus E g (b - a) := by
  have h := sub_pos.mpr hab
  refine ⟨le_sSup ?_, le_sSup ?_⟩
  · exact ⟨a, ha, b, hb, by rwa [abs_of_pos h], by simp [abs_of_pos h],
      by simp [hermiteGapA, mul_comm (b - a) (g a), abs_of_pos h]⟩
  · exact ⟨a, ha, b, hb, by simp [abs_of_pos h], rfl⟩

/-- The derivative estimate for the actual suprema, which may take the value infinity. -/
theorem hermiteGap_deriv_bound_moduli {E : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (ha : a ∈ E) (hb : b ∈ E) (hx : x ∈ Icc a b) :
    ENNReal.ofReal |deriv (hermiteGap a b (f a) (f b) (g a) (g b)) x - g a| ≤
      ENNReal.ofReal (3 / 2) * whitneyRemainderModulus E f g (b - a) + whitneySlopeModulus E g (b - a) := by
  obtain ⟨hA, hB⟩ := hermiteGap_defects_le_moduli (f := f) (g := g) hab ha hb
  have h := sub_pos.mpr hab
  refine (ENNReal.ofReal_le_ofReal (hermiteGap_deriv_bound hab hx)).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact add_le_add (mul_le_mul_right hA _) hB

/-- For finite moduli, the same estimate is an inequality of real numbers. -/
theorem hermiteGap_deriv_bound_moduli_real {E : Set ℝ} {f g : ℝ → ℝ}
    (hab : a < b) (ha : a ∈ E) (hb : b ∈ E) (hx : x ∈ Icc a b)
    (hω : whitneyRemainderModulus E f g (b - a) ≠ ∞)
    (hωg : whitneySlopeModulus E g (b - a) ≠ ∞) :
    |deriv (hermiteGap a b (f a) (f b) (g a) (g b)) x - g a| ≤
      (3 / 2) * (whitneyRemainderModulus E f g (b - a)).toReal +
        (whitneySlopeModulus E g (b - a)).toReal := by
  obtain ⟨hA, hB⟩ := hermiteGap_defects_le_moduli (f := f) (g := g) hab ha hb
  have hA' := ENNReal.toReal_mono hω hA
  have hB' := ENNReal.toReal_mono hωg hB
  rw [ENNReal.toReal_ofReal (div_nonneg (abs_nonneg _) (sub_nonneg.mpr hab.le))] at hA'
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hB'
  exact (hermiteGap_deriv_bound hab hx).trans
    (add_le_add (mul_le_mul_of_nonneg_left hA' (by norm_num)) hB')

/-- The cubic on the closed gap, extended by the two prescribed endpoint tangents. -/
def hermiteGapWithTangents (a b f₀ f₁ g₀ g₁ x : ℝ) : ℝ :=
  if x < a then f₀ + g₀ * (x - a)
  else if b < x then f₁ + g₁ * (x - b)
  else hermiteGap a b f₀ f₁ g₀ g₁ x

private theorem hasDerivAt_tangent (p y m t : ℝ) :
    HasDerivAt (fun q => y + m * (q - p)) m t := by
  simpa only [mul_one] using (((hasDerivAt_id t).sub_const p).const_mul m).const_add y

/-- Actual two-sided derivatives agree at the two joins to the tangent lines. -/
theorem hermiteGapWithTangents_endpoint_data (hab : a < b) :
    hermiteGapWithTangents a b f₀ f₁ g₀ g₁ a = f₀ ∧ hermiteGapWithTangents a b f₀ f₁ g₀ g₁ b = f₁ ∧
      HasDerivAt (hermiteGapWithTangents a b f₀ f₁ g₀ g₁) g₀ a ∧
      HasDerivAt (hermiteGapWithTangents a b f₀ f₁ g₀ g₁) g₁ b := by
  let F := hermiteGap a b f₀ f₁ g₀ g₁
  let H := hermiteGapWithTangents a b f₀ f₁ g₀ g₁
  have hData := hermiteGap_endpoint_data (f₀ := f₀) (f₁ := f₁) (g₀ := g₀) (g₁ := g₁) hab
  have hLeft : EqOn H (fun y => f₀ + g₀ * (y - a)) (Iic a) := by
    intro y hy
    change y ≤ a at hy
    rcases hy.lt_or_eq with hy | rfl
    · simp [H, hermiteGapWithTangents, hy]
    · simp [H, hermiteGapWithTangents, not_lt_of_ge hab.le, hData.1]
  have hRight : EqOn H (fun y => f₁ + g₁ * (y - b)) (Ici b) := by
    intro y hy
    change b ≤ y at hy
    rcases hy.lt_or_eq with hy | rfl
    · simp [H, hermiteGapWithTangents, not_lt_of_ge (hab.le.trans hy.le), hy]
    · simp [H, hermiteGapWithTangents, not_lt_of_ge hab.le, hData.2.1]
  have hMiddle : EqOn H F (Icc a b) := by
    intro y hy
    simp [H, F, hermiteGapWithTangents, not_lt_of_ge hy.1, not_lt_of_ge hy.2]
  refine ⟨hMiddle (left_mem_Icc.mpr hab.le) |>.trans hData.1,
    hMiddle (right_mem_Icc.mpr hab.le) |>.trans hData.2.1, ?_, ?_⟩
  · have hL : HasDerivWithinAt H g₀ (Iic a) a :=
      (hasDerivAt_tangent a f₀ g₀ a).hasDerivWithinAt.congr_of_mem hLeft self_mem_Iic
    have hM : HasDerivWithinAt H g₀ (Icc a b) a :=
      hData.2.2.1.hasDerivWithinAt.congr_of_mem hMiddle (left_mem_Icc.mpr hab.le)
    refine (hL.union hM).hasDerivAt (mem_of_superset (Iio_mem_nhds hab) ?_)
    intro y hy
    exact (le_or_gt y a).elim Or.inl (fun hy' => Or.inr ⟨hy'.le, hy.le⟩)
  · have hM : HasDerivWithinAt H g₁ (Icc a b) b :=
      hData.2.2.2.hasDerivWithinAt.congr_of_mem hMiddle (right_mem_Icc.mpr hab.le)
    have hR : HasDerivWithinAt H g₁ (Ici b) b :=
      (hasDerivAt_tangent b f₁ g₁ b).hasDerivWithinAt.congr_of_mem hRight self_mem_Ici
    refine (hM.union hR).hasDerivAt (mem_of_superset (Ioi_mem_nhds hab) ?_)
    intro y hy
    exact (le_or_gt y b).elim (fun hy' => Or.inl ⟨hy.le, hy'⟩) (fun hy' => Or.inr hy'.le)

/-- The two-point gap gives the stated cubic and derivative, and the
two tangent extensions agree with its prescribed endpoint data. -/
theorem hermiteGap_two_point_example :
    hermiteGapA 0 1 1 2 0 = 1 ∧ hermiteGapB 0 1 = 1 ∧
    (∀ x : ℝ, hermiteGap 0 1 1 2 0 1 x = 1 + 2 * x ^ 2 - x ^ 3 ∧
      HasDerivAt (hermiteGap 0 1 1 2 0 1) (4 * x - 3 * x ^ 2) x) ∧
    (hermiteGap 0 1 1 2 0 1 0 = 1 ∧ hermiteGap 0 1 1 2 0 1 1 = 2 ∧
      HasDerivAt (hermiteGap 0 1 1 2 0 1) 0 0 ∧ HasDerivAt (hermiteGap 0 1 1 2 0 1) 1 1) ∧
    hermiteGapWithTangents 0 1 1 2 0 1 0 = 1 ∧ hermiteGapWithTangents 0 1 1 2 0 1 1 = 2 ∧
      HasDerivAt (hermiteGapWithTangents 0 1 1 2 0 1) 0 0 ∧
      HasDerivAt (hermiteGapWithTangents 0 1 1 2 0 1) 1 1 := by
  refine ⟨by norm_num [hermiteGapA], by norm_num [hermiteGapB], ?_,
    hermiteGap_endpoint_data zero_lt_one, hermiteGapWithTangents_endpoint_data zero_lt_one⟩
  intro x
  constructor
  · norm_num [hermiteGap, hermiteGapCoordinate, hermiteGapA, hermiteGapB, hermiteSlopeBasis,
      hermiteValueBasis]
    ring
  · convert (hasDerivAt_hermiteGap (x := x) (f₀ := 1) (f₁ := 2) (g₀ := 0) (g₁ := 1) zero_lt_one) using 1
    norm_num [hermiteGapDerivative, hermiteGapCoordinate, hermiteGapA, hermiteGapB]
    ring

end

end MathLibrary.Analysis.Whitney
