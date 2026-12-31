import MathLibrary.MathematicalRheology.FirstTwoHausdorffMoments
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The third normalized Hausdorff moment with fixed first two moments -/

namespace MathLibrary.MathematicalRheology

open Matrix MeasureTheory Set
open scoped ENNReal

/-- The `x`-weighted block in the odd cutoff of Exercise 41.2.

Math Workspace anchor: h-3ecec9db2794318f
-/
def thirdMomentXBlock (m s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![m, s; s, t]

/-- The `(1-x)`-weighted block in the same cutoff.

Math Workspace anchor: h-3ecec9db2794318f
-/
def thirdMomentOneSubXBlock (m s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - m, m - s; m - s, s - t]

/-- The two blocks agree entry by entry with (41.4) when `D = 3`.

Math Workspace anchor: h-3ecec9db2794318f
-/
theorem third_moment_blocks (m s t : ℝ) :
    let moments : ℕ → ℝ := fun k => match k with
      | 0 => 1
      | 1 => m
      | 2 => s
      | _ => t
    sampledHankel 2 (fun j => moments (j + 1)) = thirdMomentXBlock m s t ∧
      sampledHankel 2 (fun j => moments j - moments (j + 1)) = thirdMomentOneSubXBlock m s t := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sampledHankel, thirdMomentXBlock]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sampledHankel, thirdMomentOneSubXBlock]

private theorem scalar_schur_complement {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ↔ b ^ 2 / a ≤ c := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ => a
  let B : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ => b
  let D : Matrix (Fin 1) (Fin 1) ℝ := diagonal fun _ => c
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  have hA : A.PosDef := Matrix.PosDef.diagonal (fun _ => ha)
  have hDet : A.det ≠ 0 := by simpa [A, Matrix.det_diagonal, Fintype.prod_unique] using ha.ne'
  letI : Invertible A.det := invertibleOfNonzero hDet
  letI : Invertible A := Matrix.invertibleOfDetInvertible A
  have hB : Bᴴ = B := by simp [B]
  have hInv : A⁻¹ = diagonal (fun _ : Fin 1 => a⁻¹) := by
    rw [Matrix.inv_subsingleton]
    simp [A, Ring.inverse_eq_inv]
  have hSchur : D - Bᴴ * A⁻¹ * B = diagonal (fun _ : Fin 1 => c - b ^ 2 / a) := by
    rw [hB, hInv]
    unfold B D
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub]
    congr 1
    funext i
    ring
  have hBlock : fromBlocks A B Bᴴ D = (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).submatrix e e := by
    rw [hB]
    have hLeft : e (Sum.inl (0 : Fin 1)) = 0 := rfl
    have hRight : e (Sum.inr (0 : Fin 1)) = 1 := rfl
    ext i j
    rcases i with i | i <;> rcases j with j | j
    all_goals
      fin_cases i
      fin_cases j
      norm_num [Matrix.fromBlocks, A, B, D, hLeft, hRight]
  have h := Matrix.PosDef.fromBlocks₁₁ B D hA
  rw [hBlock, Matrix.posSemidef_submatrix_equiv, hSchur, Matrix.posSemidef_diagonal_iff] at h
  refine h.trans ⟨fun hs => sub_nonneg.mp (hs 0), fun hs _ => sub_nonneg.mpr hs⟩

/-- With both leading pivots positive, Mathlib's Schur complement theorem
gives the exact lower and upper bounds for the third moment.

Math Workspace anchor: h-3ecec9db2794318f
-/
theorem third_moment_schur_bounds {m : ℝ} (hm : 0 < m) (hm₁ : m < 1) (s t : ℝ) :
    (thirdMomentXBlock m s t).PosSemidef ∧ (thirdMomentOneSubXBlock m s t).PosSemidef ↔
      s ^ 2 / m ≤ t ∧ t ≤ s - (m - s) ^ 2 / (1 - m) := by
  rw [thirdMomentXBlock, thirdMomentOneSubXBlock, scalar_schur_complement hm,
    scalar_schur_complement (sub_pos.mpr hm₁)]
  constructor <;> intro h <;> exact ⟨h.1, by linarith [h.2]⟩

/-- Normalized first through third moments of a Borel measure on `[0,1]`.

Math Workspace anchor: h-3ecec9db2794318f
-/
def HasThreeHausdorffMoments (μ : Measure unitInterval) (m s t : ℝ) : Prop :=
  μ univ = 1 ∧ (∫ x : unitInterval, (x : ℝ) ∂μ) = m ∧
    (∫ x : unitInterval, (x : ℝ) ^ 2 ∂μ) = s ∧ (∫ x : unitInterval, (x : ℝ) ^ 3 ∂μ) = t

private theorem integral_cubic_of_three_moments {μ : Measure unitInterval} {m s t : ℝ}
    (h : HasThreeHausdorffMoments μ m s t) (c₀ c₁ c₂ c₃ : ℝ) :
    (∫ x : unitInterval, c₀ + c₁ * (x : ℝ) + c₂ * (x : ℝ) ^ 2 + c₃ * (x : ℝ) ^ 3 ∂μ) =
      c₀ + c₁ * m + c₂ * s + c₃ * t := by
  obtain ⟨hMass, hm, hs, ht⟩ := h
  letI : IsProbabilityMeasure μ := ⟨hMass⟩
  have hPow (n : ℕ) : Integrable (fun x : unitInterval => (x : ℝ) ^ n) μ :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (pow_nonneg x.2.1 n)]
      simpa using pow_le_pow_left₀ x.2.1 x.2.2 n)
  have h₀ : Integrable (fun _ : unitInterval => c₀) μ := integrable_const _
  have h₁ : Integrable (fun x : unitInterval => c₁ * (x : ℝ)) μ := by
    simpa only [pow_one] using (hPow 1).const_mul c₁
  have h₂ := (hPow 2).const_mul c₂
  have h₃ := (hPow 3).const_mul c₃
  have hAdd₁ : (∫ x : unitInterval, c₀ + c₁ * (x : ℝ) ∂μ) =
      (∫ _ : unitInterval, c₀ ∂μ) + ∫ x : unitInterval, c₁ * (x : ℝ) ∂μ := integral_add h₀ h₁
  have hAdd₂ : (∫ x : unitInterval, c₀ + c₁ * (x : ℝ) + c₂ * (x : ℝ) ^ 2 ∂μ) =
      (∫ x : unitInterval, c₀ + c₁ * (x : ℝ) ∂μ) + ∫ x : unitInterval, c₂ * (x : ℝ) ^ 2 ∂μ :=
    integral_add (h₀.add h₁) h₂
  have hAdd₃ : (∫ x : unitInterval, c₀ + c₁ * (x : ℝ) + c₂ * (x : ℝ) ^ 2 + c₃ * (x : ℝ) ^ 3 ∂μ) =
      (∫ x : unitInterval, c₀ + c₁ * (x : ℝ) + c₂ * (x : ℝ) ^ 2 ∂μ) +
        ∫ x : unitInterval, c₃ * (x : ℝ) ^ 3 ∂μ := integral_add ((h₀.add h₁).add h₂) h₃
  simp only [hAdd₃, hAdd₂, hAdd₁, integral_const, probReal_univ, one_smul, integral_const_mul, hm, hs, ht]

private theorem third_bounds_of_measure {m s t : ℝ} (hm : 0 < m) (hm₁ : m < 1)
    {μ : Measure unitInterval} (h : HasThreeHausdorffMoments μ m s t) :
    s ^ 2 / m ≤ t ∧ t ≤ s - (m - s) ^ 2 / (1 - m) := by
  let a := s / m
  let b := (m - s) / (1 - m)
  have hLower : 0 ≤ ∫ x : unitInterval, (x : ℝ) * ((x : ℝ) - a) ^ 2 ∂μ :=
    integral_nonneg fun x => mul_nonneg x.2.1 (sq_nonneg _)
  have hUpper : 0 ≤ ∫ x : unitInterval, (1 - (x : ℝ)) * ((x : ℝ) - b) ^ 2 ∂μ :=
    integral_nonneg fun x => mul_nonneg (sub_nonneg.mpr x.2.2) (sq_nonneg _)
  have hLowerPoly : (fun x : unitInterval => (x : ℝ) * ((x : ℝ) - a) ^ 2) =
      (fun x : unitInterval => 0 + a ^ 2 * (x : ℝ) + (-2 * a) * (x : ℝ) ^ 2 + 1 * (x : ℝ) ^ 3) := by
    funext x
    ring
  have hUpperPoly : (fun x : unitInterval => (1 - (x : ℝ)) * ((x : ℝ) - b) ^ 2) =
      (fun x : unitInterval => b ^ 2 + (-2 * b - b ^ 2) * (x : ℝ) +
        (1 + 2 * b) * (x : ℝ) ^ 2 + (-1) * (x : ℝ) ^ 3) := by
    funext x
    ring
  rw [hLowerPoly, integral_cubic_of_three_moments h] at hLower
  rw [hUpperPoly, integral_cubic_of_three_moments h] at hUpper
  have hLowerValue : 0 + a ^ 2 * m + (-2 * a) * s + 1 * t = t - s ^ 2 / m := by
    dsimp [a]
    field_simp [hm.ne']
    all_goals ring
  have hUpperValue : b ^ 2 + (-2 * b - b ^ 2) * m + (1 + 2 * b) * s + (-1) * t =
      s - (m - s) ^ 2 / (1 - m) - t := by
    dsimp [b]
    field_simp [(sub_pos.mpr hm₁).ne']
    all_goals ring
  rw [hLowerValue] at hLower
  rw [hUpperValue] at hUpper
  exact ⟨sub_nonneg.mp hLower, sub_nonneg.mp hUpper⟩

private theorem unit_atomic_integrals {n : ℕ} (nodes : Fin n → unitInterval) (weights : Fin n → ℝ)
    (hWeights : ∀ i, 0 ≤ weights i) (hMass : ∑ i, weights i = 1) :
    let μ := Measure.sum fun i => ENNReal.ofReal (weights i) • Measure.dirac (nodes i)
    μ univ = 1 ∧ ∀ f : unitInterval → ℝ, (∫ x, f x ∂μ) = ∑ i, weights i * f (nodes i) := by
  constructor
  · simp only [Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one, tsum_fintype]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hWeights i), hMass, ENNReal.ofReal_one]
  · intro f
    rw [integral_sum_dirac_eq_tsum (fun _ => ENNReal.ofReal_ne_top) (hasSum_fintype _).summable]
    simp [tsum_fintype, ENNReal.toReal_ofReal, hWeights, smul_eq_mul]

/-- Every value between the Schur bounds is realized by a Borel probability
measure. The construction interpolates two explicit endpoint measures.

Math Workspace anchor: h-3ecec9db2794318f
-/
theorem third_hausdorff_moment_interval {m : ℝ} (hm : 0 < m) (hm₁ : m < 1) (s t : ℝ) :
    (∃ μ : Measure unitInterval, HasThreeHausdorffMoments μ m s t) ↔
      s ^ 2 / m ≤ t ∧ t ≤ s - (m - s) ^ 2 / (1 - m) := by
  constructor
  · rintro ⟨μ, h⟩
    exact third_bounds_of_measure hm hm₁ h
  · rintro ⟨hLow, hHigh⟩
    let r := 1 - m
    let q := 1 - 2 * m + s
    have hr : 0 < r := sub_pos.mpr hm₁
    have hProd : (s - m) * (s - m ^ 2) ≤ 0 := by
      have hExpr : (s ^ 2 / m + (m - s) ^ 2 / r - s) * (m * r) = (s - m) * (s - m ^ 2) := by
        dsimp [r]
        field_simp [hm.ne', (sub_pos.mpr hm₁).ne']
        all_goals ring
      rw [← hExpr]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hm.le hr.le)
    have hmSq : m ^ 2 < m := by nlinarith [mul_pos hm hr]
    have hSm : s ≤ m := by
      by_contra! h
      exact not_lt_of_ge hProd (mul_pos (sub_pos.mpr h) (sub_pos.mpr (hmSq.trans h)))
    have hmS : m ^ 2 ≤ s := by
      by_contra! h
      exact not_lt_of_ge hProd (mul_pos_of_neg_of_neg (sub_neg.mpr (h.trans hmSq)) (sub_neg.mpr h))
    have hs : 0 < s := (sq_pos_of_pos hm).trans_le hmS
    have hrq : r ^ 2 ≤ q := by dsimp [r, q]; linarith
    have hqr : q ≤ r := by dsimp [r, q]; linarith
    have hq : 0 < q := (sq_pos_of_pos hr).trans_le hrq
    let a := s / m
    let b := q / r
    let p := m ^ 2 / s
    let v := r ^ 2 / q
    let lo := s ^ 2 / m
    let hi := s - (m - s) ^ 2 / r
    let θ := if lo = hi then 0 else (t - lo) / (hi - lo)
    have ha₀ : 0 ≤ a := div_nonneg hs.le hm.le
    have ha₁ : a ≤ 1 := (div_le_iff₀ hm).mpr (by simpa using hSm)
    have hb₀ : 0 ≤ b := div_nonneg hq.le hr.le
    have hb₁ : b ≤ 1 := (div_le_iff₀ hr).mpr (by simpa using hqr)
    have hp₀ : 0 ≤ p := div_nonneg (sq_nonneg _) hs.le
    have hp₁ : p ≤ 1 := (div_le_iff₀ hs).mpr (by simpa using hmS)
    have hv₀ : 0 ≤ v := div_nonneg (sq_nonneg _) hq.le
    have hv₁ : v ≤ 1 := (div_le_iff₀ hq).mpr (by simpa using hrq)
    have hLo : lo ≤ t := hLow
    have hHi : t ≤ hi := hHigh
    have hTheta : 0 ≤ θ ∧ θ ≤ 1 := by
      by_cases he : lo = hi
      · simp [θ, he]
      · have hDen := sub_pos.mpr (lt_of_le_of_ne (hLo.trans hHi) he)
        rw [show θ = (t - lo) / (hi - lo) by simp [θ, he]]
        exact ⟨div_nonneg (sub_nonneg.mpr hLo) hDen.le, (div_le_iff₀ hDen).mpr (by linarith)⟩
    have hInterpolate : (1 - θ) * lo + θ * hi = t := by
      by_cases he : lo = hi
      · have hEq : lo = t := le_antisymm hLo (he.symm ▸ hHi)
        rw [show θ = 0 by simp [θ, he], sub_zero, one_mul, zero_mul, add_zero, hEq]
      · rw [show θ = (t - lo) / (hi - lo) by simp [θ, he]]
        field_simp [sub_ne_zero.mpr (Ne.symm he)]
        all_goals ring
    have hL₁ : p * a = m := by dsimp [p, a]; field_simp [hs.ne', hm.ne']
    have hL₂ : p * a ^ 2 = s := by dsimp [p, a]; field_simp [hs.ne', hm.ne']
    have hL₃ : p * a ^ 3 = lo := by dsimp [p, a, lo]; field_simp [hs.ne', hm.ne']
    have hR₁ : v * b = r := by dsimp [v, b]; field_simp [hq.ne', hr.ne']
    have hR₂ : v * b ^ 2 = q := by dsimp [v, b]; field_simp [hq.ne', hr.ne']
    have hR₃ : v * b ^ 3 = q ^ 2 / r := by dsimp [v, b]; field_simp [hq.ne', hr.ne']
    have hU₁ : (1 - v) + v * (1 - b) = m := by
      calc
        _ = 1 - v * b := by ring
        _ = _ := by rw [hR₁]; unfold r; ring
    have hU₂ : (1 - v) + v * (1 - b) ^ 2 = s := by
      calc
        _ = 1 - 2 * (v * b) + v * b ^ 2 := by ring
        _ = _ := by rw [hR₁, hR₂]; unfold r q; ring
    have hU₃ : (1 - v) + v * (1 - b) ^ 3 = hi := by
      calc
        _ = 1 - 3 * (v * b) + 3 * (v * b ^ 2) - v * b ^ 3 := by ring
        _ = _ := by
          rw [hR₁, hR₂, hR₃]
          dsimp [r, q, hi]
          field_simp [(sub_pos.mpr hm₁).ne']
          all_goals ring
    let nodes : Fin 4 → unitInterval := ![0, ⟨a, ha₀, ha₁⟩, 1,
      ⟨1 - b, sub_nonneg.mpr hb₁, sub_le_self _ hb₀⟩]
    let weights : Fin 4 → ℝ := ![(1 - θ) * (1 - p), (1 - θ) * p, θ * (1 - v), θ * v]
    have hWeights (i : Fin 4) : 0 ≤ weights i := by
      fin_cases i
      · exact mul_nonneg (sub_nonneg.mpr hTheta.2) (sub_nonneg.mpr hp₁)
      · exact mul_nonneg (sub_nonneg.mpr hTheta.2) hp₀
      · exact mul_nonneg hTheta.1 (sub_nonneg.mpr hv₁)
      · exact mul_nonneg hTheta.1 hv₀
    have hMass : ∑ i, weights i = 1 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      change (1 - θ) * (1 - p) + ((1 - θ) * p + (θ * (1 - v) + θ * v)) = 1
      ring
    have hBlend (j : ℕ) : (∑ i, weights i * (nodes i : ℝ) ^ j) =
        (1 - θ) * ((1 - p) * (0 : ℝ) ^ j + p * a ^ j) +
          θ * ((1 - v) * (1 : ℝ) ^ j + v * (1 - b) ^ j) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
      change (1 - θ) * (1 - p) * (0 : ℝ) ^ j + ((1 - θ) * p * a ^ j +
        (θ * (1 - v) * (1 : ℝ) ^ j + θ * v * (1 - b) ^ j)) = _
      ring
    obtain ⟨hMu, hInt⟩ := unit_atomic_integrals nodes weights hWeights hMass
    refine ⟨_, hMu, ?_, ?_, ?_⟩
    · rw [hInt]
      have hMoment : (∑ i, weights i * (nodes i : ℝ) ^ 1) = m := by
        rw [hBlend]
        simp only [pow_one, mul_zero, zero_add, mul_one, hL₁, hU₁]
        ring
      simpa only [pow_one] using hMoment
    · rw [hInt, hBlend]
      norm_num [hL₂, hU₂]
      ring
    · rw [hInt, hBlend]
      simpa [hL₃, hU₃] using hInterpolate

end MathLibrary.MathematicalRheology
