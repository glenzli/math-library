import MathLibrary.MathematicalRelativity.VelocityComposition
import Mathlib.Tactic.FieldSimp

/-! # Signed velocity readings in a same-axis change of frame -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

/-- Two positive three-fifths steps give rapidity log four and velocity fifteen-seventeenths.
Reversing the second step gives the identity change of frame.
Math Workspace anchor: h-00855c702a4d49df -/
theorem double_three_fifths_and_reverse (c : ℝ) :
    let b : ℝ := 3 / 5
    Real.artanh b = Real.log 2 ∧ Real.artanh (-b) = -Real.log 2 ∧
    velocityMatrix b * velocityMatrix b = velocityMatrix (15 / 17) ∧
    Real.artanh (15 / 17) = Real.log 4 ∧ c * Real.tanh (Real.log 4) = 15 * c / 17 ∧
    velocityMatrix (-b) * velocityMatrix b = 1 ∧ Real.artanh 0 = 0 ∧ c * Real.tanh 0 = 0 := by
  intro b
  have hb : |b| < 1 := by norm_num [b]
  have hnb : |-b| < 1 := by simpa only [abs_neg] using hb
  have hStep : Real.artanh b = Real.log 2 := by
    rw [Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self (abs_lt.mp hb)),
      show (1 + b) / (1 - b) = 4 by norm_num [b],
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hLog : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hp := collinear_velocity_composition hb hb
  have hn := collinear_velocity_composition hb hnb
  have hpVal : (b + b) / (1 + b * b) = (15 / 17 : ℝ) := by norm_num [b]
  have hnVal : (b + -b) / (1 + b * -b) = (0 : ℝ) := by simp
  have hpEta : Real.artanh (15 / 17) = Real.log 4 := by
    simpa only [hpVal, hStep, ← hLog] using hp.2.2.2
  have hnEta : Real.artanh (-b) = -Real.log 2 := by
    have h := hn.2.2.2
    rw [hnVal, Real.artanh_zero, hStep] at h
    linarith
  have hM₀ : velocityMatrix (0 : ℝ) = 1 := by
    rw [velocityMatrix_eq_boost_neg_artanh (show |(0 : ℝ)| < 1 by norm_num)]
    simp only [Real.artanh_zero, neg_zero, boostMatrix_zero]
  refine ⟨hStep, hnEta, ?_, hpEta, ?_, ?_, Real.artanh_zero, by simp⟩
  · simpa only [hpVal] using hp.2.2.1
  · rw [← hpEta, Real.tanh_artanh (show (15 / 17 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num)]
    ring
  · simpa only [hnVal, hM₀] using hn.2.2.1

/-- The actual event differences yield the speed formula and characterize its fixed points.
For strictly subluminal trajectories their rapidity changes by subtraction of frame rapidity.
Math Workspace anchor: h-744e78ad31c6d1c7 -/
theorem velocity_reading_fixed_points {c β b : ℝ} (hc : 0 < c) (hβ : |β| < 1) (hb : |b| ≤ 1)
    {P Q : MinkowskiPlane} (hT : P.1 < Q.1)
    (hX : Q.2 - P.2 = b * (Q.1 - P.1)) :
    let T := Q.1 - P.1
    let W := velocityMap β Q - velocityMap β P
    let b' := W.2 / W.1
    0 < 1 - β * b ∧
    W = (velocityFactor β * (1 - β * b) * T, velocityFactor β * (b - β) * T) ∧ 0 < W.1 ∧
    b' = (b - β) / (1 - β * b) ∧
    W.2 / (W.1 / c) = c * b' ∧ |b'| ≤ 1 ∧
    (c * b' = c * b ↔ β = 0 ∨ b = 1 ∨ b = -1) ∧
    (|b| < 1 → |b'| < 1 ∧ Real.artanh b' = Real.artanh b - Real.artanh β) := by
  intro T W b'
  let G := velocityFactor β
  have hTp : 0 < T := sub_pos.mpr hT
  have hG : 0 < G := by
    have h := (rapidity_velocity_formula (c := 1) (v := β) (by norm_num) hβ).2.2.2.1
    simp only [div_one] at h
    dsimp [G]
    rw [h]
    exact Real.cosh_pos _
  have hProd : |β * b| < 1 := calc
    |β * b| = |β| * |b| := abs_mul _ _
    _ ≤ |β| := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb (abs_nonneg β)
    _ < 1 := hβ
  have hDen : 0 < 1 - β * b := sub_pos.mpr (abs_lt.mp hProd).2
  have hW : W = (G * (1 - β * b) * T, G * (b - β) * T) := by
    dsimp only [W]
    rw [← map_sub]
    apply Prod.ext
    · change G * (T - β * (Q.2 - P.2)) = G * (1 - β * b) * T
      rw [hX]
      dsimp [T]
      ring
    · change G * ((Q.2 - P.2) - β * T) = G * (b - β) * T
      rw [hX]
      dsimp [T]
      ring
  have hWp : 0 < W.1 := by
    rw [hW]
    exact mul_pos (mul_pos hG hDen) hTp
  have hFrac : b' = (b - β) / (1 - β * b) := by
    dsimp only [b']
    rw [hW]
    change (G * (b - β) * T) / (G * (1 - β * b) * T) = _
    field_simp [hG.ne', hDen.ne', hTp.ne']
  have hClosed : |b'| ≤ 1 := by
    have hbBounds := abs_le.mp hb
    have hβBounds := abs_lt.mp hβ
    rw [hFrac, abs_le]
    constructor
    · apply (le_div_iff₀ hDen).2
      nlinarith [mul_nonneg (show 0 ≤ 1 + b by linarith [hbBounds.1])
        (show 0 ≤ 1 - β by linarith [hβBounds.2])]
    · apply (div_le_iff₀ hDen).2
      nlinarith [mul_nonneg (show 0 ≤ 1 - b by linarith [hbBounds.2])
        (show 0 ≤ 1 + β by linarith [hβBounds.1])]
  have hFixed : b' = b ↔ β = 0 ∨ b = 1 ∨ b = -1 := by
    rw [hFrac, div_eq_iff hDen.ne', ← sub_eq_zero,
      show b - β - b * (1 - β * b) = β * (b ^ 2 - 1) by ring,
      mul_eq_zero, sub_eq_zero, sq_eq_one_iff]
  refine ⟨hDen, hW, hWp, hFrac, ?_, hClosed, ?_, ?_⟩
  · dsimp only [b']
    field_simp [hc.ne', hWp.ne']
  · exact ⟨fun h => hFixed.mp (mul_left_cancel₀ hc.ne' h), fun h => congrArg (c * ·) (hFixed.mpr h)⟩
  · intro hbStrict
    have hnβ : |-β| < 1 := by simpa only [abs_neg] using hβ
    have hInv : Real.artanh (-β) = -Real.artanh β := by
      apply Real.tanh_injective
      rw [Real.tanh_artanh (abs_lt.mp hnβ), Real.tanh_neg, Real.tanh_artanh (abs_lt.mp hβ)]
    have hAddFrac : b' = (b + -β) / (1 + b * -β) := by
      rw [hFrac]
      simp [sub_eq_add_neg, mul_comm]
    have hcompose := collinear_velocity_composition hbStrict hnβ
    rw [hAddFrac]
    exact ⟨hcompose.2.1, hcompose.2.2.2.trans (by rw [hInv, sub_eq_add_neg])⟩

end

end MathLibrary.MathematicalRelativity
