import MathLibrary.MathematicalHomogenization.PeriodicRing

/-! # The two-edge ladder with a variable cross-rung -- exact end conductance -/

set_option autoImplicit false

open scoped BigOperators

namespace MathLibrary.MathematicalHomogenization

noncomputable section

/-- Power at the two interior potentials with electrode potentials two and zero. -/
def twoEdgeLadderPower (b x y : ℝ) : ℝ :=
  (2 - x) ^ 2 + 3 * x ^ 2 + 3 * (2 - y) ^ 2 + y ^ 2 + b * (x - y) ^ 2

/-- The two interior potentials selected by the node equations. -/
def twoEdgeLadderPotentials (b : ℝ) : ℝ × ℝ :=
  (1 - (b + 2)⁻¹, 1 + (b + 2)⁻¹)

/-- The total current entering at the common left electrode. -/
def twoEdgeLadderCurrent (x y : ℝ) : ℝ :=
  (2 - x) + 3 * (2 - y)

/-- The explicit longitudinal response of the two-edge ladder at unit drop per edge. -/
def twoEdgeLadderConductance (b : ℝ) : ℝ :=
  4 - 2 / (b + 2)

/-- Example 3.8. The unique minimum, the two serial/parallel bounds, and their
attainment and limiting behavior for a variable cross-rung.
Math Workspace anchor: h-0c65bbd9c174e7c8 -/
theorem two_edge_ladder_response :
    (∀ b : ℝ, 0 ≤ b →
      let (x, y) := twoEdgeLadderPotentials b
      let K := twoEdgeLadderConductance b
      (4 + b) * x - b * y = 2 ∧ (4 + b) * y - b * x = 6 ∧
      x + y = 2 ∧ y - x = 2 / (b + 2) ∧
      (∀ u v, twoEdgeLadderPower b x y ≤ twoEdgeLadderPower b u v) ∧
      (∀ u v, twoEdgeLadderPower b u v = twoEdgeLadderPower b x y ↔ u = x ∧ v = y) ∧
      K = twoEdgeLadderCurrent x y ∧ K = twoEdgeLadderPower b x y / 2 ∧
      ringHarmonic ![(1 : ℝ), 3] + ringHarmonic ![(3 : ℝ), 1] = 3 ∧
      ringHarmonic ![(4 : ℝ), 4] = 4 ∧
      3 ≤ K ∧ K < 4 ∧ (K = 3 ↔ b = 0)) ∧
    twoEdgeLadderConductance 1 = 10 / 3 ∧
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ b ≥ B, |twoEdgeLadderConductance b - 4| < ε := by
  constructor
  · intro b hb
    let t := (b + 2)⁻¹
    let x := 1 - t
    let y := 1 + t
    change (4 + b) * x - b * y = 2 ∧ (4 + b) * y - b * x = 6 ∧
      x + y = 2 ∧ y - x = 2 / (b + 2) ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
    have hdenom : 0 < b + 2 := by linarith
    have ht : (b + 2) * t = 1 := mul_inv_cancel₀ hdenom.ne'
    have hx : (4 + b) * x - b * y = 2 := by
      calc
        _ = 4 - 2 * ((b + 2) * t) := by dsimp [x, y]; ring
        _ = 2 := by rw [ht]; norm_num
    have hy : (4 + b) * y - b * x = 6 := by
      calc
        _ = 4 + 2 * ((b + 2) * t) := by dsimp [x, y]; ring
        _ = 6 := by rw [ht]; norm_num
    have hgap (u v : ℝ) :
        twoEdgeLadderPower b u v - twoEdgeLadderPower b x y =
          4 * (u - x) ^ 2 + 4 * (v - y) ^ 2 + b * ((u - x) - (v - y)) ^ 2 := by
      calc
        _ = 4 * (u - x) ^ 2 + 4 * (v - y) ^ 2 + b * ((u - x) - (v - y)) ^ 2 +
              2 * ((4 + b) * x - b * y - 2) * (u - x) +
              2 * ((4 + b) * y - b * x - 6) * (v - y) := by
            unfold twoEdgeLadderPower
            ring
        _ = _ := by simp [hx, hy]
    have hweighted : twoEdgeLadderPower b x y / 2 = twoEdgeLadderConductance b := by
      calc
        _ = 4 - 4 * t + 2 * t * ((b + 2) * t) := by dsimp [twoEdgeLadderPower, x, y]; ring
        _ = twoEdgeLadderConductance b := by
          rw [ht, twoEdgeLadderConductance, div_eq_mul_inv]
          ring
    refine ⟨hx, hy, by dsimp [x, y]; ring, by
      rw [div_eq_mul_inv]
      change 1 + t - (1 - t) = 2 * t
      ring, ?_, ?_, ?_, hweighted.symm, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      apply sub_nonneg.mp
      rw [hgap]
      positivity
    · intro u v
      constructor
      · intro heq
        have hz := hgap u v
        rw [heq, sub_self] at hz
        have hb' : 0 ≤ b * ((u - x) - (v - y)) ^ 2 := mul_nonneg hb (sq_nonneg _)
        have hu : (u - x) ^ 2 = 0 := by
          linarith [sq_nonneg (u - x), sq_nonneg (v - y)]
        have hv : (v - y) ^ 2 = 0 := by
          linarith [sq_nonneg (u - x), sq_nonneg (v - y)]
        exact ⟨sub_eq_zero.mp (eq_zero_of_pow_eq_zero hu), sub_eq_zero.mp (eq_zero_of_pow_eq_zero hv)⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    · rw [twoEdgeLadderConductance, div_eq_mul_inv, twoEdgeLadderCurrent]
      change 4 - 2 * t = (2 - x) + 3 * (2 - y)
      dsimp [x, y]
      ring
    · norm_num [ringHarmonic, Fin.sum_univ_succ]
    · norm_num [ringHarmonic, Fin.sum_univ_succ]
    · have hcap : 2 / (b + 2) ≤ 1 := (div_le_iff₀ hdenom).mpr (by linarith)
      unfold twoEdgeLadderConductance
      linarith
    · exact sub_lt_self 4 (div_pos (by norm_num) hdenom)
    · constructor
      · intro h
        have heq : 2 / (b + 2) = 1 := by
          unfold twoEdgeLadderConductance at h
          linarith
        have hmul := (div_eq_iff hdenom.ne').mp heq
        linarith
      · rintro rfl
        norm_num [twoEdgeLadderConductance]
  · refine ⟨by norm_num [twoEdgeLadderConductance], ?_⟩
    intro ε hε
    refine ⟨2 / ε, (div_pos (by norm_num) hε).le, fun b hb => ?_⟩
    have hpos : 0 < b + 2 := by linarith [show 0 < 2 / ε from div_pos (by norm_num) hε]
    have hlower := (div_le_iff₀ hε).mp hb
    have hbound : 2 / (b + 2) < ε := (div_lt_iff₀ hpos).mpr (by nlinarith)
    have hrewrite : twoEdgeLadderConductance b - 4 = -(2 / (b + 2)) := by
      unfold twoEdgeLadderConductance
      ring
    rw [hrewrite, abs_neg, abs_of_pos (div_pos (by norm_num) hpos)]
    exact hbound

end

end MathLibrary.MathematicalHomogenization
