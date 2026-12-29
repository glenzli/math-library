import MathLibrary.NumericalAnalysis.Quadrature.TanhSinh.Infinite.Error

/-! # The error rate when the mesh and cutoff are chosen together -/

open Complex MeasureTheory Set

namespace MathLibrary.NumericalAnalysis.Quadrature.TanhSinh

noncomputable section

/-- Math Workspace anchor: h-52cf6b2075e6d6c8
At fixed width and boundary mass, the first error bound increases with the grid spacing. -/
theorem stepBound_monotone {M d : ℝ} (hM : 0 ≤ M) (hd : 0 < d) :
    MonotoneOn (stepBound M d) (Ioi 0) := by
  intro h₁ hh₁ h₂ hh₂ order
  have hp₁ : 0 < h₁ := hh₁
  have hp₂ : 0 < h₂ := hh₂
  have numerator : 0 < 2 * Real.pi * d := by positivity
  have smaller : 2 * Real.pi * d / h₂ ≤ 2 * Real.pi * d / h₁ :=
    div_le_div_of_nonneg_left numerator.le hp₁ order
  have positive : 0 < Real.exp (2 * Real.pi * d / h₂) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos numerator hp₂))
  unfold stepBound
  exact div_le_div_of_nonneg_left (by positivity) positive
    (sub_le_sub_right (Real.exp_le_exp.mpr smaller) 1)

/-- Math Workspace anchor: h-52cf6b2075e6d6c8
At fixed cutoff, the truncation bound is antitone in the grid spacing. -/
theorem tailBound_antitone {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (N : ℕ) :
    Antitone (fun h : ℝ => tailBound A B h N) := by
  intro h₁ h₂ order
  let u₁ := B * Real.exp ((N : ℝ) * h₁)
  let u₂ := B * Real.exp ((N : ℝ) * h₂)
  have positive : 0 < u₁ := by dsimp [u₁]; positivity
  have growing : u₁ ≤ u₂ :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left order (Nat.cast_nonneg N))) hB.le
  change 2 * A / u₂ * Real.exp (-u₂) ≤ 2 * A / u₁ * Real.exp (-u₁)
  exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) positive growing)
    (Real.exp_le_exp.mpr (neg_le_neg growing)) (Real.exp_pos _).le (by positivity)

/-- Math Workspace anchor: h-52cf6b2075e6d6c8
The step chosen in the source has an exponential window of exactly N. -/
theorem balanced_step_window {N : ℕ} (hN : 2 ≤ N) :
    0 < Real.log (N : ℝ) / N ∧ Real.exp ((N : ℝ) * (Real.log (N : ℝ) / N)) = N := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have logp := Real.log_pos hn
  have np : 0 < (N : ℝ) := zero_lt_one.trans hn
  refine ⟨div_pos logp np, ?_⟩
  have window : (N : ℝ) * (Real.log (N : ℝ) / N) = Real.log (N : ℝ) := by field_simp [np.ne']
  rw [window, Real.exp_log np]

/-- Math Workspace anchor: h-52cf6b2075e6d6c8
The two error budgets at the balanced grid satisfy the stated bound in terms of the cutoff. -/
theorem balanced_error_budgets {M d A B : ℝ} (hM : 0 ≤ M) (hd : 0 < d) (hA : 0 ≤ A) (hB : 0 < B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      stepBound M d (Real.log (N : ℝ) / N) + tailBound A B (Real.log (N : ℝ) / N) N ≤
        C * Real.exp (-c * ((N : ℝ) / Real.log (N : ℝ))) := by
  let k := 2 * Real.pi * d
  let c := min k (B * Real.log 2)
  let S := 2 * M / (1 - Real.exp (-k))
  let T := 2 * A / B
  let C := S + T + 1
  have kp : 0 < k := by dsimp [k]; positivity
  have log2p : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have cp : 0 < c := lt_min kp (mul_pos hB log2p)
  have denominator : 0 < 1 - Real.exp (-k) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr kp))
  have S0 : 0 ≤ S := by dsimp [S]; positivity
  have T0 : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨C, c, by dsimp [C]; linarith, cp, fun N hN => ?_⟩
  let n : ℝ := N
  let t := n / Real.log n
  have hn : 2 ≤ n := by dsimp [n]; exact_mod_cast hN
  have one_lt_n : 1 < n := by linarith
  have np : 0 < n := zero_lt_one.trans one_lt_n
  have logp : 0 < Real.log n := Real.log_pos one_lt_n
  have tp : 0 < t := div_pos np logp
  have one_le_t : 1 ≤ t := by
    apply (le_div_iff₀ logp).mpr
    rw [one_mul]
    linarith [Real.log_le_sub_one_of_pos np]
  have ht : t * Real.log n = n := div_mul_cancel₀ _ logp.ne'
  have step_phase : 2 * Real.pi * d / (Real.log n / n) = k * t := by
    dsimp [k, t]
    field_simp [np.ne', logp.ne']
  have denominator_order : 1 - Real.exp (-k) ≤ 1 - Real.exp (-(k * t)) :=
    sub_le_sub_left
      (Real.exp_le_exp.mpr (neg_le_neg (by simpa only [mul_one] using mul_le_mul_of_nonneg_left one_le_t kp.le))) 1
  have step : stepBound M d (Real.log n / n) ≤ S * Real.exp (-c * t) := by
    have exp_ne := (Real.exp_pos (k * t)).ne'
    have exp_ne_one : Real.exp (k * t) ≠ 1 :=
      (Real.one_lt_exp_iff.mpr (mul_pos kp tp)).ne'
    have factor :
        2 * M / (Real.exp (k * t) - 1) =
          2 * M / (1 - Real.exp (-(k * t))) * Real.exp (-(k * t)) := by
      rw [Real.exp_neg]
      field_simp [exp_ne, exp_ne_one]
    rw [stepBound, step_phase, factor]
    have exp_order : Real.exp (-(k * t)) ≤ Real.exp (-c * t) := by
      have order : c ≤ k := min_le_left _ _
      rw [Real.exp_le_exp, neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right order tp.le)
    exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) denominator denominator_order)
      exp_order (Real.exp_pos _).le S0
  have tail : tailBound A B (Real.log n / n) N ≤ T * Real.exp (-c * t) := by
    have scaled_rate : c * t ≤ B * n := calc
      c * t ≤ (B * Real.log 2) * t := mul_le_mul_of_nonneg_right (min_le_right _ _) tp.le
      _ ≤ (B * Real.log n) * t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hn) hB.le) tp.le
      _ = B * n := by rw [mul_assoc, mul_comm (Real.log n) t, ht]
    have window : Real.exp (n * (Real.log n / n)) = n := (balanced_step_window hN).2
    change 2 * A / (B * Real.exp (n * (Real.log n / n))) * Real.exp (-(B * Real.exp (n * (Real.log n / n)))) ≤ _
    rw [window]
    exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) hB
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left one_lt_n.le hB.le))
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le T0
  calc
    _ ≤ S * Real.exp (-c * t) + T * Real.exp (-c * t) := add_le_add step tail
    _ = (S + T) * Real.exp (-c * t) := by rw [add_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

/-- Math Workspace anchor: h-52cf6b2075e6d6c8
The original integral and its balanced-grid approximation satisfy the rate in §14.3. -/
theorem tanhSinh_balanced_rate {α β d : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {w : ℂ → ℂ} (entire : Differentiable ℂ w) (hd₀ : 0 < d) (hd : d < halfWidth) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      ‖(∫ x in (-1 : ℝ)..1, originalIntegrand α β (fun t : ℝ => w (t : ℂ)) x) -
        truncatedSum (transformedIntegrand α β (fun t : ℝ => w (t : ℂ))) (Real.log (N : ℝ) / N) N‖ ≤
        C * Real.exp (-c * ((N : ℝ) / Real.log (N : ℝ))) := by
  obtain ⟨A, B, ha, hb, _, grid⟩ := tanhSinh_trapezoidal_error_exists hα hβ entire hd₀ hd
  obtain ⟨C, c, hpC, hpc, budget⟩ :=
    balanced_error_budgets (boundaryMass_nonneg (complexProfile α β w) d) hd₀ ha.le hb
  refine ⟨C, c, hpC, hpc, fun N hN => ?_⟩
  exact (grid (balanced_step_window hN).1 N).trans (budget N hN)

end
end MathLibrary.NumericalAnalysis.Quadrature.TanhSinh
