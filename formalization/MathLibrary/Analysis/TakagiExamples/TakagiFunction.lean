import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecificLimits.Basic

namespace MathLibrary.Analysis

/-- One-periodic triangular wave given by distance to the nearest integer. -/
noncomputable def takagiWave (x : ℝ) : ℝ := |x - (round x : ℤ)|

/-- The real distance to the embedded integer lattice. -/
theorem takagiWave_eq_infDist (x : ℝ) :
    takagiWave x = Metric.infDist x (Set.range ((↑) : ℤ → ℝ)) := by
  apply le_antisymm
  · apply (Metric.le_infDist (Set.range_nonempty ((↑) : ℤ → ℝ))).2
    rintro _ ⟨k, rfl⟩
    rw [Real.dist_eq]
    exact round_le x k
  · have hmem : (↑(round x) : ℝ) ∈ Set.range ((↑) : ℤ → ℝ) := ⟨round x, rfl⟩
    simpa only [takagiWave, Real.dist_eq] using Metric.infDist_le_dist_of_mem (x := x) hmem

private theorem takagiWave_eq_circle_norm (x : ℝ) :
    takagiWave x = ‖(x : AddCircle (1 : ℝ))‖ := by
  rw [AddCircle.norm_eq (1 : ℝ)]
  simp [takagiWave]

theorem takagiWave_nonneg (x : ℝ) : 0 ≤ takagiWave x := abs_nonneg _

theorem takagiWave_le_half (x : ℝ) : takagiWave x ≤ 1 / 2 := abs_sub_round x

@[simp] theorem takagiWave_intCast (k : ℤ) : takagiWave (k : ℝ) = 0 := by
  simp [takagiWave]

@[simp] theorem takagiWave_neg (x : ℝ) : takagiWave (-x) = takagiWave x := by
  simp only [takagiWave_eq_circle_norm, AddCircle.coe_neg, norm_neg]

theorem takagiWave_add_intCast (x : ℝ) (k : ℤ) : takagiWave (x + k) = takagiWave x := by
  unfold takagiWave
  rw [round_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]

theorem takagiWave_eq_self {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1 / 2) :
    takagiWave x = x := by
  calc
    takagiWave x = ‖(x : AddCircle (1 : ℝ))‖ := takagiWave_eq_circle_norm x
    _ = |x| := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (x := x) one_ne_zero).2 (by
      simpa [abs_of_nonneg hx] using hhalf)
    _ = x := abs_of_nonneg hx

/-- One summand of the Takagi series; `(1/2)^j` is the real number `2⁻ʲ`. -/
noncomputable def takagiTerm (j : ℕ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ)^j * takagiWave ((2 : ℝ)^j * x)

/-- The Takagi series, extended to the real line by the same summation formula. -/
noncomputable def takagi (x : ℝ) : ℝ := ∑' j : ℕ, takagiTerm j x

theorem summable_takagiTerm (x : ℝ) : Summable (fun j : ℕ => takagiTerm j x) := by
  have hGeom : Summable (fun j : ℕ => (1 / 2 : ℝ)^j * (1 / 2)) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)).mul_right _
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hGeom
  · exact mul_nonneg (by positivity) (takagiWave_nonneg _)
  · exact mul_le_mul_of_nonneg_left (takagiWave_le_half _) (by positivity)

theorem takagiTerm_eq_zero_of_dyadic (k : ℤ) {n j : ℕ} (hj : n ≤ j) :
    takagiTerm j ((k : ℝ) / (2 : ℝ)^n) = 0 := by
  have hArg : (2 : ℝ)^j * ((k : ℝ) / (2 : ℝ)^n) = ((2 ^ (j - n) * k : ℤ) : ℝ) := by
    calc
      _ = ((2 : ℝ)^n * (2 : ℝ)^(j - n)) * ((k : ℝ) / (2 : ℝ)^n) := by
        rw [← pow_add, Nat.add_sub_of_le hj]
      _ = _ := by push_cast; field_simp
  rw [takagiTerm, hArg, takagiWave_intCast, mul_zero]

theorem takagi_eq_sum_range_of_dyadic (k : ℤ) (n : ℕ) :
    takagi ((k : ℝ) / (2 : ℝ)^n) =
      ∑ j ∈ Finset.range n, takagiTerm j ((k : ℝ) / (2 : ℝ)^n) := by
  have hsum := (summable_takagiTerm ((k : ℝ) / (2 : ℝ)^n)).sum_add_tsum_nat_add n
  have hTail (j : ℕ) : takagiTerm (j + n) ((k : ℝ) / (2 : ℝ)^n) = 0 :=
    takagiTerm_eq_zero_of_dyadic k (Nat.le_add_left n j)
  simpa [takagi, hTail] using hsum.symm

theorem takagi_eq_wave_add_half_takagi_two_mul (x : ℝ) :
    takagi x = takagiWave x + (1 / 2 : ℝ) * takagi (2 * x) := by
  have hShift (j : ℕ) : takagiTerm (j + 1) x = (1 / 2 : ℝ) * takagiTerm j (2 * x) := by
    unfold takagiTerm
    rw [pow_succ, pow_succ, mul_assoc ((2 : ℝ)^j) 2 x]
    ring
  unfold takagi
  have hZero : takagiTerm 0 x = takagiWave x := by simp [takagiTerm]
  rw [(summable_takagiTerm x).tsum_eq_zero_add, hZero,
    ← (summable_takagiTerm (2 * x)).tsum_mul_left]
  simp_rw [hShift]

@[simp] theorem takagi_neg (x : ℝ) : takagi (-x) = takagi x := by
  unfold takagi
  congr 1
  funext j
  simp [takagiTerm]

theorem takagi_add_intCast (x : ℝ) (k : ℤ) : takagi (x + k) = takagi x := by
  unfold takagi
  congr 1
  funext j
  have hArg : (2 : ℝ)^j * (x + (k : ℝ)) = (2 : ℝ)^j * x + ((2 ^ j * k : ℤ) : ℝ) := by
    push_cast
    ring
  simp only [takagiTerm, hArg, takagiWave_add_intCast]

@[simp] theorem takagi_zero : takagi 0 = 0 := by
  have hZero : takagiWave 0 = 0 := by simpa only [Int.cast_zero] using takagiWave_intCast 0
  simp [takagi, takagiTerm, hZero]

@[simp] theorem takagi_intCast (k : ℤ) : takagi (k : ℝ) = 0 := by
  simpa only [zero_add, takagi_zero] using takagi_add_intCast 0 k

end MathLibrary.Analysis
