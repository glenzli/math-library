import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace MathLibrary.KineticTheoryOfGases.KacFourthMoment

open scoped BigOperators

noncomputable section

/-- The conserved quadratic energy on the Kac sphere. -/
def energy {N : ℕ} (v : Fin N → ℝ) : ℝ := ∑ i, v i ^ 2

/-- The sum of fourth powers denoted `M₄` in Chapter 18. -/
def fourthMoment {N : ℕ} (v : Fin N → ℝ) : ℝ := ∑ i, v i ^ 4

/-- Math Workspace anchor: h-c0457f9fea3f1178
The normalized fourth moment is between `1` and `N` everywhere on the energy sphere. -/
theorem fourthMoment_bounds {N : ℕ} (hN : 2 ≤ N) {v : Fin N → ℝ} (hv : energy v = N) :
    1 ≤ fourthMoment v / N ∧ fourthMoment v / N ≤ N := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsum : (∑ i : Fin N, (v i ^ 2) ^ 2) = fourthMoment v :=
    Finset.sum_congr rfl (fun i _ => (pow_mul (v i) 2 2).symm)
  have hlower : energy v ^ 2 ≤ (N : ℝ) * fourthMoment v := by
    rw [← hsum]
    simpa only [energy, one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin N => (1 : ℝ)) (fun i => v i ^ 2))
  have hupper : fourthMoment v ≤ energy v ^ 2 := by
    rw [← hsum]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => sq_nonneg (v i))
  rw [hv] at hlower hupper
  constructor
  · apply (le_div_iff₀ hpos).mpr
    exact le_of_mul_le_mul_left (by simpa only [one_mul, pow_two] using hlower) hpos
  · apply (div_le_iff₀ hpos).mpr
    simpa only [pow_two] using hupper

/-- Math Workspace anchor: h-c0457f9fea3f1178
Every profile of unit coordinate magnitudes attains the lower bound. -/
theorem fourthMoment_of_abs_eq_one {N : ℕ} (hN : 2 ≤ N) {v : Fin N → ℝ}
    (hflat : ∀ i, |v i| = 1) : energy v = N ∧ fourthMoment v / N = 1 := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsq (i : Fin N) : v i ^ 2 = 1 := by rw [← sq_abs, hflat, one_pow]
  have hfour (i : Fin N) : v i ^ 4 = 1 := by
    change v i ^ (2 * 2) = 1
    rw [pow_mul, hsq, one_pow]
  simp [energy, fourthMoment, hsq, hfour, hpos.ne']

/-- Math Workspace anchor: h-c0457f9fea3f1178
Concentrating all energy in any single coordinate attains the upper bound. -/
theorem fourthMoment_of_axis {N : ℕ} (hN : 2 ≤ N) (axis : Fin N) {c : ℝ} (hc : c ^ 2 = N) :
    let v : Fin N → ℝ := fun i => if i = axis then c else 0
    energy v = N ∧ fourthMoment v / N = N := by
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let v : Fin N → ℝ := fun i => if i = axis then c else 0
  change energy v = N ∧ fourthMoment v / N = N
  have hsum (p : ℕ) (hp : p ≠ 0) : ∑ i, (v i) ^ p = c ^ p := by
    simp only [v, apply_ite (fun x : ℝ => x ^ p), zero_pow hp]
    exact Fintype.sum_ite_eq' axis (fun _ => c ^ p)
  refine ⟨(hsum 2 (by decide)).trans hc, (div_eq_iff hpos.ne').mpr ?_⟩
  rw [fourthMoment, hsum 4 (by decide)]
  change c ^ (2 * 2) = (N : ℝ) * N
  rw [pow_mul, hc, pow_two]

/-- Math Workspace anchor: h-c0457f9fea3f1178
The lower and upper bounds are both attained. -/
theorem fourthMoment_extrema_attained {N : ℕ} (hN : 2 ≤ N) :
    (∃ v : Fin N → ℝ, energy v = N ∧ fourthMoment v / N = 1) ∧
      (∃ v : Fin N → ℝ, energy v = N ∧ fourthMoment v / N = N) := by
  have hNpos : 0 < N := by omega
  let axis : Fin N := ⟨0, hNpos⟩
  exact ⟨⟨fun _ => 1, fourthMoment_of_abs_eq_one hN (fun _ => abs_one)⟩,
    ⟨fun i => if i = axis then Real.sqrt (N : ℝ) else 0,
      fourthMoment_of_axis hN axis (c := Real.sqrt (N : ℝ))
        (Real.sq_sqrt (Nat.cast_nonneg N))⟩⟩

/-- Math Workspace anchor: h-c0457f9fea3f1178
The chapter's equilibrium value lies strictly inside the sharp interval. -/
theorem equilibrium_fourthMoment_between_extrema {N : ℕ} (hN : 2 ≤ N) :
    (1 : ℝ) < 3 * N / (N + 2) ∧ 3 * (N : ℝ) / (N + 2) < N := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hpos : (0 : ℝ) < N := zero_lt_one.trans hN'
  have hden : (0 : ℝ) < N + 2 := by linarith only [hN']
  constructor
  · apply (lt_div_iff₀ hden).mpr
    linarith only [hN']
  · apply (div_lt_iff₀ hden).mpr
    simpa only [mul_comm 3 (N : ℝ)] using
      (mul_lt_mul_of_pos_left (show 3 < (N : ℝ) + 2 by linarith only [hN']) hpos)

end

end MathLibrary.KineticTheoryOfGases.KacFourthMoment
