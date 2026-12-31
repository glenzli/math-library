import MathLibrary.UncertaintyQuantification.StieltjesQuantileBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open Filter Set
open scoped BigOperators NNReal Topology

noncomputable section

/-- The eight ordered observations, with both duplicated values counted twice. -/
def eightReadings : Fin 8 → ℝ := ![0, 1, 1, 2, 3, 3, 5, 8]

/-- The empirical CDF of the actual eight observations in Exercise 20.3. -/
def eightReadingCDF (x : ℝ) : ℝ := (∑ i : Fin 8, if eightReadings i ≤ x then (1 : ℝ) else 0) / 8

theorem eightReadingCDF_step (x : ℝ) :
    eightReadingCDF x =
      ((if 0 ≤ x then 1 else 0) + (if 1 ≤ x then 1 else 0) + (if 1 ≤ x then 1 else 0) +
        (if 2 ≤ x then 1 else 0) + (if 3 ≤ x then 1 else 0) + (if 3 ≤ x then 1 else 0) +
        (if 5 ≤ x then 1 else 0) + (if 8 ≤ x then 1 else 0)) / 8 := by
  simp [eightReadingCDF, eightReadings, Fin.sum_univ_succ, add_assoc, -Finset.sum_boole]
  rfl

theorem eightReadingCDF_lower_level : {x | (3 / 8 : ℝ) ≤ eightReadingCDF x} = Ici 1 := by
  ext x
  change (3 / 8 : ℝ) ≤ eightReadingCDF x ↔ 1 ≤ x
  rw [eightReadingCDF_step]
  split_ifs <;> norm_num <;> linarith

theorem eightReadingCDF_upper_level : {x | (5 / 8 : ℝ) ≤ eightReadingCDF x} = Ici 3 := by
  ext x
  change (5 / 8 : ℝ) ≤ eightReadingCDF x ↔ 3 ≤ x
  rw [eightReadingCDF_step]
  split_ifs <;> norm_num <;> linarith

/-- A unit mass at one observation, as a right-continuous step CDF. -/
def observationCDF (s : ℝ) : StieltjesFunction ℝ where
  toFun x := if s ≤ x then 1 else 0
  mono' := by
    intro x y hxy
    by_cases hx : s ≤ x
    · simp [hx, hx.trans hxy]
    · by_cases hy : s ≤ y <;> simp [hx, hy]
  right_continuous' x := by
    by_cases hx : s ≤ x
    · exact (continuousWithinAt_const (b := (1 : ℝ))).congr_of_mem
        (fun y hy => if_pos (hx.trans hy)) (Set.mem_Ici.mpr (le_refl x))
    · apply (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq_of_mem _
        (Set.mem_Ici.mpr (le_refl x))
      have hBelow : ∀ᶠ y in 𝓝[Ici x] x, y < s :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_of_not_ge hx))
      exact hBelow.mono fun _ hy => if_neg (not_le_of_gt hy)

/-- The equally weighted sum of the eight unit-step CDFs. -/
def eightReadingStieltjes : StieltjesFunction ℝ :=
  (1 / 8 : ℝ≥0) • (∑ i : Fin 8, observationCDF (eightReadings i))

theorem eightReadingStieltjes_apply (x : ℝ) : eightReadingStieltjes x = eightReadingCDF x := by
  let evaluate : StieltjesFunction ℝ →+ ℝ :=
    { toFun := fun f => f x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hSum := map_sum evaluate (fun i => observationCDF (eightReadings i)) (Finset.univ : Finset (Fin 8))
  change ((↑((1 / 8 : ℝ≥0)) : ℝ) * evaluate (∑ i : Fin 8, observationCDF (eightReadings i))) = _
  rw [hSum]
  simp [evaluate, observationCDF, eightReadingCDF, div_eq_mul_inv, mul_comm]

theorem eightReadingStieltjes_atBot : Tendsto eightReadingStieltjes atBot (𝓝 0) := by
  have hConst : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 0) := tendsto_const_nhds
  apply hConst.congr'
  filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
  rw [eightReadingStieltjes_apply, eightReadingCDF_step]
  norm_num [show ¬ (0 : ℝ) ≤ x by linarith, show ¬ (1 : ℝ) ≤ x by linarith,
    show ¬ (2 : ℝ) ≤ x by linarith, show ¬ (3 : ℝ) ≤ x by linarith,
    show ¬ (5 : ℝ) ≤ x by linarith, show ¬ (8 : ℝ) ≤ x by linarith]

theorem eightReadingStieltjes_atTop : Tendsto eightReadingStieltjes atTop (𝓝 1) := by
  have hConst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  apply hConst.congr'
  filter_upwards [eventually_ge_atTop (8 : ℝ)] with x hx
  rw [eightReadingStieltjes_apply, eightReadingCDF_step]
  norm_num [show (0 : ℝ) ≤ x by linarith, show (1 : ℝ) ≤ x by linarith,
    show (2 : ℝ) ≤ x by linarith, show (3 : ℝ) ≤ x by linarith,
    show (5 : ℝ) ≤ x by linarith, hx]

theorem eightReadingStieltjes_quantiles :
    cdfLeftQuantile eightReadingStieltjes (3 / 8) = 1 ∧
      cdfLeftQuantile eightReadingStieltjes (5 / 8) = 3 := by
  constructor
  · unfold cdfLeftQuantile
    simp only [eightReadingStieltjes_apply, eightReadingCDF_lower_level, csInf_Ici]
  · unfold cdfLeftQuantile
    simp only [eightReadingStieltjes_apply, eightReadingCDF_upper_level, csInf_Ici]

/-- Math Workspace anchor: h-151f066f96b8af2f

Exercise 20.3. The empirical probability bracket gives the closed interval `[1,3]`
for the true left median. -/
theorem eight_reading_median_bracket (F : StieltjesFunction ℝ)
    (hF₀ : Tendsto F atBot (𝓝 0)) (hF₁ : Tendsto F atTop (𝓝 1))
    (hError : cdfUniformError eightReadingStieltjes F ≤ 1 / 8) :
    eightReadings 2 = 1 ∧ eightReadings 4 = 3 ∧ cdfLeftQuantile F (1 / 2) ∈ Icc 1 3 := by
  have hBracket := cdf_quantile_probability_bracket eightReadingStieltjes F
    eightReadingStieltjes_atBot eightReadingStieltjes_atTop hF₀ hF₁
    (p := 1 / 2) hError (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 - 1 / 8 : ℝ) = 3 / 8 by norm_num,
      show (1 / 2 + 1 / 8 : ℝ) = 5 / 8 by norm_num, eightReadingStieltjes_quantiles.1,
      eightReadingStieltjes_quantiles.2] at hBracket
  exact ⟨rfl, rfl, hBracket⟩

end

end MathLibrary.UncertaintyQuantification
