import MathLibrary.ApproximationTheory.IntegerWeightedNoiseLimit
import MathLibrary.ApproximationTheory.IntegerWeightedTwelveCoefficients
import MathLibrary.ApproximationTheory.MinimalLayerTwoDimensionalNoise
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace MathLibrary.ApproximationTheory.IntegerWeightedTwelveNoise
open MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open MathLibrary.ApproximationTheory.IntegerWeightedCountPoles
open MathLibrary.ApproximationTheory.IntegerWeightedCountGrowth
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open MathLibrary.ApproximationTheory.IntegerWeightedNoiseConvolution
open MathLibrary.ApproximationTheory.IntegerWeightedNoiseLimit
open MathLibrary.ApproximationTheory.IntegerWeightedTwelveCoefficients
open MathLibrary.ApproximationTheory.MinimalLayerNoiseConvolution
open MathLibrary.ApproximationTheory.MinimalLayerTwoDimensionalNoise
open Filter Asymptotics
open scoped BigOperators Classical Topology
noncomputable section

theorem i_c12_even_zero : iCoeff iW12 (2 * 0) = 1 := by
  simpa using i_coeff_zero i_w12_pos

/-- Math Workspace anchor: h-53564219e764fc4e -/
theorem i_c12_even_neg {k : ℕ} (hk : 0 < k) : iCoeff iW12 (2 * k) < 0 := by
  rw [i_c12_even_finite, i_geometric_two_sum]
  have H : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
    have H' : (2 : ℝ) ^ (2 : ℕ) ≤ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at H'
    exact H'
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

theorem i_c12_odd_abs (k : ℕ) :
    |iCoeff iW12 (2 * k + 1)| = (1/2 : ℝ) * |iCoeff iW12 (2 * k)| := by
  rw [i_c12_odd, abs_mul, abs_of_pos (by norm_num : 0 < (1/2 : ℝ))]

theorem i_c12_even_abs_tail (k : ℕ) :
    |iCoeff iW12 (2 * (k + 1))| = (1/2 : ℝ) ^ k - (3/4 : ℝ) * (1/4 : ℝ) ^ k := by
  rw [abs_of_neg (i_c12_even_neg (by omega : 0 < k + 1)), i_c12_even]
  simp only [pow_succ]
  ring

theorem i_c12_abs_summable : Summable (fun t : ℕ => |iCoeff iW12 t|) :=
  i_abs_summable (by decide : 0 < (2 : ℕ)) i_w12_pos

theorem i_c12_even_summable : Summable (fun k : ℕ => |iCoeff iW12 (2 * k)|) :=
  i_c12_abs_summable.comp_injective (fun a b h => by omega)

theorem i_c12_odd_summable : Summable (fun k : ℕ => |iCoeff iW12 (2 * k + 1)|) :=
  i_c12_abs_summable.comp_injective (fun a b h => by omega)

/-- Math Workspace anchor: h-53564219e764fc4e -/
theorem i_c12_even_abs_sum :
    (∑' k : ℕ, |iCoeff iW12 (2 * k)|) = 2 := by
  have h1 : Summable (fun k : ℕ => (1/2 : ℝ) ^ k) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have h2 : Summable (fun k : ℕ => (3/4 : ℝ) * (1/4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/4 : ℝ)) (by norm_num)).mul_left _
  have he : (fun k : ℕ => |iCoeff iW12 (2 * (k + 1))|) =
      (fun k : ℕ => (1/2 : ℝ) ^ k - (3/4 : ℝ) * (1/4 : ℝ) ^ k) := funext i_c12_even_abs_tail
  rw [i_c12_even_summable.tsum_eq_zero_add, i_c12_even_zero, abs_one, he, h1.tsum_sub h2,
    tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num),
    tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/4 : ℝ)) (by norm_num)]
  norm_num

theorem i_c12_odd_abs_sum :
    (∑' k : ℕ, |iCoeff iW12 (2 * k + 1)|) = 1 := by
  simp_rw [i_c12_odd_abs]
  rw [tsum_mul_left, i_c12_even_abs_sum]
  norm_num

/-- Math Workspace anchor: h-53564219e764fc4e -/
theorem i_c12_total_abs_sum :
    (∑' t : ℕ, |iCoeff iW12 t|) = 3 := by
  have H : (∑' k : ℕ, |iCoeff iW12 (2 * k)|) + (∑' k : ℕ, |iCoeff iW12 (2 * k + 1)|) =
      ∑' t : ℕ, |iCoeff iW12 t| :=
    tsum_even_add_odd (f := fun t : ℕ => |iCoeff iW12 t|) i_c12_even_summable i_c12_odd_summable
  rw [i_c12_even_abs_sum, i_c12_odd_abs_sum] at H
  calc
    _ = (2 : ℝ) + 1 := H.symm
    _ = 3 := by norm_num

theorem i_K12 : iK iW12 = 1/8 := by
  norm_num [iK, iA, Fin.prod_univ_two, i_w12_zero, i_w12_one]

theorem i_Limit12 : iLimit iW12 = 3/8 := by
  rw [iLimit, i_K12, i_c12_total_abs_sum]
  norm_num

theorem i_T12_limit : Tendsto (fun L : ℕ => iT iW12 L / (L : ℝ)) atTop (𝓝 (3/8 : ℝ)) := by
  have H := i_T_limit (by decide : 0 < (2 : ℕ)) iW12 i_w12_pos i_w12_primitive
  rw [i_Limit12] at H
  simpa using H

theorem i_T12_equiv : (fun L : ℕ => iT iW12 L) ~[atTop] (fun L : ℕ => 3 * (L : ℝ) / 8) := by
  have H := i_T_equiv (by decide : 0 < (2 : ℕ)) iW12 i_w12_pos i_w12_primitive
  rw [show (fun L : ℕ => iLimit iW12 * (L : ℝ) ^ (2 - 1 : ℕ)) =
    (fun L : ℕ => 3 * (L : ℝ) / 8) by
      funext L
      rw [i_Limit12]
      rw [show (2 - 1 : ℕ) = 1 by decide, pow_one]
      ring] at H
  exact H

/-- Math Workspace anchor: h-53564219e764fc4e -/
theorem i_T12_comparison :
    Tendsto (fun L : ℕ => iT iW12 L / (L : ℝ)) atTop (𝓝 (3/8 : ℝ)) ∧
    Tendsto (fun L : ℕ => sT 2 L / (L : ℝ)) atTop (𝓝 (1/2 : ℝ)) ∧
    (3/8 : ℝ) < 1/2 ∧
    ((fun L : ℕ => iT iW12 L) ~[atTop] (fun L : ℕ => 3 * (L : ℝ) / 8)) ∧
    ((fun L : ℕ => sT 2 L) ~[atTop] (fun L : ℕ => (L : ℝ) / 2)) :=
  ⟨i_T12_limit, v_T_limit, by norm_num, i_T12_equiv, v_T_equiv⟩

/-- Math Workspace anchor: h-53564219e764fc4e -/
theorem i_T12_complete :
    iCoeff iW12 0 = 1 ∧ (∀ k : ℕ, 0 < k → iCoeff iW12 (2 * k) < 0) ∧
    (∀ k : ℕ, |iCoeff iW12 (2 * k + 1)| = (1/2 : ℝ) * |iCoeff iW12 (2 * k)|) ∧
    (∑' k : ℕ, |iCoeff iW12 (2 * k)|) = 2 ∧
    (∑' t : ℕ, |iCoeff iW12 t|) = 3 ∧ iK iW12 = 1/8 ∧
    (3/8 : ℝ) < 1/2 ∧
    ((fun L : ℕ => iT iW12 L) ~[atTop] (fun L : ℕ => 3 * (L : ℝ) / 8)) ∧
    ((fun L : ℕ => sT 2 L) ~[atTop] (fun L : ℕ => (L : ℝ) / 2)) :=
  ⟨i_coeff_zero i_w12_pos, fun k hk => i_c12_even_neg hk, i_c12_odd_abs,
    i_c12_even_abs_sum, i_c12_total_abs_sum, i_K12, by norm_num, i_T12_equiv, v_T_equiv⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedTwelveNoise
