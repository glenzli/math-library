import MathLibrary.ApproximationTheory.IntegerWeightedTwelveCoefficients
import MathLibrary.ApproximationTheory.IntegerWeightedNoiseConvolution
import Mathlib.Probability.Moments.Variance

namespace MathLibrary.ApproximationTheory.IntegerWeightedExponentError
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open MathLibrary.ApproximationTheory.IntegerWeightedNoiseConvolution
open MathLibrary.ApproximationTheory.IntegerWeightedTwelveCoefficients
open MeasureTheory ProbabilityTheory
open scoped BigOperators Classical ProbabilityTheory
noncomputable section

def iMin12 (L : ℕ) (x : Fin 2 → ℝ) (hx : x ∈ iGrid iW12 L) : Fin 2 → ℕ :=
  Classical.choose ((i_grid_unique i_w12_pos L x).mp hx).exists

theorem i_min12_spec (L : ℕ) (x : Fin 2 → ℝ) (hx : x ∈ iGrid iW12 L) :
    iCost iW12 (iMin12 L x hx) ≤ L ∧ ∀ i, x i ∈ rH (iMin12 L x hx i) :=
  Classical.choose_spec ((i_grid_unique i_w12_pos L x).mp hx).exists

theorem i_min12_eq (L : ℕ) (x : Fin 2 → ℝ) (hx : x ∈ iGrid iW12 L)
    (j : Fin 2 → ℕ) (h : ∀ i, x i ∈ rH (j i)) : iMin12 L x hx = j := by
  funext i
  exact r_H_unique ((i_min12_spec L x hx).2 i) (h i)

def iWrong12 (L : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  if h : x ∈ iGrid iW12 L then
    (1/2 : ℝ) ^ iCost iW12 (iMin12 L x h) * iCoeff iW12 (L - iCost iW12 (iMin12 L x h))
  else 0

def iWrongT (L : ℕ) : ℝ := ∑ x ∈ iGrid iW12 L, |iWrong12 L x|
def iWrongS (L : ℕ) : ℝ := ∑ x ∈ iGrid iW12 L, (iWrong12 L x)^2
def iActualS (L : ℕ) : ℝ := ∑ x ∈ iGrid iW12 L, (iWeight iW12 L x)^2

theorem i_weight12_wrong_formula (L : ℕ) (x : Fin 2 → ℝ) (j : Fin 2 → ℕ)
    (h : ∀ i, x i ∈ rH (j i)) (hj : iCost iW12 j ≤ L) :
    iWrong12 L x = (1/2 : ℝ) ^ iCost iW12 j * iCoeff iW12 (L - iCost iW12 j) := by
  have hx := (i_grid_minimum_iff i_w12_pos L h).mpr hj
  rw [iWrong12, dif_pos hx, i_min12_eq L x hx j h]

theorem i_level12_le_cost (j : Fin 2 → ℕ) : mLevel j ≤ iCost iW12 j := by
  simp only [mLevel, iCost, Fin.sum_univ_two, i_w12_zero, i_w12_one, one_mul]
  omega

theorem i_wrong_abs_le (L : ℕ) (x : Fin 2 → ℝ) (hx : x ∈ iGrid iW12 L) :
    |iWrong12 L x| ≤ |iWeight iW12 L x| := by
  let j := iMin12 L x hx
  have hj : iCost iW12 j ≤ L ∧ ∀ i, x i ∈ rH (j i) := i_min12_spec L x hx
  rw [i_weight12_wrong_formula L x j hj.2 hj.1, i_weight_actual i_w12_pos L hj.2 hj.1,
    abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ) ^ iCost iW12 j),
    abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ) ^ mLevel j)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (i_level12_le_cost j)) (abs_nonneg _)

theorem i_wrong_square_le (L : ℕ) (x : Fin 2 → ℝ) (hx : x ∈ iGrid iW12 L) :
    (iWrong12 L x)^2 ≤ (iWeight iW12 L x)^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (i_wrong_abs_le L x hx) 2

def iWitnessLayer12 : Fin 2 → ℕ := ![0, 1]

theorem i_witness_layer_values : mLevel iWitnessLayer12 = 1 ∧ iCost iW12 iWitnessLayer12 = 2 := by
  norm_num [iWitnessLayer12, mLevel, iCost, Fin.sum_univ_two, i_w12_zero, i_w12_one]

theorem i_witness_nonempty : (rHGrid iWitnessLayer12).Nonempty := by
  apply Finset.card_pos.mp
  rw [r_HGrid_card, Fin.prod_univ_two]
  norm_num [iWitnessLayer12, rHn]

/-- Math Workspace anchor: h-fbe0f558a6195314 -/
theorem i_wrong_witness :
    ∃ x ∈ iGrid iW12 2, iWeight iW12 2 x = 1/2 ∧ iWrong12 2 x = 1/4 := by
  obtain ⟨x, hx⟩ := i_witness_nonempty
  have hj := Fintype.mem_piFinset.mp hx
  have hc := i_witness_layer_values.2
  have hl := i_witness_layer_values.1
  have hle : iCost iW12 iWitnessLayer12 ≤ 2 := hc.le
  refine ⟨x, (i_grid_minimum_iff i_w12_pos 2 hj).mpr hle, ?_, ?_⟩
  · rw [i_weight_actual i_w12_pos 2 hj hle, hc, hl, Nat.sub_self, i_coeff_zero i_w12_pos]
    norm_num
  · rw [i_weight12_wrong_formula 2 x iWitnessLayer12 hj hle, hc, Nat.sub_self, i_coeff_zero i_w12_pos]
    norm_num

/-- Math Workspace anchor: h-fbe0f558a6195314 -/
theorem i_wrong_T_strict : iWrongT 2 < iT iW12 2 := by
  unfold iWrongT iT
  apply Finset.sum_lt_sum (fun x hx => i_wrong_abs_le 2 x hx)
  obtain ⟨x, hx, h1, h2⟩ := i_wrong_witness
  exact ⟨x, hx, by rw [h1, h2]; norm_num⟩

/-- Math Workspace anchor: h-fbe0f558a6195314 -/
theorem i_wrong_S_strict : iWrongS 2 < iActualS 2 := by
  unfold iWrongS iActualS
  apply Finset.sum_lt_sum (fun x hx => i_wrong_square_le 2 x hx)
  obtain ⟨x, hx, h1, h2⟩ := i_wrong_witness
  exact ⟨x, hx, by rw [h1, h2]; norm_num⟩

/-- Math Workspace anchor: h-fbe0f558a6195314 -/
theorem i_exponent_error_complete :
    (∀ (d : ℕ) (w j : Fin d → ℕ) (L : ℕ) (x : Fin d → ℝ), (∀ i, 0 < w i) →
      (∀ i, x i ∈ rH (j i)) → iCost w j ≤ L →
        iWeight w L x = (1/2 : ℝ) ^ mLevel j * iCoeff w (L - iCost w j)) ∧
    (∃ x ∈ iGrid iW12 2, iWeight iW12 2 x = 1/2 ∧ iWrong12 2 x = 1/4) ∧
    iWrongT 2 < iT iW12 2 ∧ iWrongS 2 < iActualS 2 :=
  ⟨fun _ _ _ L _ hw hx hj => i_weight_actual hw L hx hj,
    i_wrong_witness, i_wrong_T_strict, i_wrong_S_strict⟩

section Probability
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem i_variance_linear (L : ℕ) (a : (Fin 2 → ℝ) → ℝ) (ξ : (Fin 2 → ℝ) → Ω → ℝ)
    (hLp : ∀ x ∈ iGrid iW12 L, MemLp (ξ x) 2 μ)
    (hind : ∀ x ∈ iGrid iW12 L, ∀ y ∈ iGrid iW12 L, x ≠ y → IndepFun (ξ x) (ξ y) μ)
    (σ : ℝ) (hv : ∀ x ∈ iGrid iW12 L, variance (ξ x) μ = σ^2) :
    variance (fun ω => ∑ x ∈ iGrid iW12 L, a x * ξ x ω) μ =
      σ^2 * ∑ x ∈ iGrid iW12 L, (a x)^2 := by
  rw [variance_fun_sum' (X := fun x ω => a x * ξ x ω) (fun x hx => (hLp x hx).const_mul (a x)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_eq_single_of_mem x hx (fun y hy hyx => by
    rw [covariance_const_mul_left, covariance_const_mul_right,
      (hind x hx y hy hyx.symm).covariance_eq_zero (hLp x hx) (hLp y hy), mul_zero, mul_zero])]
  rw [covariance_self ((hLp x hx).const_mul _).aemeasurable, variance_const_mul, hv x hx, mul_comm]

omit [MeasurableSpace Ω] in
theorem i_actual_real_error (L : ℕ) (f : (Fin 2 → ℝ) → ℂ) (ξ : (Fin 2 → ℝ) → Ω → ℝ) :
    (fun ω => (iRule iW12 L (fun x => f x + (ξ x ω : ℂ)) - iRule iW12 L f).re) =
      (fun ω => ∑ x ∈ iGrid iW12 L, iWeight iW12 L x * ξ x ω) := by
  funext ω
  rw [i_noise_identity]
  simp

/-- Math Workspace anchor: h-fbe0f558a6195314 -/
theorem i_actual_variance_strict (f : (Fin 2 → ℝ) → ℂ) (ξ : (Fin 2 → ℝ) → Ω → ℝ)
    (hLp : ∀ x ∈ iGrid iW12 2, MemLp (ξ x) 2 μ)
    (hind : ∀ x ∈ iGrid iW12 2, ∀ y ∈ iGrid iW12 2, x ≠ y → IndepFun (ξ x) (ξ y) μ)
    (σ : ℝ) (hσ : 0 < σ) (hv : ∀ x ∈ iGrid iW12 2, variance (ξ x) μ = σ^2) :
    variance (fun ω => ∑ x ∈ iGrid iW12 2, iWrong12 2 x * ξ x ω) μ <
    variance (fun ω => (iRule iW12 2 (fun x => f x + (ξ x ω : ℂ)) - iRule iW12 2 f).re) μ := by
  rw [i_actual_real_error, i_variance_linear 2 _ ξ hLp hind σ hv, i_variance_linear 2 _ ξ hLp hind σ hv]
  exact mul_lt_mul_of_pos_left i_wrong_S_strict (pow_pos hσ _)

end Probability

end
end MathLibrary.ApproximationTheory.IntegerWeightedExponentError
