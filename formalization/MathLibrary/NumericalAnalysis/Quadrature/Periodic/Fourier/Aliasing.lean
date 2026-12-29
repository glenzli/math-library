import MathLibrary.NumericalAnalysis.Quadrature.Periodic.Sampling.Modes
import Mathlib.Analysis.Normed.Module.Basic

/-! # Absolute Fourier aliasing on the shifted periodic grid -/

open Finset

namespace MathLibrary.NumericalAnalysis.Quadrature.Periodic

noncomputable section

/-- The signed mode (e^{ikt}). -/
def fourierMode (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((↑((k : ℝ) * t) : ℂ) * Complex.I)

theorem norm_fourierMode (k : ℤ) (t : ℝ) : ‖fourierMode k t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The normalized integral over the physical period, with complex values. -/
def complexPeriodMean (f : ℝ → ℂ) : ℂ :=
  (∫ t in (0 : ℝ)..(2 * Real.pi), f t) / ((2 * Real.pi : ℝ) : ℂ)

/-- The sampled complex mean at the same shifted nodes as the real rule. -/
def complexSampleMean (N : ℕ) (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  (∑ j ∈ range N, f (sampleAngle N θ j)) / (N : ℂ)

/-- The Fourier coefficient defined by integration in the textbook. -/
def fourierCoefficient (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  complexPeriodMean (fun t => f t * fourierMode (-k) t)

@[simp] theorem fourierCoefficient_zero (f : ℝ → ℂ) :
    fourierCoefficient f 0 = complexPeriodMean f := by
  simp [fourierCoefficient, fourierMode]

private theorem sampled_signed_mode {N : ℕ} (positive : 0 < N) (k : ℤ) (θ : ℝ) :
    complexSampleMean N (fourierMode k) θ =
      if (N : ℤ) ∣ k then fourierMode k θ else 0 := by
  let root := Complex.exp (2 * Real.pi * Complex.I / N)
  have primitive : IsPrimitiveRoot root N := Complex.isPrimitiveRoot_exp N positive.ne'
  have at_node (j : ℕ) :
      fourierMode k (sampleAngle N θ j) = fourierMode k θ * (root ^ k) ^ j := by
    rw [show root = Complex.exp (2 * Real.pi * Complex.I / N) from rfl,
      ← Complex.exp_int_mul, ← Complex.exp_nat_mul, fourierMode, fourierMode, ← Complex.exp_add]
    congr 1
    push_cast [sampleAngle]
    ring
  simp_rw [complexSampleMean, at_node, ← mul_sum]
  split_ifs with divides
  · rw [(primitive.zpow_eq_one_iff_dvd k).mpr divides]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
    exact mul_div_cancel_right₀ _ hn
  · have root_pow : (root ^ k) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm k, zpow_mul, zpow_natCast,
        primitive.pow_eq_one, one_zpow]
    have different := (primitive.zpow_eq_one_iff_dvd k).not.mpr divides
    have zero_sum : ∑ j ∈ range N, (root ^ k) ^ j = 0 := by
      have product := geom_sum_mul (root ^ k) N
      rw [root_pow, sub_self] at product
      exact (mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr different)
    simp [zero_sum]

private theorem summable_modes {c : ℤ → ℂ} (absolute : Summable (fun k => ‖c k‖)) (t : ℝ) :
    Summable (fun k => c k * fourierMode k t) := by
  apply Summable.of_norm
  simpa only [norm_mul, norm_fourierMode, mul_one] using absolute

private def multiples {N : ℕ} (positive : 0 < N) : ℤ ≃ {k : ℤ // (N : ℤ) ∣ k} :=
  Equiv.ofBijective (fun ℓ => ⟨ℓ * (N : ℤ), ⟨ℓ, mul_comm ℓ _⟩⟩) (by
    constructor
    · intro i j eq
      exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr positive.ne') (congrArg Subtype.val eq)
    · rintro ⟨k, ⟨ℓ, rfl⟩⟩
      exact ⟨ℓ, Subtype.ext (mul_comm ℓ _)⟩)

private theorem reindex_multiples {N : ℕ} (positive : 0 < N) (g : ℤ → ℂ) :
    (∑' k : ℤ, if (N : ℤ) ∣ k then g k else 0) = ∑' ℓ : ℤ, g (ℓ * (N : ℤ)) := by
  let setOfMultiples : Set ℤ := {k | (N : ℤ) ∣ k}
  have mask : setOfMultiples.indicator g = fun k => if (N : ℤ) ∣ k then g k else 0 := by
    funext k
    by_cases hd : (N : ℤ) ∣ k <;> simp [Set.indicator, setOfMultiples, hd]
  rw [← mask, ← _root_.tsum_subtype]
  exact ((multiples positive).tsum_eq (fun k => g k.val)).symm

/-- Math Workspace anchor: h-1c1b455627f252af
The shifted sampled mean retains exactly the nonzero integer multiples of the grid frequency
after subtracting the actual period integral. -/
theorem absolute_fourier_aliasing {f : ℝ → ℂ} {N : ℕ} (positive : 0 < N) (θ : ℝ)
    (absolute : Summable (fun k : ℤ => ‖fourierCoefficient f k‖))
    (represents : ∀ t, f t = ∑' k : ℤ, fourierCoefficient f k * fourierMode k t) :
    complexSampleMean N f θ - complexPeriodMean f =
      ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, fourierCoefficient f (ℓ.val * (N : ℤ)) *
        fourierMode (ℓ.val * (N : ℤ)) θ := by
  let c := fourierCoefficient f
  have sampled :
      complexSampleMean N f θ =
        ∑' k : ℤ, c k * complexSampleMean N (fourierMode k) θ := by
    calc
      complexSampleMean N f θ =
          (∑ j ∈ range N, ∑' k : ℤ, c k * fourierMode k (sampleAngle N θ j)) / (N : ℂ) := by
        simp_rw [complexSampleMean, represents, c]
      _ = (∑' k : ℤ, ∑ j ∈ range N, c k * fourierMode k (sampleAngle N θ j)) / (N : ℂ) := by
        rw [Summable.tsum_finsetSum (fun j _ => summable_modes absolute (sampleAngle N θ j))]
      _ = _ := by simp_rw [complexSampleMean, ← mul_sum, ← tsum_div_const, mul_div_assoc]
  have masked :
      complexSampleMean N f θ = ∑' k : ℤ, if (N : ℤ) ∣ k then c k * fourierMode k θ else 0 := by
    rw [sampled]
    refine tsum_congr fun k => ?_
    rw [sampled_signed_mode positive]
    by_cases hd : (N : ℤ) ∣ k <;> simp [hd]
  rw [masked, reindex_multiples positive]
  have hn : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr positive.ne'
  have summed : Summable (fun ℓ : ℤ => c (ℓ * (N : ℤ)) * fourierMode (ℓ * (N : ℤ)) θ) :=
    (summable_modes absolute θ).comp_injective (fun _ _ h => mul_right_cancel₀ hn h)
  have split_zero := summed.sum_add_tsum_subtype_compl ({0} : Finset ℤ)
  simp only [sum_singleton, zero_mul, c, fourierCoefficient_zero, fourierMode, Int.cast_zero,
    zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one] at split_zero
  have tail :
      (∑' ℓ : {ℓ : ℤ // ℓ ∉ ({0} : Finset ℤ)}, c (ℓ.val * (N : ℤ)) *
        fourierMode (ℓ.val * (N : ℤ)) θ) =
      ∑' ℓ : {ℓ : ℤ // ℓ ≠ 0}, c (ℓ.val * (N : ℤ)) * fourierMode (ℓ.val * (N : ℤ)) θ :=
    tsum_congr_subtype (fun k => c (k * (N : ℤ)) * fourierMode (k * (N : ℤ)) θ)
      (fun _ => not_congr mem_singleton)
  rw [← tail]
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  simpa only [c, fourierMode] using split_zero.symm

end

end MathLibrary.NumericalAnalysis.Quadrature.Periodic
