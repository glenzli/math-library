import MathLibrary.ApproximationTheory.IntegerWeightedNoiseLimit
import MathLibrary.ApproximationTheory.IntegerWeightedTwelveNoise

namespace MathLibrary.ApproximationTheory.IntegerWeightedExercises
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.MinimalLayerWeights
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientSeries
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open MathLibrary.ApproximationTheory.IntegerWeightedCountSeries
open MathLibrary.ApproximationTheory.IntegerWeightedCountPoles
open MathLibrary.ApproximationTheory.IntegerWeightedCountGrowth
open MathLibrary.ApproximationTheory.IntegerWeightedCountAsymptotic
open MathLibrary.ApproximationTheory.IntegerWeightedNoiseConvolution
open MathLibrary.ApproximationTheory.IntegerWeightedNoiseLimit
open MathLibrary.ApproximationTheory.IntegerWeightedTwelveCoefficients
open MathLibrary.ApproximationTheory.IntegerWeightedTwelveNoise
open Filter Asymptotics
open scoped BigOperators Classical Topology
noncomputable section

/-- Math Workspace anchor: h-e2a8623e1a754a4e -/
theorem i_ex77_1 {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) :
    (∀ L : ℕ, ∀ j : Fin d → ℕ, ∀ x : Fin d → ℝ, (∀ i, x i ∈ rH (j i)) →
      iCost w j ≤ L → iWeight w L x = (1/2 : ℝ)^mLevel j * iCoeff w (L - iCost w j)) ∧
    (∀ t : ℕ, iCoeff w t = ∑ u ∈ iIndex w t, ∏ i, gV (u i)) ∧
    (∀ n : ℕ, PowerSeries.coeff n (iPSeries w hw) = ∑ u ∈ iExact w n, ∏ i, gV (u i)) ∧
    (∀ t : ℕ, iCoeff w t = ∑ q ∈ Finset.range (t + 1), PowerSeries.coeff q (iPSeries w hw)) ∧
    iCSeries w = (1 - PowerSeries.X)⁻¹ * ∏ i, (1 - PowerSeries.X ^ w i) * (iDen (w i))⁻¹ ∧
    iCSeries w = (1 - PowerSeries.X) ^ (d - 1) * ∏ i, iGeom (w i) * (iDen (w i))⁻¹ ∧
    0 < iMax w ∧ iRadius w ^ iMax w = 2 ∧ 1 < iRadius w ∧
    (∀ z : ℂ, ‖z‖ < iRadius w → DifferentiableAt ℂ (iReduced w) z) ∧
    (∀ R : ℝ, 1 < R → R < iRadius w → Summable (fun t : ℕ => R^t * |iCoeff w t|)) ∧
    (∀ i : Fin d, ∀ z : ℂ, 1 - (1/2 : ℂ) * z ^ w i = 0 → iRadius w ≤ ‖z‖) ∧
    (∀ R : ℝ, 1 < R → R < iRadius w → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, |iCoeff w n| ≤ C * (R⁻¹)^n) ∧
    Summable (fun n : ℕ => |iCoeff w n|) ∧
    Summable (fun n : ℕ => (2 : ℝ)^((n : ℝ)/(iMax w : ℝ)) * (iCoeff w n)^2) :=
  ⟨fun L _ _ hx hj => i_weight_actual hw L hx hj, fun _ => rfl, i_product_layer w hw,
    i_coeff_cumulative w hw, i_cseries_rational w hw, i_series_cancelled hd w hw,
    i_max_pos hd hw, i_radius_pow hd hw, i_radius_gt_one hd hw,
    fun _ hz => i_reduced_differentiable hd hw hz, fun _ hR hRb => i_weighted_abs_summable hd hw hR hRb,
    fun i _ hz => i_den_root_bound hd hw i hz,
    fun _ hR hRb => i_coeff_exp_bound hd hw hR hRb, i_abs_summable hd hw, i_square_summable hd hw⟩

/-- Math Workspace anchor: h-e4c515e7c0a764b6 -/
theorem i_ex77_2 {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ)
    (hw : ∀ i, 0 < w i) (hg : iGCD w = 1) :
    pHNorm 0 = 1 ∧ (∀ j : ℕ, 0 < j → pHNorm j = 1/2) ∧
    (∀ q : ℕ, iB w q = ∑ j ∈ iExact w q, ∏ i, ((1/2 : ℝ)^j i * ((rH (j i)).card : ℝ))) ∧
    (∀ p : ℕ, ∀ hp : 0 < p, PowerSeries.expand p hp.ne' pHSeries =
      (1 + PowerSeries.C (1/2 : ℝ) * PowerSeries.X ^ p * (1 - PowerSeries.X ^ p)⁻¹)) ∧
    iBSeries w = (∏ i, iDen (w i)) * ∏ i, (1 - PowerSeries.X ^ w i)⁻¹ ∧
    iPoleCount w 1 = d ∧ (∀ ζ : ℂ, (∀ i, ζ ^ w i = 1) → ζ = 1) ∧
    (∀ ζ : ℂ, ζ ≠ 1 → iPoleCount w ζ ≤ d - 1) ∧
    (∀ ζ : ℂ, ‖ζ‖ = 1 → AnalyticAt ℂ (iBPoleReduced w ζ) ζ ∧ iBPoleReduced w ζ ζ ≠ 0 ∧
      (∀ z : ℂ, z ≠ ζ → (ζ - z) ^ iPoleCount w ζ * iBComplex w z = iBPoleReduced w ζ z)) ∧
    0 < iPoleCount w 1 :=
  ⟨p_H_zero, fun _ h => p_H_pos h, i_B_actual_counts w, fun _ hp => i_B_factor_geometric hp,
    i_Bseries_fraction w hw, i_pole_count_one w, fun _ hz => i_common_roots_trivial hg hz,
    fun _ hz => i_other_pole_order hg hz,
    fun ζ hz => ⟨i_pole_reduced_analytic hw hz, i_pole_reduced_nonzero hw hz,
      fun _ h => i_pole_cancelled w ζ h⟩, by rw [i_pole_count_one]; exact hd⟩

/-- Math Workspace anchor: h-c786e3d2e31645da -/
theorem i_ex77_3 :
    (∀ d : ℕ, 2 ≤ d → ∀ w : Fin d → ℕ, (∀ i, 0 < w i) → iGCD w = 1 →
      Tendsto (fun z : ℂ => (1 - z)^d * iBComplex w z) (𝓝[≠] (1 : ℂ)) (𝓝 (iA w : ℂ)) ∧
      (∃ F : Polynomial ℂ, (iDResidual w : PowerSeries ℂ) * iResidual w = (F : PowerSeries ℂ)) ∧
      (∀ ζ ∈ (iDResidual w).roots, ‖ζ‖ = 1 ∧ (iDResidual w).rootMultiplicity ζ ≤ d - 1) ∧
      (∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ k q : ℕ, 0 < k →
        ‖PowerSeries.coeff q (iLinInv ζ ^ k)‖ = ((q + k - 1).choose (k - 1) : ℝ)) ∧
      (fun q : ℕ => iB w q - iA w * ((q + d - 1).choose (d - 1) : ℝ)) =O[atTop]
        (fun q : ℕ => (1 + (q : ℝ))^(d - 2)) ∧
      (fun q : ℕ => iB w q) ~[atTop] (fun q : ℕ => iK w * (q : ℝ)^(d - 1)) ∧
      iK w = (1/2 : ℝ)^d / (((d - 1).factorial : ℝ) * ∏ i, (w i : ℝ)) ∧
      (∀ q : ℕ, 0 ≤ iB w q ∧ iB w q ≤ ((q : ℝ) + 1)^(d - 1))) ∧
    (∀ w : Fin 1 → ℕ, (∀ i, 0 < w i) → iGCD w = 1 →
      w 0 = 1 ∧ iB w 0 = 1 ∧ (∀ q : ℕ, 0 < q → iB w q = 1/2) ∧
      (fun q : ℕ => iB w q) ~[atTop] (fun q : ℕ => iK w * (q : ℝ)^(1 - 1 : ℕ))) := by
  constructor
  · intro d hd w hw hg
    refine ⟨i_B_limit_one hw, i_residual_identity (by omega) w hw,
      fun _ hζ => i_D_residual_roots (by omega) hw hg hζ,
      fun _ hζ _ q hk => i_lin_inv_pow_norm hζ hk q, i_B_remainder_bigO hd w hw hg,
      i_B_asymptotic_equiv hd w hw hg, ?_, fun q => ⟨i_B_nonneg w q, i_B_growth_upper (by omega) hw q⟩⟩
    unfold iK iA
    simp [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro w hw hg
    exact ⟨i_dim_one_weight hg, i_dim_one_B_zero hw hg, fun _ hq => i_dim_one_B_pos hw hg hq,
      i_dim_one_equiv hw hg⟩

/-- Math Workspace anchor: h-d8cea4b84990a72d -/
theorem i_ex77_4 {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (hg : iGCD w = 1) :
    (∀ L : ℕ, ∀ f : (Fin d → ℝ) → ℂ, ∀ δ : ℝ, 0 ≤ δ →
      (∀ η : (Fin d → ℝ) → ℝ, (∀ x ∈ iGrid w L, |η x| ≤ δ) →
        ‖iRule w L (fun x => f x + (η x : ℂ)) - iRule w L f‖ ≤ δ * iT w L) ∧
      (∀ x : Fin d → ℝ, |iRealNoise w L δ x| = δ) ∧
      ‖iRule w L (fun x => f x + (iRealNoise w L δ x : ℂ)) - iRule w L f‖ = δ * iT w L ∧
      IsGreatest (iRealErrors w L f δ) (δ * iT w L)) ∧
    (∀ L : ℕ, iT w L = ∑ q ∈ Finset.range (L + 1), iB w q * |iCoeff w (L - q)|) ∧
    (∀ L : ℕ, iT w L = ∑ t ∈ Finset.range (L + 1), iB w (L - t) * |iCoeff w t|) ∧
    (∀ t : ℕ, Tendsto (fun L : ℕ => iB w (L - t)/(L : ℝ)^(d - 1)) atTop (𝓝 (iK w))) ∧
    (∀ L t : ℕ, L < t → iShiftB w L t = 0) ∧
    (∀ L t : ℕ, 1 ≤ L → 0 ≤ iShiftB w L t ∧ iShiftB w L t ≤ (2 : ℝ)^(d - 1)) ∧
    Summable (fun t : ℕ => |iCoeff w t|) ∧
    Tendsto (fun L : ℕ => iT w L/(L : ℝ)^(d - 1)) atTop (𝓝 (iK w * ∑' t : ℕ, |iCoeff w t|)) ∧
    0 < iLimit w ∧ ((fun L : ℕ => iT w L) ~[atTop] (fun L : ℕ => iLimit w * (L : ℝ)^(d - 1))) ∧
    iPoleCount w 1 = d := by
  refine ⟨?_, i_T_convolution hw, i_T_reverse hw, i_B_shift_limit hd w hw hg,
    fun _ _ h => if_neg (not_le.mpr h),
    fun L t h => ⟨i_shift_B_nonneg w L t, i_shift_B_bound hd hw L t h⟩,
    i_abs_summable hd hw, i_T_limit hd w hw hg, i_limit_positive hd hw,
    i_T_equiv hd w hw hg, i_pole_count_one w⟩
  intro L f δ hδ
  exact ⟨fun η hη => i_noise_bound w L f η hη, i_noise_sign w L hδ, i_noise_attained w L f hδ,
    i_noise_maximum w L f hδ⟩

/-- Math Workspace anchor: h-fee39eab3119e46b -/
theorem i_ex77_5_convolution (k : ℕ) :
    iCoeff iW12 (2 * k) = ∑ j ∈ Finset.range (k + 1), gV j * (1/2 : ℝ)^(2 * (k-j)) := by
  induction k with
  | zero => norm_num [i_coeff_zero i_w12_pos, gV]
  | succ k ih =>
    rw [i_c12_even_recurrence, ih, Finset.sum_range_succ
      (fun j : ℕ => gV j * (1/2 : ℝ)^(2*(k+1-j))) (k+1)]
    have H : (1/4 : ℝ) * (∑ j ∈ Finset.range (k+1), gV j * (1/2 : ℝ)^(2*(k-j))) =
        ∑ j ∈ Finset.range (k+1), gV j * (1/2 : ℝ)^(2*(k+1-j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have he : 2*(k+1-j)=2*(k-j)+2 := by
        have hj' := Finset.mem_range.mp hj
        omega
      rw [he, pow_add]
      ring
    rw [H]
    simp only [Nat.sub_self, Nat.mul_zero, pow_zero, mul_one, gV, if_neg (Nat.succ_ne_zero k), sub_eq_add_neg]

/-- Math Workspace anchor: h-fee39eab3119e46b -/
theorem i_ex77_5 :
    iCSeries iW12 = (1 - PowerSeries.X^2) * (iDen 1)⁻¹ * (iDen 2)⁻¹ ∧
    (∀ k : ℕ, iCoeff iW12 (2*k) = ∑ j ∈ Finset.range (k+1), gV j * (1/2 : ℝ)^(2*(k-j))) ∧
    (∀ k : ℕ, iCoeff iW12 (2*k) = (1/4 : ℝ)^k *
      (1 - ∑ j ∈ Finset.range k, (2 : ℝ)^(j+1))) ∧
    (∀ k : ℕ, iCoeff iW12 (2*k) = 3*(1/4 : ℝ)^k - 2*(1/2 : ℝ)^k) ∧
    (∀ k : ℕ, iCoeff iW12 (2*k+1) = (1/2 : ℝ)*iCoeff iW12 (2*k)) ∧
    iCoeff iW12 0 = 1 ∧ (∀ k : ℕ, 0 < k → iCoeff iW12 (2*k) < 0) ∧
    (∑' k : ℕ, |iCoeff iW12 (2*k)|) = 2 ∧ (∑' t : ℕ, |iCoeff iW12 t|) = 3 ∧
    iK iW12 = 1/8 ∧ Tendsto (fun L : ℕ => iT iW12 L/(L : ℝ)) atTop (𝓝 (3/8 : ℝ)) :=
  ⟨i_series12_rational, i_ex77_5_convolution, i_c12_even_finite, i_c12_even, i_c12_odd,
    i_coeff_zero i_w12_pos, fun _ hk => i_c12_even_neg hk, i_c12_even_abs_sum, i_c12_total_abs_sum,
    i_K12, i_T12_limit⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedExercises
