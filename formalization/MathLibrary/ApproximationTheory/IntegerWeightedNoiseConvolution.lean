import MathLibrary.ApproximationTheory.IntegerWeightedCountSeries

namespace MathLibrary.ApproximationTheory.IntegerWeightedNoiseConvolution
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.WeightedSparseMergedGain
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientSeries
open MathLibrary.ApproximationTheory.IntegerWeightedCountSeries
open Set
open scoped BigOperators Classical
noncomputable section

def iT {d : ℕ} (w : Fin d → ℕ) (L : ℕ) : ℝ :=
  ∑ x ∈ iGrid w L, |iWeight w L x|

def iRealErrors {d : ℕ} (w : Fin d → ℕ) (L : ℕ) (f : (Fin d → ℝ) → ℂ) (δ : ℝ) : Set ℝ :=
  {e | ∃ η : (Fin d → ℝ) → ℝ, (∀ x ∈ iGrid w L, |η x| ≤ δ) ∧
    e = ‖iRule w L (fun x => f x + (η x : ℂ)) - iRule w L f‖}

def iRealNoise {d : ℕ} (w : Fin d → ℕ) (L : ℕ) (δ : ℝ) (x : Fin d → ℝ) : ℝ :=
  δ * xSign (fun i => (w i : ℝ)) (L : ℝ) x

theorem i_T_gain {d : ℕ} (w : Fin d → ℕ) (L : ℕ) :
    iT w L = xGain (fun i => (w i : ℝ)) (L : ℝ) := rfl

theorem i_T_nonneg {d : ℕ} (w : Fin d → ℕ) (L : ℕ) : 0 ≤ iT w L :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem i_noise_identity {d : ℕ} (w : Fin d → ℕ) (L : ℕ)
    (f : (Fin d → ℝ) → ℂ) (η : (Fin d → ℝ) → ℝ) :
    iRule w L (fun x => f x + (η x : ℂ)) - iRule w L f =
      ((∑ x ∈ iGrid w L, iWeight w L x * η x : ℝ) : ℂ) := by
  calc
    _ = ∑ x ∈ iGrid w L, (iWeight w L x : ℂ) * (η x : ℂ) :=
      x_error_identity (fun i => (w i : ℝ)) (L : ℝ) f (fun x => (η x : ℂ))
    _ = _ := by simp only [Complex.ofReal_sum, Complex.ofReal_mul]

theorem i_noise_bound {d : ℕ} (w : Fin d → ℕ) (L : ℕ)
    (f : (Fin d → ℝ) → ℂ) (η : (Fin d → ℝ) → ℝ) {δ : ℝ}
    (hη : ∀ x ∈ iGrid w L, |η x| ≤ δ) :
    ‖iRule w L (fun x => f x + (η x : ℂ)) - iRule w L f‖ ≤ δ * iT w L := by
  rw [i_T_gain]
  exact x_noise_upper (fun i => (w i : ℝ)) (L : ℝ) f (fun x => (η x : ℂ))
    (fun x hx => by simpa only [Complex.norm_real, Real.norm_eq_abs] using hη x hx)

theorem i_noise_sign {d : ℕ} (w : Fin d → ℕ) (L : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin d → ℝ) :
    |iRealNoise w L δ x| = δ := by
  unfold iRealNoise
  rw [abs_mul, abs_of_nonneg hδ, x_sign_norm, mul_one]

theorem i_noise_attained {d : ℕ} (w : Fin d → ℕ) (L : ℕ) (f : (Fin d → ℝ) → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ‖iRule w L (fun x => f x + (iRealNoise w L δ x : ℂ)) - iRule w L f‖ = δ * iT w L := by
  rw [i_T_gain]
  exact x_noise_attained (fun i => (w i : ℝ)) (L : ℝ) f hδ

/-- Math Workspace anchor: h-c52e35b99d1d8562 -/
theorem i_noise_maximum {d : ℕ} (w : Fin d → ℕ) (L : ℕ) (f : (Fin d → ℝ) → ℂ)
    {δ : ℝ} (hδ : 0 ≤ δ) : IsGreatest (iRealErrors w L f δ) (δ * iT w L) := by
  refine ⟨⟨iRealNoise w L δ, fun x _ => (i_noise_sign w L hδ x).le,
    (i_noise_attained w L f hδ).symm⟩, ?_⟩
  rintro e ⟨η, hη, rfl⟩
  exact i_noise_bound w L f η hη

theorem i_noise_exact_cell {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    {q L : ℕ} (hq : q ≤ L) {j : Fin d → ℕ} (hj : j ∈ iExact w q)
    {x : Fin d → ℝ} (hx : x ∈ rHGrid j) :
    |iWeight w L x| = (1/2 : ℝ) ^ mLevel j * |iCoeff w (L - q)| := by
  have hjq := (i_exact_mem hw q j).mp hj
  rw [i_weight_actual hw L (Fintype.mem_piFinset.mp hx) (hjq.trans_le hq),
    hjq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1/2 : ℝ) ^ mLevel j)]

theorem i_layer_abs_sum {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    {q L : ℕ} (hq : q ≤ L) :
    ∑ x ∈ iLayerGrid w q, |iWeight w L x| = iB w q * |iCoeff w (L - q)| := by
  rw [iLayerGrid, Finset.sum_biUnion (fun _ _ _ _ h => r_HGrid_disjoint h)]
  calc
    _ = ∑ j ∈ iExact w q, ∑ _ ∈ rHGrid j, (1/2 : ℝ) ^ mLevel j * |iCoeff w (L - q)| := by
      apply Finset.sum_congr rfl
      intro j hj
      exact Finset.sum_congr rfl (fun x hx => i_noise_exact_cell hw hq hj hx)
    _ = ∑ j ∈ iExact w q, ((1/2 : ℝ) ^ mLevel j * ((rHGrid j).card : ℝ)) * |iCoeff w (L - q)| := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ = _ := by rw [← Finset.sum_mul, ← i_B_actual_layer_sum]

/-- Math Workspace anchor: h-c52e35b99d1d8562 -/
theorem i_T_convolution {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) (L : ℕ) :
    iT w L = ∑ q ∈ Finset.range (L + 1), iB w q * |iCoeff w (L - q)| := by
  unfold iT
  rw [i_layer_union hw, Finset.sum_biUnion (fun _ _ _ _ h => i_layer_disjoint hw h)]
  exact Finset.sum_congr rfl (fun q hq => i_layer_abs_sum hw (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)))

theorem i_T_reverse {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) (L : ℕ) :
    iT w L = ∑ t ∈ Finset.range (L + 1), iB w (L - t) * |iCoeff w t| := by
  rw [i_T_convolution hw]
  refine Finset.sum_bij' (fun q _ => L - q) (fun t _ => L - t) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_range] at hq ⊢
    change L - q < L + 1
    omega
  · intro t ht
    rw [Finset.mem_range] at ht ⊢
    change L - t < L + 1
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    change L - (L - q) = q
    omega
  · intro t ht
    rw [Finset.mem_range] at ht
    change L - (L - t) = t
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    rw [show L - (L - q) = q by omega]

/-- Math Workspace anchor: h-c52e35b99d1d8562 -/
theorem integer_weighted_noise_complete {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i)
    (L : ℕ) (f : (Fin d → ℝ) → ℂ) {δ : ℝ} (hδ : 0 ≤ δ) :
    iT w L = (∑ x ∈ iGrid w L, |iWeight w L x|) ∧
    (∀ η : (Fin d → ℝ) → ℝ, iRule w L (fun x => f x + (η x : ℂ)) - iRule w L f =
      ((∑ x ∈ iGrid w L, iWeight w L x * η x : ℝ) : ℂ)) ∧
    (∀ η : (Fin d → ℝ) → ℝ, (∀ x ∈ iGrid w L, |η x| ≤ δ) →
      ‖iRule w L (fun x => f x + (η x : ℂ)) - iRule w L f‖ ≤ δ * iT w L) ∧
    (∀ x : Fin d → ℝ, |iRealNoise w L δ x| = δ) ∧
    ‖iRule w L (fun x => f x + (iRealNoise w L δ x : ℂ)) - iRule w L f‖ = δ * iT w L ∧
    IsGreatest (iRealErrors w L f δ) (δ * iT w L) ∧
    iT w L = (∑ q ∈ Finset.range (L + 1), iB w q * |iCoeff w (L - q)|) ∧
    iT w L = (∑ t ∈ Finset.range (L + 1), iB w (L - t) * |iCoeff w t|) :=
  ⟨rfl, i_noise_identity w L f, fun η h => i_noise_bound w L f η h,
    i_noise_sign w L hδ, i_noise_attained w L f hδ, i_noise_maximum w L f hδ,
    i_T_convolution hw L, i_T_reverse hw L⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedNoiseConvolution
