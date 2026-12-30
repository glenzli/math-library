import MathLibrary.FunctionalAnalysis.L2CoordinateLimits
import MathLibrary.FunctionalAnalysis.L2DiagonalWeakNull
import MathLibrary.FunctionalAnalysis.ConvexEnergyGap

set_option autoImplicit false
noncomputable section
open Filter Set
open scoped Topology ENNReal BigOperators InnerProductSpace
namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]
local notation "ℓ₂" => lp (fun _ : ℕ => 𝕜) 2

private def invWeight (j : ℕ) : ℝ := 1/((j:ℝ)+1)
private theorem invWeight_pos (j : ℕ) : 0 < invWeight j := by unfold invWeight; positivity
private theorem invWeight_le_one (j : ℕ) : invWeight j ≤ 1 := by
  unfold invWeight
  apply (div_le_iff₀ (by positivity)).mpr
  have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
  linarith

/-- Actual bounded operator T_j=1/j, with positive coordinates indexed from zero. -/
def l2InverseMeasurement : ℓ₂ →L[𝕜] ℓ₂ :=
  l2DiagonalOperator (fun j => (invWeight j : 𝕜)) 1 (fun j => by
    rw [RCLike.norm_ofReal, abs_of_pos (invWeight_pos j)]
    exact invWeight_le_one j)

theorem l2InverseMeasurement_contracts (u : ℓ₂) : ‖l2InverseMeasurement u‖ ≤ ‖u‖ := by
  simpa only [l2InverseMeasurement, one_mul] using
    l2DiagonalValue_norm_le (fun j => (invWeight j : 𝕜)) 1
      (fun j => by rw [RCLike.norm_ofReal, abs_of_pos (invWeight_pos j)]; exact invWeight_le_one j) u

theorem l2InverseMeasurement_apply (u : ℓ₂) (j : ℕ) :
    l2InverseMeasurement u j = (invWeight j : 𝕜) * u j := rfl

def l2InversePrefixOnes (N : ℕ) : ℓ₂ :=
  ∑ j ∈ Finset.range N, lp.single 2 j (1 : 𝕜)

theorem l2InversePrefixOnes_apply (N j : ℕ) :
    l2InversePrefixOnes (𝕜 := 𝕜) N j = if j < N then 1 else 0 := by
  classical
  simp only [l2InversePrefixOnes, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single, Finset.mem_range]

theorem l2InversePrefixOnes_norm (N : ℕ) :
    ‖l2InversePrefixOnes (𝕜 := 𝕜) N‖ = Real.sqrt (N:ℝ) := by
  have h := lp.norm_sum_single (p := 2) (by norm_num) (fun _ : ℕ => (1 : 𝕜)) (Finset.range N)
  have h' : ‖l2InversePrefixOnes (𝕜 := 𝕜) N‖ ^ 2 = (N:ℝ) := by
    simpa [l2InversePrefixOnes, ENNReal.toReal_ofNat, Real.rpow_two] using h
  rw [← h', Real.sqrt_sq (norm_nonneg _)]

theorem l2InversePrefix_measurement (N : ℕ) :
    l2InverseMeasurement (l2InversePrefixOnes (𝕜 := 𝕜) N) = l2Prefix l2ReciprocalTest N := by
  classical
  apply lp.ext
  funext j
  rw [l2InverseMeasurement_apply, l2InversePrefixOnes_apply]
  simp only [l2Prefix, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single,
    Finset.mem_range, l2ReciprocalTest_apply, invWeight]
  split <;> simp

theorem l2InversePrefix_fit_tail (N : ℕ) :
    ‖l2InverseMeasurement (l2InversePrefixOnes (𝕜 := 𝕜) N) - l2ReciprocalTest‖ ^ 2 =
      ∑' j : ℕ, invWeight (j+N)^2 := by
  classical
  let y := l2InverseMeasurement (l2InversePrefixOnes (𝕜 := 𝕜) N) - l2ReciprocalTest
  have hzero (j : ℕ) (hj : j < N) : y j = 0 := by
    change l2InverseMeasurement (l2InversePrefixOnes (𝕜 := 𝕜) N) j - l2ReciprocalTest j = 0
    rw [l2InverseMeasurement_apply, l2InversePrefixOnes_apply, if_pos hj, mul_one]
    exact sub_self _
  have htail (j : ℕ) : ‖y (j+N)‖ ^ 2 = invWeight (j+N)^2 := by
    change ‖l2InverseMeasurement (l2InversePrefixOnes (𝕜 := 𝕜) N) (j+N) - l2ReciprocalTest (j+N)‖ ^ 2 = _
    rw [l2InverseMeasurement_apply, l2InversePrefixOnes_apply, if_neg (by omega), mul_zero, zero_sub,
      norm_neg, l2ReciprocalTest_apply, RCLike.norm_ofReal, abs_of_pos (by positivity)]
    rfl
  have hhead : ∑ j ∈ Finset.range N, ‖y j‖ ^ 2 = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j (Finset.mem_range.mp hj), norm_zero]; norm_num
  change ‖y‖ ^ 2 = _
  rw [l2Norm_sq_eq_tsum, ← (l2SquaredCoordinates_summable y).sum_add_tsum_nat_add N, hhead, zero_add]
  exact tsum_congr htail

theorem l2InversePrefix_fit_tends_zero :
    Tendsto (fun N => ‖l2InverseMeasurement (l2InversePrefixOnes (𝕜 := 𝕜) N) - l2ReciprocalTest‖ ^ 2)
      atTop (𝓝 0) := by
  have h := ((l2Prefix_tendsto (l2ReciprocalTest (𝕜 := 𝕜))).sub
    (tendsto_const_nhds (x := l2ReciprocalTest (𝕜 := 𝕜)))).norm.pow 2
  simpa only [l2InversePrefix_measurement, sub_self, norm_zero, zero_pow (by decide : (2:ℕ) ≠ 0)] using h

theorem l2Inverse_no_exact_fit (u : ℓ₂) :
    l2InverseMeasurement u ≠ l2ReciprocalTest := by
  intro h
  have hall (j : ℕ) : u j = 1 := by
    have hj := congrArg (fun x : ℓ₂ => x j) h
    change (invWeight j : 𝕜) * u j = (invWeight j : 𝕜) at hj
    have hn : (invWeight j : 𝕜) ≠ 0 := by exact_mod_cast (invWeight_pos j).ne'
    exact mul_left_cancel₀ hn (hj.trans (mul_one _).symm)
  obtain ⟨N,hN⟩ := exists_nat_gt (‖u‖^2)
  have hf := (l2SquaredCoordinates_summable u).sum_le_tsum (Finset.range N)
    (fun _ _ => sq_nonneg _)
  rw [← l2Norm_sq_eq_tsum] at hf
  simp [hall] at hf
  linarith

/-- The actual infimum is zero and no vector achieves it; actual truncations
have norm sqrt N and hence cannot have a uniform bound.
Math Workspace anchor: h-b162ea9e10684d32 误差可趋于零却没有最小点 -/
theorem l2Inverse_fit_infimum :
    sInf (Set.range (fun u : ℓ₂ => ‖l2InverseMeasurement u-l2ReciprocalTest‖^2)) = 0 ∧
    (∀ u : ℓ₂, 0 < ‖l2InverseMeasurement u-l2ReciprocalTest‖^2) ∧
    ¬ BddAbove (Set.range (fun N => ‖l2InversePrefixOnes (𝕜 := 𝕜) N‖)) := by
  let S := Set.range (fun u : ℓ₂ => ‖l2InverseMeasurement u-l2ReciprocalTest‖^2)
  have hb : BddBelow S := ⟨0, by rintro _ ⟨u,rfl⟩; exact sq_nonneg _⟩
  have hne : S.Nonempty := ⟨_, Set.mem_range_self (0 : ℓ₂)⟩
  have h0 : 0 ≤ sInf S := le_csInf hne (by rintro _ ⟨u,rfl⟩; exact sq_nonneg _)
  have hle : sInf S ≤ 0 := ge_of_tendsto l2InversePrefix_fit_tends_zero
    (Eventually.of_forall fun N => csInf_le hb (Set.mem_range_self (l2InversePrefixOnes (𝕜 := 𝕜) N)))
  refine ⟨le_antisymm hle h0, fun u => ?_, ?_⟩
  · have hn := sub_ne_zero.mpr (l2Inverse_no_exact_fit u)
    exact sq_pos_of_pos (norm_pos_iff.mpr hn)
  · rintro ⟨B,hB⟩
    obtain ⟨N,hN⟩ := exists_nat_gt (B^2)
    have h := hB (Set.mem_range_self N)
    rw [l2InversePrefixOnes_norm] at h
    have hs := Real.sq_sqrt (show 0 ≤ (N:ℝ) by positivity)
    have h0 : 0 ≤ B := (Real.sqrt_nonneg _).trans h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg h0 (Real.sqrt_nonneg (N:ℝ)))]

private def inverseMinCoordinate (lam : ℝ) (j : ℕ) : ℝ :=
  1/(1+lam*((j:ℝ)+1)^2)

private theorem inverseMinCoordinate_pos (lam : ℝ) (hlam : 0 < lam) (j : ℕ) :
    0 < inverseMinCoordinate lam j := by unfold inverseMinCoordinate; positivity

theorem inverseMinCoordinate_bound (lam : ℝ) (hlam : 0 < lam) (j : ℕ) :
    inverseMinCoordinate lam j ≤ 1/(lam*((j:ℝ)+1)^2) := by
  unfold inverseMinCoordinate
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

def l2InverseMinimizer (lam : ℝ) (hlam : 0 < lam) : ℓ₂ := by
  refine ⟨fun j => (inverseMinCoordinate lam j : 𝕜), memℓp_gen ?_⟩
  have h := (l2SquaredCoordinates_summable (l2ReciprocalTest (𝕜 := 𝕜))).mul_left ((1/lam)^2)
  have hsum : Summable (fun j : ℕ => ‖(inverseMinCoordinate lam j : 𝕜)‖^2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => by
      rw [RCLike.norm_ofReal, abs_of_pos (inverseMinCoordinate_pos lam hlam j),
        l2ReciprocalTest_apply, RCLike.norm_ofReal, abs_of_nonneg (by positivity), ← mul_pow]
      apply pow_le_pow_left₀ (inverseMinCoordinate_pos lam hlam j).le
      apply (inverseMinCoordinate_bound lam hlam j).trans
      have hj : 1 ≤ (j:ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      apply (div_le_iff₀ (by positivity : 0 < lam*((j:ℝ)+1)^2)).mpr
      field_simp
      nlinarith ) h
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hsum

theorem l2InverseMinimizer_apply (lam : ℝ) (hlam : 0 < lam) (j : ℕ) :
    l2InverseMinimizer (𝕜 := 𝕜) lam hlam j = ((1/(1+lam*((j:ℝ)+1)^2):ℝ):𝕜) := rfl

/-- Exact original square completion in either the real or complex scalar field. -/
theorem inverseCoordinate_square_completion (lam : ℝ) (hlam : 0 < lam) (j : ℕ) (z : 𝕜) :
    invWeight j^2 * ‖z-1‖^2 + lam*‖z‖^2 =
      (invWeight j^2+lam)*‖z-(inverseMinCoordinate lam j : 𝕜)‖^2 +
        lam/(1+lam*((j:ℝ)+1)^2) := by
  rw [← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def', ← RCLike.normSq_eq_def',
    RCLike.normSq_sub, RCLike.normSq_sub]
  simp only [map_one, mul_one, RCLike.conj_ofReal, RCLike.re_mul_ofReal,
    RCLike.normSq_eq_def', RCLike.norm_ofReal,
    abs_of_pos (inverseMinCoordinate_pos lam hlam j)]
  unfold invWeight inverseMinCoordinate
  field_simp
  ring

private theorem l2InverseEnergy_tsum (lam : ℝ) (u : ℓ₂) :
    regularizedQuadraticEnergy l2InverseMeasurement l2ReciprocalTest lam u =
    ∑' j : ℕ, (invWeight j^2 * ‖u j - 1‖^2 + lam*‖u j‖^2) := by
  have hr (j : ℕ) : ((l2InverseMeasurement u-l2ReciprocalTest : ℓ₂)) j =
      (invWeight j : 𝕜)*(u j-1) := by
    change l2InverseMeasurement u j-l2ReciprocalTest j = _
    rw [l2InverseMeasurement_apply, l2ReciprocalTest_apply, mul_sub, mul_one]
    rfl
  have he (j : ℕ) : ‖((l2InverseMeasurement u-l2ReciprocalTest : ℓ₂)) j‖^2 =
      invWeight j^2 * ‖u j-1‖^2 := by
    rw [hr, norm_mul, mul_pow, RCLike.norm_ofReal, abs_of_pos (invWeight_pos j)]
  unfold regularizedQuadraticEnergy
  rw [l2Norm_sq_eq_tsum, l2Norm_sq_eq_tsum u, ← tsum_mul_left,
    ← (l2SquaredCoordinates_summable (l2InverseMeasurement u-l2ReciprocalTest)).tsum_add
      ((l2SquaredCoordinates_summable u).mul_left lam)]
  exact tsum_congr (fun j => by rw [he])

private theorem l2InverseEnergy_summable (lam : ℝ) (u : ℓ₂) :
    Summable (fun j : ℕ => invWeight j^2 * ‖u j-1‖^2 + lam*‖u j‖^2) := by
  have h := (l2SquaredCoordinates_summable (l2InverseMeasurement u-l2ReciprocalTest)).add
    ((l2SquaredCoordinates_summable u).mul_left lam)
  apply h.congr
  intro j
  have hr : ((l2InverseMeasurement u-l2ReciprocalTest : ℓ₂)) j =
      (invWeight j : 𝕜)*(u j-1) := by
    change l2InverseMeasurement u j-l2ReciprocalTest j = _
    rw [l2InverseMeasurement_apply, l2ReciprocalTest_apply, mul_sub, mul_one]
    rfl
  rw [hr, norm_mul, mul_pow, RCLike.norm_ofReal, abs_of_pos (invWeight_pos j)]

/-- Actual original energy at a square-summable vector. -/
def l2InverseEnergy (lam : ℝ) (u : ℓ₂) : ℝ :=
  regularizedQuadraticEnergy (l2InverseMeasurement (𝕜 := 𝕜)) (l2ReciprocalTest (𝕜 := 𝕜)) lam u

/-- The explicit coordinate vector minimizes the actual energy.
Math Workspace anchor: h-b162ea9e10684d32 误差可趋于零却没有最小点 -/
theorem l2Inverse_regularized_min (lam : ℝ) (hlam : 0 < lam) (v : ℓ₂) :
    l2InverseEnergy (𝕜 := 𝕜) lam (l2InverseMinimizer (𝕜 := 𝕜) lam hlam) ≤ l2InverseEnergy lam v := by
  let u : ℓ₂ := l2InverseMinimizer lam hlam
  change l2InverseEnergy lam u ≤ l2InverseEnergy lam v
  unfold l2InverseEnergy
  rw [l2InverseEnergy_tsum, l2InverseEnergy_tsum]
  apply (l2InverseEnergy_summable lam u).tsum_le_tsum _ (l2InverseEnergy_summable lam v)
  intro j
  rw [inverseCoordinate_square_completion lam hlam, inverseCoordinate_square_completion lam hlam]
  change (invWeight j^2+lam)*‖(inverseMinCoordinate lam j : 𝕜)-(inverseMinCoordinate lam j : 𝕜)‖^2 + _ ≤ _
  simp only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add]
  exact le_add_of_nonneg_left (mul_nonneg (by positivity) (sq_nonneg _))

/-- No distinct vector can minimize this actual energy.
Math Workspace anchor: h-b162ea9e10684d32 误差可趋于零却没有最小点 -/
theorem l2Inverse_regularized_unique (lam : ℝ) (hlam : 0 < lam) (v : ℓ₂)
    (hv : ∀ w : ℓ₂, l2InverseEnergy lam v ≤ l2InverseEnergy lam w) :
    v = l2InverseMinimizer lam hlam := by
  let u : ℓ₂ := l2InverseMinimizer lam hlam
  have hu (j : ℕ) : u j = (inverseMinCoordinate lam j : 𝕜) := rfl
  have hle (j : ℕ) : invWeight j^2*‖u j-1‖^2+lam*‖u j‖^2 ≤
      invWeight j^2*‖v j-1‖^2+lam*‖v j‖^2 := by
    rw [inverseCoordinate_square_completion lam hlam, inverseCoordinate_square_completion lam hlam, hu]
    simp only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add]
    exact le_add_of_nonneg_left (mul_nonneg (by positivity) (sq_nonneg _))
  apply lp.ext
  funext j
  by_contra hn
  have hpos : 0 < ‖v j-(inverseMinCoordinate lam j : 𝕜)‖ := by
    apply norm_pos_iff.mpr
    rw [← hu]
    exact sub_ne_zero.mpr hn
  have hstrict : invWeight j^2*‖u j-1‖^2+lam*‖u j‖^2 <
      invWeight j^2*‖v j-1‖^2+lam*‖v j‖^2 := by
    rw [inverseCoordinate_square_completion lam hlam, inverseCoordinate_square_completion lam hlam, hu]
    simp only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add]
    exact lt_add_of_pos_left _ (mul_pos (by positivity) (sq_pos_of_pos hpos))
  have h := Summable.tsum_lt_tsum hle hstrict (l2InverseEnergy_summable lam u) (l2InverseEnergy_summable lam v)
  have hd := hv u
  unfold l2InverseEnergy at hd
  rw [l2InverseEnergy_tsum, l2InverseEnergy_tsum] at hd
  exact (not_lt_of_ge hd) h

end MathLibrary.FunctionalAnalysis
