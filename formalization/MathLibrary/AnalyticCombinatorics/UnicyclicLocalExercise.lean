import MathLibrary.AnalyticCombinatorics.UnicyclicHalfNormal

namespace MathLibrary.AnalyticCombinatorics
open Filter
open scoped Classical Topology
noncomputable section

/-- The actual integer length floor(2 sqrt n) from the exercise. Math Workspace anchor: h-577ea06062f5e32f -/
def unicyclicTwiceSqrtLength (n : ℕ) : ℕ := ⌊(2:ℝ)*Real.sqrt (n:ℝ)⌋₊

/-- Math Workspace anchor: h-577ea06062f5e32f -/
theorem unicyclicTwiceSqrtLength_valid :
    ∀ᶠ n in atTop,3≤unicyclicTwiceSqrtLength n ∧ unicyclicTwiceSqrtLength n≤n := by
  filter_upwards [unicyclicSqrt_tendsto.eventually_ge_atTop (2:ℝ)] with n hn
  constructor
  · unfold unicyclicTwiceSqrtLength
    apply Nat.le_floor
    norm_num
    linarith
  · unfold unicyclicTwiceSqrtLength
    apply Nat.floor_le_of_le
    calc
      _ ≤ Real.sqrt (n:ℝ)*Real.sqrt (n:ℝ) :=
        mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)
      _ = n := Real.mul_self_sqrt (by positivity)

/-- Rounding really does give the proposed scaled limit. Math Workspace anchor: h-577ea06062f5e32f -/
theorem unicyclicTwiceSqrtLength_scaled :
    Tendsto (fun n => unicyclicScaledLength n (unicyclicTwiceSqrtLength n)) atTop (𝓝 2) := by
  have hi : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp unicyclicSqrt_tendsto
  have hl : Tendsto (fun n : ℕ => 2-(Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 2) := by
    simpa using tendsto_const_nhds.sub hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hp : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
    unfold unicyclicScaledLength
    apply (le_div_iff₀ hp).2
    rw [sub_mul,inv_mul_cancel₀ hp.ne']
    have h := Nat.lt_floor_add_one (2*Real.sqrt (n:ℝ))
    unfold unicyclicTwiceSqrtLength
    linarith
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hp : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.2 (by positivity)
    unfold unicyclicScaledLength unicyclicTwiceSqrtLength
    apply (div_le_iff₀ hp).2
    exact Nat.floor_le (by positivity)

/-- Math Workspace anchor: h-577ea06062f5e32f -/
theorem unicyclicTwiceSqrtLength_exponent :
    Tendsto (fun n : ℕ => (unicyclicTwiceSqrtLength n:ℝ)^2/(2*(n:ℝ))) atTop (𝓝 2) := by
  have h := (unicyclicTwiceSqrtLength_scaled.pow 2).div_const 2
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  dsimp [unicyclicScaledLength]
  rw [div_pow,Real.sq_sqrt (by positivity)]
  ring

/-- Direct product estimate supplies the numerator of the local probability. Math Workspace anchor: h-577ea06062f5e32f -/
theorem unicyclicTwiceSqrtLength_weight :
    Tendsto (fun n => realUnicyclicWeight n (unicyclicTwiceSqrtLength n)) atTop
      (𝓝 (Real.exp (-2))) := by
  have h := unicyclicWeight_tendsto_scaled unicyclicTwiceSqrtLength 2 (by norm_num)
    (unicyclicTwiceSqrtLength_valid.mono fun _ h => h.1) unicyclicTwiceSqrtLength_scaled
  norm_num at h
  exact h

/-- Math Workspace anchor: h-577ea06062f5e32f -/
theorem unicyclicTwiceSqrtLength_local_probability :
    Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)*unicyclicActualLengthMass n (unicyclicTwiceSqrtLength n))
      atTop (𝓝 (Real.sqrt (2/Real.pi)*Real.exp (-2))) := by
  have h := unicyclicHalfNormal_local unicyclicTwiceSqrtLength 2 (by norm_num)
    (unicyclicTwiceSqrtLength_valid.mono fun _ h => h.1) unicyclicTwiceSqrtLength_scaled
  norm_num at h
  simpa only [Real.sqrt_div (by norm_num : 0≤(2:ℝ))] using h

/-- Fixed length three is on the x=0 boundary, not x=2. Math Workspace anchor: h-577ea06062f5e32f -/
theorem unicyclicThree_scaled :
    Tendsto (fun n => unicyclicScaledLength n 3) atTop (𝓝 0) := by
  unfold unicyclicScaledLength
  exact tendsto_const_nhds.div_atTop unicyclicSqrt_tendsto

/-- Math Workspace anchor: h-577ea06062f5e32f -/
theorem unicyclicThree_weight :
    Tendsto (fun n => realUnicyclicWeight n 3) atTop (𝓝 1) := by
  have h := unicyclicWeight_tendsto_scaled (fun _ => 3) 0 (by norm_num)
    (Filter.Eventually.of_forall (fun _ => le_rfl)) unicyclicThree_scaled
  simpa using h

/-- Math Workspace anchor: h-577ea06062f5e32f -/
theorem unicyclicThree_local_probability :
    Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)*unicyclicActualLengthMass n 3) atTop
      (𝓝 (Real.sqrt (2/Real.pi))) := by
  have h := unicyclicHalfNormal_local (fun _ => 3) 0 (by norm_num)
    (Filter.Eventually.of_forall (fun _ => le_rfl)) unicyclicThree_scaled
  simpa using h

end
end MathLibrary.AnalyticCombinatorics
