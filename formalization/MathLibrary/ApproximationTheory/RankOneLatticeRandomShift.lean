import MathLibrary.ApproximationTheory.RankOneLatticeDual

namespace MathLibrary.ApproximationTheory.RankOneLatticeRandomShift
open MathLibrary.ApproximationTheory.RankOneLatticeMixedSpace
open MathLibrary.ApproximationTheory.RankOneLatticeNodes
open MathLibrary.ApproximationTheory.RankOneLatticeDual
open MeasureTheory UnitAddTorus
open scoped BigOperators Classical Topology ComplexConjugate
noncomputable section

/-- Math Workspace anchor: h-86b8b5cbb7dbc63e -/
def lShiftCoeff {d : ℕ} (N : ℕ) (z : lFrequency d) (c : lFrequency d → ℂ) (k : lFrequency d) : ℂ :=
  if k∈lDualNonzero N z then c k else 0

/-- Math Workspace anchor: h-86b8b5cbb7dbc63e -/
theorem l_shift_coeff_zero {d : ℕ} (N : ℕ) (z : lFrequency d) (c : lFrequency d → ℂ) :
    lShiftCoeff N z c 0=0 := by simp [lShiftCoeff,lDualNonzero]

/-- Math Workspace anchor: h-86b8b5cbb7dbc63e -/
theorem l_shift_coeff_weighted {d : ℕ} (s : Fin d → ℝ) (N : ℕ) (z : lFrequency d)
    {c : lFrequency d → ℂ} (hc : Summable (fun k => lWeight s k*‖c k‖^2)) :
    Summable (fun k => lWeight s k*‖lShiftCoeff N z c k‖^2) := by
  apply hc.of_nonneg_of_le (fun k => mul_nonneg (l_weight_pos s k).le (sq_nonneg _)) _
  intro k
  by_cases hk : k∈lDualNonzero N z
  · simp [lShiftCoeff,hk]
  · simpa [lShiftCoeff,hk] using mul_nonneg (l_weight_pos s k).le (sq_nonneg ‖c k‖)

/-- Math Workspace anchor: h-86b8b5cbb7dbc63e -/
theorem l_shift_series_pointwise {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {N : ℕ}
    (hN : 0 < N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) (θ : lTorus d) :
    lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)=lSeries (lShiftCoeff N z (mFourierCoeff f)) θ := by
  rw [l_rule_exact_error hN hs z θ f hc,←(l_series_pointwise
    (l_absolute_coeff hs (l_shift_coeff_weighted s N z hc)).1 θ).tsum_eq]
  rw [tsum_subtype (lDualNonzero N z) (fun k => mFourierCoeff f k * mFourier k θ)]
  apply tsum_congr
  intro k
  by_cases hk : k∈lDualNonzero N z <;> simp [lShiftCoeff,hk,Set.indicator]

/-- Math Workspace anchor: h-86b8b5cbb7dbc63e -/
theorem l_shift_error_continuous {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {N : ℕ}
    (hN : 0 < N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) :
    Continuous (fun θ => lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)) := by
  have he : (fun θ => lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)) =
      fun θ => lSeries (lShiftCoeff N z (mFourierCoeff f)) θ :=
    funext (l_shift_series_pointwise hs hN z f hc)
  rw [he]
  exact (lSeries _).continuous

/-- Math Workspace anchor: h-86b8b5cbb7dbc63e -/
theorem l_shift_rule_integrable {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {N : ℕ}
    (hN : 0 < N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) :
    Integrable (fun θ => lRule N z θ f) (lMeasure d) := by
  letI : IsProbabilityMeasure (lMeasure d) := ⟨l_normalized_volume d⟩
  have he : (fun θ => lRule N z θ f) =
      fun θ => lSeries (lShiftCoeff N z (mFourierCoeff f)) θ+(∫ x : lTorus d,f x ∂lMeasure d) := by
    funext θ
    rw [← l_shift_series_pointwise hs hN z f hc θ,sub_add_cancel]
  rw [he]
  exact ((lSeries _).continuous.add continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Math Workspace anchor: h-86b8b5cbb7dbc63e -/
theorem l_shift_error_mean_zero {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {N : ℕ}
    (hN : 0 < N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) :
    (∫ θ : lTorus d, (lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)) ∂lMeasure d)=0 := by
  simp_rw [l_shift_series_pointwise hs hN z f hc]
  rw [l_integral_coeff_zero hs (l_shift_coeff_weighted s N z hc),l_shift_coeff_zero]

/-- Math Workspace anchor: h-86b8b5cbb7dbc63e -/
theorem l_shift_unbiased {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {N : ℕ}
    (hN : 0 < N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) :
    (∫ θ : lTorus d,lRule N z θ f ∂lMeasure d)=∫ x : lTorus d,f x ∂lMeasure d := by
  letI : IsProbabilityMeasure (lMeasure d) := ⟨l_normalized_volume d⟩
  have H := l_shift_error_mean_zero hs hN z f hc
  rw [integral_sub (l_shift_rule_integrable hs hN z f hc) (integrable_const _),integral_const,probReal_univ,one_smul] at H
  exact sub_eq_zero.mp H

/-- Math Workspace anchor: h-86b8b5cbb7dbc63e -/
theorem l_series_parseval {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {c : lFrequency d → ℂ}
    (hc : Summable (fun k => lWeight s k*‖c k‖^2)) :
    (∫ θ : lTorus d,‖lSeries c θ‖^2 ∂lMeasure d)=∑' k,‖c k‖^2 := by
  letI : IsProbabilityMeasure (lMeasure d) := ⟨l_normalized_volume d⟩
  let F : Lp ℂ 2 (lMeasure d) := ContinuousMap.toLp 2 (lMeasure d) ℂ (lSeries c)
  have H := (hasSum_sq_mFourierCoeff F).tsum_eq
  have he (k : lFrequency d) : mFourierCoeff F k=c k := by
    change mFourierCoeff (ContinuousMap.toLp 2 (lMeasure d) ℂ (lSeries c)) k=c k
    exact (mFourierCoeff_toLp (lSeries c) k).trans (l_series_fourier hs hc k)
  simp_rw [he] at H
  calc
    _ = ∫ θ : lTorus d,‖F θ‖^2 ∂lMeasure d := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (𝕜:=ℂ) (p:=2) (lMeasure d) (lSeries c)] with θ hθ
      change F θ=lSeries c θ at hθ
      rw [hθ]
    _ = _ := H.symm

/-- Math Workspace anchor: h-86b8b5cbb7dbc63e -/
theorem l_shift_mse {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i) {N : ℕ}
    (hN : 0 < N) (z : lFrequency d) (f : C(lTorus d,ℂ))
    (hc : Summable (fun k => lWeight s k*‖mFourierCoeff f k‖^2)) :
    (∫ θ : lTorus d, ‖lRule N z θ f-(∫ x : lTorus d,f x ∂lMeasure d)‖^2 ∂lMeasure d) =
      ∑' k : ↥(lDualNonzero N z),‖mFourierCoeff f k‖^2 := by
  simp_rw [l_shift_series_pointwise hs hN z f hc]
  rw [l_series_parseval hs (l_shift_coeff_weighted s N z hc),tsum_subtype (lDualNonzero N z) (fun k => ‖mFourierCoeff f k‖^2)]
  apply tsum_congr
  intro k
  by_cases hk : k∈lDualNonzero N z <;> simp [lShiftCoeff,hk,Set.indicator]

/-- Math Workspace anchor: h-86b8b5cbb7dbc63e -/
theorem l_shift_node_displacement {d : ℕ} (N : ℕ) (z : lFrequency d) (θ : lTorus d) (a b : ℕ) :
    lNode N z θ b-lNode N z θ a = lNode N z 0 b-lNode N z 0 a := by
  funext i
  simp only [Pi.sub_apply,lNode,Pi.zero_apply,zero_add]
  abel

/-- Math Workspace anchor: h-86b8b5cbb7dbc63e -/
theorem l_shift_dual_mode_same {d : ℕ} {N : ℕ} (hN : 0 < N) (z : lFrequency d)
    (k : ↥(lDualNonzero N z)) (θ : lTorus d) (a : ℕ) :
    mFourier k.val (lNode N z θ a)=mFourier k.val θ := by
  rw [l_node_mode,(l_root_eq_one hN z k.val).mpr k.property.1,one_pow,mul_one]

/-- Math Workspace anchor: h-86b8b5cbb7dbc63e -/
theorem l_single_mode_mean_zero {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {k : lFrequency d} (hk : k≠0) :
    (∫ θ : lTorus d,mFourier k θ ∂lMeasure d)=0 := by
  let c : lFrequency d → ℂ := fun j => if j=k then 1 else 0
  have hc : Summable (fun j => lWeight s j*‖c j‖^2) := by
    apply (hasSum_ite_eq k (lWeight s k)).summable.congr
    intro j
    by_cases hj : j=k <;> simp [c,hj]
  have hseries : lSeries c=mFourier k := by
    unfold lSeries
    rw [tsum_eq_single k]
    · simp [c]
    · intro b hb
      rw [show c b=0 by simp [c,hb]]
      exact zero_smul ℂ (mFourier b)
  rw [←hseries,l_integral_coeff_zero hs hc]
  simp [c,Ne.symm hk]

/-- Math Workspace anchor: h-86b8b5cbb7dbc63e -/
theorem l_shift_dual_mode_covariance {d : ℕ} {s : Fin d → ℝ} (hs : ∀ i,1/2 < s i)
    {N : ℕ} (hN : 0 < N) (z : lFrequency d) (k : ↥(lDualNonzero N z)) (a b : ℕ) :
    (∫ θ : lTorus d,mFourier k.val (lNode N z θ a) ∂lMeasure d)=0 ∧
    (∫ θ : lTorus d,mFourier k.val (lNode N z θ b) ∂lMeasure d)=0 ∧
    (∫ θ : lTorus d,conj (mFourier k.val (lNode N z θ a))*mFourier k.val (lNode N z θ b) ∂lMeasure d)=1 := by
  letI : IsProbabilityMeasure (lMeasure d) := ⟨l_normalized_volume d⟩
  simp_rw [l_shift_dual_mode_same hN z k]
  have hm := l_single_mode_mean_zero hs k.property.2
  refine ⟨hm,hm,?_⟩
  have he (θ : lTorus d) : conj (mFourier k.val θ)*mFourier k.val θ=1 := by
    rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,l_mode_point_norm]
    norm_num
  simp_rw [he]
  rw [integral_const,probReal_univ,one_smul]

end
end MathLibrary.ApproximationTheory.RankOneLatticeRandomShift
