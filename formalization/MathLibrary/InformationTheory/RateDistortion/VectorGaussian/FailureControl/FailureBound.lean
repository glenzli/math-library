import MathLibrary.InformationTheory.RateDistortion.VectorGaussian.FailureControl.GaussianMoments

/-!
# A bound for the zero-output rule on an arbitrary failure event
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set Filter

namespace MathLibrary.InformationTheory.RateDistortion.VectorGaussian

noncomputable section

theorem zeroFallback_event_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : Ω → ℝ) (hZ : MemLp Z 2 μ) (hZ₀ : 0 ≤ᵐ[μ] Z)
    (A : Set Ω) (hA : MeasurableSet A) :
    (∫ w in A, Z w ∂μ) ≤ Real.sqrt (∫ w, (Z w)^2 ∂μ) * Real.sqrt (μ.real A) := by
  let J : Ω → ℝ := A.indicator (fun _ => 1)
  have hJ : MemLp J 2 μ := memLp_indicator_const _ hA _ (Or.inr (measure_ne_top _ _))
  have hJ₀ : 0 ≤ᵐ[μ] J := .of_forall fun w => indicator_nonneg (fun _ _ => zero_le_one) w
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hZ₀ hJ₀
    (by norm_num; exact hZ) (by norm_num; exact hJ)
  have hmul : (fun w => Z w * J w) = A.indicator Z := by
    funext w
    by_cases hw : w ∈ A <;> simp [J, hw]
  have hsquare : (fun w => J w ^ (2:ℕ)) = J := by
    funext w
    by_cases hw : w ∈ A <;> simp [J, hw]
  have hJI : (∫ w, J w ∂μ) = μ.real A := by
    rw [show J = A.indicator (fun _ : Ω => (1:ℝ)) from rfl, integral_indicator hA, setIntegral_const]
    simp
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  rw [hmul, integral_indicator hA, hsquare, hJI] at h
  exact h

/-- Math Workspace anchor: #h-52c7f5b059054031

Both the exact second moment and the failure contribution use the actual
independent Gaussian samples. The failure event may depend on all of them. -/
theorem iid_gaussian_zeroFallback_exact {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (v : ℝ≥0)
    (hX : ∀ i, HasLaw (X i) (gaussianReal 0 v) μ) (hInd : iIndepFun X μ)
    (A : Set Ω) (hA : MeasurableSet A) :
    (∫ w, (empiricalEnergy X w)^2 ∂μ) = (v:ℝ)^2*(1+2/(n:ℝ)) ∧
      (∫ w in A, empiricalEnergy X w ∂μ) ≤
        (v:ℝ)*Real.sqrt (1+2/(n:ℝ))*Real.sqrt (μ.real A) := by
  have hM := iid_gaussian_empiricalEnergy_second_moment hn X v hX hInd
  refine ⟨hM, ?_⟩
  have h := zeroFallback_event_bound μ (empiricalEnergy X)
    (empiricalEnergy_memLp X v hX) (.of_forall (empiricalEnergy_nonneg X)) A hA
  rw [hM, Real.sqrt_mul (sq_nonneg (v:ℝ)), Real.sqrt_sq (NNReal.coe_nonneg v)] at h
  exact h

end

end MathLibrary.InformationTheory.RateDistortion.VectorGaussian
