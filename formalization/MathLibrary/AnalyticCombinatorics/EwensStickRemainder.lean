import MathLibrary.AnalyticCombinatorics.EwensBetaBinomialMoments
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.HasLaw

namespace MathLibrary.AnalyticCombinatorics
open MeasureTheory ProbabilityTheory Finset
open scoped Classical
noncomputable section

/-- Actual remainder after k independent Beta stick cuts.
Math Workspace anchor: h-ea2d95e1edfe94aa -/
def stickBetaRemainder {Ω : Type*} {k : ℕ} (B : Fin k → Ω → ℝ) (ω : Ω) : ℝ :=
  ∏ i, (1-B i ω)

/-- The complement moment in the true Beta(1,θ) law.
Math Workspace anchor: h-ea2d95e1edfe94aa -/
theorem stickBeta_complement_mean (θ : ℝ) (ht : 0<θ) :
    (∫ x : ℝ, 1-x ∂betaMeasure 1 θ) = θ/(θ+1) := by
  letI : IsProbabilityMeasure (betaMeasure 1 θ) := isProbabilityMeasureBeta (by norm_num) ht
  have hi : Integrable (fun x : ℝ => x) (betaMeasure 1 θ) := by
    apply Integrable.of_bound (C:=1) (by fun_prop)
    filter_upwards [betaBinomial_support 1 θ] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1.le]
    exact hx.2.le
  rw [integral_sub (integrable_const 1) hi,(betaBinomial_betaOneMoments θ ht).1]
  simp only [integral_const,probReal_univ,one_smul]
  field_simp
  ring

/-- Any independent true Beta coordinates satisfy the actual remainder mean and Markov bound.
Math Workspace anchor: h-ea2d95e1edfe94aa -/
theorem stickBeta_remainder_exercise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ) (θ : ℝ) (ht : 0<θ)
    (B : Fin k → Ω → ℝ) (hB : iIndepFun B P)
    (law : ∀ i, HasLaw (B i) (betaMeasure 1 θ) P) (ε : ℝ) (he : 0<ε) :
    (∫ ω, stickBetaRemainder B ω ∂P) = (θ/(θ+1))^k ∧
    P.real {ω | ε≤stickBetaRemainder B ω} ≤ min 1 ((θ/(θ+1))^k/ε) := by
  have hs : ∀ i, ∀ᵐ ω ∂P, 0<B i ω ∧ B i ω<1 := by
    intro i
    exact ((law i).ae_iff (by fun_prop : Measurable (fun x : ℝ => 0<x ∧ x<1))).2
      (betaBinomial_support 1 θ)
  have hr : ∀ᵐ ω ∂P, 0≤stickBetaRemainder B ω ∧ stickBetaRemainder B ω≤1 := by
    filter_upwards [ae_all_iff.2 hs] with ω hω
    unfold stickBetaRemainder
    exact ⟨prod_nonneg (fun i _ => by linarith [(hω i).2]),
      Finset.prod_le_one (fun i _ => by linarith [(hω i).2])
        (fun i _ => by linarith [(hω i).1])⟩
  have hmeas : ∀ i, AEStronglyMeasurable (fun ω => 1-B i ω) P := by
    intro i
    exact aestronglyMeasurable_const.sub (law i).aemeasurable.aestronglyMeasurable
  have hint : Integrable (stickBetaRemainder B) P := by
    apply Integrable.of_bound (C:=1)
    · unfold stickBetaRemainder
      exact Finset.aestronglyMeasurable_fun_prod univ (fun i _ => hmeas i)
    · filter_upwards [hr] with ω hω
      rw [Real.norm_eq_abs,abs_of_nonneg hω.1]
      exact hω.2
  have hmarg : ∀ i : Fin k, (∫ ω, 1-B i ω ∂P)=θ/(θ+1) := by
    intro i
    have h := (law i).integral_comp (f:=fun x : ℝ => 1-x) (by fun_prop)
    change (∫ ω, 1-B i ω ∂P) = _ at h
    exact h.trans (stickBeta_complement_mean θ ht)
  have hm : (∫ ω, stickBetaRemainder B ω ∂P)=(θ/(θ+1))^k := by
    unfold stickBetaRemainder
    rw [hB.integral_fun_prod_comp (fun i => (law i).aemeasurable)
      (f:=fun _ (x : ℝ) => 1-x) (fun _ => by fun_prop)]
    simp_rw [hmarg]
    simp [div_pow]
  refine ⟨hm,le_min ?_ ?_⟩
  · calc
      _ ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := probReal_univ
  · have hmarkov := mul_meas_ge_le_integral_of_nonneg (hr.mono (fun _ h => h.1)) hint ε
    rw [hm] at hmarkov
    exact (le_div_iff₀ he).2 (by simpa [mul_comm] using hmarkov)

/-- Concrete product model realizes independent Beta cuts, including empty k.
Math Workspace anchor: h-ea2d95e1edfe94aa -/
theorem stickBeta_product_exercise (k : ℕ) (θ : ℝ) (ht : 0<θ) (ε : ℝ) (he : 0<ε) :
    let P := Measure.pi (fun _ : Fin k => betaMeasure 1 θ)
    (∫ ω : Fin k → ℝ, stickBetaRemainder (fun i v => v i) ω ∂P)=(θ/(θ+1))^k ∧
    P.real {ω | ε≤stickBetaRemainder (fun i v => v i) ω} ≤ min 1 ((θ/(θ+1))^k/ε) := by
  letI : IsProbabilityMeasure (betaMeasure 1 θ) := isProbabilityMeasureBeta (by norm_num) ht
  letI hprob (i : Fin k) : IsProbabilityMeasure ((fun _ : Fin k => betaMeasure 1 θ) i) :=
    isProbabilityMeasureBeta (by norm_num) ht
  dsimp only
  apply stickBeta_remainder_exercise _ k θ ht
  · exact iIndepFun_pi (X:=fun _ (x:ℝ) => x) (fun _ => aemeasurable_id)
  · intro i
    exact (measurePreserving_eval (fun _ : Fin k => betaMeasure 1 θ) i).hasLaw
  · exact he

end
end MathLibrary.AnalyticCombinatorics
