import MathLibrary.OpticalCoherence.SplitExposurePhotocount
import Mathlib.Data.Nat.Choose.Sum

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory BigOperators

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Binomial allocation coefficient for a fixed pair of detector counts. -/
def splitExposureBinomialMass (η₁ η₂ : NNReal) (k l : ℕ) : ℝ :=
  (Nat.choose (k + l) k : ℝ) * ((η₁ : ℝ) / ((η₁ + η₂ : NNReal) : ℝ)) ^ k *
    ((η₂ : ℝ) / ((η₁ + η₂ : NNReal) : ℝ)) ^ l

private theorem poisson_split_kernel_factor (η₁ η₂ q : NNReal) (hη : 0 < η₁ + η₂) (k l : ℕ) :
    poissonPMFReal (η₁ * q) k * poissonPMFReal (η₂ * q) l =
      splitExposureBinomialMass η₁ η₂ k l * poissonPMFReal ((η₁ + η₂) * q) (k + l) := by
  have hGain : (η₁ : ℝ) + (η₂ : ℝ) ≠ 0 := by exact_mod_cast hη.ne'
  have hK : (k.factorial : ℝ) ≠ 0 := by positivity
  have hL : (l.factorial : ℝ) ≠ 0 := by positivity
  have hC : 0 < (Nat.choose (k + l) k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : k ≤ k + l)
  have hFactor : (Nat.choose (k + l) k : ℝ) * (k.factorial : ℝ) * (l.factorial : ℝ) =
      ((k + l).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := k + l) (k := k) (by omega)
    rw [show k + l - k = l by omega] at h
    exact_mod_cast h
  have hExp : Real.exp (-(((η₁ : ℝ) + (η₂ : ℝ)) * (q : ℝ))) =
      Real.exp (-((η₁ : ℝ) * (q : ℝ))) * Real.exp (-((η₂ : ℝ) * (q : ℝ))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold poissonPMFReal splitExposureBinomialMass
  push_cast
  rw [hExp, ← hFactor, pow_add]
  simp only [div_pow, mul_pow]
  field_simp [hGain, hK, hL, hC.ne']

private theorem splitExposure_binomial_mass_sum (η₁ η₂ : NNReal) (hη : 0 < η₁ + η₂) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, splitExposureBinomialMass η₁ η₂ p.1 p.2 = 1 := by
  let a : ℝ := (η₁ : ℝ) / ((η₁ + η₂ : NNReal) : ℝ)
  let b : ℝ := (η₂ : ℝ) / ((η₁ + η₂ : NNReal) : ℝ)
  have hne : ((η₁ + η₂ : NNReal) : ℝ) ≠ 0 := by exact_mod_cast hη.ne'
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← add_div, ← NNReal.coe_add, div_self hne]
  calc
    _ = ∑ p ∈ Finset.antidiagonal n, n.choose p.1 • (a ^ p.1 * b ^ p.2) := by
      apply Finset.sum_congr rfl
      intro p hp
      unfold splitExposureBinomialMass
      rw [Finset.mem_antidiagonal.mp hp, nsmul_eq_mul]
      change (n.choose p.1 : ℝ) * a ^ p.1 * b ^ p.2 = _
      ring
    _ = (a + b) ^ n := ((Commute.all a b).add_pow' n).symm
    _ = 1 := by rw [hab, one_pow]

private theorem poisson_event_singleton (a : NNReal) (k : ℕ) :
    poissonMeasure a {k} = ENNReal.ofReal (poissonPMFReal a k) := by
  rw [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), poissonPMFReal_ofReal_eq_poissonPMF]

private theorem splitExposure_joint_atom (μ : Measure NNReal) [IsProbabilityMeasure μ] (η₁ η₂ : NNReal)
    (hη : 0 < η₁ + η₂) (k l : ℕ) :
    (splitExposurePhotocountLaw μ η₁ η₂).real {(k, l)} =
      splitExposureBinomialMass η₁ η₂ k l * (exposurePoissonKernel (η₁ + η₂) ∘ₘ μ).real {k + l} := by
  let c := splitExposureBinomialMass η₁ η₂ k l
  have hc : 0 ≤ c := by unfold c splitExposureBinomialMass; positivity
  let κ := exposurePoissonKernel η₁ ×ₖ exposurePoissonKernel η₂
  let K := exposurePoissonKernel (η₁ + η₂)
  have hEq : (κ ∘ₘ μ) {(k, l)} = ENNReal.ofReal c * (K ∘ₘ μ) {k + l} := by
    rw [Measure.bind_apply (measurableSet_singleton _) κ.aemeasurable,
      Measure.bind_apply (measurableSet_singleton _) K.aemeasurable,
      ← lintegral_const_mul _ (K.measurable_coe (measurableSet_singleton _))]
    apply lintegral_congr
    intro q
    unfold κ
    rw [Kernel.prod_apply, ← singleton_prod_singleton, Measure.prod_prod]
    change poissonMeasure (η₁ * q) {k} * poissonMeasure (η₂ * q) {l} =
      ENNReal.ofReal c * poissonMeasure ((η₁ + η₂) * q) {k + l}
    simp_rw [poisson_event_singleton, ← ENNReal.ofReal_mul poissonPMFReal_nonneg, ← ENNReal.ofReal_mul hc]
    exact congrArg ENNReal.ofReal (poisson_split_kernel_factor η₁ η₂ q hη k l)
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] using congrArg ENNReal.toReal hEq

/-- Math Workspace anchor: h-c11a65419c61df1c.
The conditional binomial allocation in Section 14.3, for the actual shared
exposure count law and every total having positive probability. -/
theorem splitExposure_conditionalBinomial_source (μ : Measure NNReal) [IsProbabilityMeasure μ] (η₁ η₂ : NNReal)
    (hη : 0 < η₁ + η₂) :
    let ρ := splitExposurePhotocountLaw μ η₁ η₂
    let T := fun q : ℕ × ℕ => q.1 + q.2
    (ρ.map T = exposurePoissonKernel (η₁ + η₂) ∘ₘ μ) ∧
    ∀ n k : ℕ, 0 < (ρ.map T).real {n} →
      ρ.real {q | q.1 = k ∧ T q = n} / (ρ.map T).real {n} =
        (Nat.choose n k : ℝ) * ((η₁ : ℝ) / ((η₁ + η₂ : NNReal) : ℝ)) ^ k *
          (1 - (η₁ : ℝ) / ((η₁ + η₂ : NNReal) : ℝ)) ^ (n - k) := by
  let ρ := splitExposurePhotocountLaw μ η₁ η₂
  let T := fun q : ℕ × ℕ => q.1 + q.2
  let σ := exposurePoissonKernel (η₁ + η₂) ∘ₘ μ
  have hTotal : ρ.map T = σ := by
    apply Measure.ext_of_singleton
    intro n
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (ρ.map T).real {n} = σ.real {n}
    have hS : T ⁻¹' {n} = (↑(Finset.antidiagonal n) : Set (ℕ × ℕ)) := by
      ext p
      simp [T]
    have hT : Measurable T := Measurable.of_discrete
    rw [measureReal_def, Measure.map_apply hT (measurableSet_singleton _), ← measureReal_def, hS, ← sum_measureReal_singleton]
    have hTerms : ∑ p ∈ Finset.antidiagonal n, ρ.real {p} =
        ∑ p ∈ Finset.antidiagonal n, splitExposureBinomialMass η₁ η₂ p.1 p.2 * σ.real {n} := by
      apply Finset.sum_congr rfl
      intro p hp
      have h := splitExposure_joint_atom μ η₁ η₂ hη p.1 p.2
      rw [Finset.mem_antidiagonal.mp hp] at h
      exact h
    rw [hTerms, ← Finset.sum_mul, splitExposure_binomial_mass_sum η₁ η₂ hη, one_mul]
  refine ⟨hTotal, ?_⟩
  intro n k hP
  change 0 < (ρ.map T).real {n} at hP
  have hPos : 0 < σ.real {n} := hTotal ▸ hP
  have hne : ((η₁ + η₂ : NNReal) : ℝ) ≠ 0 := by exact_mod_cast hη.ne'
  by_cases hk : k ≤ n
  · have hS : {q : ℕ × ℕ | q.1 = k ∧ T q = n} = {(k, n - k)} := by
      ext p
      rcases p with ⟨i, j⟩
      simp only [mem_setOf_eq, mem_singleton_iff, Prod.mk.injEq, T]
      omega
    change ρ.real {q | q.1 = k ∧ T q = n} / (ρ.map T).real {n} = _
    rw [hS, hTotal, splitExposure_joint_atom μ η₁ η₂ hη, Nat.add_sub_of_le hk,
      mul_div_cancel_right₀ _ hPos.ne']
    have hComplement : (η₂ : ℝ) / ((η₁ + η₂ : NNReal) : ℝ) =
        1 - (η₁ : ℝ) / ((η₁ + η₂ : NNReal) : ℝ) := by
      rw [NNReal.coe_add]
      field_simp [show (η₁ : ℝ) + (η₂ : ℝ) ≠ 0 from hne]
      ring
    rw [splitExposureBinomialMass, Nat.add_sub_of_le hk, hComplement]
  · have hS : {q : ℕ × ℕ | q.1 = k ∧ T q = n} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q h
      rcases h with ⟨h₁, h₂⟩
      dsimp only [T] at h₂
      omega
    change ρ.real {q | q.1 = k ∧ T q = n} / (ρ.map T).real {n} = _
    simp [hS, Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

end MathLibrary.OpticalCoherence
