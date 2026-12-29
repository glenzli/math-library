import MathLibrary.OpticalCoherence.MixedPoissonMoments
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology
open Classical
noncomputable section
namespace MathLibrary.OpticalCoherence

def poissonHankel (ρ : Measure ℕ) (r d : ℕ) : Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
  fun i j => poissonCountMoment ρ ((i:ℕ)+(j:ℕ)+d)

def realMomentPolynomial {r : ℕ} (c : Fin (r+1)→ℝ) (x : ℝ) : ℝ :=
  ∑ i, c i*x^(i:ℕ)

theorem moment_polynomial_square_expansion {r : ℕ} (c : Fin (r+1)→ℝ) (x : ℝ) (d : ℕ) :
    x^d*(realMomentPolynomial c x)^2 =
      ∑ i,∑ j,(c i*c j)*x^((i:ℕ)+(j:ℕ)+d) := by
  unfold realMomentPolynomial
  rw [pow_two,Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_add,pow_add]
  ring

/-- Math Workspace anchor: h-cb2c2ff3238ba407。源对象的真实混合泊松概率及测度断言。 -/
theorem mixed_hankel_quadratic (μ : Measure NNReal) [IsProbabilityMeasure μ] (r d : ℕ)
    (c : Fin (r+1)→ℝ) :
    dotProduct c ((poissonHankel (mixedPoissonMeasure μ) r d).mulVec c) =
      ∫ x:NNReal, (x:ℝ)^d*(realMomentPolynomial c (x:ℝ))^2 ∂poissonWeightedMeasure μ := by
  simp_rw [moment_polynomial_square_expansion]
  have hInt (i j:Fin (r+1)) :
      Integrable (fun x:NNReal=>(c i*c j)*(x:ℝ)^((i:ℕ)+(j:ℕ)+d)) (poissonWeightedMeasure μ) :=
    (poisson_weighted_power_integrable μ _).const_mul _
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hInt i j))]
  simp_rw [integral_finset_sum _ (fun j _=>hInt _ j)]
  simp_rw [integral_const_mul,← poisson_weighted_moment_eq]
  simp only [Matrix.mulVec,dotProduct,poissonHankel,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Math Workspace anchor: h-cb2c2ff3238ba407。源对象的真实混合泊松概率及测度断言。 -/
theorem mixed_hankel_posSemidef (μ : Measure NNReal) [IsProbabilityMeasure μ] (r d : ℕ) :
    (poissonHankel (mixedPoissonMeasure μ) r d).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    simp [poissonHankel,add_comm (i:ℕ) (j:ℕ)]
  · intro c
    rw [show star c=c by funext i;simp,mixed_hankel_quadratic]
    exact integral_nonneg fun x=>mul_nonneg (pow_nonneg x.coe_nonneg _) (sq_nonneg _)

/-- Math Workspace anchor: h-cb2c2ff3238ba407。源对象的真实混合泊松概率及测度断言。 -/
theorem mixed_hankel_necessary {ρ : Measure ℕ} (h : IsMixedPoisson ρ) (r : ℕ) :
    (poissonHankel ρ r 0).PosSemidef ∧ (poissonHankel ρ r 1).PosSemidef := by
  obtain ⟨μ,hμ,rfl⟩ := h
  letI := hμ
  exact ⟨mixed_hankel_posSemidef μ r 0,mixed_hankel_posSemidef μ r 1⟩

theorem weighted_moments_nonnegative (μ : Measure NNReal) [IsProbabilityMeasure μ] (n : ℕ) :
    0 ≤ poissonCountMoment (mixedPoissonMeasure μ) n := by
  rw [poisson_weighted_moment_eq]
  exact integral_nonneg fun x=>pow_nonneg x.coe_nonneg _

theorem weighted_moments_logconvex (μ : Measure NNReal) [IsProbabilityMeasure μ] (n : ℕ) :
    (poissonCountMoment (mixedPoissonMeasure μ) (n+1))^2 ≤
      poissonCountMoment (mixedPoissonMeasure μ) n*poissonCountMoment (mixedPoissonMeasure μ) (n+2) := by
  let ν := poissonWeightedMeasure μ
  let f := fun x:NNReal=>Real.sqrt ((x:ℝ)^n)
  let g := fun x:NNReal=>(x:ℝ)*f x
  have hf (x:NNReal) : f x^2 = (x:ℝ)^n := Real.sq_sqrt (pow_nonneg x.coe_nonneg _)
  have hg (x:NNReal) : g x^2 = (x:ℝ)^(n+2) := by
    unfold g
    rw [mul_pow,hf,pow_add]
    ring
  have hfg (x:NNReal) : f x*g x = (x:ℝ)^(n+1) := by
    unfold g
    rw [show f x*((x:ℝ)*f x) = (x:ℝ)*f x^2 by ring,hf,pow_succ]
    ring
  have hfm : Measurable f := by unfold f;fun_prop
  have hgm : Measurable g := NNReal.continuous_coe.measurable.mul hfm
  have hfl : MemLp f 2 ν := by
    apply (memLp_two_iff_integrable_sq hfm.aestronglyMeasurable).mpr
    simpa only [hf] using poisson_weighted_power_integrable μ n
  have hgl : MemLp g 2 ν := by
    apply (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mpr
    simpa only [hg] using poisson_weighted_power_integrable μ (n+2)
  have hfpos : 0 ≤ᵐ[ν] f := Eventually.of_forall fun x=>Real.sqrt_nonneg _
  have hgpos : 0 ≤ᵐ[ν] g := Eventually.of_forall fun x=>mul_nonneg x.coe_nonneg (Real.sqrt_nonneg _)
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hfpos hgpos
    (show MemLp f (ENNReal.ofReal 2) ν by simpa using hfl)
    (show MemLp g (ENNReal.ofReal 2) ν by simpa using hgl)
  simp_rw [Real.rpow_two,hf,hg,hfg,← Real.sqrt_eq_rpow] at hh
  change (∫ x:NNReal,(x:ℝ)^(n+1) ∂poissonWeightedMeasure μ) ≤
    Real.sqrt (∫ x:NNReal,(x:ℝ)^n ∂poissonWeightedMeasure μ)*
    Real.sqrt (∫ x:NNReal,(x:ℝ)^(n+2) ∂poissonWeightedMeasure μ) at hh
  rw [← poisson_weighted_moment_eq,← poisson_weighted_moment_eq,← poisson_weighted_moment_eq] at hh
  have hsq := pow_le_pow_left₀ (weighted_moments_nonnegative μ (n+1)) hh 2
  rwa [mul_pow,Real.sq_sqrt (weighted_moments_nonnegative μ n),
    Real.sq_sqrt (weighted_moments_nonnegative μ (n+2))] at hsq

/-- Math Workspace anchor: h-cb2c2ff3238ba407。源对象的真实混合泊松概率及测度断言。 -/
theorem mixed_poisson_moments_logconvex {ρ : Measure ℕ} (h : IsMixedPoisson ρ) (n : ℕ) :
    (poissonCountMoment ρ (n+1))^2 ≤ poissonCountMoment ρ n*poissonCountMoment ρ (n+2) := by
  obtain ⟨μ,hμ,rfl⟩ := h
  letI := hμ
  exact weighted_moments_logconvex μ n

theorem poisson_probability_logconvex_scaling (ρ : Measure ℕ) (n : ℕ) :
    poissonCountMoment ρ n*poissonCountMoment ρ (n+2) - (poissonCountMoment ρ (n+1))^2 =
      ((n.factorial:ℝ)^2*((n:ℝ)+1)) *
        (((n:ℝ)+2)*ρ.real {n}*ρ.real {n+2}-((n:ℝ)+1)*(ρ.real {n+1})^2) := by
  unfold poissonCountMoment
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  -- both occurrences of (n+1)! need the same explicit recurrence.
  ring

/-- Math Workspace anchor: h-cb2c2ff3238ba407。源对象的真实混合泊松概率及测度断言。 -/
theorem mixed_poisson_probability_logconvex {ρ : Measure ℕ} (h : IsMixedPoisson ρ) (n : ℕ) :
    ((n:ℝ)+1)*(ρ.real {n+1})^2 ≤ ((n:ℝ)+2)*ρ.real {n}*ρ.real {n+2} := by
  have hnon := sub_nonneg.mpr (mixed_poisson_moments_logconvex h n)
  rw [poisson_probability_logconvex_scaling] at hnon
  have hpos : 0 < (n.factorial:ℝ)^2*((n:ℝ)+1) := by positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hnon) hpos)

/-- Math Workspace anchor: h-cb2c2ff3238ba407。源对象的真实混合泊松概率及测度断言。 -/
theorem mixed_poisson_negative_hankel_certificate {ρ : Measure ℕ} (r d : ℕ)
    (c : Fin (r+1)→ℝ) (h : dotProduct c ((poissonHankel ρ r d).mulVec c) < 0) :
    ¬IsMixedPoisson ρ := by
  intro hmix
  obtain ⟨μ,hμ,rfl⟩ := hmix
  letI := hμ
  have hpos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (mixed_hankel_posSemidef μ r d)).2 c
  simp only [show star c=c by funext i;simp] at hpos
  exact (not_lt_of_ge hpos) h

end MathLibrary.OpticalCoherence
