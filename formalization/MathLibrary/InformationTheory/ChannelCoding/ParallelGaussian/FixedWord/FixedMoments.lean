import MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian.FixedWord.ProductLikelihood
import MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian.PowerAllocation.Allocation

/-!
# Likelihood moments of a deterministic transmitted word

The auxiliary output is a genuine product of Gaussian measures. The mean and
variance estimates use the full energy constraint on the word.
-/

open scoped BigOperators ENNReal NNReal ProbabilityTheory
open Classical MeasureTheory ProbabilityTheory Set
open MathLibrary.InformationTheory.ChannelCoding

namespace MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian

noncomputable section

variable {ι : Type*} [Fintype ι]

abbrev ParallelWord (n : ℕ) (ι : Type*) := Fin n × ι → ℝ

def branchEnergy {n : ℕ} (x : ParallelWord n ι) (i : ι) : ℝ :=
  ∑ t, x (t, i)^2

def blockRow {n : ℕ} (noise : ι → ℝ≥0) (x : ParallelWord n ι) : Measure (ParallelWord n ι) :=
  gaussianRow (fun k => noise k.2) x

def blockReference (n : ℕ) (noise power : ι → ℝ≥0) : Measure (ParallelWord n ι) :=
  gaussianReference (fun k => noise k.2) (fun k => power k.2)

def blockLogLikelihood {n : ℕ} (noise power : ι → ℝ≥0) (x y : ParallelWord n ι) : ℝ :=
  parallelLogLikelihood (fun k => noise k.2) (fun k => power k.2) x y

instance blockRow_probability {n : ℕ} (noise : ι → ℝ≥0) (x : ParallelWord n ι) :
    IsProbabilityMeasure (blockRow noise x) := by
  unfold blockRow
  infer_instance

theorem blockRow_withDensity {n : ℕ} (noise power : ι → ℝ≥0) (hN : ∀ i, 0 < noise i)
    (x : ParallelWord n ι) :
    blockRow noise x = (blockReference n noise power).withDensity
      (fun y => ENNReal.ofReal (Real.exp (blockLogLikelihood noise power x y))) := by
  unfold blockRow blockReference blockLogLikelihood
  exact gaussianRow_withDensity (ι := Fin n × ι)
    (fun k => noise k.2) (fun k => power k.2) (fun k => hN k.2) x

theorem blockLogLikelihood_memLp {n : ℕ} (noise power : ι → ℝ≥0) (hN : ∀ i, 0 < noise i)
    (x : ParallelWord n ι) : MemLp (blockLogLikelihood noise power x) 2 (blockRow noise x) := by
  unfold blockRow blockLogLikelihood
  exact gaussianRow_likelihood_memLp (ι := Fin n × ι)
    (fun k => noise k.2) (fun k => power k.2) (fun k => hN k.2) x

theorem blockLogLikelihood_mean {n : ℕ} (noise power : ι → ℝ≥0) (hN : ∀ i, 0 < noise i)
    (x : ParallelWord n ι) :
    (∫ y, blockLogLikelihood noise power x y ∂blockRow noise x) =
      (n : ℝ) * (∑ i, AWGN.capacityValue (power i) (noise i)) +
        ∑ i, (branchEnergy x i - (n : ℝ) * power i) / (2 * ((power i : ℝ) + noise i)) := by
  have h := gaussianRow_likelihood_mean (ι := Fin n × ι)
    (fun k => noise k.2) (fun k => power k.2) (fun k => hN k.2) x
  change (∫ y, blockLogLikelihood noise power x y ∂blockRow noise x) = _ at h
  rw [h, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, branchEnergy, Finset.mul_sum]

theorem blockLogLikelihood_variance {n : ℕ} (noise power : ι → ℝ≥0) (hN : ∀ i, 0 < noise i)
    (x : ParallelWord n ι) :
    Var[blockLogLikelihood noise power x; blockRow noise x] =
      (∑ i, (noise i : ℝ) * branchEnergy x i / ((power i : ℝ) + noise i)^2) +
        (n : ℝ) / 2 * ∑ i, ((power i : ℝ) / ((power i : ℝ) + noise i))^2 := by
  have h := gaussianRow_likelihood_variance (ι := Fin n × ι)
    (fun k => noise k.2) (fun k => power k.2) (fun k => hN k.2) x
  change Var[blockLogLikelihood noise power x; blockRow noise x] = _ at h
  rw [h, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_div, ← Finset.mul_sum, branchEnergy]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

variable [Nonempty ι]

def optimalPowerNN (noise : ι → ℝ≥0) (P : ℝ) (i : ι) : ℝ≥0 :=
  ⟨optimalPower (fun j => (noise j : ℝ)) P i, powerAbove_nonneg _ _⟩

theorem optimalPowerNN_total (noise : ι → ℝ≥0) {P : ℝ} (hP : 0 ≤ P) :
    ∑ i, (optimalPowerNN noise P i : ℝ) = P :=
  optimalPower_total (fun i => (noise i : ℝ)) hP

theorem optimalPowerNN_reference_variance (noise : ι → ℝ≥0) (P : ℝ) (i : ι) :
    (optimalPowerNN noise P i : ℝ) + noise i =
      max (noise i : ℝ) (powerWaterLevel (fun j => (noise j : ℝ)) P) := by
  rw [add_comm]
  exact powerAbove_add_noise _ _

theorem filledRate_eq_sum_capacityValues (noise : ι → ℝ≥0) (P : ℝ) :
    filledRate (fun j => (noise j : ℝ)) P = ∑ i, AWGN.capacityValue (optimalPowerNN noise P i) (noise i) := rfl

theorem blockLogLikelihood_mean_le {n : ℕ} (noise : ι → ℝ≥0) (hN : ∀ i, 0 < noise i)
    {P : ℝ} (hP : 0 ≤ P) (x : ParallelWord n ι) (hx : ∑ i, branchEnergy x i ≤ (n : ℝ) * P) :
    (∫ y, blockLogLikelihood noise (optimalPowerNN noise P) x y ∂blockRow noise x) ≤
      (n : ℝ) * filledRate (fun j => (noise j : ℝ)) P := by
  let ν := powerWaterLevel (fun j => (noise j : ℝ)) P
  let p := optimalPowerNN noise P
  have hν : 0 < ν := powerWaterLevel_pos _ (fun i => NNReal.coe_pos.mpr (hN i)) P
  have hterm (i : ι) :
      (branchEnergy x i - (n : ℝ) * p i) / (2 * ((p i : ℝ) + noise i)) ≤
        (branchEnergy x i - (n : ℝ) * p i) / (2 * ν) := by
    rw [optimalPowerNN_reference_variance]
    rcases le_total (noise i : ℝ) ν with hi | hi
    · rw [max_eq_right hi]
    · rw [max_eq_left hi]
      have hp : (p i : ℝ) = 0 := max_eq_right (sub_nonpos.mpr hi)
      have hE : 0 ≤ branchEnergy x i := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [hp, mul_zero, sub_zero]
      exact div_le_div_of_nonneg_left hE (by positivity) (by gcongr)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, optimalPowerNN_total noise hP] at hs
  have hbound : ((∑ i, branchEnergy x i) - (n : ℝ) * P) / (2 * ν) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by positivity)
  rw [blockLogLikelihood_mean noise p hN, filledRate_eq_sum_capacityValues]
  exact add_le_of_nonpos_right (hs.trans hbound)

def peakVarianceCoeff (noise power : ι → ℝ≥0) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => (noise i : ℝ) / ((power i : ℝ) + noise i)^2)

theorem blockLogLikelihood_variance_le {n : ℕ} (noise power : ι → ℝ≥0) (hN : ∀ i, 0 < noise i)
    {P : ℝ} (x : ParallelWord n ι) (hx : ∑ i, branchEnergy x i ≤ (n : ℝ) * P) :
    Var[blockLogLikelihood noise power x; blockRow noise x] ≤
      (n : ℝ) * (P * peakVarianceCoeff noise power +
        (∑ i, ((power i : ℝ) / ((power i : ℝ) + noise i))^2) / 2) := by
  have hc (i : ι) : (noise i : ℝ) / ((power i : ℝ) + noise i)^2 ≤ peakVarianceCoeff noise power :=
    Finset.le_sup' (fun j : ι => (noise j : ℝ) / ((power j : ℝ) + noise j)^2) (Finset.mem_univ i)
  have hpos : 0 ≤ peakVarianceCoeff noise power := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (div_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)).trans (hc i)
  have h (i : ι) : (noise i : ℝ) * branchEnergy x i / ((power i : ℝ) + noise i)^2 ≤
      branchEnergy x i * peakVarianceCoeff noise power := by
    calc
      _ = branchEnergy x i * ((noise i : ℝ) / ((power i : ℝ) + noise i)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hc i) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [← Finset.sum_mul] at hs
  rw [blockLogLikelihood_variance noise power hN]
  calc
    _ ≤ (n : ℝ) * P * peakVarianceCoeff noise power +
      (n : ℝ) / 2 * ∑ i, ((power i : ℝ) / ((power i : ℝ) + noise i))^2 :=
      add_le_add (hs.trans (mul_le_mul_of_nonneg_right hx hpos)) le_rfl
    _ = _ := by ring

/-- Math Workspace anchor: #h-8c464ea3d79df2be

A deterministic energy-constrained word has the stated auxiliary-output
likelihood mean and variance bounds for the water-filling reference. -/
theorem parallel_fixed_word_moments {n : ℕ} (noise : ι → ℝ≥0) (hN : ∀ i, 0 < noise i)
    {P : ℝ} (hP : 0 ≤ P) (x : ParallelWord n ι) (hx : ∑ i, branchEnergy x i ≤ (n : ℝ) * P) :
    let p := optimalPowerNN noise P
    (∫ y, blockLogLikelihood noise p x y ∂blockRow noise x) ≤
      (n : ℝ) * filledRate (fun i => (noise i : ℝ)) P ∧
    Var[blockLogLikelihood noise p x; blockRow noise x] ≤
      (n : ℝ) * (P * peakVarianceCoeff noise p + (∑ i, ((p i : ℝ) / ((p i : ℝ) + noise i))^2) / 2) :=
  ⟨blockLogLikelihood_mean_le noise hN hP x hx,
    blockLogLikelihood_variance_le noise _ hN x hx⟩

end

end MathLibrary.InformationTheory.ChannelCoding.ParallelGaussian
