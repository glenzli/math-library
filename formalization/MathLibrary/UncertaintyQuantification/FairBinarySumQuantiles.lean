import MathLibrary.UncertaintyQuantification.EmpiricalMedianBracket
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open Set
open scoped BigOperators NNReal

noncomputable section

/-- The two equal Bernoulli marginals, with arbitrary dependence. -/
def admissibleFairBinaryCoupling (π : Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ (∀ i, (∑ j, π i j) = 1 / 2) ∧ (∀ j, (∑ i, π i j) = 1 / 2)

def fairBinaryCoupling (z : ℝ) : Fin 2 → Fin 2 → ℝ := ![![z, 1 / 2 - z], ![1 / 2 - z, z]]

theorem fairBinaryCoupling_iff (π : Fin 2 → Fin 2 → ℝ) :
    admissibleFairBinaryCoupling π ↔ ∃ z ∈ Icc (0 : ℝ) (1 / 2), π = fairBinaryCoupling z := by
  constructor
  · rintro ⟨hNonneg, hRow, hCol⟩
    have hr0 := hRow 0
    have hr1 := hRow 1
    have hc0 := hCol 0
    simp only [Fin.sum_univ_two] at hr0 hr1 hc0
    refine ⟨π 1 1, ⟨hNonneg 1 1, by linarith [hNonneg 1 0]⟩, ?_⟩
    funext i j
    fin_cases i <;> fin_cases j <;> norm_num [fairBinaryCoupling] <;> linarith
  · rintro ⟨z, ⟨hLow, hHigh⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [fairBinaryCoupling] <;> linarith
    · intro i
      fin_cases i <;> norm_num [fairBinaryCoupling, Fin.sum_univ_two]
    · intro j
      fin_cases j <;> norm_num [fairBinaryCoupling, Fin.sum_univ_two]

theorem fairBinaryCoupling_admissible {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 2)) :
    admissibleFairBinaryCoupling (fairBinaryCoupling z) :=
  (fairBinaryCoupling_iff _).2 ⟨z, hz, rfl⟩

/-- Sum CDF on the real line, assigning each joint cell's mass to its actual sum. -/
def fairBinarySumCDF (π : Fin 2 → Fin 2 → ℝ) (hπ : admissibleFairBinaryCoupling π) :
    StieltjesFunction ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    let mass : ℝ≥0 := ⟨π i j, hπ.1 i j⟩
    mass • observationCDF ((↑(i.val + j.val) : ℝ))

theorem fairBinarySumCDF_apply (z : ℝ) (hπ : admissibleFairBinaryCoupling (fairBinaryCoupling z))
    (x : ℝ) :
    fairBinarySumCDF (fairBinaryCoupling z) hπ x =
      (if 0 ≤ x then z else 0) + (if 1 ≤ x then 1 / 2 - z else 0) +
      (if 1 ≤ x then 1 / 2 - z else 0) + (if 2 ≤ x then z else 0) := by
  have smulApply (c : ℝ≥0) (G : StieltjesFunction ℝ) : (c • G) x = (c : ℝ) * G x := rfl
  norm_num [fairBinarySumCDF, Fin.sum_univ_two, smulApply, fairBinaryCoupling,
    observationCDF, mul_ite, add_assoc]

theorem fairBinarySumCDF_integer_thresholds (z : ℝ)
    (hπ : admissibleFairBinaryCoupling (fairBinaryCoupling z)) :
    fairBinarySumCDF (fairBinaryCoupling z) hπ 0 = z ∧
    fairBinarySumCDF (fairBinaryCoupling z) hπ 1 = 1 - z := by
  constructor
  · norm_num [fairBinarySumCDF_apply]
  · norm_num [fairBinarySumCDF_apply]
    linarith

theorem fair_binary_quantiles_by_overlap (z : ℝ) (hz : z ∈ Icc (0 : ℝ) (1 / 2)) :
    cdfLeftQuantile (fairBinarySumCDF (fairBinaryCoupling z) (fairBinaryCoupling_admissible hz))
      (1 / 2) = (if z = 1 / 2 then 0 else 1) ∧
    cdfLeftQuantile (fairBinarySumCDF (fairBinaryCoupling z) (fairBinaryCoupling_admissible hz))
      (3 / 4) = (if z ≤ 1 / 4 then 1 else 2) := by
  let F := fairBinarySumCDF (fairBinaryCoupling z) (fairBinaryCoupling_admissible hz)
  change cdfLeftQuantile F (1 / 2) = _ ∧ cdfLeftQuantile F (3 / 4) = _
  obtain ⟨hzLow, hzHigh⟩ := hz
  have hHalf : {x | (1 / 2 : ℝ) ≤ F x} = Ici (if z = 1 / 2 then 0 else 1) := by
    ext x
    change (1 / 2 : ℝ) ≤ F x ↔ (if z = 1 / 2 then (0 : ℝ) else 1) ≤ x
    rw [fairBinarySumCDF_apply]
    by_cases heq : z = 1 / 2
    · simp only [if_pos heq]
      split_ifs <;> constructor <;> intro h <;> linarith
    · have hlt := lt_of_le_of_ne hzHigh heq
      simp only [if_neg heq]
      split_ifs <;> constructor <;> intro h <;> linarith
  have hThree : {x | (3 / 4 : ℝ) ≤ F x} = Ici (if z ≤ 1 / 4 then 1 else 2) := by
    ext x
    change (3 / 4 : ℝ) ≤ F x ↔ (if z ≤ 1 / 4 then (1 : ℝ) else 2) ≤ x
    rw [fairBinarySumCDF_apply]
    split_ifs <;> constructor <;> intro h <;> linarith
  unfold cdfLeftQuantile
  rw [hHalf, hThree, csInf_Ici, csInf_Ici]
  exact ⟨rfl, rfl⟩

/-- Math Workspace anchor: h-56853e3c51a85b7c

Exercise 31.1. The exact quantile sets and the two stated endpoint couplings. -/
theorem fair_binary_sum_quantile_extrema :
    {q | ∃ (π : Fin 2 → Fin 2 → ℝ) (hπ : admissibleFairBinaryCoupling π),
      cdfLeftQuantile (fairBinarySumCDF π hπ) (1 / 2) = q} = ({0, 1} : Set ℝ) ∧
    {q | ∃ (π : Fin 2 → Fin 2 → ℝ) (hπ : admissibleFairBinaryCoupling π),
      cdfLeftQuantile (fairBinarySumCDF π hπ) (3 / 4) = q} = ({1, 2} : Set ℝ) ∧
    fairBinaryCoupling (1 / 2) = ![![1 / 2, 0], ![0, 1 / 2]] ∧
    fairBinaryCoupling 0 = ![![0, 1 / 2], ![1 / 2, 0]] := by
  have hSame : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hCross : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨π, hπ, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (fairBinaryCoupling_iff π).mp hπ
      rw [(fair_binary_quantiles_by_overlap z hz).1]
      split_ifs <;> simp
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨_, fairBinaryCoupling_admissible hSame, by
          rw [(fair_binary_quantiles_by_overlap _ hSame).1, if_pos rfl]⟩
      · exact ⟨_, fairBinaryCoupling_admissible hCross, by
          rw [(fair_binary_quantiles_by_overlap _ hCross).1, if_neg (by norm_num)]⟩
  · ext q
    constructor
    · rintro ⟨π, hπ, rfl⟩
      obtain ⟨z, hz, rfl⟩ := (fairBinaryCoupling_iff π).mp hπ
      rw [(fair_binary_quantiles_by_overlap z hz).2]
      split_ifs <;> simp
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨_, fairBinaryCoupling_admissible hCross, by
          rw [(fair_binary_quantiles_by_overlap _ hCross).2, if_pos (by norm_num)]⟩
      · exact ⟨_, fairBinaryCoupling_admissible hSame, by
          rw [(fair_binary_quantiles_by_overlap _ hSame).2, if_neg (by norm_num)]⟩
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [fairBinaryCoupling]
  · funext i j
    fin_cases i <;> fin_cases j <;> norm_num [fairBinaryCoupling]

end

end MathLibrary.UncertaintyQuantification
