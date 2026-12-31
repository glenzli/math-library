import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact recovery of two positive relaxation branches from four samples -/

namespace MathLibrary.MathematicalRheology

open Matrix

/-- The sample at an integer index for a spectrum with two weighted nodes.

Math Workspace anchor: h-30bcd08ef303c8d8
-/
noncomputable def twoBranchSample (g₁ z₁ g₂ z₂ : ℝ) (n : ℕ) : ℝ :=
  g₁ * z₁ ^ n + g₂ * z₂ ^ n

private theorem sample_recurrence (g₁ z₁ g₂ z₂ : ℝ) (n : ℕ) :
    twoBranchSample g₁ z₁ g₂ z₂ (n + 2) +
      z₁ * z₂ * twoBranchSample g₁ z₁ g₂ z₂ n -
      (z₁ + z₂) * twoBranchSample g₁ z₁ g₂ z₂ (n + 1) = 0 := by
  rw [show n + 2 = (n + 1) + 1 by omega]
  simp only [twoBranchSample, pow_succ]
  ring

private theorem hankel_rows {c₀ c₁ : ℝ} :
    (5 * c₀ + (8 / 3) * c₁ = -(14 / 9) ∧
      (8 / 3) * c₀ + (14 / 9) * c₁ = -(26 / 27)) ↔ c₀ = 2 / 9 ∧ c₁ = -1 := by
  constructor
  · rintro ⟨h₀, h₁⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- The given Hankel matrix is invertible and its equation fixes the recurrence.

Math Workspace anchor: h-30bcd08ef303c8d8
-/
theorem two_branch_hankel_solution :
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![5, 8 / 3; 8 / 3, 14 / 9]
    H.det = 2 / 3 ∧
    ∀ c₀ c₁ : ℝ, H *ᵥ ![c₀, c₁] = ![-(14 / 9), -(26 / 27)] ↔ c₀ = 2 / 9 ∧ c₁ = -1 := by
  dsimp
  constructor
  · norm_num [Matrix.det_fin_two_of]
  · intro c₀ c₁
    constructor
    · intro h
      have h₀ := congrFun h (0 : Fin 2)
      have h₁ := congrFun h (1 : Fin 2)
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h₀ h₁
      exact hankel_rows.1 ⟨h₀, h₁⟩
    · rintro ⟨rfl, rfl⟩
      funext i
      fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The recovered two nodes and weights reproduce the four observations and
give the stated prediction at the next sample.

Math Workspace anchor: h-30bcd08ef303c8d8
-/
theorem two_branch_samples_check :
    let sample := twoBranchSample 3 (2 / 3) 2 (1 / 3)
    sample 0 = 5 ∧ sample 1 = 8 / 3 ∧ sample 2 = 14 / 9 ∧ sample 3 = 26 / 27 ∧
    sample 4 = 50 / 81 := by
  norm_num [twoBranchSample]

/-- The four observations determine any distinct two-node representation up to
relabeling. The recurrence independently fixes the fifth sample.

Math Workspace anchor: h-30bcd08ef303c8d8
-/
theorem two_branch_samples_unique {g₁ z₁ g₂ z₂ : ℝ} (hDifferent : z₁ ≠ z₂)
    (h₀ : twoBranchSample g₁ z₁ g₂ z₂ 0 = 5)
    (h₁ : twoBranchSample g₁ z₁ g₂ z₂ 1 = 8 / 3)
    (h₂ : twoBranchSample g₁ z₁ g₂ z₂ 2 = 14 / 9)
    (h₃ : twoBranchSample g₁ z₁ g₂ z₂ 3 = 26 / 27) :
    ((z₁ = 2 / 3 ∧ z₂ = 1 / 3 ∧ g₁ = 3 ∧ g₂ = 2) ∨
      (z₁ = 1 / 3 ∧ z₂ = 2 / 3 ∧ g₁ = 2 ∧ g₂ = 3)) ∧
      twoBranchSample g₁ z₁ g₂ z₂ 4 = 50 / 81 := by
  have hFirst := sample_recurrence g₁ z₁ g₂ z₂ 0
  have hSecond := sample_recurrence g₁ z₁ g₂ z₂ 1
  norm_num only [Nat.reduceAdd] at hFirst hSecond
  rw [h₂, h₀, h₁] at hFirst
  rw [h₃, h₁, h₂] at hSecond
  have hRows := hankel_rows (c₀ := z₁ * z₂) (c₁ := -(z₁ + z₂))
  obtain ⟨hProd, hNegSum⟩ := hRows.1 ⟨by nlinarith only [hFirst], by nlinarith only [hSecond]⟩
  have hSum : z₁ + z₂ = 1 := by linarith
  have hFactor (z : ℝ) :
      (z - z₁) * (z - z₂) = (z - 2 / 3) * (z - 1 / 3) := calc
    _ = z ^ 2 - (z₁ + z₂) * z + z₁ * z₂ := by ring
    _ = _ := by rw [hSum, hProd]; ring
  have hNodes (z : ℝ) (hz : (z - z₁) * (z - z₂) = 0) : z = 2 / 3 ∨ z = 1 / 3 := by
    rw [hFactor z, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hz
    exact hz
  have hZ₁ := hNodes z₁ (by simp)
  have hZ₂ := hNodes z₂ (by simp)
  have hMass : g₁ + g₂ = 5 := by simpa [twoBranchSample] using h₀
  have hMoment : g₁ * z₁ + g₂ * z₂ = 8 / 3 := by simpa [twoBranchSample] using h₁
  constructor
  · rcases hZ₁ with hz₁ | hz₁ <;> rcases hZ₂ with hz₂ | hz₂
    · exact (hDifferent (hz₁.trans hz₂.symm)).elim
    · rw [hz₁, hz₂] at hMoment
      exact Or.inl ⟨hz₁, hz₂, by linarith, by linarith⟩
    · rw [hz₁, hz₂] at hMoment
      exact Or.inr ⟨hz₁, hz₂, by linarith, by linarith⟩
    · exact (hDifferent (hz₁.trans hz₂.symm)).elim
  · have hNext := sample_recurrence g₁ z₁ g₂ z₂ 2
    norm_num only [Nat.reduceAdd] at hNext
    rw [h₂, h₃, hProd, hSum] at hNext
    linarith

end MathLibrary.MathematicalRheology
