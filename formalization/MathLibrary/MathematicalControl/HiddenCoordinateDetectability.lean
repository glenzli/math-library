import MathLibrary.MathematicalControl.FiniteObservability
import MathLibrary.MathematicalControl.SampledSpectrum
import Mathlib.Tactic.FinCases

/-!
# Detectability of the three-state example

The first two observations determine the first two state coordinates. The untouched
third coordinate is the observation kernel and contributes an unavoidable eigenvalue.
-/

namespace MathLibrary.MathematicalControl

open Matrix
open scoped Matrix

noncomputable section

private def hiddenThreeA (a b γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -2, -3, 0; a, b, -γ]
private def hiddenThreeC : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 0]

private theorem hiddenThree_axis_eigen (a b γ : ℝ) (x : Fin 3 → ℝ) (hx₀ : x 0 = 0) (hx₁ : x 1 = 0) :
    hiddenThreeA a b γ *ᵥ x = (-γ) • x := by
  funext i
  fin_cases i <;>
    simp [hiddenThreeA, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hx₀, hx₁, Pi.smul_apply, smul_eq_mul]

/-- Exactly the states with first two coordinates zero are never seen by the output.
Math Workspace anchor: h-ab3fb10a1513927f. -/
theorem hiddenThree_observationKernel_iff (a b γ : ℝ) (x : Fin 3 → ℝ) :
    x ∈ observationKernel (hiddenThreeA a b γ) hiddenThreeC 3 ↔ x 0 = 0 ∧ x 1 = 0 := by
  rw [mem_observationKernel_iff]
  constructor
  · intro h
    have h0 := congrFun (h 0) (0 : Fin 1)
    have h1 := congrFun (h 1) (0 : Fin 1)
    rw [outputAt_eq_power] at h0 h1
    norm_num [hiddenThreeA, hiddenThreeC, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.one_apply] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩ k
    have hpow (j : ℕ) : hiddenThreeA a b γ ^ j *ᵥ x = (-γ) ^ j • x := by
      induction j with
      | zero => simp
      | succ j hj =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, hj, Matrix.mulVec_smul, hiddenThree_axis_eigen a b γ x h0 h1,
          smul_smul, pow_succ]
    rw [outputAt_eq_power, hpow, Matrix.mulVec_smul]
    have hC : hiddenThreeC *ᵥ x = 0 := by
      funext i
      fin_cases i
      simp [hiddenThreeC, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h0]
    simp [hC]

/-- The observation kernel is exactly the span of the third coordinate vector.
Math Workspace anchor: h-ab3fb10a1513927f. -/
theorem hiddenThree_observationKernel (a b γ : ℝ) :
    observationKernel (hiddenThreeA a b γ) hiddenThreeC 3 =
      Submodule.span ℝ {Pi.single (2 : Fin 3) (1 : ℝ)} := by
  ext x
  rw [hiddenThree_observationKernel_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨x 2, ?_⟩
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, h0, h1]
  · rintro ⟨c, rfl⟩
    simp [Pi.smul_apply]

/-- The restriction of the plant to the observation kernel is multiplication by −γ.
Math Workspace anchor: h-ab3fb10a1513927f. -/
theorem hiddenThree_kernel_action (a b γ : ℝ) {x : Fin 3 → ℝ}
    (hx : x ∈ observationKernel (hiddenThreeA a b γ) hiddenThreeC 3) :
    hiddenThreeA a b γ *ᵥ x = (-γ) • x := by
  obtain ⟨h0, h1⟩ := (hiddenThree_observationKernel_iff a b γ x).1 hx
  exact hiddenThree_axis_eigen a b γ x h0 h1

private theorem hiddenThree_unavoidable (a b γ : ℝ) (L : Matrix (Fin 3) (Fin 1) ℝ) :
    ((-γ : ℝ) : ℂ) ∈ spectrum ℂ (complexLift (hiddenThreeA a b γ - L * hiddenThreeC)) := by
  let M := algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) ((-γ : ℝ) : ℂ) -
    complexLift (hiddenThreeA a b γ - L * hiddenThreeC)
  have hC (i : Fin 3) : (L * hiddenThreeC) i 2 = 0 := by
    have h0 : hiddenThreeC 0 2 = 0 := rfl
    rw [Matrix.mul_apply, Fin.sum_univ_one, h0, mul_zero]
  have hscalar (i : Fin 3) : (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) ((-γ : ℝ) : ℂ)) i 2 =
      if i = 2 then ((-γ : ℝ) : ℂ) else 0 := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
    by_cases hi : i = 2 <;> simp [Matrix.one_apply, hi]
  have hM (i : Fin 3) : M i 2 = 0 := by
    change (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) ((-γ : ℝ) : ℂ)) i 2 -
      complexLift (hiddenThreeA a b γ - L * hiddenThreeC) i 2 = 0
    rw [hscalar]
    fin_cases i <;> simp [complexLift, hiddenThreeA, hC]
  have hd : M.det = 0 := by
    rw [Matrix.det_fin_three]
    simp [hM]
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not]
  exact hd

private theorem hiddenThree_spectrum (a b γ : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (complexLift (hiddenThreeA a b γ)) ↔ z = -1 ∨ z = -2 ∨ z = ((-γ : ℝ) : ℂ) := by
  let M := algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) z - complexLift (hiddenThreeA a b γ)
  have hd : M.det = (z + 1) * (z + 2) * (z + (γ : ℂ)) := by
    rw [Matrix.det_fin_three]
    simp [M, Algebra.algebraMap_eq_smul_one, complexLift, hiddenThreeA]
    ring
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not]
  change M.det = 0 ↔ _
  rw [hd, mul_eq_zero, mul_eq_zero, or_assoc]
  simp only [add_eq_zero_iff_eq_neg, Complex.ofReal_neg]

/-- Observable feedback exists exactly when the hidden decay coefficient γ is positive.
Math Workspace anchor: h-ab3fb10a1513927f. -/
theorem hiddenThree_detectable_iff (a b γ : ℝ) :
    (∃ L : Matrix (Fin 3) (Fin 1) ℝ, IsHurwitz (hiddenThreeA a b γ - L * hiddenThreeC)) ↔ 0 < γ := by
  constructor
  · rintro ⟨L, hL⟩
    have h := hL _ (hiddenThree_unavoidable a b γ L)
    simp only [Complex.ofReal_re] at h
    linarith
  · intro hγ
    refine ⟨0, ?_⟩
    rw [Matrix.zero_mul, sub_zero]
    intro z hz
    rcases (hiddenThree_spectrum a b γ z).1 hz with rfl | rfl | rfl
    · norm_num
    · norm_num
    · simpa only [Complex.ofReal_re] using neg_lt_zero.mpr hγ

end

end MathLibrary.MathematicalControl
