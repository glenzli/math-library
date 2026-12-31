import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MathLibrary.MathematicalControl

open Matrix MeasureTheory NormedSpace Set
open scoped BigOperators Matrix Matrix.Norms.Operator

noncomputable section

private def waitingTimeShift (T₁ T₂ : ℝ) : ℝ ≃ᵐ ℝ :=
  MeasurableEquiv.addRight (-(T₂ - T₁))

private theorem waitingTimeShift_preserving (T₁ T₂ : ℝ) :
    MeasurePreserving (waitingTimeShift T₁ T₂)
      (volume.restrict (Ioc (T₂ - T₁) T₂)) (volume.restrict (Ioc 0 T₁)) := by
  have h : MeasurePreserving (waitingTimeShift T₁ T₂) volume volume :=
    measurePreserving_add_right volume (-(T₂ - T₁))
  have hpre : (waitingTimeShift T₁ T₂) ⁻¹' Ioc 0 T₁ = Ioc (T₂ - T₁) T₂ := by
    ext s
    change (0 < s + -(T₂ - T₁) ∧ s + -(T₂ - T₁) ≤ T₁) ↔ (T₂ - T₁ < s ∧ s ≤ T₂)
    constructor <;> rintro ⟨h₀, h₁⟩ <;> constructor <;> linarith
  simpa only [hpre] using h.restrict_preimage (s := Ioc 0 T₁) measurableSet_Ioc

private theorem restrict_waiting_window (T₁ T₂ : ℝ) (h : T₁ ≤ T₂) :
    (volume.restrict (Ioc (0 : ℝ) T₂)).restrict (Ioc (T₂ - T₁) T₂) =
      volume.restrict (Ioc (T₂ - T₁) T₂) :=
  Measure.restrict_restrict_of_subset fun _ ht => ⟨(sub_nonneg.mpr h).trans_lt ht.1, ht.2⟩

/-- Extend a control to the longer horizon by a zero prefix and then a time translation.
Math Workspace anchor: h-7496b1beeca9e708 -/
def waitThenControl {m : ℕ} (T₁ T₂ : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    ℝ → EuclideanSpace ℝ (Fin m) :=
  (Ioc (T₂ - T₁) T₂).indicator (u ∘ waitingTimeShift T₁ T₂)

/-- Adding a waiting interval preserves admissibility in the square-integrable control space.
Math Workspace anchor: h-7496b1beeca9e708 -/
theorem waitThenControl_memLp {m : ℕ} (T₁ T₂ : ℝ) (h : T₁ ≤ T₂)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (hu : MemLp u 2 (volume.restrict (Ioc 0 T₁))) :
    MemLp (waitThenControl T₁ T₂ u) 2 (volume.restrict (Ioc 0 T₂)) := by
  rw [waitThenControl, memLp_indicator_iff_restrict measurableSet_Ioc, restrict_waiting_window _ _ h]
  exact hu.comp_measurePreserving (waitingTimeShift_preserving T₁ T₂)

private theorem integral_waitThenControl {m : ℕ} (T₁ T₂ : ℝ) (h : T₁ ≤ T₂)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (F : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (hzero : ∀ t, F t 0 = 0) :
    (∫ s in Ioc 0 T₂, F (T₂ - s) (waitThenControl T₁ T₂ u s)) =
      ∫ s in Ioc 0 T₁, F (T₁ - s) (u s) := by
  have heq : (fun s => F (T₂ - s) (waitThenControl T₁ T₂ u s)) =
      (Ioc (T₂ - T₁) T₂).indicator (fun s => F (T₂ - s) (u (waitingTimeShift T₁ T₂ s))) := by
    funext s
    by_cases hs : s ∈ Ioc (T₂ - T₁) T₂
    · simp [waitThenControl, hs]
    · simp [waitThenControl, hs, hzero]
  rw [heq, integral_indicator measurableSet_Ioc, restrict_waiting_window _ _ h]
  have htime (s : ℝ) : T₂ - s = T₁ - waitingTimeShift T₁ T₂ s := by
    change T₂ - s = T₁ - (s + -(T₂ - T₁))
    ring
  refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc ?_)
    ((waitingTimeShift_preserving T₁ T₂).integral_comp' (fun s => F (T₁ - s) (u s)))
  intro s _
  exact congrArg (fun r => F r (u (waitingTimeShift T₁ T₂ s))) (htime s)

variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)

/-- The controlled displacement from zero on a given positive horizon.
Math Workspace anchor: h-7496b1beeca9e708 -/
def horizonDisplacement (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) : Fin n → ℝ :=
  fun i => ∫ s in Ioc 0 T, ((exp ((T - s) • A) * B) *ᵥ WithLp.ofLp (u s)) i

/-- The time integral of the squared Euclidean control norm.
Math Workspace anchor: h-7496b1beeca9e708 -/
def horizonControlCost (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ s in Ioc 0 T, ‖u s‖ ^ 2

/-- Waiting with zero input and then using the translated input preserves the endpoint.
Math Workspace anchor: h-7496b1beeca9e708 -/
theorem waitThenControl_displacement (T₁ T₂ : ℝ) (h : T₁ ≤ T₂)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    horizonDisplacement A B T₂ (waitThenControl T₁ T₂ u) = horizonDisplacement A B T₁ u := by
  funext i
  exact integral_waitThenControl T₁ T₂ h u (fun t v => ((exp (t • A) * B) *ᵥ WithLp.ofLp v) i)
    (fun _ => by simp)

/-- The zero waiting prefix adds no squared control cost.
Math Workspace anchor: h-7496b1beeca9e708 -/
theorem waitThenControl_cost (T₁ T₂ : ℝ) (h : T₁ ≤ T₂) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    horizonControlCost T₂ (waitThenControl T₁ T₂ u) = horizonControlCost T₁ u :=
  integral_waitThenControl T₁ T₂ h u (fun _ v => ‖v‖ ^ 2) (fun _ => by simp)

/-- The costs of all square-integrable controls reaching displacement d.
Math Workspace anchor: h-7496b1beeca9e708 -/
def horizonCostSet (T : ℝ) (d : Fin n → ℝ) : Set ℝ :=
  {e | ∃ u, MemLp u 2 (volume.restrict (Ioc 0 T)) ∧
    horizonDisplacement A B T u = d ∧ horizonControlCost T u = e}

/-- Every feasible cost at the shorter horizon is feasible at the longer horizon.
Math Workspace anchor: h-7496b1beeca9e708 -/
theorem horizonCostSet_mono (T₁ T₂ : ℝ) (h : T₁ ≤ T₂) (d : Fin n → ℝ) :
    horizonCostSet A B T₁ d ⊆ horizonCostSet A B T₂ d := by
  rintro e ⟨u, hu, hd, he⟩
  exact ⟨waitThenControl T₁ T₂ u, waitThenControl_memLp T₁ T₂ h u hu,
    (waitThenControl_displacement A B T₁ T₂ h u).trans hd,
    (waitThenControl_cost T₁ T₂ h u).trans he⟩

/-- For a reachable displacement, the infimum of feasible costs decreases with the horizon.
Math Workspace anchor: h-7496b1beeca9e708 -/
theorem horizon_cost_inf_nonincreasing (T₁ T₂ : ℝ) (h : T₁ ≤ T₂) (d : Fin n → ℝ)
    (hd : (horizonCostSet A B T₁ d).Nonempty) :
    sInf (horizonCostSet A B T₂ d) ≤ sInf (horizonCostSet A B T₁ d) := by
  refine csInf_le_csInf ⟨0, ?_⟩ hd (horizonCostSet_mono A B T₁ T₂ h d)
  rintro e ⟨u, _, _, rfl⟩
  exact integral_nonneg (fun _ => sq_nonneg _)

/-- When the minima are achieved, the minimum cost at the later horizon is no greater.
Math Workspace anchor: h-7496b1beeca9e708 -/
theorem horizon_least_cost_nonincreasing (T₁ T₂ : ℝ) (h : T₁ ≤ T₂) (d : Fin n → ℝ)
    {e₁ e₂ : ℝ} (h₁ : IsLeast (horizonCostSet A B T₁ d) e₁)
    (h₂ : IsLeast (horizonCostSet A B T₂ d) e₂) : e₂ ≤ e₁ :=
  h₂.2 (horizonCostSet_mono A B T₁ T₂ h d h₁.1)

/-- The matrix-valued response of the input channels after elapsed time t.
Math Workspace anchor: h-7496b1beeca9e708 -/
def horizonImpulseMatrix (t : ℝ) : Matrix (Fin n) (Fin m) ℝ :=
  exp (t • A) * B

/-- The finite-horizon reachability Gramian as the integral of the response outer products.
Math Workspace anchor: h-7496b1beeca9e708 -/
def horizonGramian (T : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∫ t in 0..T,
    (horizonImpulseMatrix A B t * (horizonImpulseMatrix A B t)ᴴ) i j

private theorem horizonImpulseMatrix_entry_continuous (i : Fin n) (j : Fin m) :
    Continuous (fun t => horizonImpulseMatrix A B t i j) := by
  have hΦ : Continuous (fun t : ℝ => exp (t • A)) :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  simp only [horizonImpulseMatrix, Matrix.mul_apply]
  exact continuous_finset_sum _ fun k _ =>
    ((continuous_apply k).comp ((continuous_apply i).comp hΦ)).mul continuous_const

private theorem horizonGramian_integrand_continuous (i j : Fin n) :
    Continuous (fun t => (horizonImpulseMatrix A B t * (horizonImpulseMatrix A B t)ᴴ) i j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial]
  exact continuous_finset_sum _ fun k _ =>
    (horizonImpulseMatrix_entry_continuous A B i k).mul
      (horizonImpulseMatrix_entry_continuous A B j k)

/-- The Gramian difference is exactly the integral over the added interval.
Math Workspace anchor: h-7496b1beeca9e708 -/
theorem horizonGramian_difference (T₁ T₂ : ℝ) :
    horizonGramian A B T₂ - horizonGramian A B T₁ =
      Matrix.of (fun i j => ∫ t in T₁..T₂,
        (horizonImpulseMatrix A B t * (horizonImpulseMatrix A B t)ᴴ) i j) := by
  ext i j
  simp only [horizonGramian, Matrix.sub_apply, Matrix.of_apply]
  have h := horizonGramian_integrand_continuous A B i j
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (μ := volume) 0 T₁) (h.intervalIntegrable (μ := volume) T₁ T₂)
  linarith

private theorem integral_matrix_posSemidef (f : ℝ → Matrix (Fin n) (Fin n) ℝ)
    {a b : ℝ} (hab : a ≤ b) (hf : ∀ t, (f t).PosSemidef)
    (hc : ∀ i j, Continuous (fun t => f t i j)) :
    (Matrix.of (fun i j => ∫ t in a..b, f t i j)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    have hsym (t : ℝ) : f t j i = f t i j := by
      have h : (f t)ᴴ = f t := (hf t).1
      simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) h
    simp_rw [hsym]
  · intro z
    have hterm (i j : Fin n) : Continuous (fun t => z i * f t i j * z j) :=
      (continuous_const.mul (hc i j)).mul continuous_const
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    have hsum :
        (∫ t in a..b, ∑ i : Fin n, ∑ j : Fin n, z i * f t i j * z j) =
          ∑ i : Fin n, ∑ j : Fin n, z i * ((∫ t in a..b, f t i j) * z j) := by
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [intervalIntegral.integral_finset_sum]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, mul_assoc]
        · exact fun j _ => (hterm i j).intervalIntegrable _ _
      · exact fun i _ => (continuous_finset_sum _ fun j _ => hterm i j).intervalIntegrable _ _
    rw [← hsum]
    apply intervalIntegral.integral_nonneg hab
    intro t _
    simpa only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, mul_assoc] using
      (hf t).dotProduct_mulVec_nonneg z

/-- The difference between the two Gramians is positive semidefinite, even for singular Gramians.
Math Workspace anchor: h-7496b1beeca9e708 -/
theorem horizonGramian_difference_posSemidef (T₁ T₂ : ℝ) (h : T₁ ≤ T₂) :
    (horizonGramian A B T₂ - horizonGramian A B T₁).PosSemidef := by
  rw [horizonGramian_difference]
  exact integral_matrix_posSemidef _ h
    (fun t => Matrix.posSemidef_self_mul_conjTranspose (horizonImpulseMatrix A B t))
    (horizonGramian_integrand_continuous A B)

end

end MathLibrary.MathematicalControl
