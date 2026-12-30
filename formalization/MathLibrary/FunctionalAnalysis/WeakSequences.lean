import Mathlib.Topology.Algebra.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

noncomputable section
open Filter
open scoped Topology InnerProductSpace ENNReal

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The standard Mathlib weak topology agrees exactly with the textbook's tests
by every fixed bounded linear functional. -/
theorem weakSeq_iff_dual (u : ℕ → E) (x : E) :
    Tendsto (fun n => toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) ↔
      ∀ f : E →L[𝕜] 𝕜, Tendsto (fun n => f (u n)) atTop (𝓝 (f x)) := by
  change Tendsto (fun n => (u n : WeakSpace 𝕜 E)) atTop
    (@nhds (WeakSpace 𝕜 E) (TopologicalSpace.induced
      (fun (v : WeakSpace 𝕜 E) (f : E →L[𝕜] 𝕜) => f v) Pi.topologicalSpace) x) ↔ _
  rw [nhds_induced]
  change Tendsto u atTop (Filter.comap (fun (v : E) (f : E →L[𝕜] 𝕜) => f v)
    (𝓝 (fun f : E →L[𝕜] 𝕜 => f x))) ↔ _
  rw [tendsto_comap_iff, tendsto_pi_nhds]
  rfl

/-- Strong convergence implies weak convergence, with no completeness assumption. -/
example (u : ℕ → E) (x : E) (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => toWeakSpace 𝕜 E (u n)) atTop (𝓝 (toWeakSpace 𝕜 E x)) :=
  (toWeakSpaceCLM 𝕜 E).continuous.continuousAt.tendsto.comp h

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- In a Hilbert space these tests are exactly the fixed inner-product tests,
using Lean's convention that the second variable is linear. -/
theorem hilbert_weakSeq_iff_inner (u : ℕ → H) (x : H) :
    Tendsto (fun n => toWeakSpace 𝕜 H (u n)) atTop (𝓝 (toWeakSpace 𝕜 H x)) ↔
    ∀ y : H, Tendsto (fun n => ⟪y, u n⟫_𝕜) atTop (𝓝 ⟪y, x⟫_𝕜) := by
  rw [weakSeq_iff_dual (𝕜 := 𝕜)]
  constructor
  · intro h y
    exact h (InnerProductSpace.toDual 𝕜 H y)
  · intro h f
    obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual 𝕜 H).surjective f
    exact h y

/-- Weak convergence together with convergence of norms is precisely strong
convergence in a Hilbert space.
Math Workspace anchor: h-78ffaf7b0ca448b6 范数收敛的补充条件 -/
theorem hilbert_weakSeq_norm_iff_strong (u : ℕ → H) (x : H)
    (hw : Tendsto (fun n => toWeakSpace 𝕜 H (u n)) atTop (𝓝 (toWeakSpace 𝕜 H x))) :
    Tendsto u atTop (𝓝 x) ↔ Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖x‖) := by
  constructor
  · exact fun h => h.norm
  · intro hn
    have hi := (hilbert_weakSeq_iff_inner u x).mp hw x
    have hr : Tendsto (fun n => RCLike.re ⟪x,u n⟫_𝕜) atTop (𝓝 (‖x‖ ^ 2)) := by
      simpa only [Function.comp_def, inner_self_eq_norm_sq] using
        (RCLike.continuous_re.continuousAt.tendsto.comp hi)
    have hsq : Tendsto (fun n => ‖u n - x‖ ^ 2) atTop (𝓝 0) := by
      have h := ((hn.pow 2).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hr)).add
        (tendsto_const_nhds (x := ‖x‖ ^ 2))
      have hz : ‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 + ‖x‖ ^ 2 = 0 := by ring
      rw [hz] at h
      exact h.congr (fun n => by rw [norm_sub_sq (𝕜 := 𝕜), inner_re_symm (u n) x])
    have hdist : Tendsto (fun n => ‖u n - x‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hdist
end Hilbert

local notation "ℓ₂" => lp (fun _ : ℕ => 𝕜) 2

/-- Every square-summable sequence tends to zero in each moving coordinate. -/
theorem l2_coordinates_tendsto_zero (x : ℓ₂) :
    Tendsto (fun n : ℕ => x n) atTop (𝓝 (0 : 𝕜)) := by
  have hs : Summable (fun n : ℕ => ‖x n‖ ^ 2) := by
    have h := (lp.memℓp x).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hsq : Tendsto (fun n : ℕ => ‖x n‖ ^ 2) atTop (𝓝 0) := by
    rw [← Nat.cofinite_eq_atTop]
    exact hs.tendsto_cofinite_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)

/-- The actual coordinate vector sequence, not a finite-dimensional surrogate. -/
def l2CoordinateVector (n : ℕ) : ℓ₂ := lp.single 2 n (1 : 𝕜)

theorem l2CoordinateVector_norm (n : ℕ) : ‖l2CoordinateVector (𝕜 := 𝕜) n‖ = 1 := by
  rw [l2CoordinateVector, lp.norm_single (by norm_num), norm_one]

/-- Coordinate vectors weakly converge to zero but are all unit vectors and
hence do not converge strongly.
Math Workspace anchor: h-0d1d07e6db78ada4 移走的坐标 -/
theorem l2CoordinateVector_weak_not_strong :
    Tendsto (fun n => toWeakSpace 𝕜 ℓ₂ (l2CoordinateVector (𝕜 := 𝕜) n)) atTop
      (𝓝 (toWeakSpace 𝕜 ℓ₂ 0)) ∧
      (∀ n, ‖l2CoordinateVector (𝕜 := 𝕜) n‖ = 1) ∧
      ¬ Tendsto (l2CoordinateVector (𝕜 := 𝕜)) atTop (𝓝 0) := by
  refine ⟨(hilbert_weakSeq_iff_inner _ _).mpr ?_, l2CoordinateVector_norm, ?_⟩
  · intro y
    have hy := l2_coordinates_tendsto_zero y
    have hconj := (RCLike.continuous_conj.continuousAt.tendsto.comp hy)
    simpa only [Function.comp_def, map_zero, inner_zero_right, l2CoordinateVector,
      lp.inner_single_right, RCLike.inner_apply, one_mul] using hconj
  · intro h
    have hn : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
      simpa only [l2CoordinateVector_norm, norm_zero] using h.norm
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hn)

end MathLibrary.FunctionalAnalysis
