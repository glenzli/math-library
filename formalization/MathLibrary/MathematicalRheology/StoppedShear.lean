import MathLibrary.MathematicalRheology.SteadyShear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Oldroyd–B conformation after shear cessation -/

namespace MathLibrary.MathematicalRheology

open Matrix Set

/-- Simple shear conformation with `A₂₂ = 1`, off-diagonal component `B`,
and diagonal difference `N`.

Math Workspace anchor: h-ecae886410d5a54f
-/
noncomputable def oldroydShearConformation (B N : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 + N, B; B, 1]

private theorem shear_conformation_det (B N : ℝ) :
    (oldroydShearConformation B N).det = 1 + N - B ^ 2 := by
  simp [oldroydShearConformation, Matrix.det_fin_two_of, pow_two]

private theorem decay_eq_exp {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t ∈ Ioi 0, HasDerivAt f (-f t) t) :
    EqOn f (fun t => f 0 * Real.exp (-t)) (Ici 0) := by
  let F := fun t : ℝ => Real.exp t * f t
  have hD (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt F 0 t := by
    have h := (Real.hasDerivAt_exp t).mul (hd t ht)
    convert h using 1
    ring
  obtain ⟨c, hc₁⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected (fun t ht => (hD t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hD t ht).deriv)
  have hc₂ : EqOn F (fun _ => c) (Ioi 0) := hc₁
  have hc₃ : EqOn F (fun _ => c) (Ici 0) := by
    apply hc₂.of_subset_closure (Real.continuous_exp.continuousOn.mul hc) continuousOn_const
      Ioi_subset_Ici_self
    rw [closure_Ioi]
  intro t ht
  have hZero : F 0 = c := hc₃ (by simp)
  have hValue : Real.exp t * f t = f 0 := by
    simpa only [F, Real.exp_zero, one_mul] using (hc₃ ht).trans hZero.symm
  calc
    f t = Real.exp (-t) * (Real.exp t * f t) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ = f 0 * Real.exp (-t) := by rw [hValue, mul_comm]

/-- The exponential with the given initial value solves either of the two
scalar conformation equations once the imposed rate vanishes.

Math Workspace anchor: h-ecae886410d5a54f
-/
theorem stopped_shear_profile (x : ℝ) :
    let f := fun u : ℝ => x * Real.exp (-u)
    f 0 = x ∧ Continuous f ∧ ∀ u : ℝ, HasDerivAt f (-f u) u := by
  refine ⟨by simp, continuous_const.mul (Real.continuous_exp.comp continuous_neg), fun u => ?_⟩
  simpa only [neg_mul, mul_one, mul_neg, one_mul] using
    (((hasDerivAt_id u).neg.exp).const_mul x)

/-- The zero-rate response from (18.1) is uniquely determined by the initial
components. The exact determinant stays positive if it starts positive.

Math Workspace anchor: h-ecae886410d5a54f
-/
theorem oldroyd_stopped_shear_solution (B N : ℝ → ℝ)
    (hBc : ContinuousOn B (Ici 0)) (hNc : ContinuousOn N (Ici 0))
    (hB : ∀ u ∈ Ioi 0, HasDerivAt B (-B u) u)
    (hN : ∀ u ∈ Ioi 0, HasDerivAt N (-N u) u) {u : ℝ} (hu : 0 ≤ u) :
    let A := oldroydShearConformation (B u) (N u)
    B u = B 0 * Real.exp (-u) ∧ N u = N 0 * Real.exp (-u) ∧
    A.det = 1 + N 0 * Real.exp (-u) - (B 0) ^ 2 * Real.exp (-2 * u) ∧
    (0 < (oldroydShearConformation (B 0) (N 0)).det → 0 < A.det) := by
  have hb := decay_eq_exp hBc hB (show u ∈ Ici 0 from hu)
  have hn := decay_eq_exp hNc hN (show u ∈ Ici 0 from hu)
  have hExpSq : Real.exp (-u) ^ 2 = Real.exp (-2 * u) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hDet : (oldroydShearConformation (B u) (N u)).det =
      1 + N 0 * Real.exp (-u) - (B 0) ^ 2 * Real.exp (-2 * u) := by
    rw [shear_conformation_det, hb, hn, mul_pow, hExpSq]
  refine ⟨hb, hn, hDet, fun hInitial => ?_⟩
  rw [hDet]
  have hSplit : 1 + N 0 * Real.exp (-u) - (B 0) ^ 2 * Real.exp (-2 * u) =
      (1 - Real.exp (-u)) + Real.exp (-u) * (oldroydShearConformation (B 0) (N 0)).det +
      (B 0) ^ 2 * (Real.exp (-u) - Real.exp (-2 * u)) := by
    rw [shear_conformation_det]
    ring
  rw [hSplit]
  have hA : 0 ≤ 1 - Real.exp (-u) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hB' : 0 < Real.exp (-u) * (oldroydShearConformation (B 0) (N 0)).det :=
    mul_pos (Real.exp_pos _) hInitial
  have hC : 0 ≤ (B 0) ^ 2 * (Real.exp (-u) - Real.exp (-2 * u)) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos hA hB') hC

/-- At cessation the polymer shear stress keeps its continuous value `GB₀`,
while the solvent shear stress is zero from the first stopped instant.

Math Workspace anchor: h-ecae886410d5a54f
-/
theorem oldroyd_stopped_shear_readouts (ηp τ ηs : ℝ) (B N g : ℝ → ℝ)
    (hContinuity : ContinuousAt B 0) (hStop : ∀ u : ℝ, 0 ≤ u → g u = 0) :
    let polymer := fun u => oldroydPolymerStress ηp τ (oldroydShearConformation (B u) (N u)) 0 1
    let solvent := fun u => ηs * g u
    ContinuousAt polymer 0 ∧ polymer 0 = (ηp / τ) * B 0 ∧
      ∀ u : ℝ, 0 ≤ u → solvent u = 0 := by
  have hPolymer : (fun u => oldroydPolymerStress ηp τ (oldroydShearConformation (B u) (N u)) 0 1) =
      fun u => (ηp / τ) * B u := by
    funext u
    norm_num [oldroydPolymerStress, oldroydShearConformation, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply]
  dsimp only
  refine ⟨?_, congrFun hPolymer 0, fun u hu => by simp [hStop u hu]⟩
  rw [hPolymer]
  exact continuousAt_const.mul hContinuity

end MathLibrary.MathematicalRheology
