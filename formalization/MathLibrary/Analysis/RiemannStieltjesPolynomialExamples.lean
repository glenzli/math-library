import MathLibrary.Analysis.DarbouxStep
import MathLibrary.Analysis.RiemannStieltjesIntegrationByParts
import MathLibrary.Analysis.RiemannStieltjesJumps
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Polynomial and step Stieltjes exercises on the unit interval

The two evaluations of each actual integral use the smooth-integrator or
jump formula on one hand, and integration by parts on the other.
-/

namespace MathLibrary.Analysis.RiemannStieltjes

open BoxIntegral Darboux Set
open scoped BoxIntegral Interval

private theorem unit_ordered : (0 : ℝ) < 1 := zero_lt_one

private theorem derivWithin_square_on_unit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun s : ℝ => s ^ 2) (Icc 0 1) t = 2 * t := by
  have h := ((hasDerivAt_id t).pow 2).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc unit_ordered t ht)
  simpa using h

private theorem derivWithin_id_on_unit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin id (Icc 0 1) t = 1 :=
  (hasDerivAt_id t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc unit_ordered t ht)

private theorem lowerIntegral_square_unit :
    lowerIntegral (fun t : ℝ => t ^ 2) 0 1 = 1 / 3 := by
  have hc : Continuous (fun t : ℝ => t ^ 2) := continuous_id.pow 2
  rw [← orientedIntegral_of_le unit_ordered.le,
    orientedIntegral_eq_intervalIntegral_of_continuousOn hc.continuousOn, integral_pow]
  norm_num

private theorem lowerIntegral_twice_square_unit :
    lowerIntegral (fun t : ℝ => 2 * t ^ 2) 0 1 = 2 / 3 := by
  have hc : Continuous (fun t : ℝ => 2 * t ^ 2) := continuous_const.mul (continuous_id.pow 2)
  rw [← orientedIntegral_of_le unit_ordered.le,
    orientedIntegral_eq_intervalIntegral_of_continuousOn hc.continuousOn,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- Exercise 20.1 using the smooth integrator and the ordinary integral of `2t²`. -/
theorem hasIntegral_id_square_smooth :
    HasIntegral (intervalBox unit_ordered) IntegrationParams.Riemann
      (fun z => z 0) (increments (fun t => t ^ 2)).toSMul (2 / 3) := by
  have hs := hasIntegral_of_contDiffOn_integrator (f := id) (α := fun t => t ^ 2) unit_ordered
    continuous_id.continuousOn (contDiff_id.pow 2).contDiffOn
  let g := fun t : ℝ => t * derivWithin (fun u : ℝ => u ^ 2) (Icc 0 1) t
  change Darboux.IntegrableOn g 0 1 ∧ _ at hs
  have h := integrableOn_congr_off_finset hs.1 ∅ (g := fun t => 2 * t ^ 2) (by
    intro t ht
    dsimp [g]
    rw [derivWithin_square_on_unit ht.1]
    ring)
  have hv : lowerIntegral g 0 1 = 2 / 3 := h.2.symm.trans lowerIntegral_twice_square_unit
  have hIntegral := hs.2
  change HasIntegral _ _ _ _ (lowerIntegral g 0 1) at hIntegral
  simpa only [hv] using hIntegral

/-- The second evaluation uses the end term `1` and the ordinary integral `1/3`. -/
theorem hasIntegral_id_square_by_parts :
    HasIntegral (intervalBox unit_ordered) IntegrationParams.Riemann
      (fun z => z 0) (increments (fun t => t ^ 2)).toSMul (2 / 3) := by
  have hmono : MonotoneOn (fun t : ℝ => t ^ 2) (Icc 0 1) :=
    fun _ hs _ _ hst => pow_le_pow_left₀ hs.1 hst 2
  have hvar : BoundedVariationOn (fun t : ℝ => t ^ 2) (Icc 0 1) := by
    have h := hmono.eVariationOn_le (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, unit_ordered.le⟩)
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨unit_ordered.le, le_rfl⟩)
    rw [inter_self] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hparts := hasIntegral_integrationByParts (f := id) unit_ordered hvar contDiff_id.contDiffOn
  let g := fun t : ℝ => t ^ 2 * derivWithin id (Icc 0 1) t
  change Darboux.IntegrableOn g 0 1 ∧ _ at hparts
  have h := integrableOn_congr_off_finset hparts.1 ∅ (g := fun t => t ^ 2) (by
    intro t ht
    simp [g, derivWithin_id_on_unit ht.1])
  have hv : lowerIntegral g 0 1 = 1 / 3 := h.2.symm.trans lowerIntegral_square_unit
  have hIntegral := hparts.2
  change HasIntegral _ _ _ _ (1 * (1 : ℝ) ^ 2 - 0 * (0 : ℝ) ^ 2 - lowerIntegral g 0 1) at hIntegral
  rw [hv] at hIntegral
  norm_num at hIntegral ⊢
  exact hIntegral

/-- On `[0,1]` this is `t + 2` times the unit step of `[1/2,1]`. -/
noncomputable def midpointStepIntegrator : ℝ → ℝ := id + (2 : ℝ) • (Ici (1 / 2 : ℝ)).indicator 1

theorem midpointStepIntegrator_on_unit {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    midpointStepIntegrator t = t + 2 * (Icc (1 / 2 : ℝ) 1).indicator 1 t := by
  simp [midpointStepIntegrator, indicator, ht.2]

/-- The continuous contribution to Exercise 20.2. -/
theorem hasIntegral_square_id :
    HasIntegral (intervalBox unit_ordered) IntegrationParams.Riemann
      (fun z => (z 0) ^ 2) (increments id).toSMul (1 / 3) := by
  have hs := hasIntegral_of_contDiffOn_integrator (f := fun t => t ^ 2) (α := id) unit_ordered
    (continuous_id.pow 2).continuousOn contDiff_id.contDiffOn
  let g := fun t : ℝ => t ^ 2 * derivWithin id (Icc 0 1) t
  change Darboux.IntegrableOn g 0 1 ∧ _ at hs
  have h := integrableOn_congr_off_finset hs.1 ∅ (g := fun t => t ^ 2) (by
    intro t ht
    simp [g, derivWithin_id_on_unit ht.1])
  have hv : lowerIntegral g 0 1 = 1 / 3 := h.2.symm.trans lowerIntegral_square_unit
  have hi := hs.2
  change HasIntegral _ _ _ _ (lowerIntegral g 0 1) at hi
  simpa only [hv] using hi

/-- The integral against the unit jump in Exercise 20.2, before its weight of two. -/
theorem hasIntegral_square_midpoint_jump :
    HasIntegral (intervalBox unit_ordered) IntegrationParams.Riemann
      (fun z => (z 0) ^ 2) (increments ((Ici (1 / 2 : ℝ)).indicator 1)).toSMul (1 / 4) := by
  have h := hasIntegral_closedStep (f := fun t => t ^ 2) unit_ordered
    (c := 1 / 2) (by norm_num) (by norm_num)
    ((continuous_id.pow 2).continuousWithinAt (s := Icc (0 : ℝ) 1))
  norm_num at h ⊢
  exact h

/-- Exercise 20.2, with continuous contribution `1/3` and jump contribution `2·(1/4)`. -/
theorem hasIntegral_square_midpointStep_by_linearity :
    HasIntegral (intervalBox unit_ordered) IntegrationParams.Riemann
      (fun z => (z 0) ^ 2) (increments midpointStepIntegrator).toSMul (5 / 6) := by
  have h := hasIntegral_add_smul_integrator hasIntegral_square_id hasIntegral_square_midpoint_jump 2
  change HasIntegral _ _ _ (increments midpointStepIntegrator).toSMul _ at h
  convert h using 1
  norm_num

private theorem midpointStepIntegrator_monotone : Monotone midpointStepIntegrator := by
  intro s t hst
  change s + 2 * (Ici (1 / 2 : ℝ)).indicator 1 s ≤ t + 2 * (Ici (1 / 2 : ℝ)).indicator 1 t
  simp only [indicator, mem_Ici, Pi.one_apply]
  split_ifs <;> linarith

/-- The ordinary integral in the second integration-by-parts route. -/
theorem lowerIntegral_midpointStep_mul_two :
    lowerIntegral (fun t => midpointStepIntegrator t * (2 * t)) 0 1 = 2 / 3 + 3 / 2 := by
  let g := fun t => midpointStepIntegrator t * (2 * t)
  let left := fun t : ℝ => 2 * t ^ 2
  let right := fun t : ℝ => 2 * t ^ 2 + 4 * t
  have hc0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hc1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hcl : Continuous left := continuous_const.mul (continuous_id.pow 2)
  have hcr : Continuous right := hcl.add (continuous_const.mul continuous_id)
  have hL := integrableOn_congr_off_finset (integrableOn_of_continuousOn hc0 hcl.continuousOn)
    {1 / 2} (g := g) (by
      intro t ht
      have hlt : t < (1 / 2 : ℝ) := lt_of_le_of_ne ht.1.2 (by simpa using ht.2)
      simp only [left, g, midpointStepIntegrator, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        id_eq, indicator, mem_Ici, Pi.one_apply, if_neg (not_le.mpr hlt)]
      ring)
  have hR := integrableOn_congr_off_finset (integrableOn_of_continuousOn hc1 hcr.continuousOn)
    {1 / 2} (g := g) (by
      intro t ht
      simp only [right, g, midpointStepIntegrator, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        id_eq, indicator, mem_Ici, Pi.one_apply, if_pos (show (1 / 2 : ℝ) ≤ t from ht.1.1)]
      ring)
  have hi := (integrableOn_split_iff hc0 hc1).mpr ⟨hL.1, hR.1⟩
  change lowerIntegral g 0 1 = _
  rw [← lowerIntegral_add_of_le hi hc0 hc1, hL.2, hR.2,
    ← orientedIntegral_of_le hc0, ← orientedIntegral_of_le hc1,
    orientedIntegral_eq_intervalIntegral_of_continuousOn hcl.continuousOn,
    orientedIntegral_eq_intervalIntegral_of_continuousOn hcr.continuousOn]
  dsimp [left, right]
  have hlin : Continuous (fun t : ℝ => 4 * t) := continuous_const.mul continuous_id
  rw [intervalIntegral.integral_add (hcl.intervalIntegrable _ _) (hlin.intervalIntegrable _ _)]
  change (∫ t in (0 : ℝ)..1 / 2, 2 * t ^ 2) +
    ((∫ t in (1 / 2 : ℝ)..1, 2 * t ^ 2) + (∫ t in (1 / 2 : ℝ)..1, 4 * t)) = _
  rw [intervalIntegral.integral_const_mul _ (fun t : ℝ => t ^ 2),
    intervalIntegral.integral_const_mul _ (fun t : ℝ => t ^ 2),
    intervalIntegral.integral_const_mul _ (fun t : ℝ => t), integral_id]
  simp only [integral_pow]
  norm_num

/-- The same actual integral follows from the endpoint term `3` and ordinary integral `13/6`. -/
theorem hasIntegral_square_midpointStep_by_parts :
    HasIntegral (intervalBox unit_ordered) IntegrationParams.Riemann
      (fun z => (z 0) ^ 2) (increments midpointStepIntegrator).toSMul (5 / 6) := by
  have hvar : BoundedVariationOn midpointStepIntegrator (Icc (0 : ℝ) 1) := by
    have h := (midpointStepIntegrator_monotone.monotoneOn (Icc 0 1)).eVariationOn_le
      (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, unit_ordered.le⟩)
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨unit_ordered.le, le_rfl⟩)
    rw [inter_self] at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hparts := hasIntegral_integrationByParts (f := fun t => t ^ 2) unit_ordered hvar
    (contDiff_id.pow 2).contDiffOn
  let g := fun t : ℝ => midpointStepIntegrator t * derivWithin (fun u : ℝ => u ^ 2) (Icc 0 1) t
  change Darboux.IntegrableOn g 0 1 ∧ _ at hparts
  have h := integrableOn_congr_off_finset hparts.1 ∅ (g := fun t => midpointStepIntegrator t * (2 * t)) (by
    intro t ht
    simp [g, derivWithin_square_on_unit ht.1])
  have hv : lowerIntegral g 0 1 = 2 / 3 + 3 / 2 := h.2.symm.trans lowerIntegral_midpointStep_mul_two
  have hIntegral := hparts.2
  change HasIntegral _ _ _ _ ((1 : ℝ) ^ 2 * midpointStepIntegrator 1 -
    (0 : ℝ) ^ 2 * midpointStepIntegrator 0 - lowerIntegral g 0 1) at hIntegral
  rw [hv] at hIntegral
  norm_num [midpointStepIntegrator, indicator] at hIntegral ⊢
  exact hIntegral

end MathLibrary.Analysis.RiemannStieltjes
