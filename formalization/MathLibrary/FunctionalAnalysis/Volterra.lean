import MathLibrary.Analysis.Darboux
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UnitInterval

/-!
# The integration operator on the unit interval

Example 2.8 and exercise 2.2 use the operator that integrates from zero to the
input coordinate. Its powers have exact factorial bounds in the supremum norm.
-/

open MeasureTheory Set

namespace MathLibrary.FunctionalAnalysis

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Extend by the endpoint values so that the interval integral has a real-line integrand. -/
private noncomputable def volterraExtension (f : C(unitInterval, 𝕜)) (s : ℝ) : 𝕜 :=
  f (projIcc 0 1 zero_le_one s)

private theorem continuous_volterraExtension (f : C(unitInterval, 𝕜)) :
    Continuous (volterraExtension f) :=
  f.continuous.comp continuous_projIcc

private theorem volterraExtension_apply_coe (f : C(unitInterval, 𝕜)) (s : unitInterval) :
    volterraExtension f (s : ℝ) = f s := by
  unfold volterraExtension
  rw [projIcc_of_mem zero_le_one s.property]

private noncomputable def volterraContinuous (f : C(unitInterval, 𝕜)) : C(unitInterval, 𝕜) :=
  ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), volterraExtension f s,
    (intervalIntegral.continuous_primitive
      (fun a b => (continuous_volterraExtension f).intervalIntegrable a b) 0).comp
        continuous_subtype_val⟩

/-- The bounded linear operator taking the integral from zero to each input coordinate.

Math Workspace anchor: h-8396c6057779a107
-/
noncomputable def volterra (𝕜 : Type*) [RCLike 𝕜] :
    C(unitInterval, 𝕜) →L[𝕜] C(unitInterval, 𝕜) := by
  let V : C(unitInterval, 𝕜) →ₗ[𝕜] C(unitInterval, 𝕜) :=
    { toFun := volterraContinuous
      map_add' := fun f g => by
        ext t
        exact intervalIntegral.integral_add
          ((continuous_volterraExtension f).intervalIntegrable 0 t)
          ((continuous_volterraExtension g).intervalIntegrable 0 t)
      map_smul' := fun c f => by
        ext t
        exact intervalIntegral.integral_smul c (volterraExtension f) }
  refine V.mkContinuous 1 fun f => (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
  change ‖∫ s in (0 : ℝ)..(t : ℝ), volterraExtension f s‖ ≤ 1 * ‖f‖
  calc
    _ ≤ ‖f‖ * |(t : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun s _ => f.norm_coe_le_norm (projIcc 0 1 zero_le_one s))
    _ ≤ _ := by
      simpa only [sub_zero, abs_of_nonneg t.property.1, one_mul, mul_one] using
        mul_le_mul_of_nonneg_left t.property.2 (norm_nonneg f)

theorem volterra_apply (f : C(unitInterval, 𝕜)) (t : unitInterval) :
    volterra 𝕜 f t = ∫ s in (0 : ℝ)..(t : ℝ), f (projIcc 0 1 zero_le_one s) :=
  rfl

/-- Taking real and imaginary parts recovers the coordinatewise Darboux integrals.

Math Workspace anchor: h-8396c6057779a107
-/
theorem volterra_apply_darboux_parts (f : C(unitInterval, 𝕜)) (t : unitInterval) :
    RCLike.re (volterra 𝕜 f t) =
      Analysis.Darboux.orientedIntegral
        (fun s => RCLike.re (f (projIcc 0 1 zero_le_one s))) 0 t ∧
    RCLike.im (volterra 𝕜 f t) =
      Analysis.Darboux.orientedIntegral
        (fun s => RCLike.im (f (projIcc 0 1 zero_le_one s))) 0 t := by
  have hpart (L : 𝕜 →L[ℝ] ℝ) :
      L (volterra 𝕜 f t) =
        Analysis.Darboux.orientedIntegral (fun s => L (volterraExtension f s)) 0 t := by
    have hf := continuous_volterraExtension f
    calc
      _ = ∫ s in (0 : ℝ)..(t : ℝ), L (volterraExtension f s) :=
        (L.intervalIntegral_comp_comm (hf.intervalIntegrable 0 t)).symm
      _ = _ := (Analysis.Darboux.orientedIntegral_eq_intervalIntegral_of_continuousOn
        (L.continuous.comp hf).continuousOn).symm
  exact ⟨hpart RCLike.reCLM, hpart RCLike.imCLM⟩

/-- The primitive changes by at most the input norm times the distance of the two coordinates.

Math Workspace anchor: h-8396c6057779a107
-/
theorem norm_volterra_sub_apply_le (f : C(unitInterval, 𝕜)) (s t : unitInterval) :
    ‖volterra 𝕜 f t - volterra 𝕜 f s‖ ≤ |(t : ℝ) - (s : ℝ)| * ‖f‖ := by
  have hf := continuous_volterraExtension f
  change ‖(∫ x in (0 : ℝ)..(t : ℝ), volterraExtension f x) -
    (∫ x in (0 : ℝ)..(s : ℝ), volterraExtension f x)‖ ≤ _
  rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable 0 t)
    (hf.intervalIntegrable 0 s), mul_comm]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun x _ =>
    f.norm_coe_le_norm (projIcc 0 1 zero_le_one x)

private theorem integral_pow_div_factorial (t : ℝ) (n : ℕ) :
    (∫ s in (0 : ℝ)..t, s ^ n / (n.factorial : ℝ)) = t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_div]

/-- The pointwise bound retains the coordinate factor at every integration step.

Math Workspace anchor: h-544dc535d1d45370
-/
theorem norm_volterra_pow_apply_le (n : ℕ) (f : C(unitInterval, 𝕜)) (t : unitInterval) :
    ‖((volterra 𝕜 ^ n) f) t‖ ≤ ((t : ℝ) ^ n / (n.factorial : ℝ)) * ‖f‖ := by
  induction n generalizing t with
  | zero =>
    simpa using f.norm_coe_le_norm t
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, volterra_apply]
    let fn := (volterra 𝕜 ^ n) f
    change ‖∫ s in (0 : ℝ)..(t : ℝ), volterraExtension fn s‖ ≤ _
    have hfn := (continuous_volterraExtension fn).norm.intervalIntegrable (μ := volume) 0 (t : ℝ)
    have hg : Continuous (fun s : ℝ => (s ^ n / (n.factorial : ℝ)) * ‖f‖) :=
      ((continuous_id.pow n).div_const _).mul_const _
    calc
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖volterraExtension fn s‖ :=
        intervalIntegral.norm_integral_le_integral_norm t.property.1
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), (s ^ n / (n.factorial : ℝ)) * ‖f‖ := by
        refine intervalIntegral.integral_mono_on t.property.1 hfn (hg.intervalIntegrable 0 t)
          fun s hs => ?_
        let x : unitInterval := ⟨s, hs.1, hs.2.trans t.property.2⟩
        change ‖volterraExtension fn (x : ℝ)‖ ≤ _
        rw [volterraExtension_apply_coe]
        exact ih x
      _ = _ := by rw [intervalIntegral.integral_mul_const, integral_pow_div_factorial]

/-- The constant function one realizes the pointwise bound.

Math Workspace anchor: h-544dc535d1d45370
-/
theorem volterra_pow_apply_one (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (t : unitInterval) :
    ((volterra 𝕜 ^ n) (1 : C(unitInterval, 𝕜))) t =
      (((t : ℝ) ^ n / (n.factorial : ℝ) : ℝ) : 𝕜) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, volterra_apply]
    calc
      _ = ∫ s in (0 : ℝ)..(t : ℝ), ((s ^ n / (n.factorial : ℝ) : ℝ) : 𝕜) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le t.property.1] at hs
        let x : unitInterval := ⟨s, hs.1, hs.2.trans t.property.2⟩
        change volterraExtension ((volterra 𝕜 ^ n) 1) (x : ℝ) = _
        rw [volterraExtension_apply_coe]
        exact ih x
      _ = _ := by rw [RCLike.intervalIntegral_ofReal, integral_pow_div_factorial]

/-- The operator norm of each composition power is attained on the constant function one.

Math Workspace anchor: h-544dc535d1d45370
-/
theorem norm_volterra_pow (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ‖volterra 𝕜 ^ n‖ = 1 / (n.factorial : ℝ) := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    refine (norm_volterra_pow_apply_le n f t).trans ?_
    have ht : (t : ℝ) ^ n ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ t.property.1 t.property.2 n
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht (by positivity)) (norm_nonneg f)
  · have hvalue : ‖((volterra 𝕜 ^ n) (1 : C(unitInterval, 𝕜))) (1 : unitInterval)‖ =
        1 / (n.factorial : ℝ) := by
      rw [volterra_pow_apply_one, RCLike.norm_ofReal]
      change |(1 : ℝ) ^ n / (n.factorial : ℝ)| = _
      rw [one_pow, abs_of_nonneg (by positivity)]
    rw [← hvalue]
    exact (((volterra 𝕜 ^ n) (1 : C(unitInterval, 𝕜))).norm_coe_le_norm 1).trans
      (by simpa only [norm_one, mul_one] using (volterra 𝕜 ^ n).le_opNorm (1 : C(unitInterval, 𝕜)))

/-- The first and second operator norms give strictness in the composition inequality.

Math Workspace anchor: h-8396c6057779a107
-/
theorem volterra_norm_and_norm_comp_self (𝕜 : Type*) [RCLike 𝕜] :
    ‖volterra 𝕜‖ = 1 ∧ ‖(volterra 𝕜).comp (volterra 𝕜)‖ = 1 / 2 ∧
      ‖(volterra 𝕜).comp (volterra 𝕜)‖ < ‖volterra 𝕜‖ ^ 2 := by
  have h₁ : ‖volterra 𝕜‖ = 1 := by simpa using norm_volterra_pow 𝕜 1
  have h₂ : ‖(volterra 𝕜).comp (volterra 𝕜)‖ = 1 / 2 := by
    have h := norm_volterra_pow 𝕜 2
    rw [pow_two] at h
    norm_num [Nat.factorial] at h
    exact h
  refine ⟨h₁, h₂, ?_⟩
  rw [h₁, h₂]
  norm_num

end MathLibrary.FunctionalAnalysis
