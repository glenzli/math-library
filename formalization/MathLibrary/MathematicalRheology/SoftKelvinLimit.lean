import MathLibrary.MathematicalRheology.KelvinCompleteMonotonicity
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The soft-spring limit of a single Kelvin–Voigt branch -/

namespace MathLibrary.MathematicalRheology

open Filter Set
open scoped Topology

/-- The step compliance of one Kelvin branch with viscosity `η` and modulus `E`.

Math Workspace anchor: h-799f2b8818f2bb42
-/
noncomputable def singleKelvinCreep (η E t : ℝ) : ℝ :=
  (1 - Real.exp (-(E * t / η))) / E

/-- This is the one-branch case of the finite compliance with no series spring.

Math Workspace anchor: h-799f2b8818f2bb42
-/
theorem single_kelvin_creep_from_finite (η E t : ℝ) :
    singleKelvinCreep η E t =
      finiteKelvinCompliance 0 (fun _ : Unit => 1 / E) (fun _ => E / η) t := by
  rw [finite_kelvin_branch_formula, Fintype.sum_unique, zero_add, singleKelvinCreep]
  rw [show -(E / η) * t = -(E * t / η) by ring]
  ring

private theorem exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let F := fun u : ℝ => 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hDeriv (u : ℝ) : HasDerivAt F (u - 1 + Real.exp (-u)) u := by
    have hLinear := (hasDerivAt_id u).const_sub (1 : ℝ)
    have hSquare := ((hasDerivAt_id u).pow 2).div_const 2
    have hExp : HasDerivAt (fun v : ℝ => Real.exp (-v)) (Real.exp (-u) * (-1)) u :=
      ((hasDerivAt_id u).neg).exp
    convert (hLinear.add hSquare).sub hExp using 1
    simp only [id_eq]
    ring
  have hCont : ContinuousOn F (Ici 0) := by
    unfold F
    fun_prop
  have hMono : MonotoneOn F (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hCont
      (fun u _ => (hDeriv u).differentiableAt.differentiableWithinAt) fun u _ => ?_
    rw [(hDeriv u).deriv]
    linarith [Real.one_sub_le_exp_neg u]
  have hZero : F 0 = 0 := by norm_num [F]
  have hF : 0 ≤ F x := hZero ▸ hMono (by simp) (show x ∈ Ici 0 from hx) hx
  change 0 ≤ 1 - x + x ^ 2 / 2 - Real.exp (-x) at hF
  exact sub_nonneg.mp hF

/-- The actual pointwise error is between zero and the bound in Exercise 4.4.

Math Workspace anchor: h-799f2b8818f2bb42
-/
theorem single_kelvin_creep_error {η E t : ℝ} (hη : 0 < η) (hE : 0 < E) (ht : 0 ≤ t) :
    0 ≤ t / η - singleKelvinCreep η E t ∧
      t / η - singleKelvinCreep η E t ≤ E * t ^ 2 / (2 * η ^ 2) := by
  let x := E * t / η
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hE.le ht) hη.le
  have hLo : 0 ≤ x - (1 - Real.exp (-x)) := by linarith [Real.one_sub_le_exp_neg x]
  have hHi : x - (1 - Real.exp (-x)) ≤ x ^ 2 / 2 := by linarith [exp_neg_le_quadratic hx]
  have hX : x / E = t / η := by
    dsimp [x]
    field_simp [hE.ne', hη.ne']
  have hGap : t / η - singleKelvinCreep η E t = (x - (1 - Real.exp (-x))) / E := by
    rw [sub_div, hX]
    rfl
  have hBound : (x ^ 2 / 2) / E = E * t ^ 2 / (2 * η ^ 2) := by
    dsimp [x]
    field_simp [hE.ne', hη.ne']
  rw [hGap, ← hBound]
  exact ⟨div_nonneg hLo hE.le, div_le_div_of_nonneg_right hHi hE.le⟩

/-- As the modulus decreases to zero through positive values, convergence
to the dashpot compliance is uniform on every finite interval `[0,T]`.

Math Workspace anchor: h-799f2b8818f2bb42
-/
theorem soft_kelvin_uniform_on_compact {η T : ℝ} (hη : 0 < η) (_hT : 0 ≤ T) :
    TendstoUniformlyOn (singleKelvinCreep η) (fun t : ℝ => t / η) (𝓝[>] (0 : ℝ)) (Icc 0 T) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hPositive : ∀ᶠ E : ℝ in 𝓝[>] (0 : ℝ), 0 < E := self_mem_nhdsWithin
  have hScale : Tendsto (fun E : ℝ => E * T ^ 2 / (2 * η ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hContinuous : ContinuousAt (fun E : ℝ => E * T ^ 2 / (2 * η ^ 2)) 0 := by fun_prop
    simpa only [zero_mul, zero_div] using hContinuous.continuousWithinAt.tendsto
  have hSmall : ∀ᶠ E : ℝ in 𝓝[>] (0 : ℝ), E * T ^ 2 / (2 * η ^ 2) < ε :=
    hScale (eventually_lt_nhds hε)
  filter_upwards [hPositive, hSmall] with E hE hET t ht
  obtain ⟨hNonneg, hError⟩ := single_kelvin_creep_error hη hE ht.1
  rw [Real.dist_eq, abs_of_nonneg hNonneg]
  refine (hError.trans ?_).trans_lt hET
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) hE.le)
    (by positivity)

/-- For every fixed positive modulus, the error grows beyond every real bound
at some nonnegative time, so convergence on the entire half-line fails.

Math Workspace anchor: h-799f2b8818f2bb42
-/
theorem soft_kelvin_error_unbounded {η E : ℝ} (hη : 0 < η) (hE : 0 < E) (L : ℝ) :
    ∃ t ≥ 0, L < t / η - singleKelvinCreep η E t := by
  let t := η * (max L 0 + 1 / E + 1)
  have ht : 0 ≤ t := by
    exact mul_nonneg hη.le (add_nonneg (add_nonneg (le_max_right L 0) (one_div_pos.mpr hE).le) zero_le_one)
  have hTime : t / η = max L 0 + 1 / E + 1 := by
    dsimp [t]
    rw [mul_comm η, mul_div_cancel_right₀ _ hη.ne']
  have hCompliance : singleKelvinCreep η E t ≤ 1 / E :=
    div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) hE.le
  refine ⟨t, ht, ?_⟩
  linarith [le_max_left L 0]

/-- The one-sided family fails the uniform limit test on `[0,∞)`.

Math Workspace anchor: h-799f2b8818f2bb42
-/
theorem soft_kelvin_not_uniform_on_half_line {η : ℝ} (hη : 0 < η) :
    ¬TendstoUniformlyOn (singleKelvinCreep η) (fun t : ℝ => t / η) (𝓝[>] (0 : ℝ)) (Ici 0) := by
  intro h
  have hPositive : ∀ᶠ E : ℝ in 𝓝[>] (0 : ℝ), 0 < E := self_mem_nhdsWithin
  have hClose := Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one
  obtain ⟨E, hE, hAll⟩ := (hPositive.and hClose).exists
  obtain ⟨t, ht, hLarge⟩ := soft_kelvin_error_unbounded hη hE 1
  have hSmall := hAll t (show t ∈ Ici 0 from ht)
  rw [Real.dist_eq, abs_of_pos (zero_lt_one.trans hLarge)] at hSmall
  exact lt_asymm hLarge hSmall

/-- Each positive-modulus curve tends to its finite compliance plateau, while
the zero-modulus dashpot compliance tends to positive infinity.

Math Workspace anchor: h-799f2b8818f2bb42
-/
theorem soft_kelvin_long_time {η E : ℝ} (hη : 0 < η) (hE : 0 < E) :
    Tendsto (singleKelvinCreep η E) atTop (𝓝 (1 / E)) ∧
      Tendsto (fun t : ℝ => t / η) atTop atTop := by
  refine ⟨?_, tendsto_id.atTop_div_const hη⟩
  have hScale : Tendsto (fun t : ℝ => -(E * t / η)) atTop atBot := by
    have h := (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop).const_mul_atTop_of_neg
      (neg_neg_of_pos (div_pos hE hη))
    convert h using 1
    funext t
    simp only [id_eq]
    ring
  have hExp := Real.tendsto_exp_atBot.comp hScale
  have hConst : Tendsto (fun _ : ℝ => 1) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
  simpa only [singleKelvinCreep, Function.comp_apply, sub_zero] using (hConst.sub hExp).div_const E

end MathLibrary.MathematicalRheology
