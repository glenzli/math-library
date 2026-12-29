import MathLibrary.MathematicalRelativity.MaximalProperTime
import MathLibrary.MathematicalRelativity.Rapidity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp

/-! # Unit future timelike displacements and null velocity readings -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

/-- A nonzero null displacement retains nonzero spatial displacement under any Lorentz change of frame.
Math Workspace anchor: h-48c9759dcc33f090 -/
theorem null_displacement_no_rest {L : MinkowskiPlane ≃ₗ[ℝ] MinkowskiPlane} (hL : IsLorentz L)
    {w : MinkowskiPlane} (hw : w ≠ 0) (hnull : quadraticForm w = 0) : (L w).2 ≠ 0 := by
  intro h₂
  have h := (hL w).trans hnull
  rw [quadraticForm_apply, h₂, zero_pow two_ne_zero, sub_zero] at h
  have h₁ : (L w).1 = 0 := sq_eq_zero_iff.mp h
  exact hw (L.injective ((Prod.ext h₁ h₂).trans (map_zero L).symm))

/-- The physical speed of a positive rightgoing null displacement stays `c`.
The formal velocity endpoint still evaluates to one, outside the allowed parameter interval.
Math Workspace anchor: h-48c9759dcc33f090 -/
theorem right_null_ray_velocity {c β s : ℝ} (hc : 0 < c) (hβ : |β| < 1) (hs : 0 < s) :
    let W := velocityMap β (s, s)
    W.2 = W.1 ∧ 0 < W.1 ∧ W.2 / (W.1 / c) = c ∧
    (β + 1) / (1 + β * 1) = 1 ∧ ¬ |(1 : ℝ)| < 1 := by
  intro W
  have hF : 0 < velocityFactor β := by
    have h := (rapidity_velocity_formula (c := 1) (v := β) (by norm_num) hβ).2.2.2.1
    simp only [div_one] at h
    rw [h]
    exact Real.cosh_pos _
  have hsame : W.2 = W.1 := rfl
  have hW : 0 < W.1 := by
    change 0 < velocityFactor β * (s - β * s)
    rw [← one_sub_mul]
    exact mul_pos hF (mul_pos (sub_pos.mpr (abs_lt.mp hβ).2) hs)
  refine ⟨hsame, hW, ?_, ?_, by norm_num⟩
  · rw [hsame]
    field_simp [hc.ne', hW.ne']
  · have hden : (1 : ℝ) + β ≠ 0 := ne_of_gt (by linarith [(abs_lt.mp hβ).1])
    rw [mul_one, add_comm β 1, div_self hden]

/-- Normalize a future inertial displacement by the actual proper time of its straight segment,
in length units. Its components are the hyperbolic cosine and sine of its rapidity.
Math Workspace anchor: h-549393e32ea0915e -/
theorem inertial_displacement_normalized {c v : ℝ} (hc : 0 < c) (hv : |v| < c)
    {P Q : MinkowskiPlane} (ht : P.1 < Q.1)
    (hx : Q.2 - P.2 = v * ((Q.1 - P.1) / c)) :
    let T := Q.1 - P.1
    let X := Q.2 - P.2
    let κ := properTime (straightTimeSegment P Q 0 1) 0 1
    let η := Real.artanh (v / c)
    0 < κ ∧ κ = Real.sqrt (T ^ 2 - X ^ 2) ∧
      (T / κ, X / κ) = (Real.cosh η, Real.sinh η) := by
  intro T X κ η
  let β := v / c
  let r := Real.sqrt (1 - β ^ 2)
  have hT : 0 < T := sub_pos.mpr ht
  have hX : X = β * T := by
    change Q.2 - P.2 = (v / c) * (Q.1 - P.1)
    rw [hx]
    ring
  have hFormula := rapidity_velocity_formula hc hv
  have hβ : |β| < 1 := hFormula.1
  have hCosh : velocityFactor β = Real.cosh η := hFormula.2.2.2.1
  have hSinh : velocityFactor β * β = Real.sinh η := hFormula.2.2.2.2.1
  have hβsq : β ^ 2 < (1 : ℝ) ^ 2 := by rwa [sq_lt_sq, abs_one]
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hFuture : |Q.2 - P.2| < Q.1 - P.1 := by
    change |X| < T
    rw [hX, abs_mul, abs_of_pos hT]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hβ hT
  have hκ : κ = Real.sqrt (T ^ 2 - X ^ 2) :=
    (straightTimeSegment_attains (a := 0) (b := 1) (by norm_num) hFuture).2.2.2
  have hκMul : κ = T * r := by
    rw [hκ, hX, show T ^ 2 - (β * T) ^ 2 = T ^ 2 * (1 - β ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT.le]
  refine ⟨hκMul ▸ mul_pos hT hr, hκ, Prod.ext ?_ ?_⟩
  · change T / κ = Real.cosh η
    rw [hκMul, ← hCosh]
    change T / (T * r) = r⁻¹
    field_simp [hT.ne', hr.ne']
  · change X / κ = Real.sinh η
    rw [hκMul, hX, ← hSinh]
    change β * T / (T * r) = r⁻¹ * β
    field_simp [hT.ne', hr.ne']

/-- The future branch of the unit hyperbola has exactly one rapidity at each point.
Math Workspace anchor: h-549393e32ea0915e -/
theorem future_unit_hyperbola_rapidity (U : MinkowskiPlane) (h₀ : 0 < U.1)
    (hq : quadraticForm U = 1) :
    let η := Real.artanh (U.2 / U.1)
    (Real.cosh η, Real.sinh η) = U ∧ ∃! ξ : ℝ, (Real.cosh ξ, Real.sinh ξ) = U := by
  intro η
  let β := U.2 / U.1
  have hUnit : U.1 ^ 2 - U.2 ^ 2 = 1 := by simpa only [quadraticForm_apply] using hq
  have hAbs : |U.2| < U.1 := by
    rw [← abs_of_pos h₀, ← sq_lt_sq]
    linarith
  have hβ : |β| < 1 := by
    change |U.2 / U.1| < 1
    rwa [abs_div, abs_of_pos h₀, div_lt_one h₀]
  have hRadicand : 1 - β ^ 2 = (U.1⁻¹) ^ 2 := by
    dsimp [β]
    rw [div_pow, inv_pow]
    field_simp [h₀.ne']
    linarith
  have hScale : velocityFactor β = U.1 := by
    rw [velocityFactor, hRadicand, Real.sqrt_sq (inv_nonneg.mpr h₀.le), inv_inv]
  have hSpeed : velocityFactor β * β = U.2 := by
    rw [hScale]
    exact mul_div_cancel₀ _ h₀.ne'
  have hFormula := rapidity_velocity_formula (c := 1) (v := β) (by norm_num) hβ
  simp only [div_one] at hFormula
  have hp : (Real.cosh η, Real.sinh η) = U :=
    Prod.ext (hFormula.2.2.2.1.symm.trans hScale) (hFormula.2.2.2.2.1.symm.trans hSpeed)
  exact ⟨hp, ⟨η, hp, fun ξ h => Real.sinh_injective (congrArg Prod.snd (h.trans hp.symm))⟩⟩

/-- Without the positive time-coordinate condition the past unit displacement is a counterexample.
Math Workspace anchor: h-549393e32ea0915e -/
theorem past_unit_hyperbola_counterexample :
    quadraticForm (-1, 0) = 1 ∧ ¬ ∃ η : ℝ, (Real.cosh η, Real.sinh η) = ((-1, 0) : MinkowskiPlane) := by
  refine ⟨by norm_num [quadraticForm_apply], ?_⟩
  rintro ⟨η, hη⟩
  have h : Real.cosh η = -1 := congrArg Prod.fst hη
  linarith [Real.cosh_pos η]

end

end MathLibrary.MathematicalRelativity
