import MathLibrary.KineticTheoryOfGases.RobinBoundary
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.KineticTheoryOfGases.RobinBoundary

open Set

noncomputable section

/-- The stationary equations on the closed interval and the outward flux laws at both walls. -/
structure IsSteadyProfile (L D κ₀ κL g₀ gL : ℝ) (ρ j : ℝ → ℝ) : Prop where
  flux_derivative : ∀ x ∈ Icc 0 L, HasDerivWithinAt j 0 (Icc 0 L) x
  density_derivative : ∀ x ∈ Icc 0 L, HasDerivWithinAt ρ (-(j x) / D) (Icc 0 L) x
  left_wall : -j 0 = κ₀ * (ρ 0 - g₀)
  right_wall : j L = κL * (ρ L - gL)

private theorem hasDerivAt_affine (A J D x : ℝ) :
    HasDerivAt (fun y : ℝ => A - J * y / D) (-J / D) x := by
  simpa only [neg_div] using (((hasDerivAt_const_mul J).div_const D).const_sub A :
    HasDerivAt (fun y : ℝ => A - J * y / D) (-(J / D)) x)

/-- A steady profile has constant flux and affine density. The two remaining equations
are precisely the left and right exchange laws. -/
theorem steady_iff_affine {L D κ₀ κL g₀ gL : ℝ} {ρ j : ℝ → ℝ} (hL : 0 < L) :
    IsSteadyProfile L D κ₀ κL g₀ gL ρ j ↔
      ∃ J A : ℝ, EqOn j (fun _ => J) (Icc 0 L) ∧
        EqOn ρ (fun x => A - J * x / D) (Icc 0 L) ∧
        -J = κ₀ * (A - g₀) ∧ J = κL * (A - J * L / D - gL) := by
  have hleft : (0 : ℝ) ∈ Icc 0 L := left_mem_Icc.mpr hL.le
  have hright : L ∈ Icc 0 L := right_mem_Icc.mpr hL.le
  constructor
  · intro h
    have hdiff := uniqueDiffOn_Icc hL
    have hj : EqOn j (fun _ => j 0) (Icc 0 L) :=
      constant_of_derivWithin_zero (fun x hx => (h.flux_derivative x hx).differentiableWithinAt)
        (fun x hx =>
          (h.flux_derivative x (mem_Icc_of_Ico hx)).derivWithin (hdiff x (mem_Icc_of_Ico hx)))
    have hρ : EqOn ρ (fun x => ρ 0 - j 0 * x / D) (Icc 0 L) := by
      apply eq_of_derivWithin_eq
        (fun x hx => (h.density_derivative x hx).differentiableWithinAt)
        (fun x _ => (hasDerivAt_affine (ρ 0) (j 0) D x).differentiableAt.differentiableWithinAt)
      · intro x hx
        have hx' := mem_Icc_of_Ico hx
        rw [(h.density_derivative x hx').derivWithin (hdiff x hx'),
          (hasDerivAt_affine (ρ 0) (j 0) D x).hasDerivWithinAt.derivWithin (hdiff x hx'), hj hx']
      · simp
    exact ⟨j 0, ρ 0, hj, hρ, h.left_wall, by simpa only [hj hright, hρ hright] using h.right_wall⟩
  · rintro ⟨J, A, hj, hρ, h₀, h₁⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      exact (hasDerivAt_const x J).hasDerivWithinAt.congr_of_mem (fun _ hy => hj hy) hx
    · intro x hx
      rw [hj hx]
      exact (hasDerivAt_affine A J D x).hasDerivWithinAt.congr_of_mem (fun _ hy => hρ hy) hx
    · simpa only [hj hleft, hρ hleft, mul_zero, zero_div, sub_zero] using h₀
    · simpa only [hj hright, hρ hright] using h₁

/-- The steady rightward flux with two positive exchange coefficients. -/
def steadyFlux (L D κ₀ κL g₀ gL : ℝ) : ℝ :=
  (g₀ - gL) / (L / D + 1 / κ₀ + 1 / κL)

/-- Math Workspace anchor: h-a6b96fc91070740f
The unique steady profile with two positive exchange coefficients. -/
theorem steady_iff_positive_exchange {L D κ₀ κL g₀ gL : ℝ} {ρ j : ℝ → ℝ}
    (hL : 0 < L) (hD : 0 < D) (hκ₀ : 0 < κ₀) (hκL : 0 < κL) :
    IsSteadyProfile L D κ₀ κL g₀ gL ρ j ↔
      EqOn j (fun _ => steadyFlux L D κ₀ κL g₀ gL) (Icc 0 L) ∧
      EqOn ρ (fun x => g₀ - steadyFlux L D κ₀ κL g₀ gL / κ₀ -
        steadyFlux L D κ₀ κL g₀ gL * x / D) (Icc 0 L) := by
  let J := steadyFlux L D κ₀ κL g₀ gL
  change _ ↔ EqOn j (fun _ => J) (Icc 0 L) ∧
    EqOn ρ (fun x => g₀ - J / κ₀ - J * x / D) (Icc 0 L)
  have hres : 0 < L / D + 1 / κ₀ + 1 / κL :=
    add_pos (add_pos (div_pos hL hD) (one_div_pos.mpr hκ₀)) (one_div_pos.mpr hκL)
  rw [steady_iff_affine hL]
  constructor
  · rintro ⟨flux, A, hj, hρ, h₀, h₁⟩
    have hleft : A = g₀ - flux / κ₀ := by
      have hl := (div_eq_iff hκ₀.ne').mpr (h₀.trans (mul_comm _ _))
      calc
        A = g₀ + (-flux / κ₀) := by rw [hl]; ring
        _ = g₀ - flux / κ₀ := by rw [neg_div, ← sub_eq_add_neg]
    have hright : flux / κL = A - flux * L / D - gL :=
      (div_eq_iff hκL.ne').mpr (h₁.trans (mul_comm _ _))
    have hflux : flux = J := by
      change flux = (g₀ - gL) / (L / D + 1 / κ₀ + 1 / κL)
      apply (eq_div_iff hres.ne').mpr
      calc
        flux * (L / D + 1 / κ₀ + 1 / κL) = flux * L / D + flux / κ₀ + flux / κL := by ring
        _ = g₀ - gL := by linarith only [hleft, hright]
    simpa only [hleft, hflux] using And.intro hj hρ
  · rintro ⟨hj, hρ⟩
    have hjres : J * L / D + J / κ₀ + J / κL = g₀ - gL := by
      calc
        _ = J * (L / D + 1 / κ₀ + 1 / κL) := by ring
        _ = _ := (eq_div_iff hres.ne').mp
          (show J = (g₀ - gL) / (L / D + 1 / κ₀ + 1 / κL) from rfl)
    refine ⟨J, g₀ - J / κ₀, hj, hρ, ?_, ?_⟩
    · field_simp [hκ₀.ne']
      ring
    · have hright : J / κL = g₀ - J / κ₀ - J * L / D - gL := by linarith only [hjres]
      simpa only [mul_comm κL] using (div_eq_iff hκL.ne').mp hright

private theorem steady_iff_reflecting {L D κ₀ κL g₀ gL : ℝ} {ρ j : ℝ → ℝ}
    (hL : 0 < L) (hr : κ₀ = 0 ∨ κL = 0) :
    IsSteadyProfile L D κ₀ κL g₀ gL ρ j ↔
      EqOn j (fun _ => 0) (Icc 0 L) ∧
      ∃ A : ℝ, EqOn ρ (fun _ => A) (Icc 0 L) ∧ κ₀ * (A - g₀) = 0 ∧ κL * (A - gL) = 0 := by
  rw [steady_iff_affine hL]
  constructor
  · rintro ⟨J, A, hj, hρ, h₀, h₁⟩
    have hzero : J = 0 := by
      rcases hr with h | h
      · simpa [h] using h₀
      · simpa [h] using h₁
    subst J
    exact ⟨hj, A, by simpa using hρ, by simpa using h₀.symm, by simpa using h₁.symm⟩
  · rintro ⟨hj, A, hρ, h₀, h₁⟩
    exact ⟨0, A, hj, by simpa using hρ, by simpa using h₀.symm, by simpa using h₁.symm⟩

/-- Math Workspace anchor: h-a6b96fc91070740f
A reflecting left wall leaves the right reservoir density. -/
theorem steady_iff_left_reflecting {L D κL g₀ gL : ℝ} {ρ j : ℝ → ℝ}
    (hL : 0 < L) (hκL : 0 < κL) :
    IsSteadyProfile L D 0 κL g₀ gL ρ j ↔
      EqOn j (fun _ => 0) (Icc 0 L) ∧ EqOn ρ (fun _ => gL) (Icc 0 L) := by
  rw [steady_iff_reflecting hL (Or.inl rfl)]
  simp [hκL.ne', sub_eq_zero]

/-- Math Workspace anchor: h-a6b96fc91070740f
A reflecting right wall leaves the left reservoir density. -/
theorem steady_iff_right_reflecting {L D κ₀ g₀ gL : ℝ} {ρ j : ℝ → ℝ}
    (hL : 0 < L) (hκ₀ : 0 < κ₀) :
    IsSteadyProfile L D κ₀ 0 g₀ gL ρ j ↔
      EqOn j (fun _ => 0) (Icc 0 L) ∧ EqOn ρ (fun _ => g₀) (Icc 0 L) := by
  rw [steady_iff_reflecting hL (Or.inr rfl)]
  simp [hκ₀.ne', sub_eq_zero]

/-- Math Workspace anchor: h-a6b96fc91070740f
With both walls reflecting, any constant density is steady. -/
theorem steady_iff_two_reflecting {L D g₀ gL : ℝ} {ρ j : ℝ → ℝ} (hL : 0 < L) :
    IsSteadyProfile L D 0 0 g₀ gL ρ j ↔
      EqOn j (fun _ => 0) (Icc 0 L) ∧ ∃ A : ℝ, EqOn ρ (fun _ => A) (Icc 0 L) := by
  rw [steady_iff_reflecting hL (Or.inl rfl)]
  simp

/-- Math Workspace anchor: h-8b588511ac5b7fcb
Matching the exercise's left wall at coefficient two requires `ε ≤ 1/2`. -/
theorem exercise_12_2_left_admissible {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r ∧ r ≤ 1)
    (hmatch : exchangeCoefficient 1 ε r = 2) : ε ≤ 1 / 2 := by
  have hrden : 0 < 1 + r := add_pos_of_pos_of_nonneg zero_lt_one hr.1
  have hratio : (1 - r) / (1 + r) ≤ 1 :=
    (div_le_one hrden).mpr ((sub_le_self _ hr.1).trans (le_add_of_nonneg_right hr.1))
  have hbound : exchangeCoefficient 1 ε r ≤ 1 / ε := by
    simpa only [exchangeCoefficient, mul_one] using
      mul_le_mul_of_nonneg_left hratio (div_nonneg zero_le_one hε.le)
  rw [hmatch] at hbound
  linarith only [(le_div_iff₀ hε).mp hbound]

/-- Math Workspace anchor: h-8b588511ac5b7fcb
The exercise data uniquely determine the flux and density on `[0, 1]`. -/
theorem exercise_12_2_steady_iff {ρ j : ℝ → ℝ} :
    IsSteadyProfile 1 1 2 1 3 0 ρ j ↔
      EqOn j (fun _ => 6 / 5) (Icc 0 1) ∧ EqOn ρ (fun x => 12 / 5 - 6 * x / 5) (Icc 0 1) := by
  have hJ : steadyFlux 1 1 2 1 3 0 = 6 / 5 := by norm_num [steadyFlux]
  have hρ : (fun x : ℝ => 3 - (6 / 5) / 2 - (6 / 5) * x / 1) =
      (fun x : ℝ => 12 / 5 - 6 * x / 5) := by
    funext x
    ring
  have hsteady := steady_iff_positive_exchange (L := 1) (D := 1) (κ₀ := 2) (κL := 1)
    (g₀ := 3) (gL := 0) (ρ := ρ) (j := j) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simpa only [hJ, hρ] using hsteady

/-- Math Workspace anchor: h-8b588511ac5b7fcb
Matched reflections, the exact steady profile, and both outward wall fluxes. -/
theorem exercise_12_2 {ε : ℝ} (hε : 0 < ε) (hfit : ε ≤ 1 / 2) :
    let r₀ := (1 - 2 * ε) / (1 + 2 * ε)
    let rL := (1 - ε) / (1 + ε)
    let ρ := fun x : ℝ => 12 / 5 - 6 * x / 5
    let j := fun _ : ℝ => 6 / 5
    (0 ≤ r₀ ∧ r₀ ≤ 1 ∧ exchangeCoefficient 1 ε r₀ = 2) ∧
    (0 ≤ rL ∧ rL ≤ 1 ∧ exchangeCoefficient 1 ε rL = 1) ∧
    IsSteadyProfile 1 1 2 1 3 0 ρ j ∧
    2 * (ρ 0 - 3) = -j 0 ∧ ρ 1 - 0 = j 1 ∧ -j 0 < 0 ∧ 0 < j 1 := by
  dsimp
  have h₀ := reflectionProbability_matches zero_lt_one hε (by norm_num : (0 : ℝ) ≤ 2)
    (show ε * (2 : ℝ) ≤ 1 by linarith only [hfit])
  have h₁ := reflectionProbability_matches zero_lt_one hε zero_le_one
    (show ε * (1 : ℝ) ≤ 1 by linarith only [hfit])
  have hp : IsSteadyProfile 1 1 2 1 3 0 (fun x => 12 / 5 - 6 * x / 5) (fun _ => 6 / 5) :=
    exercise_12_2_steady_iff.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  refine ⟨?_, ?_, hp, ?_⟩
  · simpa only [reflectionProbability, mul_comm ε 2, and_assoc] using h₀
  · simpa only [reflectionProbability, mul_one, and_assoc] using h₁
  · norm_num

end

end MathLibrary.KineticTheoryOfGases.RobinBoundary
