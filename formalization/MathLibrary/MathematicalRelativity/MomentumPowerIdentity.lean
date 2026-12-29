import MathLibrary.MathematicalRelativity.FourMomentumMassShell
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Derivatives of the mass shell in proper and coordinate time -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set
open scoped Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem momentum_square_of_mass {c m : ℝ} (hc : 0 < c) (hm : 0 ≤ m) {P : ℝ × E}
    (hP : IsFourMomentum c m P) : spacetimeSquare P = (m * c) ^ 2 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hc.ne')
  calc
    c ^ 2 * spacetimeSquare P = fourMomentumEnergy c P ^ 2 - c ^ 2 * ‖P.2‖ ^ 2 := by
      rw [spacetimeSquare_eq, fourMomentumEnergy]
      ring
    _ = m ^ 2 * c ^ 4 := ((fourMomentum_iff_positive_mass_shell hc hm P).1 hP).2
    _ = c ^ 2 * (m * c) ^ 2 := by ring

/-- At any event in an actual local coordinate-time chart, differentiation of fixed-mass
four-momentum gives orthogonality and the coordinate power identity. The chain rule derives
the chart derivatives of both energy and spatial momentum from one proper-time derivative.
Math Workspace anchor: h-189c4d6d209b6733 -/
theorem fixed_mass_power_in_coordinate_time {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {X P : ℝ → ℝ × E} {τ : ℝ} {F : ℝ × E} (hP : HasDerivAt P F τ)
    (hX : HasDerivAt X (m⁻¹ • P τ) τ) (hMass : ∀ᶠ s in 𝓝 τ, IsFourMomentum c m (P s))
    {σ : ℝ → ℝ} (hσC : ContinuousAt σ ((X τ).1 / c)) (hσ₀ : σ ((X τ).1 / c) = τ)
    (hInverse : ∀ᶠ s in 𝓝 ((X τ).1 / c), (X (σ s)).1 / c = s) :
    let t := fun s : ℝ => (X s).1 / c
    let γ := (P τ).1 / (m * c)
    let p := fun s : ℝ => (P (σ s)).2
    let energy := fun s : ℝ => fourMomentumEnergy c (P (σ s))
    let x := fun s : ℝ => (X (σ s)).2
    let f := γ⁻¹ • F.2
    let v := (c ^ 2 / fourMomentumEnergy c (P τ)) • (P τ).2
    spacetimePairing (P τ) F = 0 ∧ 0 < γ ∧ HasDerivAt t γ τ ∧
    HasDerivAt p f (t τ) ∧ HasDerivAt x v (t τ) ∧
    HasDerivAt energy (inner ℝ f v) (t τ) ∧ F = γ • (inner ℝ f v / c, f) := by
  intro t γ p energy x f v
  have hE := ((fourMomentum_iff_positive_mass_shell hc hm.le (P τ)).1 hMass.self_of_nhds).1
  have ht : 0 < (P τ).1 := pos_of_mul_pos_right hE hc.le
  have hγ : 0 < γ := div_pos ht (mul_pos hm hc)
  have hP₁ : HasDerivAt (fun s => (P s).1) F.1 τ :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt τ hP
  have hP₂ : HasDerivAt (fun s => (P s).2) F.2 τ :=
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt τ hP
  have hQderiv : HasDerivAt (fun s => spacetimeSquare (P s)) (2 * spacetimePairing (P τ) F) τ := by
    have hd := (hP₁.pow 2).sub hP₂.norm_sq
    simp only [spacetimeSquare_eq]
    convert hd using 1
    simp only [spacetimePairing, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hLocalQ : (fun s => spacetimeSquare (P s)) =ᶠ[𝓝 τ] fun _ => (m * c) ^ 2 :=
    hMass.mono fun _ hs => momentum_square_of_mass hc hm.le hs
  have hQzero : HasDerivAt (fun s => spacetimeSquare (P s)) 0 τ :=
    (hasDerivAt_const τ ((m * c) ^ 2)).congr_of_eventuallyEq hLocalQ
  have hOrth : spacetimePairing (P τ) F = 0 := by linarith only [hQderiv.unique hQzero]
  have hX₁ : HasDerivAt (fun s => (X s).1) (m⁻¹ * (P τ).1) τ :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt τ hX
  have hX₂ : HasDerivAt (fun s => (X s).2) (m⁻¹ • (P τ).2) τ :=
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt τ hX
  have hT : HasDerivAt t γ τ := by
    convert hX₁.div_const c using 1
    change (P τ).1 / (m * c) = (m⁻¹ * (P τ).1) / c
    field_simp
  have hInv : HasDerivAt σ γ⁻¹ (t τ) := by
    apply HasDerivAt.of_local_left_inverse hσC (by rwa [hσ₀]) hγ.ne'
    exact hInverse
  have hAtP₁ : HasDerivAt (fun s => (P s).1) F.1 (σ (t τ)) := by rwa [hσ₀]
  have hAtP₂ : HasDerivAt (fun s => (P s).2) F.2 (σ (t τ)) := by rwa [hσ₀]
  have hAtX₂ : HasDerivAt (fun s => (X s).2) (m⁻¹ • (P τ).2) (σ (t τ)) := by rwa [hσ₀]
  have hVel : v = γ⁻¹ • (m⁻¹ • (P τ).2) := by
    change (c ^ 2 / (c * (P τ).1)) • (P τ).2 = ((P τ).1 / (m * c))⁻¹ • (m⁻¹ • (P τ).2)
    rw [smul_smul]
    congr 1
    field_simp
  have hPow : inner ℝ f v = γ⁻¹ * (c * F.1) := by
    change inner ℝ (γ⁻¹ • F.2) ((c ^ 2 / (c * (P τ).1)) • (P τ).2) = _
    have hmom := sub_eq_zero.mp hOrth
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (P τ).2 F.2, ← hmom]
    field_simp
  refine ⟨hOrth, hγ, hT, hAtP₂.scomp (t τ) hInv, ?_, ?_, ?_⟩
  · rw [hVel]
    exact hAtX₂.scomp (t τ) hInv
  · rw [hPow]
    have hDerivative := (hAtP₁.const_mul c).comp (t τ) hInv
    rw [mul_comm (c * F.1) γ⁻¹] at hDerivative
    exact hDerivative
  · refine Prod.ext ?_ ?_
    · change F.1 = γ * (inner ℝ f v / c)
      rw [hPow]
      field_simp
    · symm
      change γ • (γ⁻¹ • F.2) = F.2
      rw [smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]

/-- Under constant coordinate force and the given rest initial condition, the physical
momentum trajectory has the stated energy and coordinate velocity, and the work integral
is exactly its energy gain. The derivative assumption is only within the physical half-line.
Math Workspace anchor: h-3e64cc6757760136 -/
theorem constant_coordinate_force_momentum_work {c m f : ℝ} (hc : 0 < c) (hm : 0 < m) (hf : 0 < f)
    {P : ℝ → ℝ × ℝ} (hPhysical : ∀ s ≥ 0, IsFourMomentum c m (P s)) (hRest : (P 0).2 = 0)
    (hForce : ∀ s ≥ 0, HasDerivWithinAt (fun u => (P u).2) f (Ici 0) s) {t : ℝ} (ht : 0 ≤ t) :
    let p := fun s : ℝ => f * s
    let rad := fun s : ℝ => m ^ 2 * c ^ 4 + c ^ 2 * (p s) ^ 2
    let energy := fun s : ℝ => Real.sqrt (rad s)
    let v := fun s : ℝ => c ^ 2 * p s / energy s
    (P t).2 = p t ∧ fourMomentumEnergy c (P t) = energy t ∧
    c ^ 2 * (P t).2 / fourMomentumEnergy c (P t) = v t ∧
    0 ≤ v t ∧ |v t| < c ∧ HasDerivAt energy (f * v t) t ∧
    (∫ s in 0..t, f * v s) = energy t - m * c ^ 2 ∧ StrictMono p := by
  intro p rad energy v
  have hpDeriv (s : ℝ) : HasDerivAt p f s := by
    simpa [p] using (hasDerivAt_id s).const_mul f
  have hPC : ContinuousOn (fun s => (P s).2) (Icc 0 t) := by
    intro s hs
    exact (hForce s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hLin : (P t).2 = p t := by
    have hEqual := eq_of_has_deriv_right_eq
      (f := fun s => (P s).2) (g := p) (f' := fun _ => f) (a := 0) (b := t)
      (fun s hs => (hForce s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (fun s _ => (hpDeriv s).hasDerivWithinAt) hPC
      (HasDerivAt.continuousOn fun s _ => hpDeriv s) (by simpa [p] using hRest)
    exact hEqual t ⟨ht, le_rfl⟩
  have hRad (s : ℝ) : 0 < rad s :=
    add_pos_of_pos_of_nonneg (mul_pos (pow_pos hm 2) (pow_pos hc 4)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hPos (s : ℝ) : 0 < energy s := Real.sqrt_pos.mpr (hRad s)
  obtain ⟨hPhysE, hPhys⟩ := (fourMomentum_iff_positive_mass_shell hc hm.le (P t)).1 (hPhysical t ht)
  have hE : fourMomentumEnergy c (P t) = energy t := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq (hRad t).le hPhysE.le).2
    rw [hLin, Real.norm_eq_abs, sq_abs] at hPhys
    change m ^ 2 * c ^ 4 + c ^ 2 * (p t) ^ 2 = (fourMomentumEnergy c (P t)) ^ 2
    linarith only [hPhys]
  have hV : c ^ 2 * (P t).2 / fourMomentumEnergy c (P t) = v t := by rw [hLin, hE]
  have hNonneg : 0 ≤ v t := by
    change 0 ≤ c ^ 2 * (f * t) / energy t
    exact div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hf.le ht)) (hPos t).le
  have hVel : |v t| < c := by
    have h := (massive_fourMomentum_velocity_recovery hc hm (hPhysical t ht)).1
    change ‖(c ^ 2 / fourMomentumEnergy c (P t)) • (P t).2‖ < c at h
    rw [smul_eq_mul, div_mul_eq_mul_div, Real.norm_eq_abs, hV] at h
    exact h
  have hDeriv (s : ℝ) : HasDerivAt energy (f * v s) s := by
    have hPolynomial := (((hpDeriv s).pow 2).const_mul (c ^ 2)).const_add (m ^ 2 * c ^ 4)
    have hDerivative := hPolynomial.sqrt (hRad s).ne'
    convert hDerivative using 1
    change f * (c ^ 2 * p s / energy s) = c ^ 2 * (↑(2 : ℕ) * p s ^ (2 - 1) * f) / (2 * energy s)
    norm_num
    field_simp
  have hRadC : Continuous rad := continuous_const.add (continuous_const.mul ((continuous_const.mul continuous_id).pow 2))
  have hContinuous : Continuous energy := Real.continuous_sqrt.comp hRadC
  have hVelocityContinuous : Continuous v :=
    (continuous_const.mul (continuous_const.mul continuous_id)).div hContinuous (fun s => (hPos s).ne')
  have hIntegral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hDeriv s) (continuous_const.mul hVelocityContinuous |>.intervalIntegrable 0 t)
  have hE₀ : energy 0 = m * c ^ 2 := by
    change Real.sqrt (m ^ 2 * c ^ 4 + c ^ 2 * (f * 0) ^ 2) = _
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [show m ^ 2 * c ^ 4 = (m * c ^ 2) ^ 2 from by ring, Real.sqrt_sq (by positivity)]
  refine ⟨hLin, hE, hV, hNonneg, hVel, hDeriv t, hE₀ ▸ hIntegral, ?_⟩
  intro s u hsu
  exact mul_lt_mul_of_pos_left hsu hf

end

end MathLibrary.MathematicalRelativity
