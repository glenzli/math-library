import MathLibrary.MathematicalRelativity.NullWaveBoost
import Mathlib.Analysis.Asymptotics.Defs

/-! # Four-momentum, the positive mass shell, and signed boost coordinates -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Set
open scoped Topology Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A massive four-momentum is a mass-scaled proper-time tangent.
Math Workspace anchor: h-0214943046496cb5 -/
def fourMomentumOfTangent (c m : ℝ) (U : ℝ × E) : ℝ × E := (m * c) • U

/-- The time-coordinate readout in energy units.
Math Workspace anchor: h-0214943046496cb5 -/
def fourMomentumEnergy (c : ℝ) (P : ℝ × E) : ℝ := c * P.1

/-- Massive momenta come from future unit timelike tangents. Massless momenta are the
nonzero, future-directed null vectors themselves.
Math Workspace anchor: h-0214943046496cb5 -/
def IsFourMomentum (c m : ℝ) (P : ℝ × E) : Prop :=
  (0 < m ∧ ∃ U : ℝ × E, 0 < U.1 ∧ spacetimeSquare U = 1 ∧ P = fourMomentumOfTangent c m U) ∨
  (m = 0 ∧ P ≠ 0 ∧ P ∈ futureCausalCone E ∧ spacetimeSquare P = 0)

/-- The massive-coordinate formula uses the actual proper-time tangent, with its positive
energy, spatial momentum and rest-energy subtraction in the specified units.
Math Workspace anchor: h-0214943046496cb5 -/
theorem massiveFourMomentum_components {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {β : E} (hb : ‖β‖ < 1) :
    let v := c • β
    let γ := velocityFactor ‖β‖
    let P := fourMomentumOfTangent c m (inertialUnitTangent β)
    IsFourMomentum c m P ∧ P.1 = fourMomentumEnergy c P / c ∧
      fourMomentumEnergy c P = γ * m * c ^ 2 ∧ P.2 = (γ * m) • v ∧
      fourMomentumEnergy c P - m * c ^ 2 = (γ - 1) * m * c ^ 2 := by
  intro v γ P
  obtain ⟨hTime, hUnit, _, _, _⟩ := inertialPhaseWorldline_normalization c 0 hb 0
  refine ⟨Or.inl ⟨hm, inertialUnitTangent β, hTime, hUnit, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [fourMomentumEnergy, mul_comm, mul_div_cancel_right₀ _ hc.ne']
  · change c * ((m * c) * γ) = γ * m * c ^ 2
    ring
  · change (m * c) • (γ • β) = (γ * m) • (c • β)
    rw [smul_smul, smul_smul]
    congr 1
    ring
  · change c * ((m * c) * γ) - m * c ^ 2 = (γ - 1) * m * c ^ 2
    ring

private theorem spacetimeSquare_scale (r : ℝ) (P : ℝ × E) : spacetimeSquare (r • P) = r ^ 2 * spacetimeSquare P := by
  rw [spacetimeSquare_eq, spacetimeSquare_eq]
  change (r * P.1) ^ 2 - ‖r • P.2‖ ^ 2 = _
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- A prescribed positive frequency-proportionality constant gives massless momentum,
without treating the physical proportionality constant as an output of geometry.
Math Workspace anchor: h-0214943046496cb5 -/
theorem photon_fourMomentum_conditional {c ω a : ℝ} (hc : 0 < c) (hω : 0 < ω) (ha : 0 < a)
    {n : E} (hn : ‖n‖ = 1) :
    IsFourMomentum c 0 (a • lightWaveVector c ω n) ∧
    fourMomentumEnergy c (a • lightWaveVector c ω n) = a * ω := by
  let K := lightWaveVector c ω n
  obtain ⟨hTime, hCone, _, hNull⟩ := lightWaveVector_future_null hc hω hn
  have hTK : 0 < K.1 := hTime
  have hCK : ‖K.2‖ ≤ K.1 := hCone
  have hQK : spacetimeSquare K = 0 := hNull
  have hNonzero : a • K ≠ 0 := fun h => (mul_pos ha hTK).ne' (congrArg Prod.fst h)
  have hCone' : a • K ∈ futureCausalCone E := by
    change ‖a • K.2‖ ≤ a * K.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hCK ha.le
  refine ⟨Or.inr ⟨rfl, hNonzero, hCone', ?_⟩, ?_⟩
  · rw [spacetimeSquare_scale, hQK, mul_zero]
  · change c * (a * (ω / c)) = a * ω
    field_simp

private theorem energy_shell_eq_scale (c : ℝ) (P : ℝ × E) :
    fourMomentumEnergy c P ^ 2 - c ^ 2 * ‖P.2‖ ^ 2 = c ^ 2 * spacetimeSquare P := by
  rw [fourMomentumEnergy, spacetimeSquare_eq]
  ring

private theorem energy_shell_to_square {c m : ℝ} (hc : 0 < c) {P : ℝ × E}
    (h : fourMomentumEnergy c P ^ 2 - c ^ 2 * ‖P.2‖ ^ 2 = m ^ 2 * c ^ 4) :
    spacetimeSquare P = (m * c) ^ 2 := by
  rw [energy_shell_eq_scale] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 hc.ne') (h.trans (by ring))

private theorem energy_shell_from_square {c m : ℝ} {P : ℝ × E} (h : spacetimeSquare P = (m * c) ^ 2) :
    fourMomentumEnergy c P ^ 2 - c ^ 2 * ‖P.2‖ ^ 2 = m ^ 2 * c ^ 4 := by
  rw [energy_shell_eq_scale, h]
  ring

/-- The geometric massive-or-massless definition is equivalent to the positive mass shell.
Math Workspace anchor: h-0a84e0e80abd4840 -/
theorem fourMomentum_iff_positive_mass_shell {c m : ℝ} (hc : 0 < c) (hm : 0 ≤ m) (P : ℝ × E) :
    IsFourMomentum c m P ↔ 0 < fourMomentumEnergy c P ∧
      fourMomentumEnergy c P ^ 2 - c ^ 2 * ‖P.2‖ ^ 2 = m ^ 2 * c ^ 4 := by
  constructor
  · rintro (⟨hm', U, hU, hUnit, rfl⟩ | ⟨rfl, hne, hCone, hNull⟩)
    · have hmc := mul_pos hm' hc
      have hQ : spacetimeSquare (fourMomentumOfTangent c m U) = (m * c) ^ 2 := by
        rw [fourMomentumOfTangent, spacetimeSquare_scale, hUnit, mul_one]
      exact ⟨mul_pos hc (mul_pos hmc hU), energy_shell_from_square hQ⟩
    · have hQ : spacetimeSquare P = (0 * c) ^ 2 := by simpa using hNull
      exact ⟨mul_pos hc (futureCausal_nonzero_and_null hCone hne).1, energy_shell_from_square hQ⟩
  · rintro ⟨hEnergy, hShell⟩
    have ht : 0 < P.1 := pos_of_mul_pos_right hEnergy hc.le
    have hQ := energy_shell_to_square hc hShell
    by_cases hzero : m = 0
    · have hNull : spacetimeSquare P = 0 := by simpa [hzero] using hQ
      have hCone : P ∈ futureCausalCone E := by
        rw [spacetimeSquare_eq, sub_eq_zero] at hNull
        exact ((sq_eq_sq₀ ht.le (norm_nonneg _)).1 hNull).ge
      exact Or.inr ⟨hzero, (fun h => ht.ne' (congrArg Prod.fst h)), hCone, hNull⟩
    · have hmp : 0 < m := lt_of_le_of_ne hm (Ne.symm hzero)
      have hp := mul_pos hmp hc
      let U := (m * c)⁻¹ • P
      have hU : spacetimeSquare U = 1 := by
        change spacetimeSquare ((m * c)⁻¹ • P) = 1
        rw [spacetimeSquare_scale, hQ, ← mul_pow, inv_mul_cancel₀ hp.ne', one_pow]
      have hR : P = fourMomentumOfTangent c m U := by
        change P = (m * c) • ((m * c)⁻¹ • P)
        rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
      exact Or.inl ⟨hmp, U, mul_pos (inv_pos.mpr hp) ht, hU, hR⟩

/-- Any common future Lorentz coordinate change preserves the physical momentum class.
Math Workspace anchor: h-0a84e0e80abd4840 -/
theorem fourMomentum_lorentz_covariance [FiniteDimensional ℝ E] {c m : ℝ} (hc : 0 < c) (hm : 0 ≤ m)
    {L : (ℝ × E) →ₗ[ℝ] (ℝ × E)} (hL : PreservesSpacetimePairing L)
    (hFuture : L '' futureCausalCone E = futureCausalCone E) {P : ℝ × E} (hP : IsFourMomentum c m P) :
    IsFourMomentum c m (L P) := by
  obtain ⟨he, hs⟩ := (fourMomentum_iff_positive_mass_shell hc hm P).1 hP
  have ht : 0 < P.1 := pos_of_mul_pos_right he hc.le
  have hq := energy_shell_to_square hc hs
  have hCone : P ∈ futureCausalCone E := by
    change ‖P.2‖ ≤ P.1
    apply (sq_le_sq₀ (norm_nonneg _) ht.le).1
    have h := hq
    rw [spacetimeSquare_eq] at h
    linarith only [h, sq_nonneg (m * c)]
  have hW : L P ∈ futureCausalCone E := by rw [← hFuture]; exact ⟨P, hCone, rfl⟩
  have hpne : P ≠ 0 := fun h => ht.ne' (congrArg Prod.fst h)
  have hne : L P ≠ 0 := by
    intro h
    exact hpne ((spacetime_pairing_preserver_bijective hL).1 (h.trans (map_zero L).symm))
  have hQL : spacetimeSquare (L P) = (m * c) ^ 2 := (hL P P).trans hq
  exact (fourMomentum_iff_positive_mass_shell hc hm (L P)).2
    ⟨mul_pos hc (futureCausal_nonzero_and_null hW hne).1, energy_shell_from_square hQL⟩

/-- The signed linear boost has the stated energy, axial momentum and transverse momentum
coordinates without changing the units of the time component.
Math Workspace anchor: h-0a84e0e80abd4840 -/
theorem fourMomentum_signed_boost_coordinates {c : ℝ} (hc : 0 < c) {e : E} (he : ‖e‖ = 1)
    (b : ℝ) (P : ℝ × E) :
    let W := pureSpatialBoost (b • e) P
    let E₀ := fourMomentumEnergy c P
    let p := inner ℝ e P.2
    fourMomentumEnergy c W = velocityFactor b * (E₀ - b * c * p) ∧
      inner ℝ e W.2 = velocityFactor b * (p - b * E₀ / c) ∧
      W.2 - inner ℝ e W.2 • e = P.2 - p • e := by
  intro W E₀ p
  obtain ⟨hT, hx, hp⟩ := pureSpatialBoost_signed_axis_readouts he b P
  refine ⟨?_, ?_, hp⟩
  · change c * W.1 = velocityFactor b * (c * P.1 - b * c * p)
    rw [hT]
    change c * (velocityFactor b * (P.1 - b * p)) = _
    ring
  · have h : b * E₀ / c = b * P.1 := by
      change b * (c * P.1) / c = b * P.1
      rw [mul_comm c P.1, ← mul_assoc, mul_div_cancel_right₀ _ hc.ne']
    rwa [h]

/-- A physical massless momentum has positive energy equal to `c` times its spatial norm.
Math Workspace anchor: h-0a84e0e80abd4840 -/
theorem massless_fourMomentum_readout {c : ℝ} (hc : 0 < c) {P : ℝ × E}
    (hP : IsFourMomentum c 0 P) :
    0 < fourMomentumEnergy c P ∧ fourMomentumEnergy c P = c * ‖P.2‖ ∧ P.2 ≠ 0 := by
  obtain ⟨he, hs⟩ := (fourMomentum_iff_positive_mass_shell hc le_rfl P).1 hP
  have ht : 0 < P.1 := pos_of_mul_pos_right he hc.le
  have hNull : spacetimeSquare P = 0 := by simpa using energy_shell_to_square hc hs
  rw [spacetimeSquare_eq, sub_eq_zero] at hNull
  have hp : P.1 = ‖P.2‖ := (sq_eq_sq₀ ht.le (norm_nonneg _)).1 hNull
  exact ⟨he, congrArg (c * ·) hp, norm_pos_iff.mp (hp ▸ ht)⟩

/-- In every future Lorentz frame the spatial momentum of a nonzero massless momentum
remains nonzero.
Math Workspace anchor: h-0a84e0e80abd4840 -/
theorem massless_fourMomentum_no_rest [FiniteDimensional ℝ E] {c : ℝ} (hc : 0 < c) {P : ℝ × E}
    (hP : IsFourMomentum c 0 P) {L : (ℝ × E) →ₗ[ℝ] (ℝ × E)} (hL : PreservesSpacetimePairing L)
    (hFuture : L '' futureCausalCone E = futureCausalCone E) : (L P).2 ≠ 0 :=
  (massless_fourMomentum_readout hc (fourMomentum_lorentz_covariance hc le_rfl hL hFuture hP)).2.2

/-- The massive momentum determines a subluminal coordinate velocity and reconstructs the
actual massive four-momentum from that velocity.
Math Workspace anchor: h-0a84e0e80abd4840 -/
theorem massive_fourMomentum_velocity_recovery {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {P : ℝ × E} (hP : IsFourMomentum c m P) :
    let β := P.1⁻¹ • P.2
    let v := (c ^ 2 / fourMomentumEnergy c P) • P.2
    ‖v‖ < c ∧ ‖β‖ < 1 ∧ v = c • β ∧ P = fourMomentumOfTangent c m (inertialUnitTangent β) := by
  intro β v
  obtain ⟨he, hs⟩ := (fourMomentum_iff_positive_mass_shell hc hm.le P).1 hP
  have ht : 0 < P.1 := pos_of_mul_pos_right he hc.le
  have hmc := mul_pos hm hc
  have hq := energy_shell_to_square hc hs
  rw [spacetimeSquare_eq] at hq
  have hLess : ‖P.2‖ < P.1 := by
    apply (sq_lt_sq₀ (norm_nonneg _) ht.le).1
    linarith only [hq, pow_pos hmc 2]
  have hβNorm : ‖β‖ = ‖P.2‖ / P.1 := by
    change ‖P.1⁻¹ • P.2‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), div_eq_inv_mul]
  have hb : ‖β‖ < 1 := by rwa [hβNorm, div_lt_one ht]
  have hV : v = c • β := by
    change (c ^ 2 / (c * P.1)) • P.2 = c • (P.1⁻¹ • P.2)
    rw [smul_smul]
    congr 1
    field_simp
  have hRoot : Real.sqrt (1 - ‖β‖ ^ 2) = m * c / P.1 := by
    have hsq : ‖β‖ ^ 2 < (1 : ℝ) ^ 2 := (sq_lt_sq₀ (norm_nonneg _) zero_le_one).2 hb
    apply (Real.sqrt_eq_iff_eq_sq (by linarith) (div_nonneg hmc.le ht.le)).2
    rw [hβNorm]
    field_simp
    linarith only [hq]
  have hGamma : velocityFactor ‖β‖ = P.1 / (m * c) := by
    rw [velocityFactor, hRoot, inv_div]
  have hMassTime : (m * c) * velocityFactor ‖β‖ = P.1 := by
    rw [hGamma, mul_comm, div_mul_cancel₀ _ hmc.ne']
  refine ⟨?_, hb, hV, Prod.ext hMassTime.symm ?_⟩
  · rw [hV, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hb hc
  · change P.2 = (m * c) • (velocityFactor ‖β‖ • β)
    rw [smul_smul, hMassTime]
    change P.2 = P.1 • (P.1⁻¹ • P.2)
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

/-- Any spatial momentum and positive rest mass have the stated positive-energy lift.
The coordinate velocity reconstructed from that lift is subluminal.
Math Workspace anchor: h-0a84e0e80abd4840 -/
theorem massive_fourMomentum_from_spatial {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (p : E) :
    let E₀ := Real.sqrt (m ^ 2 * c ^ 4 + c ^ 2 * ‖p‖ ^ 2)
    let P := (E₀ / c, p)
    let v := (c ^ 2 / E₀) • p
    0 < E₀ ∧ IsFourMomentum c m P ∧ ‖v‖ < c ∧
      P = fourMomentumOfTangent c m (inertialUnitTangent (c⁻¹ • v)) := by
  intro E₀ P v
  have hp : 0 < m ^ 2 * c ^ 4 + c ^ 2 * ‖p‖ ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos (pow_pos hm 2) (pow_pos hc 4)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hE : 0 < E₀ := Real.sqrt_pos.mpr hp
  have hRead : fourMomentumEnergy c P = E₀ := by
    change c * (E₀ / c) = E₀
    rw [mul_comm, div_mul_cancel₀ _ hc.ne']
  have hShell : fourMomentumEnergy c P ^ 2 - c ^ 2 * ‖P.2‖ ^ 2 = m ^ 2 * c ^ 4 := by
    rw [hRead]
    change (Real.sqrt (m ^ 2 * c ^ 4 + c ^ 2 * ‖p‖ ^ 2)) ^ 2 - c ^ 2 * ‖p‖ ^ 2 = _
    rw [Real.sq_sqrt hp.le]
    ring
  have hP := (fourMomentum_iff_positive_mass_shell hc hm.le P).2 ⟨hRead.symm ▸ hE, hShell⟩
  obtain ⟨hv, _, hvel, hModel⟩ := massive_fourMomentum_velocity_recovery hc hm hP
  rw [hRead] at hv hvel
  change v = c • (P.1⁻¹ • P.2) at hvel
  have hβ : c⁻¹ • v = P.1⁻¹ • P.2 := by
    rw [hvel, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rw [hβ]
  exact ⟨hE, hP, hv, hModel⟩

private theorem velocityFactor_quadratic_bound {a : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1 / 2) :
    0 ≤ velocityFactor a - 1 - a ^ 2 / 2 ∧ velocityFactor a - 1 - a ^ 2 / 2 ≤ 3 * a ^ 4 := by
  let s := Real.sqrt (1 - a ^ 2)
  have hasq := (sq_le_sq₀ ha₀ (show (0 : ℝ) ≤ 1 / 2 from by norm_num)).2 ha
  have hRad : 0 ≤ 1 - a ^ 2 := by linarith only [hasq]
  have hs₀ : 1 / 2 ≤ s := (Real.le_sqrt (by norm_num) hRad).2 (by linarith only [hasq])
  have hs₁ : s ≤ 1 := (Real.sqrt_le_left zero_le_one).2 (by linarith only [sq_nonneg a])
  have hs : 0 < s := by linarith only [hs₀]
  have hsp : 0 < 1 + s := by linarith only [hs]
  have hId : a ^ 2 = (1 - s) * (1 + s) := by
    have hsq : s ^ 2 = 1 - a ^ 2 := Real.sq_sqrt hRad
    nlinarith only [hsq]
  have hRest : velocityFactor a - 1 - a ^ 2 / 2 = a ^ 4 * (s + 2) / (2 * s * (1 + s) ^ 2) := by
    change s⁻¹ - 1 - a ^ 2 / 2 = _
    rw [show a ^ 4 = (a ^ 2) ^ 2 from by ring, hId]
    field_simp
    ring
  have hDen : 0 < 2 * s * (1 + s) ^ 2 := by positivity
  have hDenLe : 1 ≤ 2 * s * (1 + s) ^ 2 := by
    have hSq : (1 : ℝ) ^ 2 ≤ (1 + s) ^ 2 := (sq_le_sq₀ zero_le_one hsp.le).2 (by linarith only [hs])
    have hTerm : 1 * 1 ^ 2 ≤ (2 * s) * (1 + s) ^ 2 :=
      mul_le_mul (by linarith only [hs₀]) hSq (by norm_num) (by positivity)
    norm_num at hTerm
    exact hTerm
  rw [hRest]
  have hPow : 0 ≤ a ^ 4 := by positivity
  refine ⟨div_nonneg (mul_nonneg hPow (by linarith only [hs])) hDen.le, (div_le_iff₀ hDen).2 ?_⟩
  calc
    a ^ 4 * (s + 2) ≤ a ^ 4 * 3 := mul_le_mul_of_nonneg_left (by linarith only [hs₁]) hPow
    _ = 3 * a ^ 4 := mul_comm _ _
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hDenLe

/-- The small-velocity kinetic-energy remainder is genuinely a big-O term in the norm
of the dimensional velocity, with an explicit bound near the zero velocity.
Math Workspace anchor: h-0a84e0e80abd4840 -/
theorem massive_kinetic_energy_small_velocity {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    let energy := fun v : E => fourMomentumEnergy c
      (fourMomentumOfTangent c m (inertialUnitTangent (c⁻¹ • v)))
    (fun v => energy v - m * c ^ 2 - m * ‖v‖ ^ 2 / 2) =O[𝓝 (0 : E)]
      (fun v => m * ‖v‖ ^ 4 / c ^ 2) := by
  intro energy
  apply Asymptotics.isBigO_iff.2
  refine ⟨3, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < c / 2 from by positivity)] with v hv
  let a := ‖c⁻¹ • v‖
  have ha : a = ‖v‖ / c := by
    change ‖c⁻¹ • v‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), div_eq_inv_mul]
  have hsmall : a ≤ 1 / 2 := by
    rw [ha, div_le_iff₀ hc]
    linarith only [(mem_ball_zero_iff.mp hv).le]
  obtain ⟨hpos, hBound⟩ := velocityFactor_quadratic_bound (norm_nonneg _) hsmall
  have hRest : energy v - m * c ^ 2 - m * ‖v‖ ^ 2 / 2 =
      (m * c ^ 2) * (velocityFactor a - 1 - a ^ 2 / 2) := by
    change c * (m * c * velocityFactor a) - m * c ^ 2 - m * ‖v‖ ^ 2 / 2 = _
    rw [ha]
    field_simp
  have hScale : m * ‖v‖ ^ 4 / c ^ 2 = (m * c ^ 2) * a ^ 4 := by
    rw [ha]
    field_simp
  change ‖energy v - m * c ^ 2 - m * ‖v‖ ^ 2 / 2‖ ≤ 3 * ‖m * ‖v‖ ^ 4 / c ^ 2‖
  have h₀ : 0 ≤ m * c ^ 2 := by positivity
  rw [hRest, hScale, Real.norm_eq_abs, Real.norm_eq_abs]
  have hA : 0 ≤ (m * c ^ 2) * (velocityFactor a - 1 - a ^ 2 / 2) := mul_nonneg h₀ hpos
  have hB : 0 ≤ (m * c ^ 2) * a ^ 4 := by positivity
  rw [abs_of_nonneg hA, abs_of_nonneg hB]
  calc
    _ ≤ (m * c ^ 2) * (3 * a ^ 4) := mul_le_mul_of_nonneg_left hBound h₀
    _ = _ := by ring

end

end MathLibrary.MathematicalRelativity
