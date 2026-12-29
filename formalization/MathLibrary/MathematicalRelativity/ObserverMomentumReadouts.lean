import MathLibrary.MathematicalRelativity.FourMomentumMassShell
import MathLibrary.MathematicalRelativity.LongitudinalNullReadouts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The energy and orthogonal momentum measured by an inertial observer -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Energy read by the observer with the given unit timelike tangent.
Math Workspace anchor: h-d59f69244173e4aa -/
def observerMomentumEnergy (c : ℝ) (P W : ℝ × E) : ℝ := c * spacetimePairing P W

/-- The four-vector projection of the momentum onto the observer's spatial hyperplane.
Math Workspace anchor: h-d59f69244173e4aa -/
def observerSpatialMomentum (P W : ℝ × E) : ℝ × E := P - spacetimePairing P W • W

private theorem observer_normalizing_boost {W : ℝ × E} (ht : 0 < W.1) (hW : spacetimeSquare W = 1) :
    let β := W.1⁻¹ • W.2
    ‖β‖ < 1 ∧ pureSpatialBoost β W = unitTimeAxis E := by
  intro β
  have hP : IsFourMomentum 1 1 W :=
    Or.inl ⟨zero_lt_one, W, ht, hW, by simp [fourMomentumOfTangent]⟩
  obtain ⟨_, hb, _, hModel⟩ := massive_fourMomentum_velocity_recovery zero_lt_one zero_lt_one hP
  change W = fourMomentumOfTangent 1 1 (inertialUnitTangent β) at hModel
  have hShape : W = inertialUnitTangent β := by simpa [fourMomentumOfTangent] using hModel
  have hVel : inertialUnitTangent β = pureSpatialBoost (-β) (unitTimeAxis E) :=
    (pureSpatialBoost_negative_unitTime β).symm
  have hNeg : ‖-β‖ < 1 := by rwa [norm_neg]
  refine ⟨hb, ?_⟩
  rw [hShape, hVel]
  simpa only [neg_neg] using pureSpatialBoost_inverse hNeg (unitTimeAxis E)

/-- In the observer's rest coordinates the projection is entirely spatial and its Euclidean
norm is the square root of the negative invariant square of the projected vector.
Math Workspace anchor: h-d59f69244173e4aa -/
theorem observerMomentum_rest_readouts (c : ℝ) (P : ℝ × E) {W : ℝ × E}
    (ht : 0 < W.1) (hW : spacetimeSquare W = 1) :
    let β := W.1⁻¹ • W.2
    let Q := pureSpatialBoost β P
    let S := observerSpatialMomentum P W
    ‖β‖ < 1 ∧ pureSpatialBoost β W = unitTimeAxis E ∧
      observerMomentumEnergy c P W = fourMomentumEnergy c Q ∧
      pureSpatialBoost β S = (0, Q.2) ∧ spacetimePairing S W = 0 ∧
      Real.sqrt (-spacetimeSquare S) = ‖Q.2‖ := by
  intro β Q S
  obtain ⟨hb, hNorm⟩ := observer_normalizing_boost ht hW
  change pureSpatialBoost β W = unitTimeAxis E at hNorm
  have hTime : spacetimePairing P W = Q.1 := by
    have hβ : ‖β‖ < 1 := hb
    rw [← pureSpatialBoost_preserves_pairing hβ P W, hNorm]
    change spacetimePairing Q (unitTimeAxis E) = Q.1
    simp [spacetimePairing, unitTimeAxis]
  have hProj : pureSpatialBoost β S = (0, Q.2) := by
    change pureSpatialBoost β (P - spacetimePairing P W • W) = _
    rw [map_sub, map_smul, hTime, hNorm]
    change Q - Q.1 • unitTimeAxis E = _
    refine Prod.ext ?_ ?_
    · change Q.1 - Q.1 * 1 = 0
      simp
    · change Q.2 - Q.1 • (0 : E) = Q.2
      simp
  have hS : spacetimePairing S W = 0 := by
    rw [← pureSpatialBoost_preserves_pairing hb S W, hProj, hNorm]
    simp [spacetimePairing, unitTimeAxis]
  have hQ : spacetimeSquare S = -‖Q.2‖ ^ 2 := by
    rw [← pureSpatialBoost_preserves_square hb S, hProj, spacetimeSquare_eq]
    norm_num
  exact ⟨hb, hNorm, congrArg (c * ·) hTime, hProj, hS,
    by rw [hQ, neg_neg, Real.sqrt_sq (norm_nonneg _)]⟩

/-- The two observer-dependent quantities are covariant under a common pairing-preserving
linear transformation of the momentum and observer tangent.
Math Workspace anchor: h-d59f69244173e4aa -/
theorem observerMomentum_covariant (c : ℝ) (P W : ℝ × E) {L : (ℝ × E) →ₗ[ℝ] (ℝ × E)}
    (hL : PreservesSpacetimePairing L) :
    observerMomentumEnergy c (L P) (L W) = observerMomentumEnergy c P W ∧
    observerSpatialMomentum (L P) (L W) = L (observerSpatialMomentum P W) := by
  have h := hL P W
  simp [observerMomentumEnergy, observerSpatialMomentum, h, map_sub, map_smul]

/-- For positive mass the unique minimum observed energy occurs at the particle's own
unit time direction.
Math Workspace anchor: h-d59f69244173e4aa -/
theorem observerMomentum_massive_minimum [FiniteDimensional ℝ E] {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    {P W : ℝ × E} (hP : IsFourMomentum c m P) (ht : 0 < W.1) (hW : spacetimeSquare W = 1) :
    m * c ^ 2 ≤ observerMomentumEnergy c P W ∧
      (observerMomentumEnergy c P W = m * c ^ 2 ↔ W = (m * c)⁻¹ • P) := by
  let β := W.1⁻¹ • W.2
  let Q := pureSpatialBoost β P
  obtain ⟨hb, hRest, hEnergy, _, _, _⟩ := observerMomentum_rest_readouts c P ht hW
  change pureSpatialBoost β W = unitTimeAxis E at hRest
  change observerMomentumEnergy c P W = fourMomentumEnergy c Q at hEnergy
  have hQ : IsFourMomentum c m Q := fourMomentum_lorentz_covariance hc hm.le
    (pureSpatialBoost_preserves_pairing hb) (pureSpatialBoost_future_cone hb) hP
  obtain ⟨he, hs⟩ := (fourMomentum_iff_positive_mass_shell hc hm.le Q).1 hQ
  have hmc := mul_pos hm hc
  have hcy : 0 ≤ m * c ^ 2 := by positivity
  have hMassSq : (m * c ^ 2) ^ 2 = m ^ 2 * c ^ 4 := by ring
  have hQuant : fourMomentumEnergy c Q = m * c ^ 2 ↔ Q.2 = 0 := by
    constructor
    · intro h
      rw [h, hMassSq] at hs
      have hProd : c ^ 2 * ‖Q.2‖ ^ 2 = 0 := by linarith only [hs]
      exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hProd).resolve_left (pow_ne_zero _ hc.ne')))
    · intro h
      rw [h, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, ← hMassSq] at hs
      exact (sq_eq_sq₀ he.le hcy).1 hs
  rw [hEnergy]
  refine ⟨?_, ?_⟩
  · apply (sq_le_sq₀ hcy he.le).1
    rw [hMassSq]
    linarith only [hs, mul_nonneg (sq_nonneg c) (sq_nonneg ‖Q.2‖)]
  · constructor
    · intro h
      have hSpace := hQuant.mp h
      have hTime : Q.1 = m * c := by
        change c * Q.1 = m * c ^ 2 at h
        apply mul_left_cancel₀ hc.ne'
        exact h.trans (by ring)
      have hProj : Q = (m * c) • unitTimeAxis E := by
        refine Prod.ext ?_ ?_
        · simpa [unitTimeAxis, Prod.smul_def] using hTime
        · simpa [unitTimeAxis, Prod.smul_def] using hSpace
      have hLeft : Function.LeftInverse (pureSpatialBoost (-β)) (pureSpatialBoost β) :=
        fun x => pureSpatialBoost_inverse hb x
      apply hLeft.injective
      rw [hRest, map_smul]
      change unitTimeAxis E = (m * c)⁻¹ • Q
      rw [hProj, smul_smul, inv_mul_cancel₀ hmc.ne', one_smul]
    · intro h
      apply hQuant.mpr
      rw [h, map_smul] at hRest
      change (m * c)⁻¹ • Q = unitTimeAxis E at hRest
      have hShape : Q = (m * c) • unitTimeAxis E := by
        rw [← hRest, smul_smul, mul_inv_cancel₀ hmc.ne', one_smul]
      simp [hShape, unitTimeAxis, Prod.smul_def]

/-- Every future unit observer sees strictly positive energy for physical massless momentum.
Math Workspace anchor: h-d59f69244173e4aa -/
theorem observerMomentum_massless_positive [FiniteDimensional ℝ E] {c : ℝ} (hc : 0 < c)
    {P W : ℝ × E} (hP : IsFourMomentum c 0 P) (ht : 0 < W.1) (hW : spacetimeSquare W = 1) :
    0 < observerMomentumEnergy c P W := by
  obtain ⟨hb, _, hEnergy, _, _, _⟩ := observerMomentum_rest_readouts c P ht hW
  rw [hEnergy]
  exact (massless_fourMomentum_readout hc (fourMomentum_lorentz_covariance hc le_rfl
    (pureSpatialBoost_preserves_pairing hb) (pureSpatialBoost_future_cone hb) hP)).1

/-- An observer following a null momentum measures the stated positive expression. The
energies along this family tend to zero from subluminal speeds, and arbitrarily small
positive measured energies are attained by actual future unit timelike observers.
Math Workspace anchor: h-d59f69244173e4aa -/
theorem observerMomentum_massless_approaches_zero [FiniteDimensional ℝ E] {c : ℝ} (hc : 0 < c)
    {P : ℝ × E} (hP : IsFourMomentum c 0 P) :
    let E₀ := fourMomentumEnergy c P
    let n := lightWaveDirection P
    let measure := fun b : ℝ => observerMomentumEnergy c P (inertialUnitTangent (b • n))
    ‖n‖ = 1 ∧ lightWaveVector c E₀ n = P ∧
      (∀ b : ℝ, 0 ≤ b → b < 1 → measure b = E₀ * Real.sqrt ((1 - b) / (1 + b))) ∧
      Tendsto measure (𝓝[<] (1 : ℝ)) (𝓝 0) ∧
      ∀ ε > 0, ∃ W : ℝ × E, 0 < W.1 ∧ spacetimeSquare W = 1 ∧
        0 < observerMomentumEnergy c P W ∧ observerMomentumEnergy c P W < ε := by
  intro E₀ n measure
  have hNullTerms : P ≠ 0 ∧ P ∈ futureCausalCone E ∧ spacetimeSquare P = 0 := by
    rcases hP with ⟨h, _⟩ | ⟨_, hn, hCone, hq⟩
    · exact (lt_irrefl _ h).elim
    · exact ⟨hn, hCone, hq⟩
  obtain ⟨hne, hCone, hq⟩ := hNullTerms
  obtain ⟨hE, hn, hWave⟩ := future_null_wave_coordinates hc hCone hne hq
  change 0 < E₀ at hE
  change ‖n‖ = 1 at hn
  change lightWaveVector c E₀ n = P at hWave
  have hFormula (b : ℝ) (hb₀ : 0 ≤ b) (hb : b < 1) : measure b = E₀ * Real.sqrt ((1 - b) / (1 + b)) := by
    have hNorm : ‖b • n‖ = b := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg hb₀]
    obtain ⟨_, hRate, _, _⟩ := inertial_observer_phase_frequency hc hE hn (β := b • n)
      (hNorm.symm ▸ hb) 0 0 0
    change c * spacetimePairing (lightWaveVector c E₀ n) (inertialUnitTangent (b • n)) =
      E₀ * velocityFactor ‖b • n‖ * (1 - inner ℝ (b • n) n) at hRate
    rw [hWave, hNorm, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at hRate
    obtain ⟨_, hF, _, hExp, _, _, _, _, _⟩ := longitudinal_lightWave_factors (c := 1) (ω := 1)
      (e := n) zero_lt_one zero_lt_one hn hb₀ hb
    have hCoeff : velocityFactor b * (1 - b) = Real.exp (-Real.artanh b) := by
      simpa only [one_mul] using hF.symm.trans hExp
    have hIoo : b ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith only [hb₀], hb⟩
    rw [Real.exp_neg, Real.exp_artanh hIoo, ← Real.sqrt_inv, inv_div] at hCoeff
    change c * spacetimePairing P (inertialUnitTangent (b • n)) = _
    rw [hRate, mul_assoc, hCoeff]
  have hContRatio : ContinuousAt (fun b : ℝ => (1 - b) / (1 + b)) 1 :=
    (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id) (by norm_num)
  have hCont : ContinuousAt (fun b : ℝ => E₀ * Real.sqrt ((1 - b) / (1 + b))) 1 :=
    continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp hContRatio)
  have hLim : Tendsto (fun b : ℝ => E₀ * Real.sqrt ((1 - b) / (1 + b))) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using hCont.tendsto
  have hPos : ∀ᶠ b in 𝓝[<] (1 : ℝ), b ∈ Ioi (0 : ℝ) :=
    (isOpen_Ioi.eventually_mem (show (1 : ℝ) ∈ Ioi (0 : ℝ) from Set.mem_Ioi.mpr zero_lt_one)).filter_mono nhdsWithin_le_nhds
  have hB : ∀ᶠ b in 𝓝[<] (1 : ℝ), 0 < b ∧ b < 1 := hPos.and self_mem_nhdsWithin
  have hMeasure : Tendsto measure (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    hLim.congr' (hB.mono fun b ⟨hb₀, hb⟩ => (hFormula b hb₀.le hb).symm)
  refine ⟨hn, hWave, hFormula, hMeasure, ?_⟩
  intro ε hε
  obtain ⟨b, ⟨hb₀, hb⟩, hSmall⟩ := (hB.and (hMeasure.eventually_lt_const hε)).exists
  have hβ : ‖b • n‖ < 1 := by
    rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_pos hb₀]
    exact hb
  obtain ⟨ht, hUnit, _, _, _⟩ := inertialPhaseWorldline_normalization c 0 hβ 0
  exact ⟨inertialUnitTangent (b • n), ht, hUnit,
    observerMomentum_massless_positive hc hP ht hUnit, hSmall⟩

private theorem real_axis_pairing (a b : ℝ) : inner ℝ a b = a * b := by
  calc
    _ = inner ℝ (a • (1 : ℝ)) (b • (1 : ℝ)) := by simp [smul_eq_mul]
    _ = _ := by
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      norm_num [Real.norm_eq_abs]

/-- The oriented unit spatial vector of the observer gives the stated signed momentum,
and both energy equality and zero signed momentum characterize equal rapidities.
Math Workspace anchor: h-9c2c1d6c3dd15ab8 -/
theorem observerMomentum_rapidity_readout {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (η ζ : ℝ) :
    let P : ℝ × ℝ := fourMomentumOfTangent c m (Real.cosh η, Real.sinh η)
    let W := (Real.cosh ζ, Real.sinh ζ)
    let S := (Real.sinh ζ, Real.cosh ζ)
    0 < W.1 ∧ spacetimeSquare W = 1 ∧ spacetimePairing S W = 0 ∧ spacetimeSquare S = -1 ∧
    observerMomentumEnergy c P W = m * c ^ 2 * Real.cosh (η - ζ) ∧
    -spacetimePairing P S = (m * c) * Real.sinh (η - ζ) ∧
    m * c ^ 2 ≤ observerMomentumEnergy c P W ∧
    (observerMomentumEnergy c P W = m * c ^ 2 ↔ η = ζ) ∧
    (-spacetimePairing P S = 0 ↔ η = ζ) := by
  intro P W S
  have hWSq : spacetimeSquare W = 1 := by
    change Real.cosh ζ * Real.cosh ζ - inner ℝ (Real.sinh ζ) (Real.sinh ζ) = 1
    rw [real_axis_pairing, ← pow_two, ← pow_two]
    exact Real.cosh_sq_sub_sinh_sq ζ
  have hOrth : spacetimePairing S W = 0 := by
    change Real.sinh ζ * Real.cosh ζ - inner ℝ (Real.cosh ζ) (Real.sinh ζ) = 0
    rw [real_axis_pairing, mul_comm, sub_self]
  have hSSq : spacetimeSquare S = -1 := by
    change Real.sinh ζ * Real.sinh ζ - inner ℝ (Real.cosh ζ) (Real.cosh ζ) = -1
    rw [real_axis_pairing, ← pow_two, ← pow_two]
    linarith only [Real.cosh_sq_sub_sinh_sq ζ]
  have hE : observerMomentumEnergy c P W = m * c ^ 2 * Real.cosh (η - ζ) := by
    change c * ((m * c) * Real.cosh η * Real.cosh ζ - inner ℝ ((m * c) * Real.sinh η) (Real.sinh ζ)) = _
    rw [real_axis_pairing, Real.cosh_sub]
    ring
  have hp : -spacetimePairing P S = (m * c) * Real.sinh (η - ζ) := by
    change -((m * c) * Real.cosh η * Real.sinh ζ - inner ℝ ((m * c) * Real.sinh η) (Real.cosh ζ)) = _
    rw [real_axis_pairing, Real.sinh_sub]
    ring
  have hMass : 0 < m * c ^ 2 := mul_pos hm (pow_pos hc 2)
  refine ⟨Real.cosh_pos ζ, hWSq, hOrth, hSSq, hE, hp, ?_, ?_, ?_⟩
  · rw [hE]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_cosh (η - ζ)) hMass.le
  · rw [hE]
    constructor
    · intro h
      have hC : Real.cosh (η - ζ) = 1 := mul_left_cancel₀ hMass.ne' (h.trans (mul_one _).symm)
      have hS := Real.cosh_sq_sub_sinh_sq (η - ζ)
      rw [hC] at hS
      have hSZero : Real.sinh (η - ζ) ^ 2 = 0 := by linarith only [hS]
      exact sub_eq_zero.mp (Real.sinh_eq_zero.mp (eq_zero_of_pow_eq_zero hSZero))
    · rintro rfl
      rw [sub_self, Real.cosh_zero, mul_one]
  · rw [hp, mul_eq_zero, or_iff_right (mul_pos hm hc).ne', Real.sinh_eq_zero, sub_eq_zero]

end

end MathLibrary.MathematicalRelativity
