import MathLibrary.MathematicalRelativity.FutureLorentzFactorization
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Null wave vectors, phase, and differentiation along an inertial observer -/

namespace MathLibrary.MathematicalRelativity

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A positive angular frequency and unit spatial direction give the textbook null vector.
Math Workspace anchor: h-3877d49a3200adff -/
def lightWaveVector (c ω : ℝ) (n : E) : ℝ × E := (ω / c, (ω / c) • n)

/-- The phase is the actual affine functional of the event given by the Minkowski pairing.
Math Workspace anchor: h-3877d49a3200adff -/
def lightWavePhase (K : ℝ × E) (θ : ℝ) (X : ℝ × E) : ℝ := spacetimePairing K X + θ

/-- The vector from positive frequency is nonzero, future-directed and null.
Math Workspace anchor: h-3877d49a3200adff -/
theorem lightWaveVector_future_null {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω) {n : E} (hn : ‖n‖ = 1) :
    0 < (lightWaveVector c ω n).1 ∧ (lightWaveVector c ω n) ∈ futureCausalCone E ∧
      lightWaveVector c ω n ≠ 0 ∧ spacetimeSquare (lightWaveVector c ω n) = 0 := by
  have hP := div_pos hω hc
  have hNorm : ‖(ω / c) • n‖ = ω / c := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hP, hn, mul_one]
  exact ⟨hP, hNorm.le, (fun h => hP.ne' (congrArg Prod.fst h)),
    (by rw [spacetimeSquare_eq]; change (ω / c) ^ 2 - ‖(ω / c) • n‖ ^ 2 = 0; rw [hNorm, sub_self])⟩

/-- Conversely a nonzero future null vector supplies the positive frequency and unit propagation
vector when the time coordinate is measured in length units.
Math Workspace anchor: h-3877d49a3200adff -/
theorem future_null_wave_coordinates {c : ℝ} (hc : 0 < c) {K : ℝ × E}
    (hCone : K ∈ futureCausalCone E) (hK : K ≠ 0) (hNull : spacetimeSquare K = 0) :
    let ω := c * K.1
    let n := K.1⁻¹ • K.2
    0 < ω ∧ ‖n‖ = 1 ∧ lightWaveVector c ω n = K := by
  intro ω n
  obtain ⟨ht, hq⟩ := futureCausal_nonzero_and_null hCone hK
  have hNorm := (hq.mp hNull).symm
  have hf : ω / c = K.1 := by
    change c * K.1 / c = K.1
    rw [mul_comm, mul_div_cancel_right₀ _ hc.ne']
  refine ⟨mul_pos hc ht, ?_, Prod.ext hf ?_⟩
  · change ‖K.1⁻¹ • K.2‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), hNorm, inv_mul_cancel₀ ht.ne']
  · change (ω / c) • (K.1⁻¹ • K.2) = K.2
    rw [hf, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

private theorem spacetimePairing_add_right (K X Y : ℝ × E) :
    spacetimePairing K (X + Y) = spacetimePairing K X + spacetimePairing K Y := by
  simp only [spacetimePairing, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

private theorem spacetimePairing_smul_right (K U : ℝ × E) (a : ℝ) :
    spacetimePairing K (a • U) = a * spacetimePairing K U := by
  simp only [spacetimePairing, Prod.smul_def, smul_eq_mul, real_inner_smul_right]
  ring

/-- With `T = c * t`, the coordinate frequency is the coefficient of ordinary time `t`.
Math Workspace anchor: h-3877d49a3200adff -/
theorem lightWavePhase_in_time {c : ℝ} (hc : 0 < c) (ω θ t : ℝ) (n x : E) :
    lightWavePhase (lightWaveVector c ω n) θ (c * t, x) = ω * t - (ω / c) * inner ℝ n x + θ := by
  dsimp only [lightWavePhase, spacetimePairing, lightWaveVector]
  rw [real_inner_smul_left]
  field_simp

/-- The phase at a fixed event is invariant under common Lorentz coordinate changes; an
origin displacement changes its constant by the indicated pairing.
Math Workspace anchor: h-3877d49a3200adff -/
theorem lightWavePhase_lorentz_affine {L : (ℝ × E) →ₗ[ℝ] (ℝ × E)}
    (hL : PreservesSpacetimePairing L) (K X d : ℝ × E) (θ : ℝ) :
    lightWavePhase (L K) (θ - spacetimePairing (L K) d) (L X + d) = lightWavePhase K θ X := by
  rw [lightWavePhase, spacetimePairing_add_right, hL, lightWavePhase]
  ring

/-- Moving with the propagating level plane keeps phase constant, and at a fixed spatial
point an advance of one cycle has the unique time increment `2π / ω`.
Math Workspace anchor: h-3877d49a3200adff -/
theorem lightWavePhase_propagation_and_cycle {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω)
    {n : E} (hn : ‖n‖ = 1) (θ t s : ℝ) (x : E) :
    lightWavePhase (lightWaveVector c ω n) θ (c * (t + s), x + (c * s) • n) =
      lightWavePhase (lightWaveVector c ω n) θ (c * t, x) ∧
    (lightWavePhase (lightWaveVector c ω n) θ (c * (t + s), x) =
      lightWavePhase (lightWaveVector c ω n) θ (c * t, x) + 2 * Real.pi ↔ s = 2 * Real.pi / ω) := by
  simp only [lightWavePhase_in_time hc]
  constructor
  · rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    field_simp
    ring
  · rw [eq_div_iff hω.ne']
    constructor <;> intro h <;> linarith only [h]

/-- The future unit timelike tangent and its associated inertial affine worldline.
Math Workspace anchor: h-3d5ad3b9663448d7 -/
def inertialUnitTangent (β : E) : ℝ × E := (velocityFactor ‖β‖, velocityFactor ‖β‖ • β)

/-- The observer's actual curve is parametrized by proper time in the stated units.
Math Workspace anchor: h-3d5ad3b9663448d7 -/
def inertialPhaseWorldline (c : ℝ) (X₀ U : ℝ × E) (τ : ℝ) : ℝ × E := X₀ + (c * τ) • U

omit [InnerProductSpace ℝ E] in
private theorem velocity_factor_pos_of_norm {β : E} (hb : ‖β‖ < 1) : 0 < velocityFactor ‖β‖ := by
  unfold velocityFactor
  have hs := (sq_lt_sq₀ (norm_nonneg β) zero_le_one).2 hb
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))

/-- The tangent is future unit timelike. Its curve has the actual derivative, the squared
interval `c²` per unit proper time, and coordinate spatial velocity `c • β`.
Math Workspace anchor: h-3d5ad3b9663448d7 -/
theorem inertialPhaseWorldline_normalization (c : ℝ) (X₀ : ℝ × E) {β : E} (hb : ‖β‖ < 1)
    (τ : ℝ) :
    let U := inertialUnitTangent β
    0 < U.1 ∧ spacetimeSquare U = 1 ∧
      HasDerivAt (inertialPhaseWorldline c X₀ U) (c • U) τ ∧
      spacetimeSquare (c • U) = c ^ 2 ∧ U.1⁻¹ • (c • U).2 = c • β := by
  intro U
  have hb' : ‖-β‖ < 1 := by simpa only [norm_neg]
  have hPos : 0 < U.1 := velocity_factor_pos_of_norm hb
  have hU : spacetimeSquare U = 1 := by
    change spacetimeSquare (velocityFactor ‖β‖, velocityFactor ‖β‖ • β) = 1
    rw [← pureSpatialBoost_negative_unitTime, pureSpatialBoost_preserves_square hb']
    simp [spacetimeSquare_eq, unitTimeAxis]
  have hDeriv : HasDerivAt (inertialPhaseWorldline c X₀ U) (c • U) τ := by
    have h := (hasDerivAt_const τ X₀).add (((hasDerivAt_id τ).const_mul c).smul (hasDerivAt_const τ U))
    simpa [inertialPhaseWorldline] using h
  refine ⟨hPos, hU, hDeriv, ?_, ?_⟩
  · rw [spacetimeSquare_eq] at hU
    rw [spacetimeSquare_eq]
    change (c * U.1) ^ 2 - ‖c • U.2‖ ^ 2 = c ^ 2
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← mul_sub, hU, mul_one]
  · change (velocityFactor ‖β‖)⁻¹ • (c • (velocityFactor ‖β‖ • β)) = c • β
    have hγ : velocityFactor ‖β‖ ≠ 0 := hPos.ne'
    rw [smul_smul, smul_smul, mul_assoc, mul_comm c, ← mul_assoc,
      inv_mul_cancel₀ hγ, one_mul]

/-- Differentiating phase along the actual observer curve gives a positive angular frequency,
with the stated exact value and simultaneous Lorentz-coordinate invariance.
Math Workspace anchor: h-3d5ad3b9663448d7 -/
theorem inertial_observer_phase_frequency {c ω : ℝ} (hc : 0 < c) (hω : 0 < ω)
    {n : E} (hn : ‖n‖ = 1) {β : E} (hb : ‖β‖ < 1) (X₀ : ℝ × E) (θ τ : ℝ) :
    let K := lightWaveVector c ω n
    let U := inertialUnitTangent β
    let Ω := c * spacetimePairing K U
    HasDerivAt (fun s => lightWavePhase K θ (inertialPhaseWorldline c X₀ U s)) Ω τ ∧
    Ω = ω * velocityFactor ‖β‖ * (1 - inner ℝ β n) ∧ 0 < Ω ∧
    ∀ {L : (ℝ × E) →ₗ[ℝ] (ℝ × E)}, PreservesSpacetimePairing L → c * spacetimePairing (L K) (L U) = Ω := by
  intro K U Ω
  have hLinear (s : ℝ) : lightWavePhase K θ (inertialPhaseWorldline c X₀ U s) =
      Ω * s + (spacetimePairing K X₀ + θ) := by
    rw [lightWavePhase, inertialPhaseWorldline, spacetimePairing_add_right, spacetimePairing_smul_right]
    dsimp [Ω]
    ring
  have hDeriv : HasDerivAt (fun s => lightWavePhase K θ (inertialPhaseWorldline c X₀ U s)) Ω τ := by
    simp_rw [hLinear]
    simpa using ((hasDerivAt_id τ).const_mul Ω).add_const (spacetimePairing K X₀ + θ)
  have hValue : Ω = ω * velocityFactor ‖β‖ * (1 - inner ℝ β n) := by
    dsimp only [Ω, K, U, lightWaveVector, inertialUnitTangent, spacetimePairing]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm n β]
    field_simp
  have hDot : inner ℝ β n < 1 := by
    have ha := abs_real_inner_le_norm β n
    rw [hn, mul_one] at ha
    exact ((le_abs_self _).trans ha).trans_lt hb
  exact ⟨hDeriv, hValue, hValue.symm ▸ mul_pos (mul_pos hω (velocity_factor_pos_of_norm hb)) (sub_pos.mpr hDot),
    fun hL => by rw [hL]⟩

end

end MathLibrary.MathematicalRelativity
