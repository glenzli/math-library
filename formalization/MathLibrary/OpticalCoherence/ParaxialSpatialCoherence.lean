import MathLibrary.OpticalCoherence.SpatialPointSources
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Support

/-!
# Paraxial spatial coherence

Factor out the common on-axis propagation phase and amplitude. The quadratic
phase gives the characteristic function of the source measure with a separate
geometric phase for the two observer positions.
-/

open Filter MeasureTheory Set
open scoped ComplexConjugate

noncomputable section

namespace MathLibrary.OpticalCoherence

private theorem spatial_phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem spatial_phase_conj (a : ℝ) : conj (phase a) = phase (-a) := by
  rw [phase, ← Complex.exp_conj, phase]
  congr 1
  simp

private theorem spatial_phase_norm_sub_le (a b : ℝ) : ‖phase a - phase b‖ ≤ |a - b| := by
  have h : phase a - phase b = (phase (a - b) - 1) * phase b := by
    rw [sub_mul, one_mul, ← spatial_phase_add, sub_add_cancel]
  rw [h, norm_mul, norm_phase, mul_one, phase, mul_comm (↑(a - b) : ℂ)]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem spatial_phase_continuous : Continuous phase := by
  unfold phase
  fun_prop

theorem spatialDistance_sq (z x s : ℝ) : (spatialDistance z x s) ^ 2 = z ^ 2 + (x - s) ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem spatialDistance_sub_le_quadratic {z : ℝ} (hz : 0 < z) (x s : ℝ) :
    spatialDistance z x s - z ≤ (x - s) ^ 2 / (2 * z) := by
  have hR := spatialDistance_ge hz x s
  apply (le_div_iff₀ (by positivity : 0 < 2 * z)).mpr
  calc
    (spatialDistance z x s - z) * (2 * z) ≤
        (spatialDistance z x s - z) * (spatialDistance z x s + z) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hR)
    _ = (x - s) ^ 2 := by nlinarith [spatialDistance_sq z x s]

theorem spatialDistance_quadratic_error {z : ℝ} (hz : 0 < z) (x s : ℝ) :
    |spatialDistance z x s - z - (x - s) ^ 2 / (2 * z)| ≤ (x - s) ^ 4 / (8 * z ^ 3) := by
  let R := spatialDistance z x s
  have hR : z ≤ R := spatialDistance_ge hz x s
  have hsquare : R ^ 2 = z ^ 2 + (x - s) ^ 2 := spatialDistance_sq z x s
  have hid : R - z - (x - s) ^ 2 / (2 * z) = -((R - z) ^ 2 / (2 * z)) := by
    field_simp
    nlinarith
  change |R - z - (x - s) ^ 2 / (2 * z)| ≤ _
  rw [hid, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (R - z) ^ 2 / (2 * z))]
  calc
    (R - z) ^ 2 / (2 * z) ≤ ((x - s) ^ 2 / (2 * z)) ^ 2 / (2 * z) :=
      div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hR) (spatialDistance_sub_le_quadratic hz x s) 2)
        (by positivity)
    _ = (x - s) ^ 4 / (8 * z ^ 3) := by
      field_simp
      norm_num

theorem spatialDistance_amplitude_error {z : ℝ} (hz : 0 < z) (x s : ℝ) :
    1 - z / spatialDistance z x s ≤ (x - s) ^ 2 / (2 * z ^ 2) := by
  let R := spatialDistance z x s
  have hR : z ≤ R := spatialDistance_ge hz x s
  have hpos : 0 < R := hz.trans_le hR
  change 1 - z / R ≤ _
  calc
    1 - z / R = (R - z) / R := by field_simp
    _ ≤ (R - z) / z := div_le_div_of_nonneg_left (sub_nonneg.mpr hR) hz hR
    _ ≤ ((x - s) ^ 2 / (2 * z)) / z :=
      div_le_div_of_nonneg_right (spatialDistance_sub_le_quadratic hz x s) hz.le
    _ = (x - s) ^ 2 / (2 * z ^ 2) := by field_simp

/-- The exact transfer after removing the common on-axis phase and amplitude. -/
def scaledSpatialTransfer (k z x s : ℝ) : ℂ :=
  (z : ℂ) * phase (k * z) * spatialTransfer k z x s

/-- The quadratic-phase transfer with the common amplitude already removed. -/
def paraxialSpatialTransfer (k z x s : ℝ) : ℂ := phase (-k * (x - s) ^ 2 / (2 * z))

theorem paraxialSpatialTransfer_eq_rescaled {z : ℝ} (hz : 0 < z) (k x s : ℝ) :
    (z : ℂ) * phase (k * z) * (phase (-k * (z + (x - s) ^ 2 / (2 * z))) / (z : ℂ)) =
      paraxialSpatialTransfer k z x s := by
  have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  calc
    _ = ((z : ℂ) / (z : ℂ)) * (phase (k * z) * phase (-k * (z + (x - s) ^ 2 / (2 * z)))) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [div_self hzc, one_mul, ← spatial_phase_add, paraxialSpatialTransfer]
      congr 1
      ring

theorem scaledSpatialTransfer_eq (k z x s : ℝ) :
    scaledSpatialTransfer k z x s = (z / spatialDistance z x s : ℝ) *
      phase (-k * (spatialDistance z x s - z)) := by
  let R := spatialDistance z x s
  change (z : ℂ) * phase (k * z) * (phase (-k * R) / (R : ℂ)) = _
  have hphase : phase (k * z) * phase (-k * R) = phase (-k * (R - z)) := by
    rw [← spatial_phase_add]
    congr 1
    ring
  calc
    _ = ((z : ℂ) / (R : ℂ)) * (phase (k * z) * phase (-k * R)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    _ = _ := by rw [hphase, Complex.ofReal_div]

theorem scaledSpatialTransfer_norm {z : ℝ} (hz : 0 < z) (k x s : ℝ) :
    ‖scaledSpatialTransfer k z x s‖ = z / spatialDistance z x s := by
  rw [scaledSpatialTransfer_eq, norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hz.le (spatialDistance_pos hz x s).le)]

theorem scaledSpatialTransfer_norm_le {z : ℝ} (hz : 0 < z) (k x s : ℝ) :
    ‖scaledSpatialTransfer k z x s‖ ≤ 1 := by
  rw [scaledSpatialTransfer_norm hz, div_le_iff₀ (spatialDistance_pos hz x s), one_mul]
  exact spatialDistance_ge hz x s

theorem scaledSpatialTransfer_norm_sq {z : ℝ} (hz : 0 < z) (k x s : ℝ) :
    ‖scaledSpatialTransfer k z x s‖ ^ 2 = (1 + ((x - s) / z) ^ 2)⁻¹ := by
  rw [scaledSpatialTransfer_norm hz, div_pow, spatialDistance_sq, inv_eq_one_div]
  have hpos : 0 < z ^ 2 + (x - s) ^ 2 := by positivity
  field_simp [hz.ne', hpos.ne']

theorem paraxialSpatialTransfer_norm (k z x s : ℝ) : ‖paraxialSpatialTransfer k z x s‖ = 1 :=
  norm_phase _

theorem spatialTransfer_paraxial_error {k z : ℝ} (hk : 0 ≤ k) (hz : 0 < z) (x s : ℝ) :
    ‖scaledSpatialTransfer k z x s - paraxialSpatialTransfer k z x s‖ ≤
      (x - s) ^ 2 / (2 * z ^ 2) + k * (x - s) ^ 4 / (8 * z ^ 3) := by
  let R := spatialDistance z x s
  let a : ℝ := z / R
  let α : ℝ := -k * (R - z)
  let β : ℝ := -k * (x - s) ^ 2 / (2 * z)
  have ha : a ≤ 1 := by
    change z / R ≤ 1
    rw [div_le_iff₀ (spatialDistance_pos hz x s), one_mul]
    exact spatialDistance_ge hz x s
  have hamp : |a - 1| ≤ (x - s) ^ 2 / (2 * z ^ 2) := by
    rw [abs_of_nonpos (sub_nonpos.mpr ha), neg_sub]
    exact spatialDistance_amplitude_error hz x s
  have hdiff : α - β = -k * (R - z - (x - s) ^ 2 / (2 * z)) := by
    unfold α β
    ring
  have hp : ‖phase α - phase β‖ ≤ k * ((x - s) ^ 4 / (8 * z ^ 3)) := by
    apply (spatial_phase_norm_sub_le α β).trans
    rw [hdiff, abs_mul, abs_neg, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (spatialDistance_quadratic_error hz x s) hk
  rw [scaledSpatialTransfer_eq]
  change ‖(a : ℂ) * phase α - phase β‖ ≤ _
  have hsplit : (a : ℂ) * phase α - phase β = ((a : ℂ) - 1) * phase α + (phase α - phase β) := by ring
  rw [hsplit]
  calc
    _ ≤ ‖((a : ℂ) - 1) * phase α‖ + ‖phase α - phase β‖ := norm_add_le _ _
    _ = |a - 1| + ‖phase α - phase β‖ := by
      rw [norm_mul, norm_phase, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := by simpa only [mul_div_assoc] using add_le_add hamp hp

theorem scaledSpatialTransfer_memLp (ν : Measure ℝ) [IsFiniteMeasure ν]
    {z : ℝ} (hz : 0 < z) (k x : ℝ) : MemLp (scaledSpatialTransfer k z x) 2 ν :=
  (spatialTransfer_memLp ν hz k x).const_mul ((z : ℂ) * phase (k * z))

theorem paraxialSpatialTransfer_memLp (ν : Measure ℝ) [IsFiniteMeasure ν] (k z x : ℝ) :
    MemLp (paraxialSpatialTransfer k z x) 2 ν := by
  have hc : Continuous (paraxialSpatialTransfer k z x) := by
    apply spatial_phase_continuous.comp
    fun_prop
  exact MemLp.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun s =>
    (paraxialSpatialTransfer_norm k z x s).le)

def spatialParaxialDegree (ν : Measure ℝ) (k z x₁ x₂ : ℝ) : ℂ :=
  cross ν (paraxialSpatialTransfer k z x₁) (paraxialSpatialTransfer k z x₂)

theorem paraxialSpatialTransfer_unit_intensity (ν : Measure ℝ) [IsProbabilityMeasure ν] (k z x : ℝ) :
    intensity ν (paraxialSpatialTransfer k z x) = 1 := by
  simp [intensity, paraxialSpatialTransfer_norm]

/-- The characteristic-function formula, with the geometric phase retained.

Math Workspace anchor: h-e59590a419dbde03
-/
theorem spatialParaxialDegree_fourier (ν : Measure ℝ) (k : ℝ) {z : ℝ} (hz : 0 < z) (x₁ x₂ : ℝ) :
    spatialParaxialDegree ν k z x₁ x₂ =
      phase (-k * (x₂ ^ 2 - x₁ ^ 2) / (2 * z)) * charFun ν (k * (x₂ - x₁) / z) := by
  let q : ℝ := k * (x₂ - x₁) / z
  let c : ℝ := -k * (x₂ ^ 2 - x₁ ^ 2) / (2 * z)
  have hpoint (s : ℝ) :
      conj (paraxialSpatialTransfer k z x₁ s) * paraxialSpatialTransfer k z x₂ s =
        phase c * phase (q * s) := by
    rw [paraxialSpatialTransfer, paraxialSpatialTransfer, spatial_phase_conj,
      ← spatial_phase_add, ← spatial_phase_add]
    congr 1
    unfold c q
    field_simp
    ring
  change cross ν (paraxialSpatialTransfer k z x₁) (paraxialSpatialTransfer k z x₂) =
    phase c * charFun ν q
  rw [cross, charFun_apply_real]
  simp_rw [hpoint]
  simp only [phase, Complex.ofReal_mul]
  exact integral_const_mul _ _

private theorem scaledSpatialTransfer_cross (ν : Measure ℝ) (k z x₁ x₂ : ℝ) :
    cross ν (scaledSpatialTransfer k z x₁) (scaledSpatialTransfer k z x₂) =
      (z : ℂ) ^ 2 * cross ν (spatialTransfer k z x₁) (spatialTransfer k z x₂) := by
  have hpoint (s : ℝ) : conj (scaledSpatialTransfer k z x₁ s) * scaledSpatialTransfer k z x₂ s =
      (z : ℂ) ^ 2 * (conj (spatialTransfer k z x₁ s) * spatialTransfer k z x₂ s) := by
    simp only [scaledSpatialTransfer, map_mul, Complex.conj_ofReal]
    calc
      _ = (z : ℂ) ^ 2 * (conj (phase (k * z)) * phase (k * z)) *
          (conj (spatialTransfer k z x₁ s) * spatialTransfer k z x₂ s) := by ring
      _ = _ := by simp [Complex.conj_mul', norm_phase]
  unfold cross
  simp_rw [hpoint]
  exact integral_const_mul _ _

private theorem scaledSpatialTransfer_intensity (ν : Measure ℝ) (k z x : ℝ) :
    intensity ν (scaledSpatialTransfer k z x) = z ^ 2 * intensity ν (spatialTransfer k z x) := by
  have h := scaledSpatialTransfer_cross ν k z x x
  rw [cross_self, cross_self, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

theorem spatialDegree_eq_scaled_ratio (ν : Measure ℝ) {P z : ℝ}
    (hP : 0 < P) (hz : 0 < z) (k x₁ x₂ : ℝ) :
    spatialDegree ν P k z x₁ x₂ = cross ν (scaledSpatialTransfer k z x₁) (scaledSpatialTransfer k z x₂) /
      (Real.sqrt (intensity ν (scaledSpatialTransfer k z x₁) * intensity ν (scaledSpatialTransfer k z x₂)) : ℂ) := by
  let r : ℝ := P / z ^ 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hΓ : spatialCoherence ν P k z x₁ x₂ =
      (r : ℂ) * cross ν (scaledSpatialTransfer k z x₁) (scaledSpatialTransfer k z x₂) := by
    rw [scaledSpatialTransfer_cross]
    change (P : ℂ) * cross ν (spatialTransfer k z x₁) (spatialTransfer k z x₂) = _
    unfold r
    push_cast
    have hzc : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
    field_simp
  have hI (x : ℝ) : spatialIntensity ν P z x = r * intensity ν (scaledSpatialTransfer k z x) := by
    rw [scaledSpatialTransfer_intensity]
    unfold spatialIntensity intensity r
    simp_rw [spatialTransfer_norm hz, one_div]
    field_simp
  have hD (a b : ℝ) : Real.sqrt (r * a * (r * b)) = r * Real.sqrt (a * b) := by
    rw [show r * a * (r * b) = r ^ 2 * (a * b) by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rw [spatialDegree, hΓ, hI x₁, hI x₂, hD, Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hr.ne')

private theorem spatialTransfer_uniform_error {k z M : ℝ} (hk : 0 ≤ k) (hz : 0 < z)
    (x s : ℝ) (hs : |x - s| ≤ M) :
    ‖scaledSpatialTransfer k z x s - paraxialSpatialTransfer k z x s‖ ≤
      M ^ 2 / (2 * z ^ 2) + k * M ^ 4 / (8 * z ^ 3) := by
  have hp (n : ℕ) : |x - s| ^ n ≤ M ^ n := pow_le_pow_left₀ (abs_nonneg _) hs n
  have h₂ : (x - s) ^ 2 ≤ M ^ 2 := by simpa only [sq_abs] using hp 2
  have h₄ : (x - s) ^ 4 ≤ M ^ 4 := by
    calc
      _ = ((x - s) ^ 2) ^ 2 := by ring
      _ ≤ (M ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h₂ 2
      _ = _ := by ring
  exact (spatialTransfer_paraxial_error hk hz x s).trans <|
    add_le_add (div_le_div_of_nonneg_right h₂ (by positivity))
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ hk) (by positivity))

private theorem spatial_cross_paraxial_error (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {k z M : ℝ} (hk : 0 ≤ k) (hz : 0 < z) (x₁ x₂ : ℝ)
    (hM : ∀ᵐ s ∂ν, |x₁ - s| ≤ M ∧ |x₂ - s| ≤ M) :
    ‖cross ν (scaledSpatialTransfer k z x₁) (scaledSpatialTransfer k z x₂) -
      spatialParaxialDegree ν k z x₁ x₂‖ ≤ 2 * (M ^ 2 / (2 * z ^ 2) + k * M ^ 4 / (8 * z ^ 3)) := by
  let δ : ℝ := M ^ 2 / (2 * z ^ 2) + k * M ^ 4 / (8 * z ^ 3)
  let F (x : ℝ) := scaledSpatialTransfer k z x
  let G (x : ℝ) := paraxialSpatialTransfer k z x
  let f (s : ℝ) := conj (F x₁ s) * F x₂ s
  let g (s : ℝ) := conj (G x₁ s) * G x₂ s
  have hf : Integrable f ν := cross_integrable
    (scaledSpatialTransfer_memLp ν hz k x₁) (scaledSpatialTransfer_memLp ν hz k x₂)
  have hg : Integrable g ν := cross_integrable
    (paraxialSpatialTransfer_memLp ν k z x₁) (paraxialSpatialTransfer_memLp ν k z x₂)
  have hpoint : ∀ᵐ s ∂ν, ‖f s - g s‖ ≤ 2 * δ := by
    filter_upwards [hM] with s hs
    have hsplit : f s - g s = conj (F x₁ s - G x₁ s) * F x₂ s +
        conj (G x₁ s) * (F x₂ s - G x₂ s) := by
      simp only [f, g, map_sub]
      ring
    have h₁ : ‖F x₁ s - G x₁ s‖ * ‖F x₂ s‖ ≤ δ := by
      calc
        _ ≤ ‖F x₁ s - G x₁ s‖ * 1 := mul_le_mul_of_nonneg_left
          (scaledSpatialTransfer_norm_le hz k x₂ s) (norm_nonneg _)
        _ ≤ δ := by rw [mul_one]; exact spatialTransfer_uniform_error hk hz x₁ s hs.1
    have h₂ : ‖G x₁ s‖ * ‖F x₂ s - G x₂ s‖ ≤ δ := by
      rw [show ‖G x₁ s‖ = 1 from paraxialSpatialTransfer_norm k z x₁ s, one_mul]
      exact spatialTransfer_uniform_error hk hz x₂ s hs.2
    rw [hsplit]
    calc
      _ ≤ ‖conj (F x₁ s - G x₁ s) * F x₂ s‖ + ‖conj (G x₁ s) * (F x₂ s - G x₂ s)‖ :=
        norm_add_le _ _
      _ ≤ δ + δ := by simpa only [norm_mul, Complex.norm_conj] using add_le_add h₁ h₂
      _ = 2 * δ := by ring
  change ‖(∫ s, f s ∂ν) - (∫ s, g s ∂ν)‖ ≤ 2 * δ
  rw [← integral_sub hf hg]
  calc
    _ ≤ ∫ s, ‖f s - g s‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, 2 * δ ∂ν := integral_mono_ae (hf.sub hg).norm (integrable_const _) hpoint
    _ = 2 * δ := by simp

private theorem scaledSpatialTransfer_intensity_bounds (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {z : ℝ} (hz : 0 < z) (k x M : ℝ) (hM : ∀ᵐ s ∂ν, |x - s| ≤ M) :
    (1 + (M / z) ^ 2)⁻¹ ≤ intensity ν (scaledSpatialTransfer k z x) ∧
      intensity ν (scaledSpatialTransfer k z x) ≤ 1 := by
  have hi := intensity_integrable (scaledSpatialTransfer_memLp ν hz k x)
  constructor
  · have hb : ∀ᵐ s ∂ν, (1 + (M / z) ^ 2)⁻¹ ≤ ‖scaledSpatialTransfer k z x s‖ ^ 2 := by
      filter_upwards [hM] with s hs
      have hsq : ((x - s) / z) ^ 2 ≤ (M / z) ^ 2 := by
        calc
          _ = |(x - s) / z| ^ 2 := (sq_abs _).symm
          _ = (|x - s| / z) ^ 2 := by rw [abs_div, abs_of_pos hz]
          _ ≤ _ := pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hs hz.le) 2
      rw [scaledSpatialTransfer_norm_sq hz]
      exact (inv_le_inv₀ (by positivity) (by positivity)).2 (add_le_add le_rfl hsq)
    simpa [intensity] using integral_mono_ae (integrable_const _) hi hb
  · have hb : ∀ᵐ s ∂ν, ‖scaledSpatialTransfer k z x s‖ ^ 2 ≤ (1 : ℝ) :=
      Eventually.of_forall fun s => by
        simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (scaledSpatialTransfer_norm_le hz k x s) 2
    simpa [intensity] using integral_mono_ae hi (integrable_const (1 : ℝ)) hb

private theorem normalized_complex_sub_bound {C : ℂ} {D : ℝ} (hD : 0 < D) (h1 : D ≤ 1)
    (hC : ‖C‖ ≤ D) : ‖C / (D : ℂ) - C‖ ≤ 1 - D := by
  have hfactor : 0 ≤ (1 - D) / D := div_nonneg (sub_nonneg.mpr h1) hD.le
  have heq : C / (D : ℂ) - C = (((1 - D) / D : ℝ) : ℂ) * C := by
    push_cast
    have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
    field_simp
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hfactor]
  exact (mul_le_mul_of_nonneg_left hC hfactor).trans_eq (div_mul_cancel₀ _ hD.ne')

/-- Proposition 3.2, absolute error for the normalized complex correlation.

Math Workspace anchor: h-e59590a419dbde03
-/
theorem spatialDegree_paraxial_error (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {P k z M : ℝ} (hP : 0 < P) (hk : 0 ≤ k) (hz : 0 < z) (x₁ x₂ : ℝ)
    (hM : ∀ s ∈ ν.support, |x₁ - s| ≤ M ∧ |x₂ - s| ≤ M) :
    ‖spatialDegree ν P k z x₁ x₂ - spatialParaxialDegree ν k z x₁ x₂‖ ≤
      2 * (M / z) ^ 2 + k * M ^ 4 / (4 * z ^ 3) := by
  let t : ℝ := (M / z) ^ 2
  let L : ℝ := (1 + t)⁻¹
  let A (x : ℝ) := intensity ν (scaledSpatialTransfer k z x)
  let C := cross ν (scaledSpatialTransfer k z x₁) (scaledSpatialTransfer k z x₂)
  let D := Real.sqrt (A x₁ * A x₂)
  let δ : ℝ := M ^ 2 / (2 * z ^ 2) + k * M ^ 4 / (8 * z ^ 3)
  have ht : 0 ≤ t := sq_nonneg _
  have ht' : 0 < 1 + t := by linarith
  have hL : 0 < L := inv_pos.mpr ht'
  have hsupport : ∀ᵐ s ∂ν, s ∈ ν.support := ν.support_mem_ae
  have hae : ∀ᵐ s ∂ν, |x₁ - s| ≤ M ∧ |x₂ - s| ≤ M :=
    hsupport.mono fun s hs => hM s hs
  have hA₁ : L ≤ A x₁ ∧ A x₁ ≤ 1 :=
    scaledSpatialTransfer_intensity_bounds ν hz k x₁ M (hae.mono fun _ hs => hs.1)
  have hA₂ : L ≤ A x₂ ∧ A x₂ ≤ 1 :=
    scaledSpatialTransfer_intensity_bounds ν hz k x₂ M (hae.mono fun _ hs => hs.2)
  have hDlo : L ≤ D := by
    calc
      L = Real.sqrt (L ^ 2) := (Real.sqrt_sq hL.le).symm
      _ ≤ D := Real.sqrt_le_sqrt (by
        rw [pow_two]
        exact mul_le_mul hA₁.1 hA₂.1 hL.le (hL.le.trans hA₁.1))
  have hDhi : D ≤ 1 := by
    refine (Real.sqrt_le_sqrt (y := (1 : ℝ)) ?_).trans_eq Real.sqrt_one
    have h := mul_le_mul hA₁.2 hA₂.2 (hL.le.trans hA₂.1) zero_le_one
    simpa only [one_mul] using h
  have hC : ‖C‖ ≤ D := Real.le_sqrt_of_sq_le <|
    coherence_bound (scaledSpatialTransfer_memLp ν hz k x₁) (scaledSpatialTransfer_memLp ν hz k x₂)
  have hDgap : 1 - D ≤ t := by
    calc
      1 - D ≤ 1 - L := sub_le_sub_left hDlo 1
      _ = t / (1 + t) := by
        change 1 - (1 + t)⁻¹ = _
        field_simp
        ring
      _ ≤ t := div_le_self ht (by linarith)
  have herrC : ‖C - spatialParaxialDegree ν k z x₁ x₂‖ ≤ 2 * δ :=
    spatial_cross_paraxial_error ν hk hz x₁ x₂ hae
  rw [spatialDegree_eq_scaled_ratio ν hP hz]
  change ‖C / (D : ℂ) - spatialParaxialDegree ν k z x₁ x₂‖ ≤ _
  have hsplit : C / (D : ℂ) - spatialParaxialDegree ν k z x₁ x₂ =
      (C / (D : ℂ) - C) + (C - spatialParaxialDegree ν k z x₁ x₂) := by abel
  rw [hsplit]
  calc
    _ ≤ ‖C / (D : ℂ) - C‖ + ‖C - spatialParaxialDegree ν k z x₁ x₂‖ := norm_add_le _ _
    _ ≤ (1 - D) + 2 * δ := add_le_add (normalized_complex_sub_bound (hL.trans_le hDlo) hDhi hC) herrC
    _ ≤ t + 2 * δ := add_le_add hDgap le_rfl
    _ = _ := by
      dsimp [t, δ]
      field_simp
      ring

theorem spatialDegree_modulus_paraxial_error (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {P k z M : ℝ} (hP : 0 < P) (hk : 0 ≤ k) (hz : 0 < z) (x₁ x₂ : ℝ)
    (hM : ∀ s ∈ ν.support, |x₁ - s| ≤ M ∧ |x₂ - s| ≤ M) :
    |‖spatialDegree ν P k z x₁ x₂‖ - ‖charFun ν (k * (x₂ - x₁) / z)‖| ≤
      2 * (M / z) ^ 2 + k * M ^ 4 / (4 * z ^ 3) := by
  have hnorm : ‖spatialParaxialDegree ν k z x₁ x₂‖ = ‖charFun ν (k * (x₂ - x₁) / z)‖ := by
    rw [spatialParaxialDegree_fourier ν k hz, norm_mul, norm_phase, one_mul]
  rw [← hnorm]
  exact (abs_norm_sub_norm_le _ _).trans (spatialDegree_paraxial_error ν hP hk hz x₁ x₂ hM)

theorem spatialVisibility_paraxial_error (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {P k z M : ℝ} (hP : 0 < P) (hk : 0 ≤ k) (hz : 0 < z) (x₁ x₂ : ℝ)
    (hM : ∀ s ∈ ν.support, |x₁ - s| ≤ M ∧ |x₂ - s| ≤ M)
    (heq : spatialIntensity ν P z x₁ = spatialIntensity ν P z x₂) :
    |visibility (spatialIntensity ν P z x₁) (spatialIntensity ν P z x₂) (spatialCoherence ν P k z x₁ x₂) -
        ‖charFun ν (k * (x₂ - x₁) / z)‖| ≤ 2 * (M / z) ^ 2 + k * M ^ 4 / (4 * z ^ 3) := by
  have h := visibility_factor (spatialIntensity_pos ν hP hz x₁) (spatialIntensity_pos ν hP hz x₂)
    (spatialCoherence ν P k z x₁ x₂)
  have hV := h.1
  rw [h.2.2.mpr heq, one_mul] at hV
  rw [hV]
  exact spatialDegree_modulus_paraxial_error ν hP hk hz x₁ x₂ hM

end MathLibrary.OpticalCoherence
