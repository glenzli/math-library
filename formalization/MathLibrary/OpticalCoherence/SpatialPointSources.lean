import MathLibrary.OpticalCoherence.FiniteModes
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Spatial covariance of uncorrelated point sources

The outgoing scalar wave has negative spatial phase. The finite-source
formula follows by applying the existing coherence matrix identity to the
propagation coefficients. A product law realizes the same covariance for
an arbitrary probability source measure.
-/

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Matrix NNReal

noncomputable section

namespace MathLibrary.OpticalCoherence

def spatialDistance (z x s : ℝ) : ℝ := Real.sqrt (z ^ 2 + (x - s) ^ 2)

def spatialTransfer (k z x s : ℝ) : ℂ :=
  phase (-k * spatialDistance z x s) / (spatialDistance z x s : ℂ)

theorem spatialDistance_ge {z : ℝ} (hz : 0 < z) (x s : ℝ) : z ≤ spatialDistance z x s := by
  unfold spatialDistance
  have h := Real.sqrt_le_sqrt (le_add_of_nonneg_right (a := z ^ 2) (sq_nonneg (x - s)))
  rwa [Real.sqrt_sq hz.le] at h

theorem spatialDistance_pos {z : ℝ} (hz : 0 < z) (x s : ℝ) : 0 < spatialDistance z x s :=
  hz.trans_le (spatialDistance_ge hz x s)

theorem spatialTransfer_norm {z : ℝ} (hz : 0 < z) (k x s : ℝ) :
    ‖spatialTransfer k z x s‖ = 1 / spatialDistance z x s := by
  rw [spatialTransfer, norm_div, norm_phase, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (spatialDistance_pos hz x s)]

theorem spatialTransfer_norm_le {z : ℝ} (hz : 0 < z) (k x s : ℝ) :
    ‖spatialTransfer k z x s‖ ≤ 1 / z := by
  rw [spatialTransfer_norm hz]
  exact one_div_le_one_div_of_le hz (spatialDistance_ge hz x s)

theorem spatialTransfer_continuous {z : ℝ} (hz : 0 < z) (k x : ℝ) :
    Continuous (spatialTransfer k z x) := by
  have hr : Continuous (spatialDistance z x) := by
    unfold spatialDistance
    fun_prop
  have hphase : Continuous phase := by
    unfold phase
    fun_prop
  apply (hphase.comp (continuous_const.mul hr)).div (Complex.continuous_ofReal.comp hr)
  exact fun s => Complex.ofReal_ne_zero.mpr (spatialDistance_pos hz x s).ne'

def spatialCoherence (ν : Measure ℝ) (P k z x₁ x₂ : ℝ) : ℂ :=
  (P : ℂ) * ∫ s, conj (spatialTransfer k z x₁ s) * spatialTransfer k z x₂ s ∂ν

def spatialIntensity (ν : Measure ℝ) (P z x : ℝ) : ℝ :=
  P * ∫ s, (spatialDistance z x s)⁻¹ ^ 2 ∂ν

def spatialDegree (ν : Measure ℝ) (P k z x₁ x₂ : ℝ) : ℂ :=
  spatialCoherence ν P k z x₁ x₂ /
    (Real.sqrt (spatialIntensity ν P z x₁ * spatialIntensity ν P z x₂) : ℂ)

theorem spatialTransfer_memLp (ν : Measure ℝ) [IsFiniteMeasure ν]
    {z : ℝ} (hz : 0 < z) (k x : ℝ) : MemLp (spatialTransfer k z x) 2 ν :=
  MemLp.of_bound (spatialTransfer_continuous hz k x).aestronglyMeasurable (1 / z)
    (Eventually.of_forall (spatialTransfer_norm_le hz k x))

theorem spatialCoherence_integrable (ν : Measure ℝ) [IsFiniteMeasure ν]
    {z : ℝ} (hz : 0 < z) (k x₁ x₂ : ℝ) :
    Integrable (fun s => conj (spatialTransfer k z x₁ s) * spatialTransfer k z x₂ s) ν :=
  cross_integrable (spatialTransfer_memLp ν hz k x₁) (spatialTransfer_memLp ν hz k x₂)

theorem spatialCoherence_diagonal (ν : Measure ℝ) {z : ℝ} (hz : 0 < z) (P k x : ℝ) :
    spatialCoherence ν P k z x x = (spatialIntensity ν P z x : ℂ) := by
  unfold spatialCoherence spatialIntensity
  simp_rw [Complex.conj_mul', spatialTransfer_norm hz, one_div, ← Complex.ofReal_pow]
  rw [integral_complex_ofReal, Complex.ofReal_mul]

theorem spatialIntensity_pos (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {P z : ℝ} (hP : 0 < P) (hz : 0 < z) (x : ℝ) : 0 < spatialIntensity ν P z x := by
  have hi : Integrable (fun s => (spatialDistance z x s)⁻¹ ^ 2) ν := by
    simpa only [spatialTransfer_norm hz, one_div] using
      intensity_integrable (spatialTransfer_memLp ν hz 0 x)
  have hpt (s : ℝ) : 0 < (spatialDistance z x s)⁻¹ ^ 2 := by
    exact pow_pos (inv_pos.mpr (spatialDistance_pos hz x s)) _
  have hsupport : Function.support (fun s => (spatialDistance z x s)⁻¹ ^ 2) = univ :=
    eq_univ_of_forall (fun s => (hpt s).ne')
  apply mul_pos hP
  rw [integral_pos_iff_support_of_nonneg (fun s => (hpt s).le) hi, hsupport, measure_univ]
  exact zero_lt_one

theorem spatialDegree_denominator_pos (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {P z : ℝ} (hP : 0 < P) (hz : 0 < z) (x₁ x₂ : ℝ) :
    0 < Real.sqrt (spatialIntensity ν P z x₁ * spatialIntensity ν P z x₂) :=
  Real.sqrt_pos.mpr (mul_pos (spatialIntensity_pos ν hP hz x₁) (spatialIntensity_pos ν hP hz x₂))

section FiniteSources

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- A finite nonnegative weighted source measure. It is a probability measure when the weights sum to one. -/
def finiteSpatialMeasure (s : ι → ℝ) (w : ι → ℝ≥0) : Measure ℝ :=
  ∑ i, (w i : ℝ≥0∞) • Measure.dirac (s i)

theorem finiteSpatialMeasure_probability (s : ι → ℝ) (w : ι → ℝ≥0)
    (hw : ∑ i, w i = 1) : IsProbabilityMeasure (finiteSpatialMeasure s w) := by
  constructor
  rw [finiteSpatialMeasure, Measure.finset_sum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one,
    ← ENNReal.coe_finset_sum, hw, ENNReal.coe_one]

theorem finiteSpatialMeasure_integral (s : ι → ℝ) (w : ι → ℝ≥0) (f : ℝ → ℂ) :
    (∫ t, f t ∂finiteSpatialMeasure s w) = ∑ i, ((w i : ℝ) : ℂ) * f (s i) := by
  rw [finiteSpatialMeasure, integral_finset_sum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.coe_toReal]
    exact Finset.sum_congr rfl fun _ _ => Complex.real_smul
  · intro i _
    exact (integrable_dirac (a := s i) (f := f) enorm_lt_top).smul_measure_nnreal

def finiteSpatialField (X : ι → Ω → ℂ) (s : ι → ℝ) (k z x : ℝ) (ω : Ω) : ℂ :=
  ∑ i, spatialTransfer k z x (s i) * X i ω

theorem finiteSpatialField_memLp (μ : Measure Ω) (X : ι → Ω → ℂ) (hX : ∀ i, MemLp (X i) 2 μ)
    (s : ι → ℝ) (k z x : ℝ) : MemLp (finiteSpatialField X s k z x) 2 μ :=
  memLp_finset_sum Finset.univ (fun i _ => (hX i).const_mul _)

theorem finiteSpatialField_cross (μ : Measure Ω) (X : ι → Ω → ℂ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hunc : ∀ i j, i ≠ j → cross μ (X i) (X j) = 0)
    (s : ι → ℝ) (k z x₁ x₂ : ℝ) :
    cross μ (finiteSpatialField X s k z x₁) (finiteSpatialField X s k z x₂) =
      ∑ i, (intensity μ (X i) : ℂ) *
        (conj (spatialTransfer k z x₁ (s i)) * spatialTransfer k z x₂ (s i)) := by
  classical
  let N : Matrix ι ℝ ℂ := fun i x => spatialTransfer k z x (s i)
  have hdiag : coherence μ X = Matrix.diagonal (fun i => (intensity μ (X i) : ℂ)) := by
    ext i j
    change cross μ (X i) (X j) = _
    by_cases hij : i = j
    · subst j
      rw [cross_self, Matrix.diagonal_apply_eq]
    · rw [hunc i j hij, Matrix.diagonal_apply_ne _ hij]
  have h := congrArg (fun M : Matrix ℝ ℝ ℂ => M x₁ x₂) (coherence_linear_outputs hX N)
  change cross μ (finiteSpatialField X s k z x₁) (finiteSpatialField X s k z x₂) =
    (Nᴴ * coherence μ X * N) x₁ x₂ at h
  rw [h, hdiag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
  change conj (spatialTransfer k z x₁ (s i)) * (intensity μ (X i) : ℂ) *
    spatialTransfer k z x₂ (s i) = _
  ring

theorem finiteSpatialField_ae_zero_of_power_zero (μ : Measure Ω) (X : ι → Ω → ℂ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hP : ∑ i, intensity μ (X i) = 0)
    (s : ι → ℝ) (k z : ℝ) : ∀ᵐ ω ∂μ, ∀ x, finiteSpatialField X s k z x ω = 0 := by
  classical
  have hi (i : ι) : intensity μ (X i) = 0 := by
    apply le_antisymm _ (intensity_nonneg _)
    have hle := Finset.single_le_sum (f := fun j => intensity μ (X j))
      (fun j _ => intensity_nonneg (X j)) (Finset.mem_univ i)
    rwa [hP] at hle
  have hXzero : ∀ᵐ ω ∂μ, ∀ i, X i ω = 0 :=
    ae_all_iff.mpr (fun i => (intensity_eq_zero_iff (hX i)).mp (hi i))
  filter_upwards [hXzero] with ω hω x
  simp [finiteSpatialField, hω]

/-- The exact weighted point masses in the finite-source paragraph of Proposition 3.1. -/
def finiteSpatialSourceLaw (μ : Measure Ω) (X : ι → Ω → ℂ) (s : ι → ℝ)
    (hP : 0 < ∑ i, intensity μ (X i)) : Measure ℝ :=
  finiteSpatialMeasure s fun i =>
    ⟨intensity μ (X i) / (∑ j, intensity μ (X j)), div_nonneg (intensity_nonneg _) hP.le⟩

theorem finiteSpatialSourceLaw_probability (μ : Measure Ω) (X : ι → Ω → ℂ) (s : ι → ℝ)
    (hP : 0 < ∑ i, intensity μ (X i)) : IsProbabilityMeasure (finiteSpatialSourceLaw μ X s hP) := by
  unfold finiteSpatialSourceLaw
  apply finiteSpatialMeasure_probability
  apply NNReal.coe_injective
  simp only [NNReal.coe_sum, NNReal.coe_mk, NNReal.coe_one, ← Finset.sum_div, div_self hP.ne']

/-- Proposition 3.1, equation (3.1) for arbitrary finite uncorrelated sources.

Math Workspace anchor: h-63ca73bd29ebc9f1
-/
theorem finiteSpatialField_cross_eq_spatialCoherence (μ : Measure Ω) (X : ι → Ω → ℂ)
    (hX : ∀ i, MemLp (X i) 2 μ) (hunc : ∀ i j, i ≠ j → cross μ (X i) (X j) = 0)
    (s : ι → ℝ) (hP : 0 < ∑ i, intensity μ (X i)) (k z x₁ x₂ : ℝ) :
    cross μ (finiteSpatialField X s k z x₁) (finiteSpatialField X s k z x₂) =
      spatialCoherence (finiteSpatialSourceLaw μ X s hP) (∑ i, intensity μ (X i)) k z x₁ x₂ := by
  rw [finiteSpatialField_cross μ X hX hunc, spatialCoherence, finiteSpatialSourceLaw,
    finiteSpatialMeasure_integral, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hP' : ((∑ j, intensity μ (X j) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP.ne'
  push_cast at hP' ⊢
  field_simp [hP']

end FiniteSources

/-- The phase coordinate has uniform law on one complete turn. -/
def spatialPhaseLaw : Measure ℝ := ProbabilityTheory.cond volume (Icc 0 (2 * Real.pi))

theorem spatialPhaseLaw_probability : IsProbabilityMeasure spatialPhaseLaw := by
  unfold spatialPhaseLaw
  have hvol : volume (Icc (0 : ℝ) (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
    rw [Real.volume_Icc, sub_zero]
  exact cond_isProbabilityMeasure_of_finite
    (by rw [hvol, ENNReal.ofReal_ne_zero_iff]; positivity)
    (by rw [hvol]; exact ENNReal.ofReal_ne_top)

def spatialSamplingMeasure (ν : Measure ℝ) : Measure (ℝ × ℝ) := ν.prod spatialPhaseLaw

def sampledSpatialField (P k z x : ℝ) (ω : ℝ × ℝ) : ℂ :=
  (Real.sqrt P : ℂ) * phase ω.2 * spatialTransfer k z x ω.1

theorem sampledSpatialField_memLp (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {z : ℝ} (hz : 0 < z) (P k x : ℝ) : MemLp (sampledSpatialField P k z x) 2 (spatialSamplingMeasure ν) := by
  letI := spatialPhaseLaw_probability
  unfold spatialSamplingMeasure
  have hp : Continuous phase := by unfold phase; fun_prop
  have hc : Continuous (sampledSpatialField P k z x) :=
    (continuous_const.mul (hp.comp continuous_snd)).mul ((spatialTransfer_continuous hz k x).comp continuous_fst)
  refine MemLp.of_bound hc.aestronglyMeasurable (Real.sqrt P * (1 / z)) ?_
  refine Eventually.of_forall fun ω => ?_
  rw [sampledSpatialField, norm_mul, norm_mul, norm_phase, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg P)]
  exact mul_le_mul_of_nonneg_left (spatialTransfer_norm_le hz k x ω.1) (Real.sqrt_nonneg P)

theorem sampledSpatialField_cross (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {P : ℝ} (hP : 0 ≤ P) (k z x₁ x₂ : ℝ) :
    cross (spatialSamplingMeasure ν) (sampledSpatialField P k z x₁) (sampledSpatialField P k z x₂) =
      spatialCoherence ν P k z x₁ x₂ := by
  letI := spatialPhaseLaw_probability
  have hpoint (ω : ℝ × ℝ) :
      conj (sampledSpatialField P k z x₁ ω) * sampledSpatialField P k z x₂ ω =
      (P : ℂ) * (conj (spatialTransfer k z x₁ ω.1) * spatialTransfer k z x₂ ω.1) := by
    simp only [sampledSpatialField, map_mul, Complex.conj_ofReal]
    calc
      _ = (Real.sqrt P : ℂ) ^ 2 * (conj (phase ω.2) * phase ω.2) *
          (conj (spatialTransfer k z x₁ ω.1) * spatialTransfer k z x₂ ω.1) := by ring
      _ = _ := by simp [Complex.conj_mul', norm_phase, ← Complex.ofReal_pow, Real.sq_sqrt hP]
  unfold cross spatialCoherence spatialSamplingMeasure
  simp_rw [hpoint]
  let f (s : ℝ) := conj (spatialTransfer k z x₁ s) * spatialTransfer k z x₂ s
  calc
    (∫ ω, (P : ℂ) * f ω.1 ∂ν.prod spatialPhaseLaw) = ∫ s, (P : ℂ) * f s ∂ν := by
      rw [integral_fun_fst (fun s => (P : ℂ) * f s)]
      simp
    _ = (P : ℂ) * ∫ s, f s ∂ν := integral_const_mul _ _

/-- Proposition 3.1, realization on a product probability space for any probability source law.

Math Workspace anchor: h-63ca73bd29ebc9f1
-/
theorem spatial_point_source_realization (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {P z : ℝ} (hP : 0 < P) (hz : 0 < z) (k : ℝ) :
    IsProbabilityMeasure (spatialSamplingMeasure ν) ∧
    Measure.map (Prod.fst : ℝ × ℝ → ℝ) (spatialSamplingMeasure ν) = ν ∧
    Measure.map (Prod.snd : ℝ × ℝ → ℝ) (spatialSamplingMeasure ν) = spatialPhaseLaw ∧
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (spatialSamplingMeasure ν) ∧
    (∀ x, MemLp (sampledSpatialField P k z x) 2 (spatialSamplingMeasure ν)) ∧
    (∀ x₁ x₂, cross (spatialSamplingMeasure ν) (sampledSpatialField P k z x₁) (sampledSpatialField P k z x₂) =
      spatialCoherence ν P k z x₁ x₂) ∧
    (∀ x, 0 < spatialIntensity ν P z x ∧
      cross (spatialSamplingMeasure ν) (sampledSpatialField P k z x) (sampledSpatialField P k z x) =
        (spatialIntensity ν P z x : ℂ)) := by
  letI := spatialPhaseLaw_probability
  refine ⟨by unfold spatialSamplingMeasure; infer_instance, by simp [spatialSamplingMeasure],
    by simp [spatialSamplingMeasure], ?_, sampledSpatialField_memLp ν hz P k,
    sampledSpatialField_cross ν hP.le k z, fun x => ⟨spatialIntensity_pos ν hP hz x, ?_⟩⟩
  · exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  · rw [sampledSpatialField_cross ν hP.le, spatialCoherence_diagonal ν hz]

end MathLibrary.OpticalCoherence
