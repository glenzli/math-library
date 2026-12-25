import MathLibrary.Probability.CharacteristicFunctions.BinomialPoisson
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Complex Filter Set
open scoped ENNReal NNReal Real Topology

namespace MathLibrary.Probability.CharacteristicFunctions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Equality in the unit modulus bound forces the unit phases to agree almost surely. -/
theorem charFun_norm_eq_one_iff_constant_phase {X : Ω → ℝ} (hX : AEMeasurable X μ) (t : ℝ) :
    ‖charFun (μ.map X) t‖ = 1 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ᵐ w ∂μ, Complex.exp ((↑(t * X w) : ℂ) * I) = c := by
  let F (w : Ω) := Complex.exp ((↑(t * X w) : ℂ) * I)
  constructor
  · let c := charFun (μ.map X) t
    intro hc
    have hUnit (w : Ω) : ‖F w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    let R (w : Ω) := F w * (starRingEnd ℂ) c
    have hRot (w : Ω) : ‖R w‖ = 1 := by
      dsimp only [R]
      rw [norm_mul, hUnit, Complex.norm_conj,hc,mul_one]
    have hIntegral : (∫ w, R w ∂μ) = 1 := by
      change (∫ w, F w * (starRingEnd ℂ) c ∂μ) = _
      calc
        _ = (∫ w, F w ∂μ) * (starRingEnd ℂ) c := integral_mul_const _ _
        _ = 1 := by
          rw [← charFun_map_integral hX t]
          change c * (starRingEnd ℂ) c = _
          rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
    let gap (w : Ω) : ℝ := 1 - (R w).re
    have hRotInt : Integrable R μ := (characteristic_integrand_integrable hX t).mul_const _
    have hReInt : Integrable (fun w ↦ (R w).re) μ :=
      Complex.reCLM.integrable_comp hRotInt
    have hGapInt : Integrable gap μ := (integrable_const _).sub hReInt
    have hGapNonneg (w : Ω) : 0 ≤ gap w :=
      sub_nonneg.mpr ((Complex.re_le_norm (R w)).trans_eq (hRot w))
    have hGapZero : (∫ w, gap w ∂μ) = 0 := by
      change (∫ w, 1 - (R w).re ∂μ) = _
      rw [integral_sub (integrable_const _) hReInt]
      have hRe : (∫ w, (R w).re ∂μ) = 1 := by
        calc
          _ = (∫ w, R w ∂μ).re := by simpa only [RCLike.re_to_complex] using integral_re hRotInt
          _ = 1 := by rw [hIntegral,Complex.one_re]
      rw [integral_const,probReal_univ,one_smul,hRe,sub_self]
    refine ⟨c,hc,?_⟩
    filter_upwards [(integral_eq_zero_iff_of_nonneg hGapNonneg hGapInt).mp hGapZero] with w hw
    have hRe : (R w).re = 1 := by
      change 1 - (R w).re = 0 at hw
      linarith
    have hIm : (R w).im = 0 := by
      have hs := Complex.normSq_eq_norm_sq (R w)
      rw [hRot,one_pow,Complex.normSq_apply,hRe,one_mul] at hs
      nlinarith
    have hOne : R w = 1 := Complex.ext (by simpa using hRe) (by simpa using hIm)
    have hcConj : (starRingEnd ℂ) c * c = 1 := by
      rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
    calc
      F w = F w * ((starRingEnd ℂ) c * c) := by rw [hcConj,mul_one]
      _ = c := by rw [← mul_assoc, show F w * (starRingEnd ℂ) c = 1 from hOne,one_mul]
  · rintro ⟨c,hc,h⟩
    have he : charFun (μ.map X) t = c := by
      rw [charFun_map_integral hX t, integral_congr_ae h, integral_const,probReal_univ,one_smul]
    rw [he,hc]

private theorem phase_eq_iff_integer {t a x : ℝ} :
    Complex.exp ((↑(t*x):ℂ)*I) = Complex.exp ((↑(t*a):ℂ)*I) ↔
      ∃ k : ℤ, t*x = t*a + (k : ℝ)*(2*π) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    have he := congrArg Complex.im hk
    simp [Complex.mul_im,Complex.add_im] at he
    linarith
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    rw [hk]
    push_cast
    ring

/-- The translate of the lattice whose spacing is the positive reciprocal frequency period. -/
def phaseLattice (t a : ℝ) : Set ℝ := {x | ∃ k : ℤ, x = a + (2*π / |t|) * (k : ℝ)}

theorem measurableSet_phaseLattice (t a : ℝ) : MeasurableSet (phaseLattice t a) := by
  have he : phaseLattice t a =
      ⋃ k : ℤ, {a + (2*π / |t|) * (k : ℝ)} := by
    ext x
    simp only [phaseLattice,mem_setOf_eq,mem_iUnion,mem_singleton_iff]
  rw [he]
  exact MeasurableSet.iUnion (fun _ ↦ measurableSet_singleton _)

theorem phase_eq_iff_lattice {t a x : ℝ} (ht : t ≠ 0) :
    Complex.exp ((↑(t*x):ℂ)*I) = Complex.exp ((↑(t*a):ℂ)*I) ↔ x ∈ phaseLattice t a := by
  rw [phase_eq_iff_integer]
  change (∃ k : ℤ, t*x = t*a + (k : ℝ)*(2*π)) ↔
    ∃ k : ℤ, x = a + (2*π / |t|) * (k : ℝ)
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · rw [abs_of_neg hneg]
    constructor
    · rintro ⟨k,hk⟩
      refine ⟨-k,?_⟩
      push_cast
      field_simp [ht]
      linarith [hk]
    · rintro ⟨k,hk⟩
      refine ⟨-k,?_⟩
      rw [hk]
      push_cast
      field_simp [ht]
  · rw [abs_of_pos hpos]
    constructor
    · rintro ⟨k,hk⟩
      refine ⟨k,?_⟩
      field_simp [ht]
      linarith [hk]
    · rintro ⟨k,hk⟩
      refine ⟨k,?_⟩
      rw [hk]
      field_simp [ht]

/-- At a nonzero frequency, equality holds precisely for a probability-one lattice translate. -/
theorem charFun_norm_eq_one_iff_lattice {X : Ω → ℝ} (hX : Measurable X) {t : ℝ} (ht : t ≠ 0) :
    ‖charFun (μ.map X) t‖ = 1 ↔ ∃ a : ℝ, μ (X ⁻¹' phaseLattice t a) = 1 := by
  rw [charFun_norm_eq_one_iff_constant_phase hX.aemeasurable]
  constructor
  · rintro ⟨c,hc,hPhase⟩
    let a := Complex.arg c / t
    have ha : Complex.exp ((↑(t*a):ℂ)*I) = c := by
      have hArg : t*a = Complex.arg c := by dsimp [a]; field_simp
      rw [hArg]
      have he := Complex.norm_mul_exp_arg_mul_I c
      simpa only [hc,Complex.ofReal_one,one_mul] using he
    refine ⟨a,(ae_iff_prob_eq_one (hX (measurableSet_phaseLattice t a)).mem).1 ?_⟩
    filter_upwards [hPhase] with w hw
    exact (phase_eq_iff_lattice ht).mp (hw.trans ha.symm)
  · rintro ⟨a,ha⟩
    refine ⟨Complex.exp ((↑(t*a):ℂ)*I),Complex.norm_exp_ofReal_mul_I _,?_⟩
    have hAE := (ae_iff_prob_eq_one (hX (measurableSet_phaseLattice t a)).mem).2 ha
    filter_upwards [hAE] with w hw
    exact (phase_eq_iff_lattice ht).mpr hw

/-- The two deterministic Bernoulli parameters attain the unit bound at every frequency.
At any interior parameter, the frequencies are exactly the integer multiples of two pi. -/
theorem bernoulli_charFun_norm_eq_one_iff {p : ℝ≥0} (hp : p ≤ 1) (t : ℝ) :
    ‖charFun ((PMF.bernoulli p hp).toMeasure.map bernoulliReadout) t‖ = 1 ↔
      p = 0 ∨ p = 1 ∨ ∃ k : ℤ, t = (k : ℝ) * (2*π) := by
  constructor
  · intro h
    by_cases h0 : p = 0
    · exact Or.inl h0
    by_cases h1 : p = 1
    · exact Or.inr (Or.inl h1)
    obtain ⟨c,_,hc⟩ := (charFun_norm_eq_one_iff_constant_phase
      (μ := (PMF.bernoulli p hp).toMeasure) (X := bernoulliReadout)
      Measurable.of_discrete.aemeasurable t).mp h
    let ν := (PMF.bernoulli p hp).toMeasure
    have hPositive (b : Bool) : 0 < ν {b} := by
      change 0 < (PMF.bernoulli p hp).toMeasure {b}
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.bernoulli_apply]
      cases b
      · exact tsub_pos_iff_lt.mpr (ENNReal.coe_lt_coe.mpr (lt_of_le_of_ne hp h1))
      · exact ENNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)
    have hBoth (b : Bool) : Complex.exp ((↑(t * bernoulliReadout b):ℂ)*I) = c := by
      by_contra hb
      have hSub : ({b} : Set Bool) ⊆ {v | ¬ Complex.exp ((↑(t * bernoulliReadout v):ℂ)*I) = c} := by
        intro v hv
        rw [mem_singleton_iff.mp hv]
        exact hb
      exact (hPositive b).ne' (measure_mono_null hSub (ae_iff.mp hc))
    have hOne : Complex.exp (t * I) = 1 := by
      simpa [bernoulliReadout] using (hBoth true).trans (hBoth false).symm
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp hOne
    have hIm := congrArg Complex.im hk
    exact Or.inr (Or.inr ⟨k,by simpa [Complex.mul_im] using hIm⟩)
  · intro h
    rw [bernoulli_readout_charFun hp]
    rcases h with rfl | rfl | ⟨k,rfl⟩
    · norm_num
    · norm_num [Complex.norm_exp_ofReal_mul_I]
    · have hExp : Complex.exp ((↑((k : ℝ) * (2*π)) : ℂ) * I) = 1 := by
        apply Complex.exp_eq_one_iff.mpr
        refine ⟨k,?_⟩
        push_cast
        ring
      rw [hExp]
      simp

end MathLibrary.Probability.CharacteristicFunctions
