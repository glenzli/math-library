import MathLibrary.OpticalCoherence.SpatialFourierClosure
import MathLibrary.OpticalCoherence.TwoPointSpatialCoherence

open MeasureTheory
open scoped ComplexConjugate ENNReal NNReal

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- Two atoms at zero and the separation distance, with brightness ratio (1:p). -/
def twoPointClosureSource (d : ℝ) (p : ℝ≥0) : Measure ℝ :=
  twoPointSpatialSource 0 d (1 / (1 + p)) (p / (1 + p))

theorem twoPointClosureSource_probability (d : ℝ) (p : ℝ≥0) :
    IsProbabilityMeasure (twoPointClosureSource d p) := by
  apply twoPointSpatialSource_probability
  rw [← add_div, div_self (by positivity)]

theorem twoPointClosureSource_charFun (d q : ℝ) (p : ℝ≥0) :
    charFun (twoPointClosureSource d p) q = (1 + ((p : ℝ) : ℂ) * phase (q * d)) / (1 + ((p : ℝ) : ℂ)) := by
  rw [twoPointClosureSource, twoPointSpatialSource_charFun, mul_zero]
  simp only [phase, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, NNReal.coe_div,
    NNReal.coe_add, NNReal.coe_one, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one]
  rw [div_mul_eq_mul_div, ← add_div]

private theorem phase_pi_half : phase (Real.pi / 2) = Complex.I := by
  simp [phase]

private theorem phase_pi_value : phase Real.pi = -1 := by
  simpa only [phase] using Complex.exp_pi_mul_I

private theorem phase_neg_pi_value : phase (-Real.pi) = -1 := by
  rw [← temporal_phase_conj, phase_pi_value]
  simp

private theorem phase_neg_two_pi_value : phase (-2 * Real.pi) = 1 := by
  rw [show -2 * Real.pi = -(2 * Real.pi) by ring, ← temporal_phase_conj]
  have h : phase (2 * Real.pi) = 1 := by simp [phase]
  rw [h, map_one]

private theorem arg_one_add_imaginary (p : ℝ) :
    (Complex.arg (1 + (p : ℂ) * Complex.I) : Real.Angle) = (Real.arctan p : Real.Angle) := by
  have hs : 0 < Real.sqrt (1 + p ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h :
      (Real.sqrt (1 + p ^ 2) : ℂ) *
        ((Real.cos (Real.arctan p) : ℂ) + (Real.sin (Real.arctan p) : ℂ) * Complex.I) =
          1 + (p : ℂ) * Complex.I := by
    rw [Real.cos_arctan, Real.sin_arctan, Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_one]
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
  have ha := Complex.arg_mul_cos_add_sin_mul_I_coe_angle hs (Real.arctan p : Real.Angle)
  simpa only [Real.Angle.cos_coe, Real.Angle.sin_coe, h] using ha

/-- Math Workspace anchor: h-dc75828d95eb23fa.
Math Workspace anchor: h-3396d517f37fec94.
The three specified baselines on the actual unequal two-atom source. -/
theorem twoPointClosure_quarter_quarter_half {d q₁ q₂ q₃ : ℝ} {p : ℝ≥0} (hp : p < 1)
    (h₁ : q₁ * d = Real.pi / 2) (h₂ : q₂ * d = Real.pi / 2)
    (h₃ : q₃ * d = -Real.pi) (hsum : q₁ + q₂ + q₃ = 0) :
    let ν := twoPointClosureSource d p
    let B := spatialFourierClosure ν q₁ q₂ q₃
    let x := (p : ℝ)
    B = (1 - (x : ℂ)) * (1 + (x : ℂ) * Complex.I) ^ 2 / (1 + (x : ℂ)) ^ 3 ∧
      (Complex.arg B : Real.Angle) = ((2 * Real.arctan x : ℝ) : Real.Angle) ∧
      (∀ s : ℝ, spatialFourierClosure (ν.map (fun y => y + s)) q₁ q₂ q₃ = B) ∧
      (Complex.arg (spatialFourierClosure (ν.map (fun y => -y)) q₁ q₂ q₃) : Real.Angle) =
        ((-2 * Real.arctan x : ℝ) : Real.Angle) := by
  let ν := twoPointClosureSource d p
  let B := spatialFourierClosure ν q₁ q₂ q₃
  let x := (p : ℝ)
  let A : ℂ := 1 + (x : ℂ) * Complex.I
  have hr : 0 < (1 - x) / (1 + x) ^ 3 :=
    div_pos (sub_pos.mpr (by exact_mod_cast hp)) (pow_pos (by positivity) _)
  have he : B = (1 - (x : ℂ)) * A ^ 2 / (1 + (x : ℂ)) ^ 3 := by
    simp only [B, ν, A, x, spatialFourierClosure, twoPointClosureSource_charFun, h₁, h₂, h₃,
      phase_pi_half, phase_neg_pi_value, mul_neg, ← sub_eq_add_neg]
    rw [div_mul_div_comm, div_mul_div_comm]
    congr 1 <;> ring
  have hA : A ≠ 0 := by
    intro e
    have hz := congrArg Complex.re e
    norm_num [A, Complex.mul_re] at hz
  have hArg : (Complex.arg B : Real.Angle) = ((2 * Real.arctan x : ℝ) : Real.Angle) := by
    have hFactor : B = ((((1 - x) / (1 + x) ^ 3 : ℝ)) : ℂ) * A ^ 2 := by
      rw [he]
      push_cast
      ring
    rw [hFactor, Complex.arg_real_mul _ hr, pow_two, Complex.arg_mul_coe_angle hA hA,
      arg_one_add_imaginary x, two_mul, Real.Angle.coe_add]
  refine ⟨he, hArg, fun s => spatialFourierClosure_translation ν s hsum, ?_⟩
  rw [spatialFourierClosure_reflection, Complex.arg_conj_coe_angle, hArg, ← Real.Angle.coe_neg]
  congr 1
  ring

/-- Math Workspace anchor: h-e202994b0b49234f.
Math Workspace anchor: h-a994070a44a7a37f.
Distinct points with unequal positive masses are not centrally symmetric. -/
theorem twoPointClosureSource_not_centrally_symmetric {d : ℝ} {p : ℝ≥0}
    (hd : 0 < d) (hp₀ : 0 < p) (hp₁ : p < 1) (s : ℝ) :
    (twoPointClosureSource d p).map (fun x => 2 * s - x) ≠ twoPointClosureSource d p := by
  let a : ℝ≥0 := 1 / (1 + p)
  let b : ℝ≥0 := p / (1 + p)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hba : b < a := div_lt_div_of_pos_right hp₁ (by positivity)
  intro h
  change (twoPointSpatialSource 0 d a b).map (fun x => 2 * s - x) = twoPointSpatialSource 0 d a b at h
  rw [twoPointSpatialSource_map _ _ _ _ (by fun_prop), sub_zero] at h
  by_cases h₀ : 2 * s = 0
  · have hleft : 2 * s ≠ d := by rw [h₀]; exact hd.ne
    have hright : 2 * s - d ≠ d := by linarith
    have he := congrArg (fun m : Measure ℝ => m {d}) h
    change twoPointSpatialSource (2 * s) (2 * s - d) a b {d} = twoPointSpatialSource 0 d a b {d} at he
    simp only [twoPointSpatialSource_apply_singleton, if_neg hleft, if_neg hright, if_neg hd.ne,
      zero_add] at he
    exact (ne_of_gt (ENNReal.coe_pos.mpr hb)) he.symm
  · have he := congrArg (fun m : Measure ℝ => m {0}) h
    change twoPointSpatialSource (2 * s) (2 * s - d) a b {0} = twoPointSpatialSource 0 d a b {0} at he
    simp only [twoPointSpatialSource_apply_singleton, if_neg h₀, if_neg hd.ne', zero_add, add_zero] at he
    by_cases h₁ : 2 * s - d = 0
    · rw [if_pos h₁] at he
      exact hba.ne (ENNReal.coe_inj.mp he)
    · rw [if_neg h₁] at he
      exact (ne_of_gt (ENNReal.coe_pos.mpr ha)) he.symm

/-- Math Workspace anchor: h-e202994b0b49234f.
Math Workspace anchor: h-a994070a44a7a37f.
A nonsymmetric two-atom brightness has a positive real closure on the
specified three nonzero frequencies. -/
theorem twoPointClosure_positive_without_symmetry {d : ℝ} {p : ℝ≥0}
    (hd : 0 < d) (hp₀ : 0 < p) (hp₁ : p < 1) :
    let ν := twoPointClosureSource d p
    let q := Real.pi / d
    let B := spatialFourierClosure ν q q (-2 * q)
    q ≠ 0 ∧ -2 * q ≠ 0 ∧ q + q + (-2 * q) = 0 ∧
      B = (((((1 - (p : ℝ)) / (1 + (p : ℝ))) ^ 2 : ℝ)) : ℂ) ∧ B ≠ 0 ∧ Complex.arg B = 0 ∧
        ∀ s : ℝ, ν.map (fun x => 2 * s - x) ≠ ν := by
  let q := Real.pi / d
  let ν := twoPointClosureSource d p
  let x := (p : ℝ)
  let B := spatialFourierClosure ν q q (-2 * q)
  let b := ((1 - x) / (1 + x)) ^ 2
  have hq : q ≠ 0 := div_ne_zero Real.pi_pos.ne' hd.ne'
  have h₁ : q * d = Real.pi := by dsimp only [q]; field_simp
  have h₂ : (-2 * q) * d = -2 * Real.pi := by rw [mul_assoc, h₁]
  have hB : B = (b : ℂ) := by
    have hD : (1 + ((p : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (show (1 + (p : ℝ)) ≠ 0 by positivity)
    simp only [B, ν, spatialFourierClosure, twoPointClosureSource_charFun, h₁, h₂, phase_pi_value,
      phase_neg_two_pi_value, mul_neg, ← sub_eq_add_neg, mul_one, div_self hD, b, x]
    push_cast
    ring
  have hPos : 0 < b := pow_pos (div_pos (sub_pos.mpr (by exact_mod_cast hp₁)) (by positivity)) 2
  refine ⟨hq, mul_ne_zero (by norm_num) hq, by ring, hB, ?_, ?_, ?_⟩
  · change B ≠ 0
    rw [hB]
    exact Complex.ofReal_ne_zero.mpr hPos.ne'
  · change Complex.arg B = 0
    rw [hB, Complex.arg_ofReal_of_nonneg hPos.le]
  · exact twoPointClosureSource_not_centrally_symmetric hd hp₀ hp₁

end MathLibrary.OpticalCoherence
