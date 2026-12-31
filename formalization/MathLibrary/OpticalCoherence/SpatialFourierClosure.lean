import MathLibrary.OpticalCoherence.ParaxialSpatialCoherence
import MathLibrary.OpticalCoherence.TemporalProbabilitySpectra

open MeasureTheory
open scoped ComplexConjugate

noncomputable section
namespace MathLibrary.OpticalCoherence

/-- The three Fourier coefficients on oriented frequencies in the paraxial plane. -/
def spatialFourierClosure (ν : Measure ℝ) (q₁ q₂ q₃ : ℝ) : ℂ :=
  charFun ν q₁ * charFun ν q₂ * charFun ν q₃

private theorem phase_triple_zero {a b c : ℝ} (h : a + b + c = 0) :
    phase a * phase b * phase c = 1 := by
  rw [← temporal_phase_add, ← temporal_phase_add, h]
  simp [phase]

/-- Math Workspace anchor: h-3e3b20aa8a0dd7d0.
The geometric phases of the actual paraxial degrees cancel, and their three
oriented Fourier frequencies sum to zero. -/
theorem spatialParaxial_closure_fourier (ν : Measure ℝ) (k x₁ x₂ x₃ : ℝ)
    {z : ℝ} (hz : 0 < z) :
    let q₁ := k * (x₂ - x₁) / z
    let q₂ := k * (x₃ - x₂) / z
    let q₃ := k * (x₁ - x₃) / z
    q₁ + q₂ + q₃ = 0 ∧
      spatialParaxialDegree ν k z x₁ x₂ * spatialParaxialDegree ν k z x₂ x₃ *
        spatialParaxialDegree ν k z x₃ x₁ = spatialFourierClosure ν q₁ q₂ q₃ := by
  let q₁ := k * (x₂ - x₁) / z
  let q₂ := k * (x₃ - x₂) / z
  let q₃ := k * (x₁ - x₃) / z
  let a₁ := -k * (x₂ ^ 2 - x₁ ^ 2) / (2 * z)
  let a₂ := -k * (x₃ ^ 2 - x₂ ^ 2) / (2 * z)
  let a₃ := -k * (x₁ ^ 2 - x₃ ^ 2) / (2 * z)
  refine ⟨by change q₁ + q₂ + q₃ = 0; simp only [q₁, q₂, q₃]; ring, ?_⟩
  rw [spatialParaxialDegree_fourier ν k hz, spatialParaxialDegree_fourier ν k hz,
    spatialParaxialDegree_fourier ν k hz]
  change _ = spatialFourierClosure ν q₁ q₂ q₃
  have ha : a₁ + a₂ + a₃ = 0 := by simp only [a₁, a₂, a₃]; ring
  calc
    _ = (phase a₁ * phase a₂ * phase a₃) * spatialFourierClosure ν q₁ q₂ q₃ := by
      change (phase a₁ * charFun ν q₁) * (phase a₂ * charFun ν q₂) * (phase a₃ * charFun ν q₃) = _
      unfold spatialFourierClosure
      ring
    _ = _ := by rw [phase_triple_zero ha, one_mul]

private theorem spatialCharFun_translation (ν : Measure ℝ) (s q : ℝ) :
    charFun (ν.map (fun x => x + s)) q = charFun ν q * phase (q * s) := by
  rw [charFun_map_add_const, phase, show inner ℝ s q = q * s from rfl]

/-- Math Workspace anchor: h-3e3b20aa8a0dd7d0.
An actual spatial translation multiplies the three Fourier coefficients by
phases whose product is one on a closed triangle. -/
theorem spatialFourierClosure_translation (ν : Measure ℝ) (s : ℝ)
    {q₁ q₂ q₃ : ℝ} (hq : q₁ + q₂ + q₃ = 0) :
    spatialFourierClosure (ν.map (fun x => x + s)) q₁ q₂ q₃ = spatialFourierClosure ν q₁ q₂ q₃ := by
  unfold spatialFourierClosure
  simp only [spatialCharFun_translation]
  have hphase : q₁ * s + q₂ * s + q₃ * s = 0 := by rw [← add_mul, ← add_mul, hq, zero_mul]
  calc
    _ = (phase (q₁ * s) * phase (q₂ * s) * phase (q₃ * s)) *
        (charFun ν q₁ * charFun ν q₂ * charFun ν q₃) := by ring
    _ = _ := by rw [phase_triple_zero hphase, one_mul]

private theorem spatialCharFun_reflection (ν : Measure ℝ) (q : ℝ) :
    charFun (ν.map (fun x => -x)) q = conj (charFun ν q) := by
  rw [show (fun x : ℝ => -x) = ((-1 : ℝ) * ·) by ext x; simp,
    charFun_map_mul, neg_one_mul, charFun_neg]

theorem spatialFourierClosure_reflection (ν : Measure ℝ) (q₁ q₂ q₃ : ℝ) :
    spatialFourierClosure (ν.map (fun x => -x)) q₁ q₂ q₃ = conj (spatialFourierClosure ν q₁ q₂ q₃) := by
  simp only [spatialFourierClosure, spatialCharFun_reflection, map_mul]

/-- Math Workspace anchor: h-3e3b20aa8a0dd7d0.
If the actual brightness measure is centrally symmetric, the closure is real
and a nonzero closure has argument zero or pi. -/
theorem spatialFourierClosure_centrally_symmetric (ν : Measure ℝ) (s : ℝ)
    (hs : ν.map (fun x => 2 * s - x) = ν) {q₁ q₂ q₃ : ℝ} (hq : q₁ + q₂ + q₃ = 0) :
    let B := spatialFourierClosure ν q₁ q₂ q₃
    B.im = 0 ∧ (B ≠ 0 → Complex.arg B = 0 ∨ Complex.arg B = Real.pi) := by
  let ρ := ν.map (fun x => x + -s)
  have hρ : ρ.map (fun x => -x) = ρ := by
    calc
      _ = ν.map (fun x => s - x) := by
        unfold ρ
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1
        funext x
        change -(x + -s) = s - x
        ring
      _ = (ν.map (fun x => 2 * s - x)).map (fun x => x + -s) := by
        rw [Measure.map_map (by fun_prop) (by fun_prop)]
        congr 1
        funext x
        change s - x = (2 * s - x) + -s
        ring
      _ = _ := by rw [hs]
  let B := spatialFourierClosure ν q₁ q₂ q₃
  have hShift : spatialFourierClosure ρ q₁ q₂ q₃ = B := spatialFourierClosure_translation ν (-s) hq
  have h := spatialFourierClosure_reflection ρ q₁ q₂ q₃
  rw [hρ, hShift] at h
  have hi : B.im = 0 := by
    have hi := congrArg Complex.im h
    rw [Complex.conj_im] at hi
    linarith
  refine ⟨hi, fun _ => ?_⟩
  rcases le_or_gt 0 B.re with hr | hr
  · exact Or.inl (Complex.arg_eq_zero_iff.mpr ⟨hr, hi⟩)
  · exact Or.inr (Complex.arg_eq_pi_iff.mpr ⟨hr, hi⟩)

end MathLibrary.OpticalCoherence
