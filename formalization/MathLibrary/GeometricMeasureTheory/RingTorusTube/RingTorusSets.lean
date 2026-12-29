import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Euclidean ring tori in the coordinates of a meridian half-plane -/

open MeasureTheory Metric Set

noncomputable section

namespace MathLibrary.GeometricMeasureTheory

/-- The Euclidean product of the horizontal complex plane and the vertical real axis. -/
abbrev TorusAmbient := WithLp 2 (ℂ × ℝ)

/-- The actual radial and vertical coordinates, represented by a complex point. -/
def torusMeridian (p : TorusAmbient) : ℂ := ⟨‖p.fst‖, p.snd⟩

/-- Rotation about the vertical axis of the radius-r circle centered at radial coordinate R. -/
def ringTorus (R r : ℝ) : Set TorusAmbient :=
  torusMeridian ⁻¹' sphere (R : ℂ) r

/-- The ordinary open-outer, closed-inner circular annulus in the meridian plane. -/
def torusMeridianAnnulus (R r ε : ℝ) : Set ℂ :=
  ball (R : ℂ) (r + ε) \ closedBall (R : ℂ) (r - ε)

/-- The usual two-angle torus parametrization in the actual physical coordinates. -/
def ringTorusParam (R r θ φ : ℝ) : TorusAmbient :=
  WithLp.toLp 2 (Complex.polarCoord.symm (R + r * Real.cos θ, φ), r * Real.sin θ)

/-- The meridian equation defines exactly the image of the textbook torus
parametrization, including all azimuths. -/
theorem ring_torus_eq_range_param {R r : ℝ} (hr : 0 < r) (hrR : r < R) :
    ringTorus R r = Set.range (fun p : ℝ × ℝ => ringTorusParam R r p.1 p.2) := by
  ext p
  constructor
  · intro hp
    let q := torusMeridian p - (R : ℂ)
    have hn : ‖q‖ = r := by
      simpa only [q, dist_eq_norm] using (mem_sphere.mp hp)
    have hcos := Complex.norm_mul_cos_arg q
    have hsin := Complex.norm_mul_sin_arg q
    rw [hn] at hcos hsin
    have hradial : R + r * Real.cos (Complex.arg q) = ‖p.fst‖ := by
      rw [hcos]
      simp [q, torusMeridian]
    have hvertical : r * Real.sin (Complex.arg q) = p.snd := by
      rw [hsin]
      simp [q, torusMeridian]
    refine ⟨(Complex.arg q, Complex.arg p.fst), ?_⟩
    change WithLp.toLp 2
        (Complex.polarCoord.symm (R + r * Real.cos (Complex.arg q), Complex.arg p.fst),
          r * Real.sin (Complex.arg q)) = p
    have hazimuth : Complex.polarCoord.symm (‖p.fst‖, Complex.arg p.fst) = p.fst := by
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    calc
      _ = WithLp.toLp 2 (p.fst, p.snd) := by rw [hradial, hvertical, hazimuth]
      _ = p := rfl
  · rintro ⟨⟨θ, φ⟩, rfl⟩
    have hρ : 0 ≤ R + r * Real.cos θ := by
      have hcos : 0 ≤ Real.cos θ + 1 := by linarith [Real.neg_one_le_cos θ]
      linarith [mul_nonneg hr.le hcos]
    have hreal : (torusMeridian (ringTorusParam R r θ φ)).re = R + r * Real.cos θ := by
      change ‖Complex.polarCoord.symm (R + r * Real.cos θ, φ)‖ = _
      rw [Complex.norm_polarCoord_symm, abs_of_nonneg hρ]
    have himag : (torusMeridian (ringTorusParam R r θ φ)).im = r * Real.sin θ := rfl
    change torusMeridian (ringTorusParam R r θ φ) ∈ sphere (R : ℂ) r
    rw [mem_sphere, dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, hreal, himag]
    calc
      _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- The product coordinates preserve actual Lebesgue volume when the
physical space carries its Euclidean product norm. -/
theorem torus_meridian_preimage_volume {S : Set ℂ} (hS : MeasurableSet S) :
    volume (torusMeridian ⁻¹' S) =
      volume {p : ℂ × ℝ | (⟨‖p.1‖, p.2⟩ : ℂ) ∈ S} := by
  let meridian : ℂ × ℝ → ℂ := fun p => ⟨‖p.1‖, p.2⟩
  have hc : Continuous meridian :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.norm.prodMk continuous_snd)
  have hp := WithLp.volume_preserving_ofLp ℂ ℝ
  exact hp.measure_preimage (hS.preimage hc.measurable).nullMeasurableSet

end MathLibrary.GeometricMeasureTheory
