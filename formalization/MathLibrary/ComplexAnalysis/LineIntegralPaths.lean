import MathLibrary.ComplexAnalysis.PiecewiseC1LineIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Smooth curves and oriented segments for the complex line integral -/

namespace MathLibrary.ComplexAnalysis

open Set intervalIntegral
open scoped Convex

theorem isPiecewiseC1CurveOn_of_contDiffOn {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (h : ContDiffOn ℝ 1 γ (Icc a b)) : IsPiecewiseC1CurveOn γ a b := by
  refine ⟨hab, ⟨{
    count := 1
    node := fun n => if n = 0 then a else b
    start := by simp
    finish := by simp
    increasing := ?_
    continuous := h.continuousOn
    smooth := ?_
  }⟩⟩
  · intro i hi j hj hij
    have hi' : i ≤ 1 := hi
    have hj' : j ≤ 1 := hj
    have hi0 : i = 0 := by omega
    have hj1 : j = 1 := by omega
    simpa only [hi0, hj1, if_pos rfl, one_ne_zero, if_false] using hab
  · intro i hi
    have hi0 : i = 0 := by omega
    simpa only [hi0, zero_add, if_pos rfl, one_ne_zero, if_false] using h

/-- The oriented affine parametrization of the segment `p → q` on `[0,1]`. -/
noncomputable abbrev complexSegment (p q : ℂ) : ℝ → ℂ := AffineMap.lineMap p q

theorem complexSegment_apply (p q : ℂ) (t : ℝ) :
    complexSegment p q t = p + (t : ℂ) * (q - p) := by
  change AffineMap.lineMap p q t = _
  rw [AffineMap.lineMap_apply_module']
  exact add_comm _ _

@[simp] theorem complexSegment_zero (p q : ℂ) : complexSegment p q 0 = p := AffineMap.lineMap_apply_zero _ _

@[simp] theorem complexSegment_one (p q : ℂ) : complexSegment p q 1 = q := AffineMap.lineMap_apply_one _ _

theorem complexSegment_mapsTo (p q : ℂ) : MapsTo (complexSegment p q) (Icc 0 1) [p -[ℝ] q] := by
  intro t ht
  exact (segment_eq_image_lineMap ℝ p q).symm ▸ mem_image_of_mem (complexSegment p q) ht

theorem hasDerivAt_complexSegment (p q : ℂ) (t : ℝ) :
    HasDerivAt (complexSegment p q) (q - p) t := by
  simpa only [funext (complexSegment_apply p q), Complex.ofReal_one, one_mul] using
    (((hasDerivAt_id' t).ofReal_comp).mul_const (q - p)).const_add p

theorem contDiff_complexSegment (p q : ℂ) : ContDiff ℝ 1 (complexSegment p q) := by
  rw [funext (complexSegment_apply p q)]
  exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)

/-- The line integral on one oriented segment. -/
noncomputable def complexSegmentIntegral (f : ℂ → ℂ) (p q : ℂ) : ℂ :=
  complexLineIntegral f (complexSegment p q) 0 1

theorem complexSegmentIntegral_eq (f : ℂ → ℂ) (p q : ℂ) :
    complexSegmentIntegral f p q = ∫ t in (0 : ℝ)..1, f (complexSegment p q t) * (q - p) := by
  simp only [complexSegmentIntegral, complexLineIntegral, (hasDerivAt_complexSegment p q _).deriv]

theorem complexCurveLength_complexSegment (p q : ℂ) :
    complexCurveLength (complexSegment p q) 0 1 = ‖q - p‖ := by
  simp [complexCurveLength, (hasDerivAt_complexSegment p q _).deriv]

theorem complexSegmentIntegral_reverse (f : ℂ → ℂ) (p q : ℂ) :
    complexSegmentIntegral f q p = -complexSegmentIntegral f p q := by
  rw [complexSegmentIntegral_eq, complexSegmentIntegral_eq, ← integral_neg]
  calc
    _ = ∫ t in (0 : ℝ)..1, -(f (complexSegment p q (1 - t)) * (q - p)) := by
      apply integral_congr
      intro t _
      have h : complexSegment q p t = complexSegment p q (1 - t) := by
        simp only [complexSegment_apply, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      change f (complexSegment q p t) * (p - q) = -(f (complexSegment p q (1 - t)) * (q - p))
      rw [h, show p - q = -(q - p) by ring, mul_neg]
    _ = _ := by
      simpa only [sub_self, sub_zero] using
        integral_comp_sub_left (a := 0) (b := 1) (fun t : ℝ => -(f (complexSegment p q t) * (q - p))) 1

end MathLibrary.ComplexAnalysis
