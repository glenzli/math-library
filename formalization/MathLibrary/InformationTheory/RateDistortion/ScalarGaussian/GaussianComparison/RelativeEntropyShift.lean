import MathLibrary.InformationTheory.RateDistortion.ScalarGaussian.GaussianComparison.GaussianReference

/-!
# The change of reference for finite relative entropy
-/

open scoped ENNReal NNReal
open MeasureTheory InformationTheory Set Filter

namespace MathLibrary.InformationTheory.RateDistortion.ScalarGaussian

noncomputable section

theorem llr_reference_add {α : Type*} [MeasurableSpace α] {P A B : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure A] [IsFiniteMeasure B]
    (hPA : P ≪ A) (hAB : A ≪ B) :
    llr P B =ᵐ[P] fun w => llr P A w + llr A B w := by
  have hPB := hPA.trans hAB
  filter_upwards [hPB.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := B) hPA),
    Measure.rnDeriv_pos hPA, hPA.ae_le (Measure.rnDeriv_pos hAB),
    hPA.ae_le (Measure.rnDeriv_lt_top P A), hPB.ae_le (Measure.rnDeriv_lt_top A B)] with w hw h₁ h₂ h₃ h₄
  have hp := ENNReal.toReal_pos h₁.ne' h₃.ne
  have hq := ENNReal.toReal_pos h₂.ne' h₄.ne
  rw [llr, llr, llr, ← hw, Pi.mul_apply, ENNReal.toReal_mul, Real.log_mul hp.ne' hq.ne']

theorem integrable_llr_reference_iff {α : Type*} [MeasurableSpace α] {P A B : Measure α}
    [IsFiniteMeasure P] [IsFiniteMeasure A] [IsFiniteMeasure B]
    (hPA : P ≪ A) (hAB : A ≪ B) (h : Integrable (llr A B) P) :
    Integrable (llr P A) P ↔ Integrable (llr P B) P := by
  have hllr := llr_reference_add hPA hAB
  constructor
  · intro ha
    exact (ha.add h).congr hllr.symm
  · intro hb
    refine (hb.sub h).congr ?_
    filter_upwards [hllr] with w hw
    change llr P B w - llr A B w = llr P A w
    rw [hw, add_sub_cancel_right]

theorem klDiv_reference_change {α : Type*} [MeasurableSpace α] {P A B : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    (hPA : P ≪ A) (hAB : A ≪ B) (h : Integrable (llr A B) P)
    (hfinite : klDiv P A ≠ ⊤) :
    klDiv P B ≠ ⊤ ∧
      (klDiv P B).toReal = (klDiv P A).toReal + ∫ w, llr A B w ∂P := by
  have hint := (klDiv_ne_top_iff.mp hfinite).2
  refine ⟨klDiv_ne_top (hPA.trans hAB) ((integrable_llr_reference_iff hPA hAB h).mp hint), ?_⟩
  rw [toReal_klDiv_of_measure_eq (hPA.trans hAB) (by simp),
    toReal_klDiv_of_measure_eq hPA (by simp)]
  exact (integral_congr_ae (llr_reference_add hPA hAB)).trans (integral_add hint h)

end

end MathLibrary.InformationTheory.RateDistortion.ScalarGaussian
