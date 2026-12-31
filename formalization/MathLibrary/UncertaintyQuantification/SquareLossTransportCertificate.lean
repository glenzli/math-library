import MathLibrary.UncertaintyQuantification.OpenEventZeroTransportBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open MeasureTheory Set
open scoped ENNReal

noncomputable section

def unitTransportEndpoint : UnitTransportSpace := ⟨1, zero_le_one, le_rfl⟩

/-- The proposed law leaves two thirds at zero and sends one third to one. -/
def squareLossWorstLaw : Measure UnitTransportSpace :=
  ENNReal.ofReal (2 / 3) • Measure.dirac unitTransportOrigin +
    ENNReal.ofReal (1 / 3) • Measure.dirac unitTransportEndpoint

theorem squareLossWorstLaw_probability : IsProbabilityMeasure squareLossWorstLaw := by
  constructor
  simp only [squareLossWorstLaw, Measure.add_apply, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  norm_num

def unitSquareLossExpectation (Q : Measure UnitTransportSpace) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (y.val ^ 2) ∂Q

theorem unitOriginDistance (y : UnitTransportSpace) :
    dist unitTransportOrigin y = y.val := by
  change |0 - y.val| = y.val
  rw [zero_sub, abs_neg, abs_of_nonneg y.property.1]

theorem unitSquareLoss_expectation_le_cost (Q : Measure UnitTransportSpace) [IsProbabilityMeasure Q] :
    unitSquareLossExpectation Q ≤ unitOriginTransportCost Q := by
  rw [unitSquareLossExpectation, unitOriginTransportCost_eq]
  apply lintegral_mono
  intro y
  rw [edist_dist, unitOriginDistance]
  apply ENNReal.ofReal_le_ofReal
  simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left y.property.2 y.property.1

theorem squareLossWorstLaw_cost_and_expectation :
    unitOriginTransportCost squareLossWorstLaw = ENNReal.ofReal (1 / 3) ∧
    unitSquareLossExpectation squareLossWorstLaw = ENNReal.ofReal (1 / 3) := by
  haveI := squareLossWorstLaw_probability
  constructor
  · rw [unitOriginTransportCost_eq]
    unfold squareLossWorstLaw
    rw [lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac, edist_self,
      edist_dist, unitOriginDistance]
    norm_num [unitTransportEndpoint, smul_eq_mul]
  · unfold unitSquareLossExpectation squareLossWorstLaw
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac]
    norm_num [unitTransportOrigin, unitTransportEndpoint, smul_eq_mul]

/-- The row maximum in (28.1) for this single nominal atom and candidate price. -/
def unitSquareLossRowValue (price : ℝ) : ℝ :=
  sSup (range fun y : UnitTransportSpace => y.val ^ 2 - price * dist unitTransportOrigin y)

theorem unitSquareLossPriceCertificate :
    unitSquareLossRowValue 1 = 0 ∧ (1 : ℝ) * (1 / 3) + unitSquareLossRowValue 1 = 1 / 3 ∧
    ∀ price : ℝ, 0 ≤ price → 1 / 3 ≤ price * (1 / 3) + unitSquareLossRowValue price := by
  have hAtZero (price : ℝ) : (0 : ℝ) ∈ range
      (fun y : UnitTransportSpace => y.val ^ 2 - price * dist unitTransportOrigin y) := by
    exact ⟨unitTransportOrigin, by simp [unitTransportOrigin]⟩
  have hRow : unitSquareLossRowValue 1 = 0 := by
    have hAll (y : UnitTransportSpace) :
        y.val ^ 2 - (1 : ℝ) * dist unitTransportOrigin y ≤ 0 := by
      rw [unitOriginDistance, one_mul]
      exact sub_nonpos.mpr (by simpa only [pow_two, mul_one] using
        mul_le_mul_of_nonneg_left y.property.2 y.property.1)
    have hBound : BddAbove (range fun y : UnitTransportSpace => y.val ^ 2 - (1 : ℝ) * dist unitTransportOrigin y) :=
      ⟨0, by rintro _ ⟨y, rfl⟩; exact hAll y⟩
    have hNonempty : (range fun y : UnitTransportSpace =>
        y.val ^ 2 - (1 : ℝ) * dist unitTransportOrigin y).Nonempty := ⟨0, hAtZero 1⟩
    exact (csSup_le hNonempty (by rintro _ ⟨y, rfl⟩; exact hAll y)).antisymm (le_csSup hBound (hAtZero 1))
  refine ⟨hRow, by simp [hRow], fun price _ => ?_⟩
  have hBound : BddAbove (range fun y : UnitTransportSpace => y.val ^ 2 - price * dist unitTransportOrigin y) := by
    refine ⟨1 + |price|, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hSquare : y.val ^ 2 ≤ 1 := (by
      calc
        y.val ^ 2 ≤ y.val := by simpa only [pow_two, mul_one] using
          mul_le_mul_of_nonneg_left y.property.2 y.property.1
        _ ≤ 1 := y.property.2)
    change y.val ^ 2 - price * dist unitTransportOrigin y ≤ 1 + |price|
    rw [unitOriginDistance]
    have hProduct : (-price) * y.val ≤ |price| :=
      (mul_le_mul_of_nonneg_right (neg_le_abs price) y.property.1).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left y.property.2 (abs_nonneg price))
    linarith
  have hAtOne : 1 - price ∈ range
      (fun y : UnitTransportSpace => y.val ^ 2 - price * dist unitTransportOrigin y) :=
    ⟨unitTransportEndpoint, by
      change unitTransportEndpoint.val ^ 2 - price * dist unitTransportOrigin unitTransportEndpoint = 1 - price
      rw [unitOriginDistance]
      simp [unitTransportEndpoint]⟩
  have hZero := le_csSup hBound (hAtZero price)
  have hOne := le_csSup hBound hAtOne
  change (0 : ℝ) ≤ unitSquareLossRowValue price at hZero
  change (1 : ℝ) - price ≤ unitSquareLossRowValue price at hOne
  by_cases h : price ≤ 1 <;> linarith

/-- Math Workspace anchor: h-f9e4973a1b20c013

Exercise 28.2. The worst law and a tight price certificate at budget one third. -/
theorem square_loss_transport_budget_one_third :
    IsProbabilityMeasure squareLossWorstLaw ∧
    unitOriginTransportCost squareLossWorstLaw = ENNReal.ofReal (1 / 3) ∧
    unitSquareLossExpectation squareLossWorstLaw = ENNReal.ofReal (1 / 3) ∧
    sSup {p | ∃ (Q : Measure UnitTransportSpace) (_ : IsProbabilityMeasure Q),
      unitOriginTransportCost Q ≤ ENNReal.ofReal (1 / 3) ∧ unitSquareLossExpectation Q = p} =
        ENNReal.ofReal (1 / 3) ∧
    (1 : ℝ) * (1 / 3) + unitSquareLossRowValue 1 = 1 / 3 := by
  obtain ⟨hCost, hValue⟩ := squareLossWorstLaw_cost_and_expectation
  refine ⟨squareLossWorstLaw_probability, hCost, hValue, ?_, unitSquareLossPriceCertificate.2.1⟩
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨Q, hQ, hBudget, rfl⟩
    letI := hQ
    exact (unitSquareLoss_expectation_le_cost Q).trans hBudget
  · exact le_sSup ⟨squareLossWorstLaw, squareLossWorstLaw_probability, hCost.le, hValue⟩

end

end MathLibrary.UncertaintyQuantification
