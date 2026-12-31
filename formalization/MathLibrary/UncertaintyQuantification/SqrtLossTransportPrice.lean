import MathLibrary.UncertaintyQuantification.SquareLossTransportCertificate
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.UncertaintyQuantification

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

def unitSqrtLossExpectation (Q : Measure UnitTransportSpace) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (Real.sqrt y.val) ∂Q

/-- Jensen's bound for the concave square root, proved by integrating its tangent majorant. -/
theorem unitSqrtLoss_jensen (Q : Measure UnitTransportSpace) [IsProbabilityMeasure Q] :
    unitSqrtLossExpectation Q ≤ ENNReal.ofReal (Real.sqrt (unitOriginTransportCost Q).toReal) := by
  have hCostLe : unitOriginTransportCost Q ≤ 1 := by
    rw [unitOriginTransportCost_eq]
    calc
      (∫⁻ y, edist unitTransportOrigin y ∂Q) ≤ ∫⁻ _ : UnitTransportSpace, (1 : ℝ≥0∞) ∂Q := by
        apply lintegral_mono
        intro y
        rw [edist_dist, unitOriginDistance, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal y.property.2
      _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
  have hCostFinite : unitOriginTransportCost Q ≠ ∞ := ne_top_of_le_ne_top (by simp) hCostLe
  let m := (unitOriginTransportCost Q).toReal
  have hm : unitOriginTransportCost Q = ENNReal.ofReal m := (ENNReal.ofReal_toReal hCostFinite).symm
  by_cases hz : m = 0
  · have hLaw := (unitOriginTransportCost_zero_iff Q).1 (by rw [hm, hz, ENNReal.ofReal_zero])
    change unitSqrtLossExpectation Q ≤ ENNReal.ofReal (Real.sqrt m)
    rw [hLaw, unitSqrtLossExpectation, lintegral_dirac, hz]
    norm_num [unitTransportOrigin]
  · have hmPos : 0 < m := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
    let s := Real.sqrt m
    have hs : 0 < s := Real.sqrt_pos.2 hmPos
    have hsSq : s ^ 2 = m := Real.sq_sqrt hmPos.le
    let c := (2 * s)⁻¹
    have hc : 0 ≤ c := inv_nonneg.mpr (mul_nonneg zero_le_two hs.le)
    change unitSqrtLossExpectation Q ≤ ENNReal.ofReal s
    calc
      unitSqrtLossExpectation Q ≤ ∫⁻ y, ENNReal.ofReal c *
          (edist unitTransportOrigin y + ENNReal.ofReal m) ∂Q := by
        unfold unitSqrtLossExpectation
        apply lintegral_mono
        intro y
        change ENNReal.ofReal (Real.sqrt y.val) ≤ ENNReal.ofReal c *
          (edist unitTransportOrigin y + ENNReal.ofReal m)
        rw [edist_dist, unitOriginDistance, ← ENNReal.ofReal_add y.property.1 hmPos.le,
          ← ENNReal.ofReal_mul hc]
        apply ENNReal.ofReal_le_ofReal
        change Real.sqrt y.val ≤ (2 * s)⁻¹ * (y.val + m)
        rw [← div_eq_inv_mul]
        apply (le_div_iff₀ (mul_pos two_pos hs)).2
        nlinarith [sq_nonneg (Real.sqrt y.val - s), Real.sq_sqrt y.property.1]
      _ = ENNReal.ofReal c * (unitOriginTransportCost Q + ENNReal.ofReal m) := by
        rw [lintegral_const_mul _ (by fun_prop), lintegral_add_right _ measurable_const,
          lintegral_const, measure_univ, mul_one, unitOriginTransportCost_eq]
      _ = ENNReal.ofReal s := by
        rw [hm, ← ENNReal.ofReal_add hmPos.le hmPos.le, ← ENNReal.ofReal_mul hc]
        congr 1
        change (2 * s)⁻¹ * (m + m) = s
        field_simp [hs.ne']
        nlinarith

/-- The exact worst expectation for a positive budget up to one, attained by moving the atom. -/
theorem unitSqrtLoss_worst_value {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    sSup {p | ∃ (Q : Measure UnitTransportSpace) (_ : IsProbabilityMeasure Q),
      unitOriginTransportCost Q ≤ ENNReal.ofReal r ∧ unitSqrtLossExpectation Q = p} =
      ENNReal.ofReal (Real.sqrt r) := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨Q, hQ, hCost, rfl⟩
    letI := hQ
    apply (unitSqrtLoss_jensen Q).trans
    apply ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt _)
    have hFinite : unitOriginTransportCost Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hCost
    simpa only [ENNReal.toReal_ofReal hr.le] using
      (ENNReal.toReal_le_toReal hFinite ENNReal.ofReal_ne_top).2 hCost
  · let y : UnitTransportSpace := ⟨r, hr.le, hr₁⟩
    apply le_sSup
    refine ⟨Measure.dirac y, inferInstance, ?_, ?_⟩
    · rw [unitOriginTransportCost_eq, lintegral_dirac, edist_dist, unitOriginDistance]
    · rw [unitSqrtLossExpectation, lintegral_dirac]

def unitSqrtLossRowValue (price : ℝ) : ℝ :=
  sSup (range fun y : UnitTransportSpace => Real.sqrt y.val - price * dist unitTransportOrigin y)

theorem unitSqrtLossRow_bddAbove {price : ℝ} (hp : 0 ≤ price) :
    BddAbove (range fun y : UnitTransportSpace => Real.sqrt y.val - price * dist unitTransportOrigin y) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨y, rfl⟩
  change Real.sqrt y.val - price * dist unitTransportOrigin y ≤ 1
  have hS : Real.sqrt y.val ≤ 1 := by simpa using Real.sqrt_le_sqrt y.property.2
  exact (sub_le_self _ (mul_nonneg hp dist_nonneg)).trans hS

theorem unitSqrtLossRow_eq {price : ℝ} (hp : 1 / 2 ≤ price) :
    unitSqrtLossRowValue price = 1 / (4 * price) := by
  have hp₀ : 0 < price := by linarith
  let s := 1 / (2 * price)
  have hs : 0 ≤ s := div_nonneg zero_le_one (mul_nonneg zero_le_two hp₀.le)
  have hs₁ : s ≤ 1 := (div_le_one (mul_pos two_pos hp₀)).2 (by linarith)
  have hsSq : s ^ 2 ≤ 1 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs₁)]
  let y : UnitTransportSpace := ⟨s ^ 2, sq_nonneg _, hsSq⟩
  have hUpper (t : UnitTransportSpace) : Real.sqrt t.val - price * dist unitTransportOrigin t ≤
      1 / (4 * price) := by
    rw [unitOriginDistance]
    have hIdentity : 1 / (4 * price) - (Real.sqrt t.val - price * t.val) =
        price * (Real.sqrt t.val - s) ^ 2 := by
      have hSq : price * t.val = price * (Real.sqrt t.val) ^ 2 :=
        congrArg (fun z => price * z) (Real.sq_sqrt t.property.1).symm
      rw [hSq]
      change _ = price * (Real.sqrt t.val - 1 / (2 * price)) ^ 2
      field_simp [hp₀.ne']
      ring
    linarith [mul_nonneg hp₀.le (sq_nonneg (Real.sqrt t.val - s))]
  have hAt : Real.sqrt y.val - price * dist unitTransportOrigin y = 1 / (4 * price) := by
    rw [unitOriginDistance]
    change Real.sqrt (s ^ 2) - price * s ^ 2 = _
    rw [Real.sqrt_sq hs]
    change 1 / (2 * price) - price * (1 / (2 * price)) ^ 2 = _
    field_simp [hp₀.ne']
    ring
  unfold unitSqrtLossRowValue
  exact (csSup_le (range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hUpper t)).antisymm
    (le_csSup (unitSqrtLossRow_bddAbove hp₀.le) ⟨y, hAt⟩)

theorem unitSqrtLossRow_pos {price : ℝ} (hp : 0 ≤ price) : 0 < unitSqrtLossRowValue price := by
  by_cases h : 1 / 2 ≤ price
  · rw [unitSqrtLossRow_eq h]
    exact one_div_pos.mpr (mul_pos (by norm_num) (by linarith))
  · have hEndpoint : 1 - price ∈ range
        (fun y : UnitTransportSpace => Real.sqrt y.val - price * dist unitTransportOrigin y) := by
      refine ⟨unitTransportEndpoint, ?_⟩
      change Real.sqrt unitTransportEndpoint.val - price * dist unitTransportOrigin unitTransportEndpoint = _
      rw [unitOriginDistance]
      simp [unitTransportEndpoint]
    exact (show 0 < 1 - price by linarith).trans_le (le_csSup (unitSqrtLossRow_bddAbove hp) hEndpoint)

theorem unitSqrtLossRow_tendsto_zero : Tendsto unitSqrtLossRowValue atTop (𝓝 0) := by
  have hInv : Tendsto (fun p : ℝ => (1 / 4 : ℝ) * p⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (1 / 4 : ℝ)
  apply hInv.congr'
  filter_upwards [eventually_ge_atTop (1 / 2 : ℝ)] with p hp
  rw [unitSqrtLossRow_eq hp]
  have hp' : p ≠ 0 := by linarith
  field_simp [hp']

theorem unitSqrtLoss_worst_zero :
    sSup {p | ∃ (Q : Measure UnitTransportSpace) (_ : IsProbabilityMeasure Q),
      unitOriginTransportCost Q ≤ 0 ∧ unitSqrtLossExpectation Q = p} = 0 := by
  apply le_antisymm ?_ (zero_le _)
  apply sSup_le
  rintro _ ⟨Q, hQ, hCost, rfl⟩
  letI := hQ
  have hLaw := (unitOriginTransportCost_zero_iff Q).1 (hCost.antisymm (zero_le _))
  rw [hLaw, unitSqrtLossExpectation, lintegral_dirac]
  norm_num [unitTransportOrigin]

/-- Math Workspace anchor: h-d8ef3b5196213b10

Exercise 28.3. The positive-budget optimum and the zero-budget price infimum. -/
theorem sqrt_loss_transport_price_nonattainment :
    (∀ r : ℝ, 0 < r → r ≤ 1 →
      sSup {p | ∃ (Q : Measure UnitTransportSpace) (_ : IsProbabilityMeasure Q),
        unitOriginTransportCost Q ≤ ENNReal.ofReal r ∧ unitSqrtLossExpectation Q = p} =
        ENNReal.ofReal (Real.sqrt r)) ∧
    sSup {p | ∃ (Q : Measure UnitTransportSpace) (_ : IsProbabilityMeasure Q),
      unitOriginTransportCost Q ≤ 0 ∧ unitSqrtLossExpectation Q = p} = 0 ∧
    (∀ price : ℝ, 1 / 2 ≤ price → unitSqrtLossRowValue price = 1 / (4 * price)) ∧
    IsGLB {v | ∃ price : ℝ, 0 ≤ price ∧ unitSqrtLossRowValue price = v} 0 ∧
    0 ∉ {v | ∃ price : ℝ, 0 ≤ price ∧ unitSqrtLossRowValue price = v} := by
  refine ⟨fun _ => unitSqrtLoss_worst_value, unitSqrtLoss_worst_zero,
    fun _ => unitSqrtLossRow_eq, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (unitSqrtLossRow_pos hp).le
    · intro b hb
      apply ge_of_tendsto unitSqrtLossRow_tendsto_zero
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with p hp
      exact hb ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, h⟩
    exact (unitSqrtLossRow_pos hp).ne' h

end

end MathLibrary.UncertaintyQuantification
