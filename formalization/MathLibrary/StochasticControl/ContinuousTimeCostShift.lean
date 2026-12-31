import MathLibrary.StochasticControl.ContinuousTimeClockDiscount

/-! A deterministic shift of discounted cost rates, including the original policy comparison. -/

open MeasureTheory Set

namespace MathLibrary.StochasticControl.ContinuousTime

noncomputable section

/-- Math Workspace anchor: h-11c49ca5e498c017

The actual continuous-time discounted running cost integral along a path. -/
def discountedFlowCost (ρ : ℝ) (flow : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ in Ici 0, Real.exp (-(ρ * t)) * flow t

/-- Math Workspace anchor: h-11c49ca5e498c017

The discounted running cost integral is averaged over the actual path law. -/
def expectedDiscountedFlowCost {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω) (ρ : ℝ)
    (flow : Ω → ℝ → ℝ) : ℝ :=
  ∫ ω, discountedFlowCost ρ (flow ω) ∂law

/-- Math Workspace anchor: h-baf1c87346692506

The deterministic discounted integral of the common cost shift is exactly k divided by the discount rate. -/
theorem discountedFlowCost_const {ρ : ℝ} (hρ : 0 < ρ) (k : ℝ) :
    discountedFlowCost ρ (fun _ => k) = k / ρ := by
  have hh : 0 < ρ / 2 := half_pos hρ
  have hs : ρ / 2 + ρ / 2 = ρ := by ring
  simpa only [hs, neg_mul, mul_comm k, discountedFlowCost] using expClock_running_cost_survival_integral hh hh k

private theorem integrableOn_discounted_constant {ρ : ℝ} (hρ : 0 < ρ) (k : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(ρ * t)) * k) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simpa only [neg_mul] using (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hρ) 0).mul_const k

/-- Math Workspace anchor: h-11c49ca5e498c017

Bounded running costs give the stated pathwise integral bound. -/
theorem discountedFlowCost_bound {ρ C : ℝ} (hρ : 0 < ρ) (flow : ℝ → ℝ)
    (hC : ∀ t ∈ Ici (0 : ℝ), |flow t| ≤ C) : |discountedFlowCost ρ flow| ≤ C / ρ := by
  have hdom : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ici 0),
      ‖Real.exp (-(ρ * t)) * flow t‖ ≤ Real.exp (-(ρ * t)) * C := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ici] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hC t ht) (Real.exp_pos _).le
  have h := norm_integral_le_of_norm_le (integrableOn_discounted_constant hρ C) hdom
  rw [← Real.norm_eq_abs]
  exact h.trans_eq (discountedFlowCost_const hρ C)

/-- Math Workspace anchor: h-11c49ca5e498c017

The probability-law expectation preserves the same absolute bound. -/
theorem expectedDiscountedFlowCost_bound {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω)
    [IsProbabilityMeasure law] {ρ C : ℝ} (hρ : 0 < ρ) (flow : Ω → ℝ → ℝ)
    (hC : ∀ᵐ ω ∂law, ∀ t ∈ Ici (0 : ℝ), |flow ω t| ≤ C) :
    |expectedDiscountedFlowCost law ρ flow| ≤ C / ρ := by
  have hdom : ∀ᵐ ω ∂law, ‖discountedFlowCost ρ (flow ω)‖ ≤ C / ρ :=
    hC.mono fun ω hw => (Real.norm_eq_abs _).symm ▸ discountedFlowCost_bound hρ (flow ω) hw
  have h := norm_integral_le_of_norm_le (integrable_const (C / ρ)) hdom
  simpa only [expectedDiscountedFlowCost, Real.norm_eq_abs, integral_const, probReal_univ, one_smul] using h

/-- Math Workspace anchor: h-11c49ca5e498c017

The policy-cost infimum has absolute value at most the rate bound divided by the discount. -/
theorem discounted_policy_value_bound {Ω P : Type*} [MeasurableSpace Ω] [Nonempty P]
    (law : P → Measure Ω) (hlaw : ∀ p, IsProbabilityMeasure (law p)) {ρ C : ℝ} (hρ : 0 < ρ)
    (flow : P → Ω → ℝ → ℝ)
    (hC : ∀ p, ∀ᵐ ω ∂law p, ∀ t ∈ Ici (0 : ℝ), |flow p ω t| ≤ C) :
    |sInf (range (fun p => expectedDiscountedFlowCost (law p) ρ (flow p)))| ≤ C / ρ := by
  let J (p : P) := expectedDiscountedFlowCost (law p) ρ (flow p)
  have hJ (p : P) : -(C / ρ) ≤ J p ∧ J p ≤ C / ρ := by
    letI := hlaw p
    exact abs_le.mp (expectedDiscountedFlowCost_bound (law p) hρ (flow p) (hC p))
  have hb : -(C / ρ) ∈ lowerBounds (range J) := by
    rintro _ ⟨p, rfl⟩
    exact (hJ p).1
  have hbelow : BddBelow (range J) := ⟨_, hb⟩
  let p := Classical.arbitrary P
  exact abs_le.mpr ⟨le_csInf (range_nonempty J) hb,
    (csInf_le hbelow (mem_range_self p)).trans (hJ p).2⟩

/-- Math Workspace anchor: h-baf1c87346692506

Every original path incurs that same additive discounted cost. -/
theorem discountedFlowCost_add_constant {ρ : ℝ} (hρ : 0 < ρ) (flow : ℝ → ℝ)
    (hf : IntegrableOn (fun t : ℝ => Real.exp (-(ρ * t)) * flow t) (Ici 0)) (k : ℝ) :
    discountedFlowCost ρ (fun t => flow t + k) = discountedFlowCost ρ flow + k / ρ := by
  simp only [discountedFlowCost, mul_add]
  rw [integral_add hf (integrableOn_discounted_constant hρ k)]
  congr 1
  exact discountedFlowCost_const hρ k

/-- Math Workspace anchor: h-baf1c87346692506

Every actual policy path law gives the same cost shift in expectation. -/
theorem expectedDiscountedFlowCost_add_constant {Ω : Type*} [MeasurableSpace Ω]
    (law : Measure Ω) [IsProbabilityMeasure law] {ρ : ℝ} (hρ : 0 < ρ) (flow : Ω → ℝ → ℝ)
    (hpath : ∀ᵐ ω ∂law, IntegrableOn (fun t : ℝ => Real.exp (-(ρ * t)) * flow ω t) (Ici 0))
    (hmean : Integrable (fun ω => discountedFlowCost ρ (flow ω)) law) (k : ℝ) :
    expectedDiscountedFlowCost law ρ (fun ω t => flow ω t + k) =
      expectedDiscountedFlowCost law ρ flow + k / ρ := by
  unfold expectedDiscountedFlowCost
  calc
    _ = ∫ ω, discountedFlowCost ρ (flow ω) + k / ρ ∂law :=
      integral_congr_ae (hpath.mono fun ω hw => discountedFlowCost_add_constant hρ (flow ω) hw k)
    _ = _ := by rw [integral_add hmean (integrable_const _), integral_const, probReal_univ, one_smul]

private theorem shifted_infimum {P : Type*} [Nonempty P] (C : P → ℝ) (t : ℝ)
    (hC : BddBelow (range C)) :
    sInf (range (fun p => C p + t)) = sInf (range C) + t := by
  have hg := isGLB_csInf (Set.range_nonempty C) hC
  have hs : IsGLB (range (fun p => C p + t)) (sInf (range C) + t) := by
    constructor
    · rintro _ ⟨p, rfl⟩
      exact add_le_add_left (hg.1 (Set.mem_range_self p)) t
    · intro b hb
      have hb' : b - t ∈ lowerBounds (range C) := by
        rintro _ ⟨p, rfl⟩
        have hp := hb (Set.mem_range_self (f := fun p => C p + t) p)
        linarith only [hp]
      have hb'' := hg.2 hb'
      linarith only [hb'']
  exact hs.csInf_eq (Set.range_nonempty _)

/-- Math Workspace anchor: h-baf1c87346692506

The policy-value infimum shifts exactly by the common cost and the minimizing set is preserved. -/
theorem discounted_cost_shift_policy_optima {Ω P : Type*} [MeasurableSpace Ω] [Nonempty P]
    (law : P → Measure Ω) (hlaw : ∀ p, IsProbabilityMeasure (law p)) {ρ : ℝ} (hρ : 0 < ρ)
    (flow : P → Ω → ℝ → ℝ)
    (hpath : ∀ p, ∀ᵐ ω ∂law p, IntegrableOn (fun t : ℝ => Real.exp (-(ρ * t)) * flow p ω t) (Ici 0))
    (hmean : ∀ p, Integrable (fun ω => discountedFlowCost ρ (flow p ω)) (law p))
    (hBdd : BddBelow (range (fun p => expectedDiscountedFlowCost (law p) ρ (flow p)))) (k : ℝ) :
    let C := fun p => expectedDiscountedFlowCost (law p) ρ (flow p)
    let D := fun p => expectedDiscountedFlowCost (law p) ρ (fun ω t => flow p ω t + k)
    (∀ p, D p = C p + k / ρ) ∧ sInf (range D) = sInf (range C) + k / ρ ∧
      ∀ p, (∀ q, D p ≤ D q) ↔ ∀ q, C p ≤ C q := by
  dsimp only
  have hshift (p : P) : expectedDiscountedFlowCost (law p) ρ (fun ω t => flow p ω t + k) =
      expectedDiscountedFlowCost (law p) ρ (flow p) + k / ρ := by
    letI := hlaw p
    exact expectedDiscountedFlowCost_add_constant (law p) hρ (flow p) (hpath p) (hmean p) k
  refine ⟨hshift, ?_, fun p => ?_⟩
  · simp only [hshift]
    exact shifted_infimum _ _ hBdd
  · simp only [hshift]
    constructor <;> intro hp q <;> linarith only [hp q]

end

end MathLibrary.StochasticControl.ContinuousTime
