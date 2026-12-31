import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

abbrev UnitTransportSpace := Icc (0 : ℝ) 1

def unitTransportOrigin : UnitTransportSpace := ⟨0, le_rfl, zero_le_one⟩

/-- The feasible couplings with nominal law a unit atom at the left endpoint. -/
def UnitOriginPlans (Q : Measure UnitTransportSpace) :=
  {γ : Measure (UnitTransportSpace × UnitTransportSpace) //
    γ.map Prod.fst = Measure.dirac unitTransportOrigin ∧ γ.map Prod.snd = Q}

/-- The original first-power Wasserstein budget on the interval. -/
def unitOriginTransportCost (Q : Measure UnitTransportSpace) : ℝ≥0∞ :=
  ⨅ γ : UnitOriginPlans Q, ∫⁻ p, edist p.1 p.2 ∂γ.val

theorem unitOriginTransportCost_eq (Q : Measure UnitTransportSpace) [IsProbabilityMeasure Q] :
    unitOriginTransportCost Q = ∫⁻ y, edist unitTransportOrigin y ∂Q := by
  have hCost (γ : UnitOriginPlans Q) :
      (∫⁻ p, edist p.1 p.2 ∂γ.val) = ∫⁻ y, edist unitTransportOrigin y ∂Q := by
    have hFirst : ∀ᵐ p ∂γ.val, p.1 = unitTransportOrigin := by
      refine ae_of_ae_map (μ := γ.val) (p := fun y : UnitTransportSpace => y = unitTransportOrigin)
        measurable_fst.aemeasurable ?_
      rw [γ.property.1]
      exact (ae_dirac_iff (measurableSet_singleton unitTransportOrigin)).2 rfl
    calc
      (∫⁻ p, edist p.1 p.2 ∂γ.val) = ∫⁻ p, edist unitTransportOrigin p.2 ∂γ.val :=
        lintegral_congr_ae (hFirst.mono fun p hp => by
          change edist p.1 p.2 = edist unitTransportOrigin p.2
          rw [hp])
      _ = ∫⁻ y, edist unitTransportOrigin y ∂(γ.val.map Prod.snd) :=
        (lintegral_map (by fun_prop) measurable_snd).symm
      _ = _ := congrArg (fun μ => ∫⁻ y, edist unitTransportOrigin y ∂μ) γ.property.2
  let g (y : UnitTransportSpace) := (unitTransportOrigin, y)
  have hg : Measurable g := measurable_const.prodMk measurable_id
  have hFst : (Q.map g).map Prod.fst = Measure.dirac unitTransportOrigin := by
    rw [Measure.map_map measurable_fst hg]
    change Q.map (fun _ => unitTransportOrigin) = _
    rw [Measure.map_const, measure_univ, one_smul]
  have hSnd : (Q.map g).map Prod.snd = Q := by
    rw [Measure.map_map measurable_snd hg]
    change Q.map id = Q
    exact Measure.map_id
  let γ : UnitOriginPlans Q := ⟨Q.map g, hFst, hSnd⟩
  refine le_antisymm ?_ ?_
  · exact (iInf_le (fun γ : UnitOriginPlans Q => ∫⁻ p, edist p.1 p.2 ∂γ.val) γ).trans (hCost γ).le
  · exact le_iInf (fun δ => (hCost δ).ge)

/-- With a unit atom at the origin, a zero transport cost forces the same target law. -/
theorem unitOriginTransportCost_zero_iff (Q : Measure UnitTransportSpace) [IsProbabilityMeasure Q] :
    unitOriginTransportCost Q = 0 ↔ Q = Measure.dirac unitTransportOrigin := by
  rw [unitOriginTransportCost_eq Q]
  constructor
  · intro hCost
    have hAe := (lintegral_eq_zero_iff (by fun_prop : Measurable fun y => edist unitTransportOrigin y)).1 hCost
    have hEq : (id : UnitTransportSpace → UnitTransportSpace) =ᵐ[Q] fun _ => unitTransportOrigin := by
      filter_upwards [hAe] with y hy
      exact (edist_eq_zero.mp hy).symm
    calc
      Q = Q.map id := Measure.map_id.symm
      _ = Q.map (fun _ => unitTransportOrigin) := Measure.map_congr hEq
      _ = Measure.dirac unitTransportOrigin := by rw [Measure.map_const, measure_univ, one_smul]
  · rintro rfl
    rw [lintegral_dirac, edist_self]

/-- The set `(0,1]`, understood relative to the original state space `[0,1]`. -/
def unitTransportOpenEvent : Set UnitTransportSpace := {y | (0 : ℝ) < y.val}

def unitOpenEventWorstProbability (r : ℝ) : ℝ≥0∞ :=
  sSup {p | ∃ (Q : Measure UnitTransportSpace) (_ : IsProbabilityMeasure Q),
    unitOriginTransportCost Q ≤ ENNReal.ofReal r ∧ Q unitTransportOpenEvent = p}

theorem unitOpenEventWorst_le_one (r : ℝ) : unitOpenEventWorstProbability r ≤ 1 := by
  apply sSup_le
  rintro _ ⟨Q, hQ, _, rfl⟩
  letI := hQ
  exact prob_le_one

theorem unitOpenEventWorst_zero : unitOpenEventWorstProbability 0 = 0 := by
  apply le_antisymm ?_ (zero_le _)
  apply sSup_le
  rintro _ ⟨Q, hQ, hCost, rfl⟩
  letI := hQ
  rw [ENNReal.ofReal_zero] at hCost
  have hLaw := (unitOriginTransportCost_zero_iff Q).1 (hCost.antisymm (zero_le _))
  simp [hLaw, Measure.dirac_apply, unitTransportOpenEvent, unitTransportOrigin]

theorem unitOpenEventWorst_positive {r : ℝ} (hr : 0 < r) : unitOpenEventWorstProbability r = 1 := by
  have hm : 0 < min r 1 := lt_min hr zero_lt_one
  let y : UnitTransportSpace := ⟨min r 1, hm.le, min_le_right _ _⟩
  have hy : y ∈ unitTransportOpenEvent := hm
  have hEdist : edist unitTransportOrigin y = ENNReal.ofReal (min r 1) := by
    change edist (0 : ℝ) (min r 1) = ENNReal.ofReal (min r 1)
    rw [edist_dist, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hm.le]
  refine le_antisymm (unitOpenEventWorst_le_one _) (le_sSup ?_)
  refine ⟨Measure.dirac y, inferInstance, ?_, Measure.dirac_apply_of_mem hy⟩
  rw [unitOriginTransportCost_eq, lintegral_dirac, hEdist]
  exact ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- Math Workspace anchor: h-0dd1f26a5073114b

Exercise 29.5. The open-event worst probability has value zero and right limit one. -/
theorem open_event_zero_budget_jump :
    unitOpenEventWorstProbability 0 = 0 ∧
    (∀ r > 0, unitOpenEventWorstProbability r = 1) ∧
    Tendsto (fun r => (unitOpenEventWorstProbability r).toReal) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  refine ⟨unitOpenEventWorst_zero, fun _ hr => unitOpenEventWorst_positive hr, ?_⟩
  have hConst : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
  apply hConst.congr'
  filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Ioi 0)] with r hr
  rw [unitOpenEventWorst_positive (mem_Ioi.mp hr), ENNReal.toReal_one]

end

end MathLibrary.UncertaintyQuantification
