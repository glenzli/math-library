import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

abbrev MidpointTransportSpace := Icc (0 : ℝ) 2

def midpointLeft : MidpointTransportSpace := ⟨0, by norm_num, by norm_num⟩
def midpointCenter : MidpointTransportSpace := ⟨1, by norm_num, by norm_num⟩
def midpointRight : MidpointTransportSpace := ⟨2, by norm_num, by norm_num⟩

def midpointNominalLaw : Measure MidpointTransportSpace :=
  ENNReal.ofReal (1 / 3) • Measure.dirac midpointLeft + ENNReal.ofReal (2 / 3) • Measure.dirac midpointRight

theorem midpointNominalLaw_probability : IsProbabilityMeasure midpointNominalLaw := by
  constructor
  simp only [midpointNominalLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  norm_num

def MidpointPlans (Q : Measure MidpointTransportSpace) :=
  {γ : Measure (MidpointTransportSpace × MidpointTransportSpace) //
    γ.map Prod.fst = midpointNominalLaw ∧ γ.map Prod.snd = Q}

def midpointWasserstein (Q : Measure MidpointTransportSpace) : ℝ≥0∞ :=
  ⨅ γ : MidpointPlans Q, ∫⁻ z, edist z.1 z.2 ∂γ.val

theorem midpoint_left_distance : edist midpointLeft midpointCenter = 1 := by
  change edist (0 : ℝ) 1 = 1
  norm_num [edist_dist, Real.dist_eq]

theorem midpoint_right_distance : edist midpointRight midpointCenter = 1 := by
  change edist (2 : ℝ) 1 = 1
  norm_num [edist_dist, Real.dist_eq]

theorem midpoint_source_supported : ∀ᵐ x ∂midpointNominalLaw, x = midpointLeft ∨ x = midpointRight := by
  letI := midpointNominalLaw_probability
  have hSet : MeasurableSet ({midpointLeft, midpointRight} : Set MidpointTransportSpace) :=
    (measurableSet_singleton midpointRight).insert midpointLeft
  change {x | x = midpointLeft ∨ x = midpointRight} ∈ ae midpointNominalLaw
  rw [show {x | x = midpointLeft ∨ x = midpointRight} = {midpointLeft, midpointRight} by ext x; simp]
  apply (mem_ae_iff_prob_eq_one hSet).2
  simp only [midpointNominalLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [Measure.dirac_apply_of_mem (by simp), Measure.dirac_apply_of_mem (by simp), mul_one, mul_one,
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (0 : ℝ) ≤ 2 / 3)]
  norm_num

theorem midpoint_event_le_transport_cost (Q : Measure MidpointTransportSpace) :
    Q {midpointCenter} ≤ midpointWasserstein Q := by
  apply le_iInf
  intro γ
  let E : Set (MidpointTransportSpace × MidpointTransportSpace) := Prod.snd ⁻¹' {midpointCenter}
  have hE : MeasurableSet E := measurable_snd (measurableSet_singleton _)
  have hSource : ∀ᵐ z ∂γ.val, z.1 = midpointLeft ∨ z.1 = midpointRight := by
    refine ae_of_ae_map (μ := γ.val) (p := fun x : MidpointTransportSpace =>
      x = midpointLeft ∨ x = midpointRight) measurable_fst.aemeasurable ?_
    rw [γ.property.1]
    exact midpoint_source_supported
  calc
    Q {midpointCenter} = (γ.val.map Prod.snd) {midpointCenter} :=
      congrArg (fun ν : Measure MidpointTransportSpace => ν {midpointCenter}) γ.property.2.symm
    _ = γ.val E := Measure.map_apply measurable_snd (measurableSet_singleton _)
    _ = ∫⁻ z, E.indicator 1 z ∂γ.val := (lintegral_indicator_one hE).symm
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hSource] with z hz
      by_cases hzE : z ∈ E
      · have hz₂ : z.2 = midpointCenter := hzE
        rw [indicator_of_mem hzE]
        change (1 : ℝ≥0∞) ≤ edist z.1 z.2
        rw [hz₂]
        rcases hz with hLeft | hRight
        · rw [hLeft, midpoint_left_distance]
        · rw [hRight, midpoint_right_distance]
      · rw [indicator_of_notMem hzE]
        exact zero_le _

/-- Transport mass `a` from zero to one, and the remaining half-budget from two. -/
def midpointCandidatePlan (a : ℝ) : Measure (MidpointTransportSpace × MidpointTransportSpace) :=
  (ENNReal.ofReal a • Measure.dirac (midpointLeft, midpointCenter) +
    ENNReal.ofReal (1 / 3 - a) • Measure.dirac (midpointLeft, midpointLeft)) +
  (ENNReal.ofReal (1 / 2 - a) • Measure.dirac (midpointRight, midpointCenter) +
    ENNReal.ofReal (1 / 6 + a) • Measure.dirac (midpointRight, midpointRight))

def midpointCandidateTarget (a : ℝ) : Measure MidpointTransportSpace :=
  (midpointCandidatePlan a).map Prod.snd

theorem midpointCandidate_fst {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1 / 3) :
    (midpointCandidatePlan a).map Prod.fst = midpointNominalLaw := by
  have hR : 0 ≤ 1 / 2 - a := by linarith
  have hR' : 0 ≤ 1 / 6 + a := by linarith
  simp only [midpointCandidatePlan, midpointNominalLaw, Measure.map_add _ _ measurable_fst,
    Measure.map_smul, Measure.map_dirac]
  rw [← add_smul, ← add_smul, ← ENNReal.ofReal_add ha (sub_nonneg.mpr ha₁), ← ENNReal.ofReal_add hR hR',
    show a + (1 / 3 - a) = 1 / 3 by ring, show (1 / 2 - a) + (1 / 6 + a) = 2 / 3 by ring]

theorem midpointCandidate_probability {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1 / 3) :
    IsProbabilityMeasure (midpointCandidateTarget a) := by
  haveI : IsProbabilityMeasure ((midpointCandidatePlan a).map Prod.fst) :=
    (midpointCandidate_fst ha ha₁).symm ▸ midpointNominalLaw_probability
  haveI : IsProbabilityMeasure (midpointCandidatePlan a) := Measure.isProbabilityMeasure_of_map Prod.fst
  exact Measure.isProbabilityMeasure_map measurable_snd.aemeasurable

theorem midpointCandidate_cost {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1 / 3) :
    (∫⁻ z, edist z.1 z.2 ∂midpointCandidatePlan a) = ENNReal.ofReal (1 / 2) := by
  simp only [midpointCandidatePlan, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
    midpoint_left_distance, midpoint_right_distance, edist_self, smul_eq_mul, mul_zero, mul_one, add_zero]
  rw [← ENNReal.ofReal_add ha (by linarith : 0 ≤ 1 / 2 - a), show a + (1 / 2 - a) = 1 / 2 by ring]

theorem midpointCandidate_center_mass {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1 / 3) :
    midpointCandidateTarget a {midpointCenter} = ENNReal.ofReal (1 / 2) := by
  have hL : midpointLeft ≠ midpointCenter := by
    intro h
    have := congrArg Subtype.val h
    norm_num [midpointLeft, midpointCenter] at this
  have hR : midpointRight ≠ midpointCenter := by
    intro h
    have := congrArg Subtype.val h
    norm_num [midpointRight, midpointCenter] at this
  simp [midpointCandidateTarget, midpointCandidatePlan, Measure.map_add _ _ measurable_snd,
    Measure.add_apply, Measure.smul_apply, smul_eq_mul, hL, hR]
  have hSum : ENNReal.ofReal a + ENNReal.ofReal (1 / 2 - a) = ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_add ha (by linarith : 0 ≤ 1 / 2 - a), show a + (1 / 2 - a) = 1 / 2 by ring]
  simpa using hSum

theorem midpointCandidate_left_mass (a : ℝ) :
    midpointCandidateTarget a {midpointLeft} = ENNReal.ofReal (1 / 3 - a) := by
  have hC : midpointCenter ≠ midpointLeft := by
    intro h
    have := congrArg Subtype.val h
    norm_num [midpointLeft, midpointCenter] at this
  have hR : midpointRight ≠ midpointLeft := by
    intro h
    have := congrArg Subtype.val h
    norm_num [midpointLeft, midpointRight] at this
  simp [midpointCandidateTarget, midpointCandidatePlan, Measure.map_add _ _ measurable_snd,
    Measure.add_apply, Measure.smul_apply, hC, hR, smul_eq_mul]

theorem midpointCandidate_wasserstein {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1 / 3) :
    midpointWasserstein (midpointCandidateTarget a) = ENNReal.ofReal (1 / 2) := by
  let γ : MidpointPlans (midpointCandidateTarget a) := ⟨midpointCandidatePlan a, midpointCandidate_fst ha ha₁, rfl⟩
  apply le_antisymm
  · exact (iInf_le (fun δ : MidpointPlans (midpointCandidateTarget a) => ∫⁻ z, edist z.1 z.2 ∂δ.val) γ).trans
      (midpointCandidate_cost ha ha₁).le
  · rw [← midpointCandidate_center_mass ha ha₁]
    exact midpoint_event_le_transport_cost _

/-- Math Workspace anchor: h-cee80ae20df31d8c

Exercise 29.2. The two distinct couplings from the solution both reach the sharp bound. -/
theorem midpoint_distinct_optimal_transport_plans :
    midpointCandidatePlan (1 / 3) ≠ midpointCandidatePlan 0 ∧
    (∀ a : ℝ, 0 ≤ a → a ≤ 1 / 3 →
      (midpointCandidatePlan a).map Prod.fst = midpointNominalLaw ∧
      (∫⁻ z, edist z.1 z.2 ∂midpointCandidatePlan a) = ENNReal.ofReal (1 / 2) ∧
      midpointWasserstein (midpointCandidateTarget a) = ENNReal.ofReal (1 / 2) ∧
      midpointCandidateTarget a {midpointCenter} = ENNReal.ofReal (1 / 2)) ∧
    sSup {p | ∃ (Q : Measure MidpointTransportSpace) (_ : IsProbabilityMeasure Q),
      midpointWasserstein Q ≤ ENNReal.ofReal (1 / 2) ∧ Q {midpointCenter} = p} = ENNReal.ofReal (1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hEq
    have hTarget : midpointCandidateTarget (1 / 3) = midpointCandidateTarget 0 := by
      unfold midpointCandidateTarget
      rw [hEq]
    have hProb := congrArg (fun Q : Measure MidpointTransportSpace => Q {midpointLeft}) hTarget
    simp only [midpointCandidate_left_mass, sub_self, sub_zero, ENNReal.ofReal_zero] at hProb
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 3)).ne' hProb.symm
  · intro a ha ha₁
    exact ⟨midpointCandidate_fst ha ha₁, midpointCandidate_cost ha ha₁,
      midpointCandidate_wasserstein ha ha₁, midpointCandidate_center_mass ha ha₁⟩
  · apply le_antisymm
    · apply sSup_le
      rintro _ ⟨Q, _, hCost, rfl⟩
      exact (midpoint_event_le_transport_cost Q).trans hCost
    · have h : (0 : ℝ) ≤ 1 / 3 := by norm_num
      exact le_sSup ⟨midpointCandidateTarget 0, midpointCandidate_probability le_rfl h,
        (midpointCandidate_wasserstein le_rfl h).le, midpointCandidate_center_mass le_rfl h⟩

end

end MathLibrary.UncertaintyQuantification
