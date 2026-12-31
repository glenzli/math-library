import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Real.Sign
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Total variation for shifted intervals, moving atoms and an explicit coupling -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace MathLibrary.MeasureIntegration

/-- The event definition of total variation distance for probability measures. -/
def event_tv_distance {α : Type*} [MeasurableSpace α] (P Q : Measure α) : ℝ :=
  sSup {r | ∃ A, MeasurableSet A ∧ r = |P.real A - Q.real A|}

private theorem event_tv_eq_of_attained {α : Type*} [MeasurableSpace α]
    {P Q : Measure α} {r : ℝ}
    (upper : ∀ A, MeasurableSet A → |P.real A - Q.real A| ≤ r)
    (attained : ∃ A, MeasurableSet A ∧ |P.real A - Q.real A| = r) :
    event_tv_distance P Q = r := by
  obtain ⟨A, hA, hAr⟩ := attained
  have hr : r ∈ {u | ∃ B, MeasurableSet B ∧ u = |P.real B - Q.real B|} :=
    ⟨A, hA, hAr.symm⟩
  refine le_antisymm (csSup_le ⟨r, hr⟩ ?_) (le_csSup ⟨r, ?_⟩ hr)
  all_goals
    rintro _ ⟨B, hB, rfl⟩
    exact upper B hB

private theorem abs_probability_difference_le_one {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A : Set α) :
    |P.real A - Q.real A| ≤ 1 := by
  have hP : P.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have hQ : Q.real A ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := P) (s := A)],
    by linarith [measureReal_nonneg (μ := Q) (s := A)]⟩

/-- Normalized Lebesgue measure on the closed interval with endpoints a and b. -/
def interval_uniform (a b : ℝ) : Measure ℝ :=
  volume[|Icc a b]

private theorem interval_uniform_is_probability {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (interval_uniform a b) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  · rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top

/-- The uniform law on a closed interval of length one starting at a. -/
def unit_interval_uniform (a : ℝ) : Measure ℝ :=
  interval_uniform a (a + 1)

private theorem unit_interval_uniform_eq_restrict (a : ℝ) :
    unit_interval_uniform a = volume.restrict (Icc a (a + 1)) := by
  have h : a + 1 - a = (1 : ℝ) := by ring
  simp [unit_interval_uniform, interval_uniform, ProbabilityTheory.cond, Real.volume_Icc, h]

private theorem greatest_common_restriction {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    IsGreatest {ν : Measure α | ν ≤ μ.restrict s ∧ ν ≤ μ.restrict t} (μ.restrict (s ∩ t)) := by
  refine ⟨⟨Measure.restrict_mono_set μ inter_subset_left,
    Measure.restrict_mono_set μ inter_subset_right⟩, ?_⟩
  intro ν hν
  have hνs : ν sᶜ = 0 := by
    apply le_antisymm ?_ bot_le
    simpa [Measure.restrict_apply hs.compl] using (Measure.le_iff'.mp hν.1) sᶜ
  have hνt : ν tᶜ = 0 := by
    apply le_antisymm ?_ bot_le
    simpa [Measure.restrict_apply ht.compl] using (Measure.le_iff'.mp hν.2) tᶜ
  have hνst : ν (s ∩ t)ᶜ = 0 := by
    rw [compl_inter]
    exact measure_union_null hνs hνt
  calc
    ν = ν.restrict (s ∩ t) := (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hνst)).symm
    _ ≤ μ.restrict (s ∩ t) :=
      Measure.restrict_mono_measure (hν.1.trans Measure.restrict_le_self) _

private theorem restricted_event_gap {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s t A : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hsfin : μ s ≠ ∞) (htfin : μ t ≠ ∞) (hA : MeasurableSet A) :
    (μ.restrict s).real A - (μ.restrict t).real A =
      μ.real (A ∩ (s \ t)) - μ.real (A ∩ (t \ s)) := by
  rw [measureReal_restrict_apply hA, measureReal_restrict_apply hA]
  have hps := measureReal_inter_add_diff (μ := μ) (s := A ∩ s) ht
    (measure_ne_top_of_subset inter_subset_right hsfin)
  have hqt := measureReal_inter_add_diff (μ := μ) (s := A ∩ t) hs
    (measure_ne_top_of_subset inter_subset_right htfin)
  rw [inter_right_comm A t s] at hqt
  rw [inter_diff_assoc] at hps hqt
  linarith

private theorem tv_restricted_to_unit_mass_sets {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμs : μ s = 1) (hμt : μ t = 1) :
    event_tv_distance (μ.restrict s) (μ.restrict t) = 1 - μ.real (s ∩ t) := by
  have hsfin : μ s ≠ ∞ := by simp [hμs]
  have htfin : μ t ≠ ∞ := by simp [hμt]
  let d := 1 - μ.real (s ∩ t)
  have hsleft : μ.real (s \ t) = d := by
    have h := measureReal_inter_add_diff (μ := μ) (s := s) ht hsfin
    rw [show μ.real s = 1 by simp [Measure.real, hμs]] at h
    linarith only [h]
  have htleft : μ.real (t \ s) = d := by
    have h := measureReal_inter_add_diff (μ := μ) (s := t) hs htfin
    rw [inter_comm t s, show μ.real t = 1 by simp [Measure.real, hμt]] at h
    linarith only [h]
  have hd : 0 ≤ d := hsleft ▸ measureReal_nonneg
  refine event_tv_eq_of_attained ?_ ⟨s \ t, hs.diff ht, ?_⟩
  · intro A hA
    rw [restricted_event_gap μ hs ht hsfin htfin hA]
    have h₁ := (measureReal_mono (μ := μ) (s₁ := A ∩ (s \ t)) inter_subset_right
      (measure_ne_top_of_subset diff_subset hsfin)).trans_eq hsleft
    have h₂ := (measureReal_mono (μ := μ) (s₁ := A ∩ (t \ s)) inter_subset_right
      (measure_ne_top_of_subset diff_subset htfin)).trans_eq htleft
    exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ := μ) (s := A ∩ (s \ t))],
      by linarith [measureReal_nonneg (μ := μ) (s := A ∩ (t \ s))]⟩
  · rw [restricted_event_gap μ hs ht hsfin htfin (hs.diff ht), inter_self]
    have hdis : Disjoint (s \ t) (t \ s) :=
      disjoint_left.mpr fun _ hx hy => hx.2 hy.1
    rw [hdis.inter_eq, measureReal_empty, sub_zero, hsleft, abs_of_nonneg hd]

private theorem volume_unit_interval_overlap (a : ℝ) :
    volume.real (Icc (0 : ℝ) 1 ∩ Icc a (a + 1)) = max (1 - |a|) 0 := by
  rw [Icc_inter_Icc, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal']
  change max (min 1 (a + 1) - max 0 a) 0 = max (1 - |a|) 0
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha, max_eq_right ha, min_eq_left (by linarith)]
  · rw [abs_of_nonpos ha, max_eq_left ha, min_eq_right (by linarith)]
    ring_nf

/-- Math Workspace anchor: h-2535d0d9cbb5dd22
The shifted uniform laws have indicator densities. Their largest common measure is
Lebesgue measure restricted to the overlap, whose mass is the positive part of one minus
the magnitude of the shift. -/
theorem translated_uniform_common_part (t : ℝ) :
    (∀ a : ℝ, unit_interval_uniform a =
      volume.withDensity ((Icc a (a + 1)).indicator (1 : ℝ → ℝ≥0∞))) ∧
    IsGreatest
      {ν : Measure ℝ | ν ≤ unit_interval_uniform 0 ∧ ν ≤ unit_interval_uniform t}
      (volume.restrict (Icc 0 1 ∩ Icc t (t + 1))) ∧
    volume.real (Icc 0 1 ∩ Icc t (t + 1)) = max (1 - |t|) 0 := by
  refine ⟨fun a => ?_, ?_, volume_unit_interval_overlap t⟩
  · rw [unit_interval_uniform_eq_restrict, withDensity_indicator_one measurableSet_Icc]
  · rw [unit_interval_uniform_eq_restrict, unit_interval_uniform_eq_restrict, zero_add]
    exact greatest_common_restriction volume measurableSet_Icc measurableSet_Icc

/-- Math Workspace anchor: h-2535d0d9cbb5dd22
The normalized total variation of two shifted unit uniforms is the shift magnitude
truncated at one. At and beyond that threshold a measurable event separates the laws. -/
theorem translated_uniform_total_variation (t : ℝ) :
    event_tv_distance (unit_interval_uniform 0) (unit_interval_uniform t) = min 1 |t| ∧
    (1 ≤ |t| → ∃ A, MeasurableSet A ∧ unit_interval_uniform 0 A = 1 ∧
      unit_interval_uniform t A = 0) := by
  rw [unit_interval_uniform_eq_restrict, unit_interval_uniform_eq_restrict, zero_add]
  let s : Set ℝ := Icc 0 1
  let q : Set ℝ := Icc t (t + 1)
  have hs : MeasurableSet s := measurableSet_Icc
  have hq : MeasurableSet q := measurableSet_Icc
  have hvS : volume s = 1 := by simp [s, Real.volume_Icc]
  have hvQ : volume q = 1 := by
    have h : t + 1 - t = (1 : ℝ) := by ring
    simp [q, Real.volume_Icc, h]
  have hoverlap : volume.real (s ∩ q) = max (1 - |t|) 0 := volume_unit_interval_overlap t
  constructor
  · rw [tv_restricted_to_unit_mass_sets volume hs hq hvS hvQ, hoverlap]
    rcases le_total |t| 1 with ht | ht
    · rw [max_eq_left (sub_nonneg.mpr ht), min_eq_right ht]
      ring
    · rw [max_eq_right (sub_nonpos.mpr ht), sub_zero, min_eq_left ht]
  · intro ht
    have hfin : volume (s ∩ q) ≠ ∞ :=
      measure_ne_top_of_subset inter_subset_left (by simp [hvS])
    have hzero : volume (s ∩ q) = 0 := by
      have hz : (volume (s ∩ q)).toReal = 0 := by
        change volume.real (s ∩ q) = 0
        rw [hoverlap, max_eq_right (sub_nonpos.mpr ht)]
      simpa only [ENNReal.ofReal_toReal hfin, ENNReal.ofReal_zero] using congrArg ENNReal.ofReal hz
    refine ⟨s \ q, hs.diff hq, ?_, ?_⟩
    · rw [Measure.restrict_eq_self volume diff_subset,
        measure_diff_null' (s₁ := s) (s₂ := q) hzero, hvS]
    · have hEmpty : (s \ q) ∩ q = ∅ := (disjoint_left.mpr fun _ hx hy => hx.2 hy).inter_eq
      rw [Measure.restrict_apply (hs.diff hq), hEmpty, measure_empty]

private theorem tendsto_reciprocal_nat :
    Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_one_div_atTop_nhds_zero_nat

/-- Math Workspace anchor: h-9f57d86ce4067aa4
The reciprocal Dirac sequence converges weakly to the point mass at zero. Each
bounded continuous test integral is exactly the test function at the atom. -/
theorem reciprocal_dirac_weak_convergence :
    Tendsto (fun n : ℕ => diracProba (1 / (n : ℝ))) atTop (𝓝 (diracProba (0 : ℝ))) ∧
    (∀ (g : BoundedContinuousFunction ℝ ℝ) (a : ℝ), (∫ x, g x ∂(Measure.dirac a)) = g a) := by
  refine ⟨continuous_diracProba.continuousAt.tendsto.comp tendsto_reciprocal_nat, ?_⟩
  intro g a
  exact integral_dirac (fun x => g x) a

/-- Math Workspace anchor: h-9f57d86ce4067aa4
For each positive index, the event consisting of zero separates the laws.
Its bounded measurable indicator is discontinuous at zero. -/
theorem reciprocal_dirac_total_variation :
    (∀ n : ℕ, 0 < n →
      Measure.dirac (1 / (n : ℝ)) ({0} : Set ℝ) = 0 ∧
      Measure.dirac (0 : ℝ) ({0} : Set ℝ) = 1 ∧
      event_tv_distance (Measure.dirac (1 / (n : ℝ))) (Measure.dirac 0) = 1) ∧
    Measurable (({0} : Set ℝ).indicator (1 : ℝ → ℝ)) ∧
    (∀ x, |({0} : Set ℝ).indicator (1 : ℝ → ℝ) x| ≤ 1) ∧
    ¬ ContinuousAt (({0} : Set ℝ).indicator (1 : ℝ → ℝ)) 0 := by
  classical
  have hrecip {n : ℕ} (hn : 0 < n) : 1 / (n : ℝ) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  have htest {n : ℕ} (hn : 0 < n) :
      ({0} : Set ℝ).indicator (1 : ℝ → ℝ) (1 / (n : ℝ)) = 0 := by
    exact indicator_of_notMem (fun hx => hrecip hn (mem_singleton_iff.mp hx)) _
  refine ⟨?_, measurable_const.indicator (measurableSet_singleton 0), ?_, ?_⟩
  · intro n hn
    have hatom : Measure.dirac (1 / (n : ℝ)) ({0} : Set ℝ) = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton 0)]
      exact indicator_of_notMem (fun hx => hrecip hn (mem_singleton_iff.mp hx)) _
    have hzero : Measure.dirac (0 : ℝ) ({0} : Set ℝ) = 1 :=
      Measure.dirac_apply_of_mem (mem_singleton 0)
    refine ⟨hatom, hzero, event_tv_eq_of_attained (fun A _ =>
      abs_probability_difference_le_one (Measure.dirac (1 / (n : ℝ))) (Measure.dirac 0) A)
      ⟨{0}, measurableSet_singleton 0, ?_⟩⟩
    simp only [Measure.real, hatom, hzero, ENNReal.toReal_zero, ENNReal.toReal_one,
      zero_sub, abs_neg, abs_one]
  · intro x
    by_cases hx : x = 0 <;> simp [hx]
  · intro hc
    have ht : Tendsto (fun n : ℕ => ({0} : Set ℝ).indicator (1 : ℝ → ℝ) (1 / (n : ℝ)))
        atTop (𝓝 1) := by
      simpa using hc.tendsto.comp tendsto_reciprocal_nat
    have hz : Tendsto (fun n : ℕ => ({0} : Set ℝ).indicator (1 : ℝ → ℝ) (1 / (n : ℝ)))
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn using (htest hn).symm
    exact one_ne_zero (tendsto_nhds_unique ht hz)

private theorem half_weight_uniform_eq_restrict {a b : ℝ} (h : b - a = 1 / 2) :
    ENNReal.ofReal (1 / 2) • interval_uniform a b = volume.restrict (Icc a b) := by
  rw [interval_uniform, ProbabilityTheory.cond, Real.volume_Icc, h, smul_smul,
    ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofReal_ne_top, one_smul]

private theorem join_half_uniforms {a b c : ℝ} (hab : b - a = 1 / 2)
    (hbc : c - b = 1 / 2) :
    ENNReal.ofReal (1 / 2) • interval_uniform a b +
      ENNReal.ofReal (1 / 2) • interval_uniform b c = interval_uniform a c := by
  have hac : c - a = 1 := by linarith
  rw [half_weight_uniform_eq_restrict hab, half_weight_uniform_eq_restrict hbc,
    ← restrict_Ico_eq_restrict_Icc, ← restrict_Ico_eq_restrict_Icc,
    ← Measure.restrict_union Ico_disjoint_Ico_same measurableSet_Ico,
    Ico_union_Ico_eq_Ico (by linarith) (by linarith), restrict_Ico_eq_restrict_Icc]
  simp [interval_uniform, ProbabilityTheory.cond, Real.volume_Icc, hac]

private theorem measurable_diagonal_map : Measurable (fun z : ℝ => (z, z)) :=
  measurable_id.prodMk measurable_id

private theorem measurable_real_diagonal : MeasurableSet (diagonal ℝ) :=
  isClosed_diagonal.measurableSet

/-- Math Workspace anchor: h-2c32588a7a4afb33
The fair mixture of the diagonal law on the common interval and the independent
product of the two residual uniform laws. -/
def half_shift_coupling : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (1 / 2) • Measure.map (fun z : ℝ => (z, z)) (interval_uniform (1 / 2) 1) +
    ENNReal.ofReal (1 / 2) • ((interval_uniform 0 (1 / 2)).prod (interval_uniform 1 (3 / 2)))

/-- Math Workspace anchor: h-2c32588a7a4afb33
The fair mixture has the two prescribed uniform marginals and puts exactly half
its mass on equality. -/
theorem half_shift_coupling_marginals_and_equality :
    IsProbabilityMeasure half_shift_coupling ∧
    Measure.map Prod.fst half_shift_coupling = unit_interval_uniform 0 ∧
    Measure.map Prod.snd half_shift_coupling = unit_interval_uniform (1 / 2) ∧
    half_shift_coupling (diagonal ℝ) = ENNReal.ofReal (1 / 2) := by
  let L := interval_uniform 0 (1 / 2)
  let C := interval_uniform (1 / 2) 1
  let R := interval_uniform 1 (3 / 2)
  haveI : IsProbabilityMeasure L := interval_uniform_is_probability (by norm_num)
  haveI : IsProbabilityMeasure C := interval_uniform_is_probability (by norm_num)
  haveI : IsProbabilityMeasure R := interval_uniform_is_probability (by norm_num)
  have hf : Measure.map Prod.fst half_shift_coupling = unit_interval_uniform 0 := by
    change Measure.map Prod.fst
      (ENNReal.ofReal (1 / 2) • Measure.map (fun z : ℝ => (z, z)) C +
        ENNReal.ofReal (1 / 2) • L.prod R) = _
    rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
      Measure.map_map measurable_fst measurable_diagonal_map, Measure.map_fst_prod,
      measure_univ, one_smul]
    change ENNReal.ofReal (1 / 2) • Measure.map id C + ENNReal.ofReal (1 / 2) • L = _
    rw [Measure.map_id, add_comm]
    simpa [L, C, unit_interval_uniform] using
      (join_half_uniforms (a := 0) (b := 1 / 2) (c := 1) (by norm_num) (by norm_num))
  have hg : Measure.map Prod.snd half_shift_coupling = unit_interval_uniform (1 / 2) := by
    change Measure.map Prod.snd
      (ENNReal.ofReal (1 / 2) • Measure.map (fun z : ℝ => (z, z)) C +
        ENNReal.ofReal (1 / 2) • L.prod R) = _
    rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul,
      Measure.map_map measurable_snd measurable_diagonal_map, Measure.map_snd_prod,
      measure_univ, one_smul]
    change ENNReal.ofReal (1 / 2) • Measure.map id C + ENNReal.ofReal (1 / 2) • R = _
    rw [Measure.map_id]
    have hsum : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    rw [unit_interval_uniform, hsum]
    simpa [C, R] using
      (join_half_uniforms (a := 1 / 2) (b := 1) (c := 3 / 2) (by norm_num) (by norm_num))
  have hprob : IsProbabilityMeasure half_shift_coupling := by
    haveI : IsProbabilityMeasure (unit_interval_uniform 0) :=
      interval_uniform_is_probability (by norm_num)
    refine ⟨?_⟩
    have h := congrArg (fun μ : Measure ℝ => μ univ) hf
    change (Measure.map Prod.fst half_shift_coupling) univ = unit_interval_uniform 0 univ at h
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
    exact h.trans (measure_univ (μ := unit_interval_uniform 0))
  refine ⟨hprob, hf, hg, ?_⟩
  let box : Set (ℝ × ℝ) := Icc 0 (1 / 2) ×ˢ Icc 1 (3 / 2)
  have hbox : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hbox_mass : (L.prod R) box = 1 := by
    have hm {a b : ℝ} (hab : a < b) : interval_uniform a b (Icc a b) = 1 := by
      have h := interval_uniform_is_probability hab
      have hmass : interval_uniform a b univ = 1 := h.measure_univ
      rw [interval_uniform, ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply_self]
      simpa [interval_uniform, ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply_univ] using hmass
    rw [show box = Icc 0 (1 / 2) ×ˢ Icc 1 (3 / 2) by rfl, Measure.prod_prod]
    change interval_uniform 0 (1 / 2) (Icc 0 (1 / 2)) *
      interval_uniform 1 (3 / 2) (Icc 1 (3 / 2)) = 1
    rw [hm (by norm_num), hm (by norm_num), one_mul]
  have hproduct : (L.prod R) (diagonal ℝ) = 0 := by
    have hsubset : diagonal ℝ ⊆ boxᶜ := by
      rintro ⟨x, y⟩ (hxy : x = y) ⟨hx, hy⟩
      have h₁ : x ≤ 1 / 2 := hx.2
      have h₂ : 1 ≤ y := hy.1
      linarith
    apply measure_mono_null hsubset
    rw [measure_compl hbox (by rw [hbox_mass]; exact ENNReal.one_ne_top),
      measure_univ, hbox_mass, tsub_self]
  have hcommon : Measure.map (fun z : ℝ => (z, z)) C (diagonal ℝ) = 1 := by
    rw [Measure.map_apply measurable_diagonal_map measurable_real_diagonal,
      show (fun z : ℝ => (z, z)) ⁻¹' diagonal ℝ = univ by ext; simp [diagonal],
      measure_univ]
  change (ENNReal.ofReal (1 / 2) • Measure.map (fun z : ℝ => (z, z)) C +
    ENNReal.ofReal (1 / 2) • L.prod R) (diagonal ℝ) = _
  simp only [Measure.add_apply, Measure.smul_apply, hcommon, hproduct, smul_eq_mul,
    mul_one, mul_zero, add_zero]

/-- Math Workspace anchor: h-2c32588a7a4afb33
The separating event has masses one half and zero. Its discrepancy forces every
coupling to have unequal coordinates with probability at least one half. -/
theorem half_shift_coupling_optimal :
    unit_interval_uniform 0 (Ico 0 (1 / 2)) = ENNReal.ofReal (1 / 2) ∧
    unit_interval_uniform (1 / 2) (Ico 0 (1 / 2)) = 0 ∧
    (∀ κ : Measure (ℝ × ℝ),
      Measure.map Prod.fst κ = unit_interval_uniform 0 →
      Measure.map Prod.snd κ = unit_interval_uniform (1 / 2) →
      ENNReal.ofReal (1 / 2) ≤ κ (diagonal ℝ)ᶜ ∧
        κ (diagonal ℝ) ≤ ENNReal.ofReal (1 / 2)) := by
  let A : Set ℝ := Ico 0 (1 / 2)
  have hA : MeasurableSet A := measurableSet_Ico
  have hP : unit_interval_uniform 0 A = ENNReal.ofReal (1 / 2) := by
    rw [unit_interval_uniform_eq_restrict, zero_add,
      Measure.restrict_eq_self volume (show A ⊆ Icc 0 1 by
        intro x hx
        exact ⟨hx.1, hx.2.le.trans (by norm_num)⟩)]
    simp [A, Real.volume_Ico]
  have hQ : unit_interval_uniform (1 / 2) A = 0 := by
    have hempty : A ∩ Icc (1 / 2 : ℝ) (1 / 2 + 1) = ∅ :=
      (disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy.1).inter_eq
    rw [unit_interval_uniform_eq_restrict, Measure.restrict_apply hA, hempty, measure_empty]
  refine ⟨hP, hQ, ?_⟩
  intro κ hp hq
  let U : Set (ℝ × ℝ) := Prod.fst ⁻¹' A
  let V : Set (ℝ × ℝ) := Prod.snd ⁻¹' A
  have hU : κ U = ENNReal.ofReal (1 / 2) := by
    change κ (Prod.fst ⁻¹' A) = _
    rwa [← Measure.map_apply measurable_fst hA, hp]
  have hV : κ V = 0 := by
    change κ (Prod.snd ⁻¹' A) = _
    rwa [← Measure.map_apply measurable_snd hA, hq]
  have hUV : U \ V ⊆ (diagonal ℝ)ᶜ := by
    intro z hz (heq : z.1 = z.2)
    apply hz.2
    show z.2 ∈ A
    exact heq ▸ (show z.1 ∈ A from hz.1)
  have hoff : ENNReal.ofReal (1 / 2) ≤ κ (diagonal ℝ)ᶜ := by
    rw [← hU, ← measure_diff_null hV]
    exact measure_mono hUV
  haveI : IsProbabilityMeasure (unit_interval_uniform 0) :=
    interval_uniform_is_probability (by norm_num)
  have hκ : κ univ = 1 := by
    have h := congrArg (fun μ : Measure ℝ => μ univ) hp
    change (Measure.map Prod.fst κ) univ = unit_interval_uniform 0 univ at h
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h
    exact h.trans (measure_univ (μ := unit_interval_uniform 0))
  have hsum := measure_add_measure_compl (μ := κ) measurable_real_diagonal
  rw [hκ] at hsum
  have hfin : κ (diagonal ℝ) ≠ ∞ := measure_ne_top_of_subset (subset_univ _) (by simp [hκ])
  have hfin' : κ (diagonal ℝ)ᶜ ≠ ∞ := measure_ne_top_of_subset (subset_univ _) (by simp [hκ])
  have hs := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hfin hfin', ENNReal.toReal_one] at hs
  refine ⟨hoff, (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mp ?_⟩
  have hoff_real := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin').mpr hoff
  rw [ENNReal.toReal_ofReal (by norm_num)] at hoff_real ⊢
  linarith


/-! ## Two Bernoulli laws and a small amount of mass moving to infinity -/

private theorem bernoulli_real_singleton (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) :
    (PMF.bernoulli p hp).toMeasure.real {b} = cond b (p : ℝ) (1 - (p : ℝ)) := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.bernoulli_apply]
  cases b
  · change ((↑(1 - p) : ℝ≥0∞).toReal : ℝ) = 1 - (p : ℝ)
    rw [ENNReal.coe_toReal, NNReal.coe_sub hp, NNReal.coe_one]
  · exact ENNReal.coe_toReal p

private theorem bernoulli_integral_formula (p : ℝ≥0) (hp : p ≤ 1) (g : Bool → ℝ) :
    (∫ b, g b ∂(PMF.bernoulli p hp).toMeasure) =
      (p : ℝ) * g true + (1 - (p : ℝ)) * g false := by
  rw [PMF.integral_eq_sum, Fintype.sum_bool]
  simp only [PMF.bernoulli_apply, Bool.cond_true, Bool.cond_false, ENNReal.coe_toReal,
    NNReal.coe_sub hp, NNReal.coe_one, smul_eq_mul]

/-- Math Workspace anchor: h-59b85a364b41ad65
Success and failure have opposite mass differences. The success singleton attains
the normalized total variation between the two Bernoulli laws. -/
theorem bernoulli_event_total_variation (u v : ℝ≥0) (hu : u ≤ 1) (hv : v ≤ 1) :
    let P := (PMF.bernoulli u hu).toMeasure
    let Q := (PMF.bernoulli v hv).toMeasure
    event_tv_distance P Q = |(u : ℝ) - (v : ℝ)| ∧
      P.real {true} - Q.real {true} = (u : ℝ) - (v : ℝ) ∧
      P.real {false} - Q.real {false} = (v : ℝ) - (u : ℝ) := by
  let P := (PMF.bernoulli u hu).toMeasure
  let Q := (PMF.bernoulli v hv).toMeasure
  have hTrue : P.real {true} - Q.real {true} = (u : ℝ) - (v : ℝ) := by
    simp only [P, Q, bernoulli_real_singleton, Bool.cond_true]
  have hFalse : P.real {false} - Q.real {false} = (v : ℝ) - (u : ℝ) := by
    rw [bernoulli_real_singleton, bernoulli_real_singleton]
    change 1 - (u : ℝ) - (1 - (v : ℝ)) = _
    ring
  refine ⟨event_tv_eq_of_attained ?_ ⟨{true}, measurableSet_singleton _, by rw [hTrue]⟩,
    hTrue, hFalse⟩
  intro A _
  classical
  by_cases hT : true ∈ A
  · by_cases hF : false ∈ A
    · have hA : A = univ := by ext b; cases b <;> simp [hT, hF]
      rw [hA, probReal_univ, probReal_univ, sub_self, abs_zero]
      exact abs_nonneg _
    · have hA : A = {true} := by ext b; cases b <;> simp [hT, hF]
      rw [hA, hTrue]
  · by_cases hF : false ∈ A
    · have hA : A = {false} := by ext b; cases b <;> simp [hT, hF]
      rw [hA, hFalse, abs_sub_comm (v : ℝ) (u : ℝ)]
    · have hA : A = ∅ := by ext b; cases b <;> simp [hT, hF]
      rw [hA, measureReal_empty, measureReal_empty, sub_self, abs_zero]
      exact abs_nonneg _

/-- Math Workspace anchor: h-59b85a364b41ad65
The sign test on success and its negative on failure attain twice total variation.
Every test in the unit interval of values in absolute value satisfies this bound,
and equal parameters make the expectation difference vanish for all tests. -/
theorem bernoulli_test_expectation_optimal (u v : ℝ≥0) (hu : u ≤ 1) (hv : v ≤ 1) :
    let P := (PMF.bernoulli u hu).toMeasure
    let Q := (PMF.bernoulli v hv).toMeasure
    let d := (u : ℝ) - (v : ℝ)
    let g := fun b : Bool => cond b (Real.sign d) (-Real.sign d)
    (∀ b, |g b| ≤ 1) ∧
      (∫ b, g b ∂P) - (∫ b, g b ∂Q) = 2 * |d| ∧
      (∀ f : Bool → ℝ, (∀ b, |f b| ≤ 1) →
        |(∫ b, f b ∂P) - (∫ b, f b ∂Q)| ≤ 2 * |d|) ∧
      (u = v → ∀ f : Bool → ℝ, (∫ b, f b ∂P) = (∫ b, f b ∂Q)) := by
  let P := (PMF.bernoulli u hu).toMeasure
  let Q := (PMF.bernoulli v hv).toMeasure
  let d := (u : ℝ) - (v : ℝ)
  let g := fun b : Bool => cond b (Real.sign d) (-Real.sign d)
  have hgap (f : Bool → ℝ) :
      (∫ b, f b ∂P) - (∫ b, f b ∂Q) = d * (f true - f false) := by
    dsimp only [P, Q, d]
    rw [bernoulli_integral_formula, bernoulli_integral_formula]
    ring
  have hsign : d * Real.sign d = |d| := by
    rcases lt_trichotomy d 0 with h | h | h
    · rw [Real.sign_of_neg h, abs_of_neg h, mul_neg_one]
    · simp [h]
    · rw [Real.sign_of_pos h, abs_of_pos h, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    have hsign_bound : |Real.sign d| ≤ 1 := by
      rcases Real.sign_apply_eq d with h | h | h <;> rw [h] <;> norm_num
    change |cond b (Real.sign d) (-Real.sign d)| ≤ 1
    cases b
    · simpa only [Bool.cond_false, abs_neg] using hsign_bound
    · exact hsign_bound
  · rw [hgap]
    change d * (Real.sign d - -Real.sign d) = 2 * |d|
    calc
      _ = 2 * (d * Real.sign d) := by ring
      _ = _ := by rw [hsign]
  · intro f hf
    rw [hgap, abs_mul]
    have hdiff : |f true - f false| ≤ 2 := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp (hf true)
      obtain ⟨h₃, h₄⟩ := abs_le.mp (hf false)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      _ ≤ |d| * 2 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg d)
      _ = _ := mul_comm _ _
  · intro huv f
    apply sub_eq_zero.mp
    rw [hgap]
    simp [d, huv]

/-- The indicator of a closed unit interval, viewed as a real Lebesgue density. -/
def unit_interval_indicator (a : ℝ) : ℝ → ℝ :=
  (Icc a (a + 1)).indicator 1

/-- The prescribed real density for the example with a small amount of mass far away. -/
def escaping_density (n : ℕ) (x : ℝ) : ℝ :=
  (1 - 1 / (n : ℝ)) * unit_interval_indicator 0 x +
    (1 / (n : ℝ)) * unit_interval_indicator n x

/-- The law that transfers a mass of one over n from the initial interval to its nth translate. -/
def escaping_mixture (n : ℕ) : Measure ℝ :=
  ENNReal.ofReal (1 - 1 / (n : ℝ)) • unit_interval_uniform 0 +
    ENNReal.ofReal (1 / (n : ℝ)) • unit_interval_uniform n

private theorem escaping_weight_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ 1 / (n : ℝ) ∧ 0 ≤ 1 - 1 / (n : ℝ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  refine ⟨div_nonneg zero_le_one hp.le, sub_nonneg.mpr ?_⟩
  rw [div_le_iff₀ hp, one_mul]
  linarith

private theorem unit_interval_probability (a : ℝ) :
    IsProbabilityMeasure (unit_interval_uniform a) :=
  interval_uniform_is_probability (by linarith)

private theorem unit_interval_volume (a : ℝ) : volume (Icc a (a + 1)) = 1 := by
  have h : a + 1 - a = (1 : ℝ) := by ring
  rw [Real.volume_Icc, h, ENNReal.ofReal_one]

private theorem unit_interval_indicator_nonneg (a x : ℝ) :
    0 ≤ unit_interval_indicator a x :=
  indicator_nonneg (fun _ _ => zero_le_one) x

private theorem unit_interval_density_measure (a : ℝ) :
    volume.withDensity (fun x => ENNReal.ofReal (unit_interval_indicator a x)) =
      unit_interval_uniform a := by
  have h : (fun x => ENNReal.ofReal (unit_interval_indicator a x)) =
      (Icc a (a + 1)).indicator (1 : ℝ → ℝ≥0∞) := by
    funext x
    by_cases hx : x ∈ Icc a (a + 1) <;> simp [unit_interval_indicator, indicator, hx]
  rw [h, withDensity_indicator_one measurableSet_Icc, unit_interval_uniform_eq_restrict]

/-- Math Workspace anchor: h-91fd22584a1ffb04
The starting density and the prescribed two-term density represent probability measures
with the stated Lebesgue densities and mixture weights. -/
theorem escaping_mixture_density (n : ℕ) (hn : 2 ≤ n) :
    IsProbabilityMeasure (escaping_mixture n) ∧
      volume.withDensity (fun x => ENNReal.ofReal (unit_interval_indicator 0 x)) =
        unit_interval_uniform 0 ∧
      volume.withDensity (fun x => ENNReal.ofReal (escaping_density n x)) =
        escaping_mixture n := by
  let w := 1 / (n : ℝ)
  obtain ⟨hw, ha⟩ := escaping_weight_bounds hn
  haveI := unit_interval_probability 0
  haveI := unit_interval_probability n
  refine ⟨⟨?_⟩, unit_interval_density_measure 0, ?_⟩
  · simp only [escaping_mixture, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ha hw, sub_add_cancel, ENNReal.ofReal_one]
  · let f := fun x => ENNReal.ofReal (unit_interval_indicator 0 x)
    let g := fun x => ENNReal.ofReal (unit_interval_indicator n x)
    have hf : Measurable f :=
      ENNReal.measurable_ofReal.comp (measurable_const.indicator measurableSet_Icc)
    have hg : Measurable g :=
      ENNReal.measurable_ofReal.comp (measurable_const.indicator measurableSet_Icc)
    have hsum : (fun x => ENNReal.ofReal (escaping_density n x)) =
        ENNReal.ofReal (1 - w) • f + ENNReal.ofReal w • g := by
      funext x
      change ENNReal.ofReal (escaping_density n x) =
        ENNReal.ofReal (1 - w) * f x + ENNReal.ofReal w * g x
      rw [escaping_density, ENNReal.ofReal_add
        (mul_nonneg ha (unit_interval_indicator_nonneg 0 x))
        (mul_nonneg hw (unit_interval_indicator_nonneg n x)),
        ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hw]
    have hscaled : Measurable (ENNReal.ofReal (1 - w) • f) := by
      change Measurable (fun x => ENNReal.ofReal (1 - w) • f x)
      exact measurable_const.smul hf
    rw [hsum, withDensity_add_left hscaled, withDensity_smul _ hf, withDensity_smul _ hg]
    change ENNReal.ofReal (1 - w) •
      volume.withDensity (fun x => ENNReal.ofReal (unit_interval_indicator 0 x)) +
        ENNReal.ofReal w •
          volume.withDensity (fun x => ENNReal.ofReal (unit_interval_indicator n x)) =
      ENNReal.ofReal (1 - w) • unit_interval_uniform 0 + ENNReal.ofReal w • unit_interval_uniform n
    rw [unit_interval_density_measure 0, unit_interval_density_measure n]

private theorem integrable_unit_interval_indicator (a : ℝ) :
    Integrable (unit_interval_indicator a) volume := by
  rw [unit_interval_indicator, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const (by rw [unit_interval_volume]; exact ENNReal.one_ne_top)

private theorem integral_unit_interval_indicator (a : ℝ) :
    (∫ x, unit_interval_indicator a x) = 1 := by
  rw [unit_interval_indicator, integral_indicator_one measurableSet_Icc, Measure.real,
    unit_interval_volume, ENNReal.toReal_one]

private theorem escaping_intervals_disjoint {n : ℕ} (hn : 2 ≤ n) :
    Disjoint (Icc (0 : ℝ) (0 + 1)) (Icc (n : ℝ) ((n : ℝ) + 1)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine disjoint_left.mpr fun x hx hy => ?_
  have hx' : x ≤ (0 : ℝ) + 1 := hx.2
  have hy' : (n : ℝ) ≤ x := hy.1
  linarith

/-- Math Workspace anchor: h-91fd22584a1ffb04
Both real densities are integrable and their L1 distance is two divided by n. -/
theorem escaping_density_l1 (n : ℕ) (hn : 2 ≤ n) :
    Integrable (escaping_density n) volume ∧ Integrable (unit_interval_indicator 0) volume ∧
      (∫ x, |escaping_density n x - unit_interval_indicator 0 x|) = 2 / (n : ℝ) := by
  let w := 1 / (n : ℝ)
  obtain ⟨hw, _⟩ := escaping_weight_bounds hn
  have hf := integrable_unit_interval_indicator 0
  have hg := integrable_unit_interval_indicator n
  have hpoint : (fun x => |escaping_density n x - unit_interval_indicator 0 x|) =
      (fun x => w * unit_interval_indicator 0 x + w * unit_interval_indicator n x) := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) (0 + 1)
    · have hy : x ∉ Icc (n : ℝ) ((n : ℝ) + 1) :=
        fun hy => disjoint_left.mp (escaping_intervals_disjoint hn) hx hy
      have h₀ : unit_interval_indicator 0 x = 1 := indicator_of_mem hx _
      have hₙ : unit_interval_indicator n x = 0 := indicator_of_notMem hy _
      change |(1 - w) * unit_interval_indicator 0 x + w * unit_interval_indicator n x -
        unit_interval_indicator 0 x| =
          w * unit_interval_indicator 0 x + w * unit_interval_indicator n x
      have hdiff : 1 - w - 1 = -w := by ring
      rw [h₀, hₙ]
      simp only [mul_one, mul_zero, add_zero, hdiff, abs_neg, abs_of_nonneg (show 0 ≤ w from hw)]
    · have h₀ : unit_interval_indicator 0 x = 0 := indicator_of_notMem hx _
      have hnonneg := mul_nonneg hw (unit_interval_indicator_nonneg n x)
      change |(1 - w) * unit_interval_indicator 0 x + w * unit_interval_indicator n x -
        unit_interval_indicator 0 x| =
          w * unit_interval_indicator 0 x + w * unit_interval_indicator n x
      simp only [h₀, mul_zero, zero_add, sub_zero]
      exact abs_of_nonneg hnonneg
  refine ⟨(hf.const_mul (1 - w)).add (hg.const_mul w), hf, ?_⟩
  rw [hpoint, integral_add (hf.const_mul w) (hg.const_mul w), integral_const_mul,
    integral_const_mul, integral_unit_interval_indicator, integral_unit_interval_indicator]
  dsimp [w]
  ring

private theorem escaping_mixture_real_apply (n : ℕ) (hn : 2 ≤ n) (A : Set ℝ) :
    (escaping_mixture n).real A =
      (1 - 1 / (n : ℝ)) * (unit_interval_uniform 0).real A +
        (1 / (n : ℝ)) * (unit_interval_uniform n).real A := by
  obtain ⟨hw, ha⟩ := escaping_weight_bounds hn
  haveI := unit_interval_probability 0
  haveI := unit_interval_probability n
  simp only [escaping_mixture, Measure.real, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hw]

/-- Math Workspace anchor: h-91fd22584a1ffb04
The two intervals carry masses one minus one over n and one over n, respectively.
The far interval attains the total variation distance of one over n. -/
theorem escaping_mixture_total_variation (n : ℕ) (hn : 2 ≤ n) :
    event_tv_distance (escaping_mixture n) (unit_interval_uniform 0) = 1 / (n : ℝ) ∧
      (escaping_mixture n).real (Icc 0 1) = 1 - 1 / (n : ℝ) ∧
      (escaping_mixture n).real (Icc (n : ℝ) ((n : ℝ) + 1)) = 1 / (n : ℝ) := by
  let A : Set ℝ := Icc 0 (0 + 1)
  let B : Set ℝ := Icc (n : ℝ) ((n : ℝ) + 1)
  let P := unit_interval_uniform 0
  let Q := unit_interval_uniform n
  let w := 1 / (n : ℝ)
  have hw : 0 ≤ w := (escaping_weight_bounds hn).1
  haveI : IsProbabilityMeasure P := unit_interval_probability 0
  haveI : IsProbabilityMeasure Q := unit_interval_probability n
  have hd : Disjoint A B := escaping_intervals_disjoint hn
  have hself (a : ℝ) : (unit_interval_uniform a).real (Icc a (a + 1)) = 1 := by
    rw [unit_interval_uniform_eq_restrict, measureReal_restrict_apply_self,
      Measure.real, unit_interval_volume, ENNReal.toReal_one]
  have hPA : P.real A = 1 := hself 0
  have hQB : Q.real B = 1 := hself n
  have hPB : P.real B = 0 := by
    change (unit_interval_uniform 0).real B = 0
    rw [unit_interval_uniform_eq_restrict, measureReal_restrict_apply
      (show MeasurableSet B from measurableSet_Icc)]
    change volume.real (B ∩ A) = 0
    rw [hd.symm.inter_eq, measureReal_empty]
  have hQA : Q.real A = 0 := by
    change (unit_interval_uniform n).real A = 0
    rw [unit_interval_uniform_eq_restrict, measureReal_restrict_apply
      (show MeasurableSet A from measurableSet_Icc)]
    change volume.real (A ∩ B) = 0
    rw [hd.inter_eq, measureReal_empty]
  have hgap (E : Set ℝ) :
      (escaping_mixture n).real E - P.real E = w * (Q.real E - P.real E) := by
    rw [escaping_mixture_real_apply n hn E]
    dsimp [P, Q, w]
    ring
  have htv : event_tv_distance (escaping_mixture n) P = w := by
    refine event_tv_eq_of_attained ?_ ⟨B, measurableSet_Icc, ?_⟩
    · intro E _
      rw [hgap, abs_mul, abs_of_nonneg hw]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (abs_probability_difference_le_one Q P E) hw
    · rw [hgap, hQB, hPB, sub_zero, mul_one, abs_of_nonneg hw]
  have hA : A = Icc 0 1 := by simp [A]
  rw [← hA]
  refine ⟨htv, ?_, ?_⟩
  all_goals
    rw [escaping_mixture_real_apply n hn]
  · change (1 - w) * P.real A + w * Q.real A = _
    rw [hPA, hQA, mul_one, mul_zero, add_zero]
  · change (1 - w) * P.real B + w * Q.real B = _
    rw [hPB, hQB, mul_zero, mul_one, zero_add]

private theorem escaping_mixture_integral (n : ℕ) (hn : 2 ≤ n) (g : ℝ → ℝ)
    (hP : Integrable g (unit_interval_uniform 0))
    (hQ : Integrable g (unit_interval_uniform n)) :
    (∫ x, g x ∂escaping_mixture n) =
      (1 - 1 / (n : ℝ)) * (∫ x, g x ∂unit_interval_uniform 0) +
        (1 / (n : ℝ)) * (∫ x, g x ∂unit_interval_uniform n) := by
  obtain ⟨hw, ha⟩ := escaping_weight_bounds hn
  rw [escaping_mixture, integral_add_measure (hP.smul_measure ENNReal.ofReal_ne_top)
    (hQ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hw, smul_eq_mul, smul_eq_mul]

private theorem unit_interval_integrable_id (a : ℝ) :
    Integrable id (unit_interval_uniform a) := by
  rw [unit_interval_uniform_eq_restrict]
  exact continuous_id.continuousOn.integrableOn_Icc

private theorem unit_interval_mean (a : ℝ) :
    (∫ x, x ∂unit_interval_uniform a) = a + 1 / 2 := by
  rw [unit_interval_uniform_eq_restrict, ← restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le (by linarith : a ≤ a + 1), integral_id]
  ring

/-- Math Workspace anchor: h-91fd22584a1ffb04
Both laws have finite first moments. The original mean is one half and the
mixture mean is three halves for every admissible index. -/
theorem escaping_mixture_means (n : ℕ) (hn : 2 ≤ n) :
    Integrable id (unit_interval_uniform 0) ∧ Integrable id (escaping_mixture n) ∧
      (∫ x, x ∂unit_interval_uniform 0) = (1 / 2 : ℝ) ∧
      (∫ x, x ∂escaping_mixture n) = (3 / 2 : ℝ) := by
  have hP := unit_interval_integrable_id 0
  have hQ := unit_interval_integrable_id n
  refine ⟨hP, (hP.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hQ.smul_measure ENNReal.ofReal_ne_top), ?_, ?_⟩
  · simpa only [zero_add] using unit_interval_mean 0
  · change (∫ x, id x ∂escaping_mixture n) = (3 / 2 : ℝ)
    rw [escaping_mixture_integral n hn id hP hQ]
    simp only [id_eq, unit_interval_mean, zero_add]
    have hn0 : (n : ℝ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by omega)
    field_simp
    ring

/-- Math Workspace anchor: h-91fd22584a1ffb04
Bounded measurable tests have the stated total variation control.
The identity test that defines the first moment is unbounded. -/
theorem escaping_mixture_bounded_tests (n : ℕ) (hn : 2 ≤ n) :
    (∀ g : ℝ → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
      |(∫ x, g x ∂escaping_mixture n) - (∫ x, g x ∂unit_interval_uniform 0)| ≤
        2 / (n : ℝ)) ∧ ¬ ∃ M : ℝ, ∀ x : ℝ, |x| ≤ M := by
  constructor
  · intro g hg hbound
    let P := unit_interval_uniform 0
    let Q := unit_interval_uniform n
    let w := 1 / (n : ℝ)
    haveI : IsProbabilityMeasure P := unit_interval_probability 0
    haveI : IsProbabilityMeasure Q := unit_interval_probability n
    have heval (μ : Measure ℝ) [IsProbabilityMeasure μ] :
        Integrable g μ ∧ |∫ x, g x ∂μ| ≤ 1 := by
      have hnorm : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1 := ae_of_all μ fun x => by
        simpa only [Real.norm_eq_abs] using hbound x
      refine ⟨Integrable.of_bound hg.aestronglyMeasurable 1 hnorm, ?_⟩
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hnorm
    obtain ⟨hP, hPbound⟩ := heval P
    obtain ⟨hQ, hQbound⟩ := heval Q
    have hgap : (∫ x, g x ∂escaping_mixture n) - (∫ x, g x ∂P) =
        w * ((∫ x, g x ∂Q) - (∫ x, g x ∂P)) := by
      rw [escaping_mixture_integral n hn g hP hQ]
      dsimp [w, P, Q]
      ring
    change |(∫ x, g x ∂escaping_mixture n) - (∫ x, g x ∂P)| ≤ _
    rw [hgap, abs_mul, abs_of_nonneg (escaping_weight_bounds hn).1]
    have hdiff : |(∫ x, g x ∂Q) - (∫ x, g x ∂P)| ≤ 2 := by
      obtain ⟨h₁, h₂⟩ := abs_le.mp hPbound
      obtain ⟨h₃, h₄⟩ := abs_le.mp hQbound
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      _ ≤ w * 2 := mul_le_mul_of_nonneg_left hdiff (escaping_weight_bounds hn).1
      _ = _ := by dsimp [w]; ring
  · rintro ⟨M, hM⟩
    have h := hM (|M| + 1)
    rw [abs_of_nonneg (by positivity)] at h
    linarith [le_abs_self M]

end MathLibrary.MeasureIntegration
