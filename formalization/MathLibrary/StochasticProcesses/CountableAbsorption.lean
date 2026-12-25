import MathLibrary.StochasticProcesses.FirstStep
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Almost-sure absorption with infinite mean on a countable state space

At start `i`, the increasing part of a path survives to time `n` on the interval
`(0, i/(i+n)]`. The remaining paths have reached zero. A single uniform coordinate
realizes the nested events for each start.
-/

open Filter MeasureTheory Set
open scoped BigOperators ENat ENNReal MeasureTheory Topology

namespace MathLibrary.StochasticProcesses

/-- The survival probability, including the zero start with immediate absorption. -/
noncomputable def escalationSurvival (i n : ℕ) : ℝ := (i : ℝ) / ((i : ℝ) + (n : ℝ))

/-- The uniform probability measure on `(0,1]`. -/
noncomputable def escalationMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

theorem escalationMeasure_probability : IsProbabilityMeasure escalationMeasure := by
  constructor
  rw [escalationMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
  norm_num

/-- The sample path advances while the common uniform coordinate stays in the survival interval. -/
noncomputable def escalatingChain (i n : ℕ) (u : ℝ) : ℕ :=
  if u ∈ Ioc 0 (escalationSurvival i n) then i + n else 0

theorem escalatingChain_measurable (i n : ℕ) : Measurable (escalatingChain i n) :=
  measurable_const.ite measurableSet_Ioc measurable_const

private theorem escalationSurvival_nonneg (i n : ℕ) : 0 ≤ escalationSurvival i n := by
  unfold escalationSurvival
  positivity

private theorem escalationSurvival_le_one (i n : ℕ) : escalationSurvival i n ≤ 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [escalationSurvival]
  have hd : 0 < (i : ℝ) + (n : ℝ) := by positivity
  apply (div_le_iff₀ hd).mpr
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem escalationSurvival_antitone (i : ℕ) : Antitone (escalationSurvival i) := by
  intro n m hnm
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [escalationSurvival]
  have hd : 0 < (i : ℝ) + (n : ℝ) := by positivity
  have hcast : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg i) hd (by linarith)

private theorem escalationSurvival_pos_index {i n : ℕ} {u : ℝ}
    (hu : u ∈ Ioc 0 (escalationSurvival i n)) : 0 < i := by
  by_contra! hi
  have he : i = 0 := Nat.eq_zero_of_le_zero hi
  have hu' := hu.1.trans_le hu.2
  simp [he, escalationSurvival] at hu'

private theorem earlier_survival {i n m : ℕ} (hnm : n ≤ m) :
    Ioc 0 (escalationSurvival i m) ⊆ Ioc 0 (escalationSurvival i n) :=
  Ioc_subset_Ioc_right (escalationSurvival_antitone i hnm)

private theorem survivalOf_unitInterval (i n : ℕ) : Ioc 0 (escalationSurvival i n) ⊆ Ioc 0 (1 : ℝ) :=
  Ioc_subset_Ioc_right (escalationSurvival_le_one i n)

private theorem escalationMeasure_survival (i n : ℕ) :
    escalationMeasure (Ioc 0 (escalationSurvival i n)) = ENNReal.ofReal (escalationSurvival i n) := by
  rw [escalationMeasure, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (survivalOf_unitInterval i n), Real.volume_Ioc, sub_zero]

private theorem escalationMeasure_real_survival (i n : ℕ) :
    escalationMeasure.real (Ioc 0 (escalationSurvival i n)) = escalationSurvival i n := by
  rw [measureReal_def, escalationMeasure_survival, ENNReal.toReal_ofReal (escalationSurvival_nonneg i n)]

theorem escalatingChain_initial (i : ℕ) : ∀ᵐ u ∂escalationMeasure, escalatingChain i 0 u = i := by
  have hunit : ∀ᵐ u ∂escalationMeasure, u ∈ Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [hunit] with u hu
  by_cases hi : i = 0
  · simp [hi, escalatingChain, escalationSurvival]
  · have hs : escalationSurvival i 0 = 1 := by simp [escalationSurvival, Nat.cast_ne_zero.mpr hi]
    simp [escalatingChain, hs, hu]

/-- A row gives the probability of a jump to zero or an advance by one. -/
noncomputable def escalationTransition (j k : ℕ) : ℝ :=
  if k = 0 then 1 / ((j : ℝ) + 1)
  else if k = j + 1 then (j : ℝ) / ((j : ℝ) + 1) else 0

theorem escalationTransition_probability (j : ℕ) :
    (∀ k, 0 ≤ escalationTransition j k) ∧ (∑' k, escalationTransition j k) = 1 := by
  constructor
  · intro k
    unfold escalationTransition
    split_ifs <;> positivity
  · rw [tsum_eq_sum (s := {0, j + 1})]
    · have hn : (j : ℝ) + 1 ≠ 0 := by positivity
      simp [escalationTransition, Finset.sum_insert]
      field_simp
      ring
    · intro k hk
      have hk' : k ≠ 0 ∧ k ≠ j + 1 := by simpa using hk
      simp [escalationTransition, hk'.1, hk'.2]

private theorem escalatingChain_zero_persists (i n : ℕ) (u : ℝ) (hzero : escalatingChain i n u = 0) :
    escalatingChain i (n + 1) u = 0 := by
  by_cases hnext : u ∈ Ioc 0 (escalationSurvival i (n + 1))
  · have hi := escalationSurvival_pos_index hnext
    rw [escalatingChain, if_pos (earlier_survival (Nat.le_succ n) hnext)] at hzero
    omega
  · exact if_neg hnext

private theorem escalationSurvival_succ_ratios {i : ℕ} (hi : 0 < i) (n : ℕ) :
    escalationSurvival i (n + 1) / escalationSurvival i n = ((i + n : ℕ) : ℝ) / (((i + n : ℕ) : ℝ) + 1) ∧
      (escalationSurvival i n - escalationSurvival i (n + 1)) / escalationSurvival i n =
        1 / (((i + n : ℕ) : ℝ) + 1) := by
  have hi' : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
  unfold escalationSurvival
  push_cast
  have hd : (i : ℝ) + (n : ℝ) ≠ 0 := by positivity
  have hd' : (i : ℝ) + ((n : ℝ) + 1) ≠ 0 := by positivity
  have he : (i : ℝ) + (n : ℝ) + 1 ≠ 0 := by positivity
  constructor <;> field_simp [hi', hd, hd', he] <;> ring

/-- The specified probabilities hold after every positive-probability finite history. -/
theorem escalatingChain_conditional (i n : ℕ) (v : Fin (n + 1) → ℕ) (j : ℕ)
    (hpos : 0 < escalationMeasure.real (historyEvent (escalatingChain i) v)) :
    escalationMeasure.real (historyEvent (escalatingChain i) v ∩
        stateEvent (escalatingChain i) (n + 1) j) /
          escalationMeasure.real (historyEvent (escalatingChain i) v) = escalationTransition (v (Fin.last n)) j := by
  letI := escalationMeasure_probability
  let H := historyEvent (escalatingChain i) v
  let A := Ioc 0 (escalationSurvival i n)
  let B := Ioc 0 (escalationSurvival i (n + 1))
  have hstate {u : ℝ} (hu : u ∈ H) : escalatingChain i n u = v (Fin.last n) :=
    congrFun (show history (escalatingChain i) n u = v from hu) (Fin.last n)
  change 0 < escalationMeasure.real H at hpos
  change escalationMeasure.real (H ∩ stateEvent (escalatingChain i) (n + 1) j) /
    escalationMeasure.real H = _
  by_cases hv : v (Fin.last n) = 0
  · have hz {u : ℝ} (hu : u ∈ H) : escalatingChain i (n + 1) u = 0 :=
      escalatingChain_zero_persists i n u ((hstate hu).trans hv)
    by_cases hj : j = 0
    · have he : H ∩ stateEvent (escalatingChain i) (n + 1) j = H :=
        inter_eq_left.mpr (fun _ hu => (hz hu).trans hj.symm)
      rw [he, div_self hpos.ne', hv, hj]
      norm_num [escalationTransition]
    · have he : H ∩ stateEvent (escalatingChain i) (n + 1) j = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro u hu
        exact hj ((show escalatingChain i (n + 1) u = j from hu.2).symm.trans (hz hu.1))
      rw [he, measureReal_empty, zero_div, hv]
      simp [escalationTransition, hj]
  · have hHA : H ⊆ A := by
      intro u hu
      by_contra hnot
      exact hv ((hstate hu).symm.trans (if_neg hnot))
    have hnonempty : H.Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty.mp hn, measureReal_empty] at hpos
      exact (lt_irrefl 0) hpos
    obtain ⟨u₀, hu₀⟩ := hnonempty
    have ha₀ := hHA hu₀
    have hi := escalationSurvival_pos_index ha₀
    have hH : H = A := by
      apply le_antisymm hHA
      intro u hu
      change history (escalatingChain i) n u = v
      funext k
      have hkn : (k : ℕ) ≤ n := Nat.le_of_lt_succ k.isLt
      calc
        escalatingChain i k u = i + (k : ℕ) := if_pos (earlier_survival hkn hu)
        _ = escalatingChain i k u₀ := (if_pos (earlier_survival hkn ha₀)).symm
        _ = v k := congrFun (show history (escalatingChain i) n u₀ = v from hu₀) k
    have hv' : v (Fin.last n) = i + n := (hstate hu₀).symm.trans (if_pos ha₀)
    have hBA : B ⊆ A := earlier_survival (Nat.le_succ n)
    have hmA : escalationMeasure.real A = escalationSurvival i n := escalationMeasure_real_survival i n
    have hmB : escalationMeasure.real B = escalationSurvival i (n + 1) := escalationMeasure_real_survival i (n + 1)
    rw [hH, hmA, hv']
    by_cases hj : j = 0
    · have he : A ∩ stateEvent (escalatingChain i) (n + 1) j = A \ B := by
        ext u
        change (u ∈ A ∧ escalatingChain i (n + 1) u = j) ↔ (u ∈ A ∧ u ∉ B)
        by_cases hu : u ∈ B
        · rw [escalatingChain, if_pos hu, hj]
          simp [hu]
        · rw [escalatingChain, if_neg hu, hj]
          simp [hu]
      rw [he, measureReal_diff hBA measurableSet_Ioc, hmA, hmB, hj]
      exact (escalationSurvival_succ_ratios hi n).2
    · by_cases hk : j = i + (n + 1)
      · have he : A ∩ stateEvent (escalatingChain i) (n + 1) j = B := by
          ext u
          change (u ∈ A ∧ escalatingChain i (n + 1) u = j) ↔ u ∈ B
          by_cases hu : u ∈ B
          · rw [escalatingChain, if_pos hu, hk]
            simp [hu, hBA hu]
          · rw [escalatingChain, if_neg hu]
            simp [hu, Ne.symm hj]
        rw [he, hmB, escalationTransition, if_neg hj, if_pos (hk.trans (Nat.add_assoc i n 1).symm)]
        exact (escalationSurvival_succ_ratios hi n).1
      · have he : A ∩ stateEvent (escalatingChain i) (n + 1) j = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro u hu
          have hu' : escalatingChain i (n + 1) u = j := hu.2
          by_cases hs : u ∈ B
          · exact hk (hu'.symm.trans (if_pos hs))
          · exact hj (hu'.symm.trans (if_neg hs))
        rw [he, measureReal_empty, zero_div, escalationTransition, if_neg hj]
        exact (if_neg (fun he => hk (he.trans (Nat.add_assoc i n 1)))).symm

theorem escalationSurvival_tendsto_zero (i : ℕ) :
    Tendsto (escalationSurvival i) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => i + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n i) tendsto_id
  simpa only [escalationSurvival, Function.comp_def, Nat.cast_add] using
    (tendsto_const_div_atTop_nhds_zero_nat (C := (i : ℝ))).comp h

private theorem escalationTail_event (i n : ℕ) :
    {u | (n : ℕ∞) < hittingAfter (escalatingChain i) {0} 0 u} = Ioc 0 (escalationSurvival i n) := by
  ext u
  change (n : ℕ∞) < hittingAfter (escalatingChain i) {0} 0 u ↔ u ∈ Ioc 0 (escalationSurvival i n)
  constructor
  · intro hn
    by_contra hu
    have hzero : escalatingChain i n u ∈ ({0} : Set ℕ) := by
      rw [escalatingChain, if_neg hu]
      rfl
    exact (not_lt_of_ge (hittingAfter_le_of_mem (Nat.zero_le _) hzero)) hn
  · intro hu
    have hi := escalationSurvival_pos_index hu
    apply not_le.mp
    intro hle
    have hlt : hittingAfter (escalatingChain i) {0} 0 u < ((n + 1 : ℕ) : ℕ∞) :=
      hle.trans_lt (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n))
    obtain ⟨k, hk, hzero⟩ := hittingAfter_lt_iff.mp hlt
    have hkn : k ≤ n := Nat.le_of_lt_succ hk.2
    have hactive := earlier_survival hkn hu
    change escalatingChain i k u = 0 at hzero
    rw [escalatingChain, if_pos hactive] at hzero
    omega

/-- The actual tail is `i/(i+n)` and vanishes identically for the zero start. -/
theorem escalatingChain_hitting_tail (i n : ℕ) :
    escalationMeasure.real {u | (n : ℕ∞) < hittingAfter (escalatingChain i) {0} 0 u} =
      escalationSurvival i n := by
  rw [escalationTail_event, escalationMeasure_real_survival]

/-- The transition probabilities along the only surviving trajectory give a telescoping product. -/
theorem escalationSurvival_product {i : ℕ} (hi : 0 < i) (n : ℕ) :
    (∏ k ∈ Finset.range n, ((i + k : ℕ) : ℝ) / (((i + k : ℕ) : ℝ) + 1)) = escalationSurvival i n := by
  induction n with
  | zero => simp [escalationSurvival, Nat.cast_ne_zero.mpr hi.ne']
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    unfold escalationSurvival
    push_cast
    have hd : (i : ℝ) + (n : ℝ) ≠ 0 := by positivity
    have hd' : (i : ℝ) + (n : ℝ) + 1 ≠ 0 := by positivity
    have he : (i : ℝ) + ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hd, hd', he]
    ring

private theorem escalatingChain_hitting_finite (i : ℕ) (u : ℝ) :
    hittingAfter (escalatingChain i) {0} 0 u ≠ ⊤ := by
  intro ht
  have halive (n : ℕ) : u ∈ Ioc 0 (escalationSurvival i n) := by
    rw [← escalationTail_event]
    change (n : ℕ∞) < hittingAfter (escalatingChain i) {0} 0 u
    rw [ht]
    exact WithTop.coe_lt_top n
  have hz : u ≤ 0 := ge_of_tendsto' (escalationSurvival_tendsto_zero i) (fun n => (halive n).2)
  exact (not_le_of_gt (halive 0).1) hz

theorem escalatingChain_absorption_probability (i : ℕ) :
    escalationMeasure.real {u | hittingAfter (escalatingChain i) {0} 0 u ≠ ⊤} = 1 := by
  letI := escalationMeasure_probability
  have he : {u | hittingAfter (escalatingChain i) {0} 0 u ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall (escalatingChain_hitting_finite i)
  rw [he, probReal_univ]

private theorem harmonic_ennreal : (∑' n : ℕ, ENNReal.ofReal (1 / ((n : ℝ) + 1))) = ⊤ := by
  by_contra hs
  have hnn := ENNReal.summable_toNNReal_of_tsum_ne_top hs
  have hr : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
    have hp (n : ℕ) : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    refine (NNReal.summable_coe.mpr hnn).congr fun n => ?_
    change ((ENNReal.ofReal (1 / ((n : ℝ) + 1))).toNNReal : ℝ) = _
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal (hp n)]
  apply Real.not_summable_one_div_natCast
  exact (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hr)

private theorem harmonic_le_escalationSurvival {i : ℕ} (hi : 0 < i) (n : ℕ) :
    1 / ((n : ℝ) + 1) ≤ escalationSurvival i n := by
  have hi' : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold escalationSurvival
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hi') hn]

/-- The tail-sum identity shows that every positive start has infinite actual mean. -/
theorem escalatingChain_hitting_mean (i : ℕ) :
    (∫⁻ u, ENat.toENNReal (hittingAfter (escalatingChain i) {0} 0 u) ∂escalationMeasure) =
      if i = 0 then 0 else ⊤ := by
  rw [lintegral_enat_eq_tsum_tails _ (fun n => by rw [escalationTail_event]; exact measurableSet_Ioc)]
  simp_rw [escalationTail_event, escalationMeasure_survival]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [escalationSurvival]
  · rw [if_neg hi.ne']
    apply top_unique
    rw [← harmonic_ennreal]
    exact ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (harmonic_le_escalationSurvival hi n)

theorem escalatingChain_hitting_by (i M : ℕ) :
    escalationMeasure.real {u | hittingAfter (escalatingChain i) {0} 0 u ≤ (M : ℕ∞)} =
      1 - escalationSurvival i M := by
  letI := escalationMeasure_probability
  have hcomp : {u | hittingAfter (escalatingChain i) {0} 0 u ≤ (M : ℕ∞)} =
      (Ioc 0 (escalationSurvival i M))ᶜ := by
    rw [← escalationTail_event i M]
    ext u
    exact (not_lt : ¬ (M : ℕ∞) < hittingAfter (escalatingChain i) {0} 0 u ↔ _).symm
  rw [hcomp, measureReal_compl measurableSet_Ioc, probReal_univ, escalationMeasure_real_survival]

theorem escalatingChain_hitting_by_pos {i : ℕ} (hi : 0 < i) (M : ℕ) :
    escalationMeasure.real {u | hittingAfter (escalatingChain i) {0} 0 u ≤ (M : ℕ∞)} =
      (M : ℝ) / ((i : ℝ) + (M : ℝ)) := by
  rw [escalatingChain_hitting_by, escalationSurvival]
  have hd : (i : ℝ) + (M : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem escalatingChain_hitting_by_tendsto_zero (M : ℕ) :
    Tendsto (fun i : ℕ =>
      escalationMeasure.real {u | hittingAfter (escalatingChain i) {0} 0 u ≤ (M : ℕ∞)}) atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ => i + M) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right i M) tendsto_id
  have hr : Tendsto (fun i : ℕ => (M : ℝ) / ((i : ℝ) + (M : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.cast_add] using
      (tendsto_const_div_atTop_nhds_zero_nat (C := (M : ℝ))).comp h
  refine hr.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with i hi
  exact (escalatingChain_hitting_by_pos hi M).symm

/-- Every proposed positive uniform lower bound fails for every fixed time block. -/
theorem escalatingChain_no_uniform_bound (M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ i : ℕ, 0 < i ∧
      escalationMeasure.real {u | hittingAfter (escalatingChain i) {0} 0 u ≤ (M : ℕ∞)} < ε := by
  have he := (escalatingChain_hitting_by_tendsto_zero M).eventually (Iio_mem_nhds hε)
  exact ((eventually_gt_atTop (0 : ℕ)).and he).exists

/-- The absorbing probability equation viewed as an equation on arbitrary real functions. -/
def SatisfiesEscalationEquation (f : ℕ → ℝ) : Prop :=
  f 0 = 1 ∧ ∀ i : ℕ, 0 < i →
    f i = 1 / ((i : ℝ) + 1) * f 0 + (i : ℝ) / ((i : ℝ) + 1) * f (i + 1)

/-- The actual absorption probability is one, and both it and `i ↦ 1+i` solve the equation. -/
theorem escalationEquation_nonunique :
    SatisfiesEscalationEquation (fun _ => 1) ∧
      SatisfiesEscalationEquation (fun i => 1 + (i : ℝ)) ∧
      (fun _ : ℕ => (1 : ℝ)) ≠ (fun i : ℕ => 1 + (i : ℝ)) := by
  have hn (i : ℕ) : (i : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨⟨rfl, fun i _ => ?_⟩, ⟨by simp, fun i _ => ?_⟩, fun he => ?_⟩
  · field_simp [hn i]
    ring
  · push_cast
    field_simp [hn i]
    ring
  · have h := congrFun he 1
    norm_num at h

theorem escalatingChain_probability_solves_equation :
    SatisfiesEscalationEquation
      (fun i => escalationMeasure.real {u | hittingAfter (escalatingChain i) {0} 0 u ≠ ⊤}) := by
  simp_rw [escalatingChain_absorption_probability]
  exact escalationEquation_nonunique.1

end MathLibrary.StochasticProcesses
