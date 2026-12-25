import MathLibrary.StochasticProcesses.Absorption

/-!
# Probabilistic first-step equations

An absorbing state, once visited, is constant along almost every ensuing trajectory.
Finite-time distributions then determine the actual outlet probabilities and the mean hitting time.
-/

open Filter Finset MeasureTheory
open scoped BigOperators ENat ENNReal Matrix MeasureTheory Topology

namespace MathLibrary.StochasticProcesses

variable {S Ω : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S] [MeasurableSpace Ω]

/-- Restrict a path of `t + n` transitions to the `t + 1` states through time `t`. -/
def takeHistory {t n : ℕ} (u : Fin (t + n + 1) → S) : Fin (t + 1) → S :=
  fun k => u (Fin.castLE (by omega) k)

variable {μ : Measure Ω} {X : ℕ → Ω → S} {P : Matrix S S ℝ}

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω] in
theorem historyEvent_subset_takeHistory (X : ℕ → Ω → S) {t n : ℕ} (u : Fin (t + n + 1) → S) :
    historyEvent X u ⊆ historyEvent X (takeHistory (t := t) (n := n) u) := by
  intro ω hω
  change history X t ω = takeHistory (t := t) (n := n) u
  funext k
  exact congrFun (show history X (t + n) ω = u from hω) (Fin.castLE (by omega) k)

omit [MeasurableSingletonClass S] in
/-- A fixed extension of a positive-probability history has conditional probability equal
to the product of the appended transition probabilities. The extension may have zero mass. -/
theorem IsFiniteHomogeneousMarkov.conditional_continuation
    (h : IsFiniteHomogeneousMarkov μ X P) (t n : ℕ) (u : Fin (t + n + 1) → S)
    (hstart : 0 < μ.real (historyEvent X (takeHistory (t := t) (n := n) u))) :
    μ.real (historyEvent X u) / μ.real (historyEvent X (takeHistory (t := t) (n := n) u)) =
      ∏ k : Fin n, P (u (Fin.natAdd t k).castSucc) (u (Fin.natAdd t k).succ) := by
  have hfactor : μ.real (historyEvent X u) =
      μ.real (historyEvent X (takeHistory (t := t) (n := n) u)) *
        ∏ k : Fin n, P (u (Fin.natAdd t k).castSucc) (u (Fin.natAdd t k).succ) := by
    rw [h.path_probability (t + n) u, h.path_probability t (takeHistory (t := t) (n := n) u),
      Fin.prod_univ_add, mul_assoc]
    rfl
  rw [hfactor, mul_div_cancel_left₀ _ hstart.ne']

/-- Conditional probabilities of disjoint finite continuations add within the same history. -/
theorem IsFiniteHomogeneousMarkov.conditional_continuations
    (h : IsFiniteHomogeneousMarkov μ X P) (t n : ℕ) (v : Fin (t + 1) → S)
    (U : Finset (Fin (t + n + 1) → S)) (hv : ∀ u ∈ U, takeHistory (t := t) (n := n) u = v)
    (hstart : 0 < μ.real (historyEvent X v)) :
    μ.real (⋃ u ∈ U, historyEvent X u) / μ.real (historyEvent X v) =
      ∑ u ∈ U, ∏ k : Fin n, P (u (Fin.natAdd t k).castSucc) (u (Fin.natAdd t k).succ) := by
  letI := h.probability
  have hd : (↑U : Set (Fin (t + n + 1) → S)).PairwiseDisjoint (historyEvent X) := by
    intro u _ w _ huw
    apply Set.disjoint_left.mpr
    intro ω hu hw
    exact huw ((show history X (t + n) ω = u from hu).symm.trans
      (show history X (t + n) ω = w from hw))
  have hm (u : Fin (t + n + 1) → S) : MeasurableSet (historyEvent X u) :=
    (measurable_pi_lambda (history X (t + n)) (fun k => h.measurable_state k)) (measurableSet_singleton u)
  rw [measureReal_biUnion_finset hd (fun u _ => hm u), Finset.sum_div]
  exact Finset.sum_congr rfl fun u hu => by
    have hp : 0 < μ.real (historyEvent X (takeHistory (t := t) (n := n) u)) := by
      rwa [hv u hu]
    simpa only [hv u hu] using h.conditional_continuation t n u hp

variable {A B : Set S}

/-- On one common full-measure set, each visit to a state with self-transition probability one
determines the state at every later time. -/
theorem IsFiniteHomogeneousMarkov.ae_stays_at_absorbing_state
    (h : IsFiniteHomogeneousMarkov μ X P) :
    ∀ᵐ ω ∂μ, ∀ i : S, P i i = 1 → ∀ m n, m ≤ n → X m ω = i → X n ω = i := by
  letI := h.probability
  have hstep (k : ℕ) (i : S) : ∀ᵐ ω ∂μ, P i i = 1 → X k ω = i → X (k + 1) ω = i := by
    by_cases hi : P i i = 1
    · let e (j : S) := stateEvent X k i ∩ stateEvent X (k + 1) j
      have hnone (j : S) (hj : j ≠ i) : μ (e j) = 0 := by
        apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
        have hz : P i j = 0 := by
          have hs := Finset.sum_erase_add (s := Finset.univ) (f := P i) (Finset.mem_univ i)
          rw [hi, Matrix.sum_row_of_mem_rowStochastic h.stochastic] at hs
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
            Matrix.nonneg_of_mem_rowStochastic h.stochastic (i := i) (j := a))).mp
              (by linarith) j (by simp [hj])
        dsimp only [e]
        rw [h.state_next, hz, mul_zero]
      have hbad : μ (⋃ j : {j : S // j ≠ i}, e j) = 0 :=
        measure_iUnion_null fun j => hnone j j.property
      have hae : ∀ᵐ ω ∂μ, ω ∉ ⋃ j : {j : S // j ≠ i}, e j :=
        ae_iff.mpr (by simpa only [not_not] using hbad)
      filter_upwards [hae] with ω hω
      intro _ hk
      by_contra hj
      exact hω (Set.mem_iUnion.mpr ⟨⟨X (k + 1) ω, hj⟩, hk, rfl⟩)
    · exact Filter.Eventually.of_forall fun _ hi' => False.elim (hi hi')
  have hae : ∀ᵐ ω ∂μ, ∀ k i, P i i = 1 → X k ω = i → X (k + 1) ω = i :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr (hstep k)
  filter_upwards [hae] with ω hω
  intro i hi m n hmn hm
  have hm' : Monotone (fun k => X k ω = i) := monotone_nat_of_le_succ (fun k => hω k i hi)
  exact hm' hmn hm

/-- The first finite hit of `A` occurs at an element of `B`. -/
def firstHitIn (X : ℕ → Ω → S) (A B : Set S) : Set Ω :=
  {ω | ∃ n : ℕ, hittingAfter X A 0 ω = (n : WithTop ℕ) ∧ X n ω ∈ B}

/-- Reading the outlet only on finite first hits gives a measurable event. -/
theorem IsFiniteHomogeneousMarkov.measurableSet_firstHitIn
    (h : IsFiniteHomogeneousMarkov μ X P) (A B : Set S) : MeasurableSet (firstHitIn X A B) := by
  have hl (n : ℕ) : MeasurableSet {ω | hittingAfter X A 0 ω ≤ (n : WithTop ℕ)} := by
    have he : {ω | hittingAfter X A 0 ω ≤ (n : WithTop ℕ)} = ⋃ k : Set.Icc (0 : ℕ) n, X k ⁻¹' A := by
      ext ω
      simpa only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, SetCoe.exists, exists_prop]
        using (hittingAfter_le_iff (u := X) (s := A) (n := 0) (i := n) (ω := ω))
    rw [he]
    exact MeasurableSet.iUnion fun k : Set.Icc (0 : ℕ) n =>
      h.measurable_state k.val (Set.to_countable A).measurableSet
  have ht (n : ℕ) : MeasurableSet {ω | hittingAfter X A 0 ω < (n : WithTop ℕ)} := by
    have he : {ω | hittingAfter X A 0 ω < (n : WithTop ℕ)} = ⋃ k : Set.Ico (0 : ℕ) n, X k ⁻¹' A := by
      ext ω
      simpa only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage, SetCoe.exists, exists_prop]
        using (hittingAfter_lt_iff (u := X) (s := A) (n := 0) (i := n) (ω := ω))
    rw [he]
    exact MeasurableSet.iUnion fun k : Set.Ico (0 : ℕ) n =>
      h.measurable_state k.val (Set.to_countable A).measurableSet
  have he : firstHitIn X A B = ⋃ n : ℕ,
      ({ω | hittingAfter X A 0 ω ≤ (n : WithTop ℕ)} \ {ω | hittingAfter X A 0 ω < (n : WithTop ℕ)}) ∩
        (X n ⁻¹' B) := by
    ext ω
    simp only [firstHitIn, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_diff,
      Set.mem_preimage, not_lt, le_antisymm_iff]
  rw [he]
  exact MeasurableSet.iUnion fun n => ((hl n).diff (ht n)).inter
    (h.measurable_state n (Set.to_countable B).measurableSet)

/-- When `B` is a subset of absorbing states, exiting in `B` is equivalent almost surely
to visiting `B` at some finite time. -/
theorem IsFiniteHomogeneousMarkov.firstHitIn_ae_eq_visits
    (h : IsFiniteHomogeneousMarkov μ X P) (hself : ∀ a ∈ A, P a a = 1) (hBA : B ⊆ A) :
    firstHitIn X A B =ᵐ[μ] ⋃ n : ℕ, X n ⁻¹' B := by
  filter_upwards [h.ae_stays_at_absorbing_state] with ω hω
  apply propext
  change ω ∈ firstHitIn X A B ↔ ω ∈ ⋃ n : ℕ, X n ⁻¹' B
  simp only [firstHitIn, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage]
  constructor
  · rintro ⟨n, _, hb⟩
    exact ⟨n, hb⟩
  · rintro ⟨n, hb⟩
    have hle : hittingAfter X A 0 ω ≤ (n : WithTop ℕ) :=
      hittingAfter_le_of_mem (Nat.zero_le n) (hBA hb)
    have hne : hittingAfter X A 0 ω ≠ ⊤ :=
      (hle.trans_lt (WithTop.coe_lt_top n)).ne
    have hmem := hittingAfter_mem_set_of_ne_top hne
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
    have hm' : hittingAfter X A 0 ω = (m : WithTop ℕ) := hm.symm
    rw [hm'] at hle hmem
    have ha : X m ω ∈ A := by simpa using hmem
    have he := hω (X m ω) (hself _ ha) m n (WithTop.coe_le_coe.mp hle) rfl
    exact ⟨m, hm', he ▸ hb⟩

private noncomputable def onSet (B : Set S) : S → ℝ := B.indicator 1

private theorem visit_eq_power (h : IsFiniteHomogeneousMarkov μ X P) (i : S)
    (hi : marginal μ X 0 = pointMass i) (n : ℕ) (B : Set S) :
    μ.real (X n ⁻¹' B) = (P ^ n *ᵥ onSet B) i := by
  have hB : MeasurableSet (X n ⁻¹' B) :=
    h.measurable_state n (Set.to_countable B).measurableSet
  have he : (fun ω => onSet B (X n ω)) = (X n ⁻¹' B).indicator 1 := by
    funext ω
    by_cases hb : X n ω ∈ B
    · simp only [onSet, Set.indicator_of_mem hb,
        Set.indicator_of_mem (show ω ∈ X n ⁻¹' B from hb), Pi.one_apply]
    · rw [onSet, Set.indicator_of_notMem hb, Set.indicator_of_notMem (show ω ∉ X n ⁻¹' B from hb)]
  have hEq := h.integral_from_state i hi n (onSet B)
  rw [he, integral_indicator_one hB, ← Matrix.toLin'_pow, Matrix.toLin'_apply] at hEq
  exact hEq

private def visitsBy (X : ℕ → Ω → S) (B : Set S) (n : ℕ) : Set Ω :=
  ⋃ k : Set.Iic n, X k ⁻¹' B

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω] in
private theorem visitsBy_mono (X : ℕ → Ω → S) (B : Set S) : Monotone (visitsBy X B) := by
  intro m n hmn ω hω
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hω
  exact Set.mem_iUnion.mpr ⟨⟨k.val, k.property.trans hmn⟩, hk⟩

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω] in
private theorem iUnion_visitsBy (X : ℕ → Ω → S) (B : Set S) :
    (⋃ n, visitsBy X B n) = ⋃ n, X n ⁻¹' B := by
  ext ω
  constructor
  · intro hω
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hn
    exact Set.mem_iUnion.mpr ⟨k.val, hk⟩
  · intro hω
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hω
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨⟨n, Set.mem_Iic.mpr le_rfl⟩, hn⟩⟩

private theorem visitsBy_ae_eq_state (h : IsFiniteHomogeneousMarkov μ X P)
    (hself : ∀ b ∈ B, P b b = 1) (n : ℕ) : visitsBy X B n =ᵐ[μ] X n ⁻¹' B := by
  filter_upwards [h.ae_stays_at_absorbing_state] with ω hω
  apply propext
  change ω ∈ visitsBy X B n ↔ ω ∈ X n ⁻¹' B
  constructor
  · intro hn
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hn
    change X k ω ∈ B at hk
    change X n ω ∈ B
    rw [hω (X k ω) (hself _ hk) k n k.property rfl]
    exact hk
  · intro hn
    exact Set.mem_iUnion.mpr ⟨⟨n, Set.mem_Iic.mpr le_rfl⟩, hn⟩

private theorem outlet_tendsto (h : IsFiniteHomogeneousMarkov μ X P) (i : S)
    (hi : marginal μ X 0 = pointMass i) (hself : ∀ a ∈ A, P a a = 1) (hBA : B ⊆ A) :
    Tendsto (fun n => (P ^ n *ᵥ onSet B) i) atTop (𝓝 (μ.real (firstHitIn X A B))) := by
  letI := h.probability
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n, visitsBy X B n))).comp
    (tendsto_measure_iUnion_atTop (μ := μ) (visitsBy_mono X B))
  change Tendsto (fun n => μ.real (visitsBy X B n)) atTop (𝓝 (μ.real (⋃ n, visitsBy X B n))) at hlim
  have he (n : ℕ) : μ.real (visitsBy X B n) = (P ^ n *ᵥ onSet B) i :=
    (measureReal_congr (visitsBy_ae_eq_state h (fun b hb => hself b (hBA hb)) n)).trans
      (visit_eq_power h i hi n B)
  rw [iUnion_visitsBy, ← measureReal_congr (h.firstHitIn_ae_eq_visits hself hBA)] at hlim
  simpa only [he] using hlim

/-- A point-mass initial distribution fixes the first recorded state almost surely. -/
theorem ae_initial_state (h : IsFiniteHomogeneousMarkov μ X P) (i : S)
    (hi : marginal μ X 0 = pointMass i) : ∀ᵐ ω ∂μ, X 0 ω = i := by
  letI := h.probability
  have hm : MeasurableSet (stateEvent X 0 i) := h.measurable_state 0 (measurableSet_singleton i)
  apply (ae_mem_iff_measure_eq hm.nullMeasurableSet).mpr
  have he : μ.real (stateEvent X 0 i) = 1 := by
    change marginal μ X 0 i = 1
    simp [hi, pointMass]
  rw [← ofReal_measureReal (measure_ne_top μ (stateEvent X 0 i)), he, ENNReal.ofReal_one, measure_univ]

private theorem outlet_boundary (h : IsFiniteHomogeneousMarkov μ X P) (i : S)
    (hi : marginal μ X 0 = pointMass i) (ha : i ∈ A) :
    μ.real (firstHitIn X A B) = B.indicator 1 i := by
  letI := h.probability
  have he : firstHitIn X A B =ᵐ[μ] { _ω : Ω | i ∈ B } := by
    filter_upwards [ae_initial_state h i hi] with ω hω
    apply propext
    change (∃ n : ℕ, hittingAfter X A 0 ω = (n : WithTop ℕ) ∧ X n ω ∈ B) ↔ i ∈ B
    have hA : X 0 ω ∈ A := by rwa [hω]
    have ht : hittingAfter X A 0 ω = ((0 : ℕ) : WithTop ℕ) :=
      le_antisymm (hittingAfter_le_of_mem le_rfl hA) bot_le
    rw [ht]
    constructor
    · rintro ⟨n, hn, hb⟩
      have hzero : n = 0 := (WithTop.coe_injective hn).symm
      simpa [hzero, hω] using hb
    · intro hb
      exact ⟨0, rfl, hω.symm ▸ hb⟩
  rw [measureReal_congr he]
  by_cases hb : i ∈ B
  · simp [hb]
  · simp [hb]

section PointStarts

variable {Space : S → Type*} [∀ i : S, MeasurableSpace (Space i)]
variable (laws : ∀ i, Measure (Space i)) (chains : ∀ i, ℕ → Space i → S)

/-- The law's probability of arriving at the specified part of the outlet set on the first hit. -/
noncomputable def outletProbability (A B : Set S) (i : S) : ℝ :=
  (laws i).real (firstHitIn (chains i) A B)

/-- The actual outlet probabilities satisfy the absorbing boundary and first-step equations.
The boundary set may be empty and each chain is started from its specified point mass. -/
theorem outlet_first_step (hself : ∀ a ∈ A, P a a = 1) (hBA : B ⊆ A)
    (h : ∀ i, IsFiniteHomogeneousMarkov (laws i) (chains i) P)
    (hstart : ∀ i, marginal (laws i) (chains i) 0 = pointMass i) :
    (∀ a ∈ A, outletProbability laws chains A B a = B.indicator 1 a) ∧
      ∀ i ∉ A, outletProbability laws chains A B i = (P *ᵥ outletProbability laws chains A B) i := by
  refine ⟨fun a ha => outlet_boundary (h a) a (hstart a) ha, fun i _ => ?_⟩
  have hlim (j : S) : Tendsto (fun n => (P ^ n *ᵥ onSet B) j) atTop
      (𝓝 (outletProbability laws chains A B j)) := outlet_tendsto (h j) j (hstart j) hself hBA
  have hleft := (tendsto_add_atTop_iff_nat 1).mpr (hlim i)
  have hright : Tendsto (fun n => ∑ j, P i j * (P ^ n *ᵥ onSet B) j) atTop
      (𝓝 ((P *ᵥ outletProbability laws chains A B) i)) :=
    tendsto_finset_sum _ (fun j _ => (hlim j).const_mul (P i j))
  exact tendsto_nhds_unique hleft (by simpa only [pow_succ', ← Matrix.mulVec_mulVec] using hright)

end PointStarts

/-- Missing a selected group of outlets forever has the complementary probability. -/
theorem IsFiniteHomogeneousMarkov.never_hit_outlets (h : IsFiniteHomogeneousMarkov μ X P)
    (hself : ∀ a ∈ A, P a a = 1) (hBA : B ⊆ A) :
    μ.real {ω | hittingAfter X B 0 ω = ⊤} = 1 - μ.real (firstHitIn X A B) := by
  letI := h.probability
  have he : {ω | hittingAfter X B 0 ω = ⊤} = (⋃ n : ℕ, X n ⁻¹' B)ᶜ := by
    ext ω
    simp [hittingAfter_eq_top_iff]
  have hm : MeasurableSet (⋃ n : ℕ, X n ⁻¹' B) :=
    MeasurableSet.iUnion fun n => h.measurable_state n (Set.to_countable B).measurableSet
  rw [he, measureReal_compl hm, probReal_univ, measureReal_congr (h.firstHitIn_ae_eq_visits hself hBA)]

/-- A positive probability of missing the selected outlets forces their hitting mean to be infinite. -/
theorem IsFiniteHomogeneousMarkov.mean_hit_outlets_eq_top (h : IsFiniteHomogeneousMarkov μ X P)
    (hself : ∀ a ∈ A, P a a = 1) (hBA : B ⊆ A) (hmiss : μ.real (firstHitIn X A B) < 1) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X B 0 ω) ∂μ) = ∞ := by
  letI := h.probability
  let E : Set Ω := {ω | hittingAfter X B 0 ω = ⊤}
  have he : E = (⋃ n : ℕ, X n ⁻¹' B)ᶜ := by
    ext ω
    simp [E, hittingAfter_eq_top_iff]
  have hm : MeasurableSet E := by
    rw [he]
    exact (MeasurableSet.iUnion fun n => h.measurable_state n (Set.to_countable B).measurableSet).compl
  have hnz : μ E ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top μ E)).mp (by
    change μ.real {ω | hittingAfter X B 0 ω = ⊤} ≠ 0
    rw [h.never_hit_outlets hself hBA]
    exact (sub_pos.mpr hmiss).ne')
  apply top_unique
  calc
    ∞ = ∫⁻ ω, E.indicator (fun _ => (∞ : ℝ≥0∞)) ω ∂μ := by
      rw [lintegral_indicator_const hm, ENNReal.top_mul hnz]
    _ ≤ _ := lintegral_mono fun ω => by
      by_cases hω : ω ∈ E
      · have ht : hittingAfter X B 0 ω = ⊤ := hω
        rw [Set.indicator_of_mem hω]
        exact (ENat.toENNReal_top.symm.trans (congrArg ENat.toENNReal ht.symm)).le
      · rw [Set.indicator_of_notMem hω]
        exact zero_le _

section Waiting

private theorem enat_eq_tsum_tails (T : ℕ∞) :
    (T : ℝ≥0∞) = ∑' n : ℕ, if (n : ℕ∞) < T then 1 else 0 := by
  classical
  rcases eq_or_ne T ⊤ with rfl | hT
  · have hf : (fun n : ℕ => if (n : ℕ∞) < ⊤ then (1 : ℝ≥0∞) else 0) = fun _ => 1 :=
      funext fun n => if_pos (show (n : ℕ∞) < ⊤ from WithTop.coe_lt_top n)
    rw [ENat.toENNReal_top, hf, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  · lift T to ℕ using hT with m
    have hz (n : ℕ) (hn : n ∉ Finset.range m) :
        (if (n : ℕ∞) < (m : ℕ∞) then (1 : ℝ≥0∞) else 0) = 0 :=
      if_neg fun hl => hn (Finset.mem_range.mpr (WithTop.coe_lt_coe.mp hl))
    rw [ENat.toENNReal_coe, tsum_eq_sum hz]
    calc
      (m : ℝ≥0∞) = ∑ _n ∈ Finset.range m, (1 : ℝ≥0∞) := by simp
      _ = _ := Finset.sum_congr rfl (fun n hn => (if_pos (show (n : ℕ∞) < (m : ℕ∞) from
        WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hn))).symm)

private def missed (X : ℕ → Ω → S) (A : Set S) (n : ℕ) : Set Ω :=
  {ω | (n : WithTop ℕ) < hittingAfter X A 0 ω}

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω] in
private theorem missed_eq_compl (X : ℕ → Ω → S) (A : Set S) (n : ℕ) :
    missed X A n = (visitsBy X A n)ᶜ := by
  ext ω
  simp only [missed, visitsBy, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion,
    Set.mem_preimage, SetCoe.exists, exists_prop, ← not_le]
  apply not_congr
  have he : hittingAfter X A 0 ω ≤ (n : WithTop ℕ) ↔ ∃ k ∈ Set.Icc 0 n, X k ω ∈ A :=
    hittingAfter_le_iff
  simpa [Set.mem_Icc, Set.mem_Iic] using he

/-- Missing the target through a fixed time is a measurable event. -/
theorem IsFiniteHomogeneousMarkov.measurableSet_hittingTail (h : IsFiniteHomogeneousMarkov μ X P)
    (A : Set S) (n : ℕ) : MeasurableSet {ω | (n : WithTop ℕ) < hittingAfter X A 0 ω} := by
  change MeasurableSet (missed X A n)
  rw [missed_eq_compl, visitsBy]
  exact (MeasurableSet.iUnion fun k : Set.Iic n =>
    h.measurable_state k.val (Set.to_countable A).measurableSet).compl

/-- The integral of an extended natural waiting time is the sum of its strict tail masses. -/
theorem lintegral_enat_eq_tsum_tails (T : Ω → ℕ∞)
    (hT : ∀ n : ℕ, MeasurableSet {ω | (n : ℕ∞) < T ω}) :
    (∫⁻ ω, ENat.toENNReal (T ω) ∂μ) = ∑' n : ℕ, μ {ω | (n : ℕ∞) < T ω} := by
  let f (n : ℕ) := {ω | (n : ℕ∞) < T ω}.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : (fun ω => ENat.toENNReal (T ω)) = fun ω => ∑' n, f n ω := by
    funext ω
    have hg : (fun n => f n ω) = fun n : ℕ =>
        if (n : ℕ∞) < T ω then (1 : ℝ≥0∞) else 0 := by
      funext n
      by_cases hn : (n : ℕ∞) < T ω
      · exact (Set.indicator_of_mem (show ω ∈ {ω | (n : ℕ∞) < T ω} from hn) _).trans (if_pos hn).symm
      · exact (Set.indicator_of_notMem (show ω ∉ {ω | (n : ℕ∞) < T ω} from hn) _).trans (if_neg hn).symm
    rw [hg]
    exact enat_eq_tsum_tails (T ω)
  rw [hf, lintegral_tsum (fun n => (measurable_const.indicator (hT n)).aemeasurable)]
  congr with n
  dsimp only [f]
  rw [lintegral_indicator_const (hT n), one_mul]

private theorem lintegral_hitting_eq_tsum (h : IsFiniteHomogeneousMarkov μ X P) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X A 0 ω) ∂μ) = ∑' n, μ (missed X A n) :=
  lintegral_enat_eq_tsum_tails (hittingAfter X A 0) (h.measurableSet_hittingTail A)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- One transition followed by an `n`-step survival row yields the next survival mass. -/
theorem survivalMass_succ (P : Matrix S S ℝ) (A : Set S) (n : ℕ) (i : S) :
    survivalMass P A (n + 1) i = ∑ j, P i j * survivalMass P A n j := by
  simp only [survivalMass, pow_succ', ← Matrix.mulVec_mulVec]
  rfl

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Before any transitions, a point start outside the target contributes full mass. -/
theorem survivalMass_zero_outside (P : Matrix S S ℝ) {A : Set S} {i : S} (hi : i ∉ A) :
    survivalMass P A 0 i = 1 := by
  classical
  rw [survivalMass, pow_zero, Matrix.one_mulVec]
  change (if i ∈ A then (0 : ℝ) else 1) = 1
  simp [hi]

section PointStarts

variable {Space : S → Type*} [∀ i : S, MeasurableSpace (Space i)]
variable (laws : ∀ i, Measure (Space i)) (chains : ∀ i, ℕ → Space i → S)

/-- The real-valued mean on point-started laws with finite nonnegative hitting expectation. -/
noncomputable def meanFirstHit (A : Set S) (i : S) : ℝ :=
  (∫⁻ ω, ENat.toENNReal (hittingAfter (chains i) A 0 ω) ∂laws i).toReal

/-- For a finite mean, the sum of survival masses equals the actual mean hitting time. -/
theorem hasSum_survivalMass (hA : IsAbsorbingSet P A) (i : S)
    (h : IsFiniteHomogeneousMarkov (laws i) (chains i) P)
    (hstart : marginal (laws i) (chains i) 0 = pointMass i)
    (hfin : (∫⁻ ω, ENat.toENNReal (hittingAfter (chains i) A 0 ω) ∂laws i) ≠ ∞) :
    HasSum (fun n => survivalMass P A n i) (meanFirstHit laws chains A i) := by
  letI := h.probability
  have hsum : (∑' n, laws i (missed (chains i) A n)) ≠ ∞ :=
    (lintegral_hitting_eq_tsum (A := A) h) ▸ hfin
  have he (n : ℕ) : (laws i (missed (chains i) A n)).toReal = survivalMass P A n i :=
    h.hitting_tail_eq_survivalMass hA i hstart n
  rw [meanFirstHit, lintegral_hitting_eq_tsum h, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  simpa only [he] using ENNReal.hasSum_toReal hsum

/-- The actual first hitting expectation is finite and satisfies the waiting-time equation. -/
theorem mean_first_step (hP : P ∈ Matrix.rowStochastic ℝ S) (hA : IsAbsorbingSet P A)
    (h : ∀ i, IsFiniteHomogeneousMarkov (laws i) (chains i) P)
    (hstart : ∀ i, marginal (laws i) (chains i) 0 = pointMass i) :
    (∀ i, (∫⁻ ω, ENat.toENNReal (hittingAfter (chains i) A 0 ω) ∂laws i) < ∞) ∧
      (∀ a ∈ A, meanFirstHit laws chains A a = 0) ∧
      (∀ i ∉ A, meanFirstHit laws chains A i = 1 + (P *ᵥ meanFirstHit laws chains A) i) := by
  have hfinite (i : S) : (∫⁻ ω, ENat.toENNReal (hittingAfter (chains i) A 0 ω) ∂laws i) < ∞ := by
    obtain ⟨_, _, _, _, _, hb⟩ := finite_absorption_geometric (Ω := Space i) hP hA
    exact (hb i (laws i) (chains i) (h i) (hstart i)).2.2.2.trans_lt ENNReal.ofReal_lt_top
  have hs (i : S) := hasSum_survivalMass laws chains hA i (h i) (hstart i) (hfinite i).ne
  refine ⟨hfinite, fun a ha => ?_, fun i hi => ?_⟩
  · simpa only [survivalMass_eq_zero hP hA ha, tsum_zero] using (hs a).tsum_eq.symm
  · have htail : HasSum (fun n => survivalMass P A (n + 1) i)
        ((P *ᵥ meanFirstHit laws chains A) i) := by
      simp only [survivalMass_succ, Matrix.mulVec, dotProduct]
      exact hasSum_sum (s := Finset.univ) (f := fun j n => P i j * survivalMass P A n j)
        (a := fun j => P i j * meanFirstHit laws chains A j) (fun j _ => (hs j).mul_left (P i j))
    have hall := (hasSum_nat_add_iff (f := fun n : ℕ => survivalMass P A n i) 1).mp htail
    have hconst := (hs i).unique hall
    simpa only [Finset.range_one, Finset.sum_singleton, survivalMass_zero_outside P hi, add_comm] using hconst

end PointStarts

end Waiting

end MathLibrary.StochasticProcesses
