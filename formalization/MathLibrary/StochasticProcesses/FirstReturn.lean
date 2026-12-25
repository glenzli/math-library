import MathLibrary.StochasticProcesses.FirstStep
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop

/-!
# Changing the transitions after a first visit

Each finite atom of the first-hitting law is a disjoint union of histories whose transitions
all leave states outside the target. The missing infinite atom follows by complement.
-/

open Filter Finset MeasureTheory Set
open scoped BigOperators ENat ENNReal Matrix MeasureTheory

namespace MathLibrary.StochasticProcesses

variable {S Ω Ξ : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S] [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} {X : ℕ → Ω → S} {Y : ℕ → Ξ → S}
  {P Q : Matrix S S ℝ}

private noncomputable def firstHitPaths (B : Set S) (n : ℕ) : Finset (Fin (n + 1) → S) := by
  classical
  exact Finset.univ.filter fun u => u (Fin.last n) ∈ B ∧ ∀ k : Fin n, u k.castSucc ∉ B

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω] in
private theorem firstHitAt_iff (X : ℕ → Ω → S) (B : Set S) (n : ℕ) (ω : Ω) :
    hittingAfter X B 0 ω = (n : WithTop ℕ) ↔ X n ω ∈ B ∧ ∀ k < n, X k ω ∉ B := by
  constructor
  · intro he
    have hne : hittingAfter X B 0 ω ≠ ⊤ := he.symm ▸ WithTop.coe_ne_top
    have ht := hittingAfter_mem_set_of_ne_top hne
    rw [he] at ht
    refine ⟨by simpa using ht, fun k hk => ?_⟩
    have hlt : (k : WithTop ℕ) < hittingAfter X B 0 ω := he.symm ▸ WithTop.coe_lt_coe.mpr hk
    exact notMem_of_lt_hittingAfter hlt (Nat.zero_le _)
  · rintro ⟨hn, hbefore⟩
    apply le_antisymm (hittingAfter_le_of_mem (Nat.zero_le _) hn)
    apply not_lt.mp
    intro hlt
    obtain ⟨k, hk, ha⟩ := hittingAfter_lt_iff.mp hlt
    exact hbefore k hk.2 ha

omit [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω] in
private theorem firstHitAt_paths (X : ℕ → Ω → S) (B : Set S) (n : ℕ) :
    {ω | hittingAfter X B 0 ω = (n : WithTop ℕ)} =
      ⋃ u ∈ firstHitPaths B n, historyEvent X u := by
  classical
  ext ω
  constructor
  · intro hω
    obtain ⟨hB, hbefore⟩ := (firstHitAt_iff X B n ω).mp hω
    refine Set.mem_iUnion.mpr ⟨history X n ω, Set.mem_iUnion.mpr ⟨?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB, fun k => hbefore k k.isLt⟩
  · intro hω
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hω
    obtain ⟨huU, hEq⟩ := Set.mem_iUnion.mp hu
    have huFull : history X n ω = u := hEq
    obtain ⟨hB, hbefore⟩ := (Finset.mem_filter.mp huU).2
    apply (firstHitAt_iff X B n ω).mpr
    have he : X n ω = u (Fin.last n) := congrFun huFull (Fin.last n)
    refine ⟨he.symm ▸ hB, fun k hk => ?_⟩
    have he' : X k ω = u (⟨k, hk⟩ : Fin n).castSucc := congrFun huFull (⟨k, hk⟩ : Fin n).castSucc
    exact he'.symm ▸ hbefore ⟨k, hk⟩

private theorem firstHitAt_measurable (h : IsFiniteHomogeneousMarkov μ X P) (B : Set S) (n : ℕ) :
    MeasurableSet {ω | hittingAfter X B 0 ω = (n : WithTop ℕ)} := by
  rw [firstHitAt_paths]
  exact MeasurableSet.iUnion fun u =>
    MeasurableSet.iUnion fun _ =>
      (measurable_pi_lambda (history X n) (fun k => h.measurable_state k)) (measurableSet_singleton u)

private theorem atom_eq_sum_histories (h : IsFiniteHomogeneousMarkov μ X P) (B : Set S) (n : ℕ) :
    μ.real {ω | hittingAfter X B 0 ω = (n : WithTop ℕ)} =
      ∑ u ∈ firstHitPaths B n, μ.real (historyEvent X u) := by
  letI := h.probability
  rw [firstHitAt_paths]
  apply measureReal_biUnion_finset
  · intro u _ v _ huv
    exact Set.disjoint_left.mpr fun _ hu hv => huv
      ((show history X n _ = u from hu).symm.trans (show history X n _ = v from hv))
  · intro u _
    exact (measurable_pi_lambda (history X n) (fun k => h.measurable_state k)) (measurableSet_singleton u)
  · exact fun _ _ => measure_ne_top _ _

private theorem firstHitAt_eq_of_rows (h : IsFiniteHomogeneousMarkov μ X P)
    (h' : IsFiniteHomogeneousMarkov ν Y Q) (hstart : marginal μ X 0 = marginal ν Y 0)
    (B : Set S) (hrows : ∀ i ∉ B, ∀ j, P i j = Q i j) (n : ℕ) :
    μ.real {ω | hittingAfter X B 0 ω = (n : WithTop ℕ)} =
      ν.real {ω | hittingAfter Y B 0 ω = (n : WithTop ℕ)} := by
  classical
  rw [atom_eq_sum_histories h B n, atom_eq_sum_histories h' B n]
  apply Finset.sum_congr rfl
  intro u hu
  rw [h.path_probability n u, h'.path_probability n u, hstart]
  congr 1
  exact Finset.prod_congr rfl fun k _ => hrows (u k.castSucc) ((Finset.mem_filter.mp hu).2.2 k) _

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω] in
private theorem hittingAfter_top_event (X : ℕ → Ω → S) (B : Set S) :
    {ω | hittingAfter X B 0 ω = ⊤} = (⋃ n : ℕ, {ω | hittingAfter X B 0 ω = (n : WithTop ℕ)})ᶜ := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion]
  constructor
  · intro ht hn
    obtain ⟨n, hn⟩ := hn
    exact WithTop.coe_ne_top (hn.symm.trans ht)
  · intro h
    by_contra hne
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hne
    exact h ⟨n, hn.symm⟩

private theorem hittingAfter_measurable (h : IsFiniteHomogeneousMarkov μ X P) (B : Set S) :
    Measurable (hittingAfter X B 0) := by
  apply measurable_to_countable'
  intro t
  rcases eq_or_ne t ⊤ with rfl | ht
  · change MeasurableSet {ω | hittingAfter X B 0 ω = ⊤}
    rw [hittingAfter_top_event]
    exact (MeasurableSet.iUnion (firstHitAt_measurable h B)).compl
  · obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.mp ht
    exact firstHitAt_measurable h B n

private theorem probability_measure_on_enat_eq_of_finite_atoms {σ τ : Measure (WithTop ℕ)}
    [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
    (h : ∀ n : ℕ, σ {↑n} = τ {↑n}) : σ = τ := by
  have hu : ({(⊤ : WithTop ℕ)} : Set (WithTop ℕ))ᶜ = ⋃ n : ℕ, ({↑n} : Set (WithTop ℕ)) := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_iUnion, WithTop.ne_top_iff_exists]
    exact exists_congr fun n => eq_comm
  have hd : Pairwise (fun n m : ℕ => Disjoint ({↑n} : Set (WithTop ℕ)) {↑m}) := by
    intro n m hneq
    exact Set.disjoint_left.mpr fun _ hn hm => hneq
      (WithTop.coe_injective ((show _ = (n : WithTop ℕ) from hn).symm.trans (show _ = (m : WithTop ℕ) from hm)))
  have hcomp : σ ({⊤} : Set (WithTop ℕ))ᶜ = τ ({⊤} : Set (WithTop ℕ))ᶜ := by
    rw [hu, measure_iUnion hd (fun _ => measurableSet_singleton _),
      measure_iUnion hd (fun _ => measurableSet_singleton _)]
    simp only [h]
  apply Measure.ext_of_singleton
  intro t
  rcases eq_or_ne t ⊤ with rfl | ht
  · have hre : σ.real ({⊤} : Set (WithTop ℕ))ᶜ = τ.real ({⊤} : Set (WithTop ℕ))ᶜ :=
      congrArg ENNReal.toReal hcomp
    have hσ := measureReal_compl (μ := σ) ((measurableSet_singleton (⊤ : WithTop ℕ)).compl)
    have hτ := measureReal_compl (μ := τ) ((measurableSet_singleton (⊤ : WithTop ℕ)).compl)
    rw [compl_compl, probReal_univ, hre] at hσ
    rw [compl_compl, probReal_univ] at hτ
    have he : σ.real {⊤} = τ.real {⊤} := hσ.trans hτ.symm
    rw [← ofReal_measureReal (measure_ne_top σ {⊤}), he, ofReal_measureReal (measure_ne_top τ {⊤})]
  · obtain ⟨n, rfl⟩ := WithTop.ne_top_iff_exists.mp ht
    exact h n

/-- Changing only the transition rows of target states preserves the entire first-hitting law. -/
theorem first_hit_law_eq_of_rows (h : IsFiniteHomogeneousMarkov μ X P)
    (h' : IsFiniteHomogeneousMarkov ν Y Q) (hstart : marginal μ X 0 = marginal ν Y 0)
    (B : Set S) (hrows : ∀ i ∉ B, ∀ j, P i j = Q i j) :
    μ.map (hittingAfter X B 0) = ν.map (hittingAfter Y B 0) := by
  letI := h.probability
  letI := h'.probability
  letI : IsProbabilityMeasure (μ.map (hittingAfter X B 0)) :=
    Measure.isProbabilityMeasure_map (hittingAfter_measurable h B).aemeasurable
  letI : IsProbabilityMeasure (ν.map (hittingAfter Y B 0)) :=
    Measure.isProbabilityMeasure_map (hittingAfter_measurable h' B).aemeasurable
  apply probability_measure_on_enat_eq_of_finite_atoms
  intro n
  rw [Measure.map_apply (hittingAfter_measurable h B) (measurableSet_singleton _),
    Measure.map_apply (hittingAfter_measurable h' B) (measurableSet_singleton _)]
  change μ {ω | hittingAfter X B 0 ω = (n : WithTop ℕ)} =
    ν {ω | hittingAfter Y B 0 ω = (n : WithTop ℕ)}
  rw [← ofReal_measureReal (measure_ne_top μ _), ← ofReal_measureReal (measure_ne_top ν _),
    firstHitAt_eq_of_rows h h' hstart B hrows n]

/-- The nonnegative, possibly infinite expectation is preserved with the whole hitting law. -/
theorem lintegral_first_hit_eq_of_rows (h : IsFiniteHomogeneousMarkov μ X P)
    (h' : IsFiniteHomogeneousMarkov ν Y Q) (hstart : marginal μ X 0 = marginal ν Y 0)
    (B : Set S) (hrows : ∀ i ∉ B, ∀ j, P i j = Q i j) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X B 0 ω) ∂μ) =
      ∫⁻ ω, ENat.toENNReal (hittingAfter Y B 0 ω) ∂ν := by
  let f (t : WithTop ℕ) : ℝ≥0∞ := ENat.toENNReal t
  have hm : @Measurable (WithTop ℕ) ℝ≥0∞ WithTop.instMeasurableSpace inferInstance f :=
    measurable_of_countable f
  change (∫⁻ ω, f (hittingAfter X B 0 ω) ∂μ) = ∫⁻ ω, f (hittingAfter Y B 0 ω) ∂ν
  rw [← lintegral_map (μ := μ) hm (hittingAfter_measurable h B),
    ← lintegral_map (μ := ν) hm (hittingAfter_measurable h' B), first_hit_law_eq_of_rows h h' hstart B hrows]

private theorem shifted_history_ae_eq (h : IsFiniteHomogeneousMarkov μ X P) (i : S)
    (hstart : marginal μ X 0 = pointMass i) (t : ℕ) (u : Fin (t + 1) → S) :
    historyEvent (fun k => X (k + 1)) u =ᵐ[μ] historyEvent X (Fin.cons i u) := by
  filter_upwards [ae_initial_state h i hstart] with ω hω
  apply propext
  change (history (fun k => X (k + 1)) t ω = u) ↔ (history X (t + 1) ω = Fin.cons i u)
  constructor
  · intro hu
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · exact hω
    · exact congrFun hu j
  · intro hu
    funext k
    exact congrFun hu k.succ

/-- Dropping the initial coordinate of a point-started homogeneous chain gives a homogeneous
chain with the same transition matrix. Its initial law is the old time-one marginal. -/
theorem IsFiniteHomogeneousMarkov.shift_one_of_point_start
    (h : IsFiniteHomogeneousMarkov μ X P) (i : S) (hstart : marginal μ X 0 = pointMass i) :
    IsFiniteHomogeneousMarkov μ (fun k => X (k + 1)) P := by
  refine ⟨h.probability, fun n => h.measurable_state (n + 1), h.stochastic, ?_⟩
  intro t u j hp
  let Z := fun k => X (k + 1)
  have he := shifted_history_ae_eq h i hstart t u
  have hj : (historyEvent Z u ∩ stateEvent Z (t + 1) j : Set Ω) =ᵐ[μ]
      (historyEvent X (Fin.cons i u) ∩ stateEvent X (t + 2) j : Set Ω) := by
    filter_upwards [he] with ω hω
    exact congrArg (fun q : Prop => q ∧ ω ∈ stateEvent X (t + 2) j) hω
  rw [measureReal_congr he] at hp
  change μ.real (historyEvent Z u ∩ stateEvent Z (t + 1) j) / μ.real (historyEvent Z u) = _
  rw [measureReal_congr hj, measureReal_congr he]
  simpa only [← Fin.succ_last, Fin.cons_succ] using h.conditional (t + 1) (Fin.cons i u) j hp

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω] in
/-- A hit with the search started at time one is one step plus the hit in the shifted path. -/
theorem hittingAfter_one_eq_shift (X : ℕ → Ω → S) (B : Set S) (ω : Ω) :
    hittingAfter X B 1 ω = hittingAfter (fun k => X (k + 1)) B 0 ω + 1 := by
  let T := hittingAfter (fun k => X (k + 1)) B 0 ω
  change hittingAfter X B 1 ω = T + 1
  rcases eq_or_ne T ⊤ with ht | hnt
  · rw [ht, WithTop.top_add]
    apply hittingAfter_eq_top_iff.mpr
    intro j hj hb
    have he : j - 1 + 1 = j := Nat.sub_add_cancel hj
    exact (hittingAfter_eq_top_iff.mp ht) (j - 1) (Nat.zero_le _) (by simpa only [he] using hb)
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hnt
    have hmem := hittingAfter_mem_set_of_ne_top hnt
    change X (T.untopA + 1) ω ∈ B at hmem
    rw [← hn] at hmem
    have hhit : X (n + 1) ω ∈ B := by simpa using hmem
    rw [← hn]
    change hittingAfter X B 1 ω = (n : WithTop ℕ) + (↑(1 : ℕ))
    have hadd : (n : WithTop ℕ) + (↑(1 : ℕ)) = (↑(n + 1) : WithTop ℕ) :=
      (WithTop.coe_add n (1 : ℕ)).symm
    rw [hadd]
    apply le_antisymm (hittingAfter_le_of_mem (by omega : 1 ≤ n + 1) hhit)
    apply not_lt.mp
    intro ht
    obtain ⟨k, hk, hb⟩ := hittingAfter_lt_iff.mp ht
    have hk₁ : 1 ≤ k := hk.1
    have hk₂ : k < n + 1 := hk.2
    have hkn : k - 1 < n := by omega
    have hs : ((k - 1 : ℕ) : WithTop ℕ) < T := by
      rw [← hn]
      exact WithTop.coe_lt_coe.mpr hkn
    have hbad := notMem_of_lt_hittingAfter (u := fun j => X (j + 1)) (s := B) (ω := ω) hs (Nat.zero_le _)
    apply hbad
    change X (k - 1 + 1) ω ∈ B
    rwa [Nat.sub_add_cancel hk₁]

omit [MeasurableSingletonClass S] in
/-- The positive-time hitting expectation is one plus the expectation after discarding the
initial observation. -/
theorem IsFiniteHomogeneousMarkov.lintegral_hittingAfter_one_eq_shift
    (h : IsFiniteHomogeneousMarkov μ X P) (B : Set S) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X B 1 ω) ∂μ) =
      1 + ∫⁻ ω, ENat.toENNReal (hittingAfter (fun k => X (k + 1)) B 0 ω) ∂μ := by
  letI := h.probability
  have hf : (fun ω => ENat.toENNReal (hittingAfter X B 1 ω)) = fun ω =>
      1 + ENat.toENNReal (hittingAfter (fun k => X (k + 1)) B 0 ω) := by
    funext ω
    rw [hittingAfter_one_eq_shift]
    exact (ENat.toENNReal_add _ 1).trans (by rw [ENat.toENNReal_one, add_comm])
  rw [hf, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

section ReflectingExample

/-- The reflected three-cell chain moves from either endpoint back to the middle. -/
noncomputable def reflectedThreeCell : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1/2, 0, 1/2; 0, 1, 0]

/-- Only the right endpoint is changed to an absorbing state. -/
noncomputable def rightAbsorbingThreeCell : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1/2, 0, 1/2; 0, 0, 1]

theorem reflectedThreeCell_stochastic : reflectedThreeCell ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [reflectedThreeCell, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
  · intro i
    fin_cases i <;> norm_num [reflectedThreeCell, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]

theorem rightAbsorbingThreeCell_stochastic : rightAbsorbingThreeCell ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [rightAbsorbingThreeCell, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
  · intro i
    fin_cases i <;> norm_num [rightAbsorbingThreeCell, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]

theorem rightAbsorbingThreeCell_isAbsorbingSet : IsAbsorbingSet rightAbsorbingThreeCell {2} := by
  refine ⟨⟨2, rfl⟩, ?_, ?_⟩
  · intro a ha
    have he : a = (2 : Fin 3) := ha
    subst a
    rfl
  · intro i hi
    fin_cases i
    · exact ⟨2, by decide, 2, rfl, 1, by norm_num [rightAbsorbingThreeCell],
        2, by norm_num [rightAbsorbingThreeCell, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail], rfl⟩
    · exact ⟨1, Nat.one_pos, 2, rfl, 2, by norm_num [rightAbsorbingThreeCell,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail], rfl⟩
    · exact (hi rfl).elim

private theorem right_endpoint_rows (i : Fin 3) (hi : i ∉ ({2} : Set (Fin 3))) (j : Fin 3) :
    reflectedThreeCell i j = rightAbsorbingThreeCell i j := by
  fin_cases i
  · rfl
  · rfl
  · exact (hi rfl).elim

private theorem rightAbsorbing_update_zero (f : Fin 3 → ℝ) : (rightAbsorbingThreeCell *ᵥ f) 0 = f 1 := by
  norm_num [rightAbsorbingThreeCell, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem rightAbsorbing_update_middle (f : Fin 3 → ℝ) :
    (rightAbsorbingThreeCell *ᵥ f) 1 = (1/2) * f 0 + (1/2) * f 2 := by
  norm_num [rightAbsorbingThreeCell, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

variable {Space : Fin 3 → Type*} [∀ i : Fin 3, MeasurableSpace (Space i)]
variable (laws : ∀ i, Measure (Space i)) (chains : ∀ i, ℕ → Space i → Fin 3)

/-- Actual nonnegative hitting means at the three point starts of the altered chain. -/
theorem rightAbsorbingThreeCell_expectations
    (h : ∀ i, IsFiniteHomogeneousMarkov (laws i) (chains i) rightAbsorbingThreeCell)
    (hstart : ∀ i, marginal (laws i) (chains i) 0 = pointMass i) (i : Fin 3) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter (chains i) {2} 0 ω) ∂laws i) = ![4,3,0] i := by
  let m := meanFirstHit laws chains {2}
  obtain ⟨hfin, hb, hs⟩ := mean_first_step laws chains rightAbsorbingThreeCell_stochastic
    rightAbsorbingThreeCell_isAbsorbingSet h hstart
  have hm2 : m 2 = 0 := hb 2 rfl
  have hz : m 0 = 1 + (rightAbsorbingThreeCell *ᵥ m) 0 := hs 0 (by decide)
  have ho : m 1 = 1 + (rightAbsorbingThreeCell *ᵥ m) 1 := hs 1 (by decide)
  rw [rightAbsorbing_update_zero] at hz
  rw [rightAbsorbing_update_middle, hm2] at ho
  have hm0 : m 0 = 4 := by linarith
  have hm1 : m 1 = 3 := by linarith
  rw [← ENNReal.ofReal_toReal (hfin i).ne]
  change ENNReal.ofReal (m i) = _
  fin_cases i
  · norm_num [hm0]
  · norm_num [hm1]
  · change ENNReal.ofReal (m 2) = 0
    rw [hm2, ENNReal.ofReal_zero]

variable {μ : Measure Ω} {X : ℕ → Ω → Fin 3}

/-- The original reflected chain has the same actual means of the first hit of the right end. -/
theorem reflectedThreeCell_hitting_expectation (h : IsFiniteHomogeneousMarkov μ X reflectedThreeCell)
    (i : Fin 3) (hi : marginal μ X 0 = pointMass i) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X {2} 0 ω) ∂μ) = ![4,3,0] i := by
  let law (j : Fin 3) := chainMeasure rightAbsorbingThreeCell rightAbsorbingThreeCell_stochastic
    (pointMass j) (pointMass_isProbabilityRow j)
  let chain (_ : Fin 3) := fun n (w : ℕ → Fin 3) => w n
  have hQ (j : Fin 3) : IsFiniteHomogeneousMarkov (law j) (chain j) rightAbsorbingThreeCell ∧
      marginal (law j) (chain j) 0 = pointMass j :=
    chainMeasure_spec rightAbsorbingThreeCell rightAbsorbingThreeCell_stochastic
      (pointMass j) (pointMass_isProbabilityRow j)
  have he := lintegral_first_hit_eq_of_rows h (hQ i).1 (hi.trans (hQ i).2.symm) {2} right_endpoint_rows
  exact he.trans (rightAbsorbingThreeCell_expectations law chain (fun j => (hQ j).1) (fun j => (hQ j).2) i)

/-- The first strictly positive return to the right endpoint has actual mean four. -/
theorem reflectedThreeCell_positive_return (h : IsFiniteHomogeneousMarkov μ X reflectedThreeCell)
    (hi : marginal μ X 0 = pointMass 2) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X {2} 1 ω) ∂μ) = 4 := by
  have hshift := h.shift_one_of_point_start 2 hi
  have hmiddle : marginal μ (fun n => X (n + 1)) 0 = pointMass 1 := by
    funext j
    change marginal μ X 1 j = pointMass 1 j
    rw [h.marginal_from_state 2 hi, pow_one]
    fin_cases j <;> norm_num [reflectedThreeCell, pointMass, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
  rw [h.lintegral_hittingAfter_one_eq_shift {2}, reflectedThreeCell_hitting_expectation hshift 1 hmiddle]
  norm_num

end ReflectingExample

end MathLibrary.StochasticProcesses
