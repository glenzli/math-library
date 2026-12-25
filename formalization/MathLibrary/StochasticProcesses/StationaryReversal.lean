import MathLibrary.StochasticProcesses.FirstStep

/-!
# Stationary reversal of finite Markov chains

A reversed record is a finite window of the actual process. Its initial law is the
last marginal of the original window, and its transition probabilities are obtained
by reversing the stationary flows. Rows at states of zero mass can be chosen freely.
-/

open Finset MeasureTheory
open scoped BigOperators Matrix MeasureTheory

namespace MathLibrary.StochasticProcesses

/-- Detailed balance is symmetry of the joint masses of two successive states. -/
def DetailedBalance {S : Type*} (P : Matrix S S ℝ) (p : S → ℝ) : Prop :=
  ∀ i j, p i * P i j = p j * P j i

section Kernels

variable {S : Type*} [Fintype S] [DecidableEq S]
  {P R : Matrix S S ℝ} {p : S → ℝ}

/-- Any kernel with the reversed stationary flows preserves the stationary row. -/
theorem stationary_of_reverse_flow (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hp : IsProbabilityRow p) (hflow : ∀ i j, p i * R i j = p j * P j i) :
    IsStationaryRow R p := by
  refine ⟨hp, funext fun j => ?_⟩
  simp only [Matrix.vecMul, dotProduct]
  simp_rw [hflow _ j]
  rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hP, mul_one]

/-- Summing detailed balance proves stationarity, including for rows with zero entries. -/
theorem DetailedBalance.stationary (hb : DetailedBalance P p)
    (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsProbabilityRow p) :
    IsStationaryRow P p :=
  stationary_of_reverse_flow hP hp hb

omit [Fintype S] [DecidableEq S] in
/-- For a strictly positive constant row, detailed balance is matrix symmetry. -/
theorem detailedBalance_const_iff (c : ℝ) (hc : 0 < c) :
    DetailedBalance P (fun _ => c) ↔ P.transpose = P := by
  constructor
  · intro hb
    ext i j
    exact (mul_left_cancel₀ hc.ne' (hb i j)).symm
  · intro hs i j
    have he := congrFun (congrFun hs i) j
    exact congrArg (c * ·) he.symm

/-- Reverse the stationary flows. At a zero-mass state use a self-loop as one
arbitrary stochastic completion of that row. -/
noncomputable def reverseKernel (P : Matrix S S ℝ) (p : S → ℝ) : Matrix S S ℝ :=
  fun i j => if p i = 0 then pointMass i j else p j * P j i / p i

omit [Fintype S] in
theorem reverseKernel_of_pos (i j : S) (hi : 0 < p i) :
    reverseKernel P p i j = p j * P j i / p i := by
  simp [reverseKernel, hi.ne']

private theorem stationary_incoming_zero (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hp : IsStationaryRow P p) {i : S} (hi : p i = 0) (j : S) : p j * P j i = 0 := by
  have hsum : ∑ k, p k * P k i = 0 := by
    rw [← dotProduct, ← Matrix.vecMul, hp.2, hi]
  have hnonneg (k : S) : 0 ≤ p k * P k i :=
    mul_nonneg (hp.1.1 k) (Matrix.nonneg_of_mem_rowStochastic hP)
  apply le_antisymm _ (hnonneg j)
  exact hsum ▸ Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ j)

/-- The reverse kernel agrees with the transposed stationary flows at all states.
At a state of zero mass, all the corresponding incoming stationary masses vanish. -/
theorem reverseKernel_flow (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p)
    (i j : S) : p i * reverseKernel P p i j = p j * P j i := by
  by_cases hi : p i = 0
  · rw [hi, zero_mul, stationary_incoming_zero hP hp hi]
  · simp only [reverseKernel, hi, if_false]
    field_simp

theorem reverseKernel_stochastic (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p) :
    reverseKernel P p ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    by_cases hi : p i = 0
    · simpa [reverseKernel, hi] using (pointMass_isProbabilityRow i).1 j
    · simpa [reverseKernel, hi] using
        div_nonneg (mul_nonneg (hp.1.1 j) (Matrix.nonneg_of_mem_rowStochastic hP)) (hp.1.1 i)
  · intro i
    by_cases hi : p i = 0
    · simpa [reverseKernel, hi] using (pointMass_isProbabilityRow i).2
    · simp only [reverseKernel, hi, if_false]
      rw [← Finset.sum_div, ← dotProduct, ← Matrix.vecMul, hp.2, div_self hi]

theorem reverseKernel_stationary (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p) :
    IsStationaryRow (reverseKernel P p) p :=
  stationary_of_reverse_flow hP hp.1 (reverseKernel_flow hP hp)

/-- The flow identity determines every row of positive stationary mass. -/
theorem reverseKernel_row_unique (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p)
    (hflow : ∀ i j, p i * R i j = p j * P j i) (i : S) (hi : 0 < p i) :
    R i = reverseKernel P p i := by
  funext j
  exact mul_left_cancel₀ hi.ne' ((hflow i j).trans (reverseKernel_flow hP hp i j).symm)

/-- On full support, the reverse kernel equals the original exactly under detailed balance. -/
theorem reverseKernel_eq_self_iff (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p)
    (hpos : ∀ i, 0 < p i) : reverseKernel P p = P ↔ DetailedBalance P p := by
  constructor
  · intro he i j
    simpa only [he] using reverseKernel_flow hP hp i j
  · intro hb
    exact (funext fun i => reverseKernel_row_unique hP hp hb i (hpos i)).symm

/-- Reversed flows are preserved by taking powers of both kernels. -/
theorem reverse_flow_pow (hflow : ∀ i j, p i * R i j = p j * P j i)
    (n : ℕ) (i j : S) : p i * (R ^ n) i j = p j * (P ^ n) j i := by
  induction n generalizing i j with
  | zero => by_cases hij : i = j <;> simp [hij, Ne.symm]
  | succ n ih =>
    simp only [pow_succ R, pow_succ' P, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc
      p i * ((R ^ n) i k * R k j) = (p i * (R ^ n) i k) * R k j := by ring
      _ = (p k * R k j) * (P ^ n) k i := by rw [ih]; ring
      _ = p j * (P j k * (P ^ n) k i) := by rw [hflow]; ring

/-- On full support, reversing a sampled kernel commutes with taking its power. -/
theorem reverseKernel_pow (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p)
    (hpos : ∀ i, 0 < p i) (n : ℕ) :
    reverseKernel (P ^ n) p = (reverseKernel P p) ^ n := by
  ext i j
  rw [reverseKernel_of_pos _ _ (hpos i)]
  exact (div_eq_iff (hpos i).ne').mpr (by
    simpa only [mul_comm ((reverseKernel P p ^ n) i j) (p i)] using
      (reverse_flow_pow (reverseKernel_flow hP hp) n i j).symm)

end Kernels

section Records

variable {S Ω : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : ℕ → Ω → S} {P R : Matrix S S ℝ} {p : S → ℝ}

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace Ω] in
private theorem state_eq_of_history_eq {n t : ℕ} (ht : t ≤ n) {ω ν : Ω}
    (he : history X n ω = history X n ν) : X t ω = X t ν :=
  congrFun he ⟨t, Nat.lt_succ_of_le ht⟩

/-- The event that the states at the selected times equal a given record. -/
def selectedEvent {A B : Type*} (X : ℕ → A → B) {n : ℕ}
    (times : Fin (n + 1) → ℕ) (u : Fin (n + 1) → B) : Set A :=
  {ω | ∀ k, X (times k) ω = u k}

omit [Fintype S] [DecidableEq S] in
private theorem selectedEvent_measurable (hX : ∀ t, Measurable (X t))
    {n : ℕ} (times : Fin (n + 1) → ℕ) (u : Fin (n + 1) → S) :
    MeasurableSet (selectedEvent X times u) := by
  let record (ω : Ω) (k : Fin (n + 1)) := X (times k) ω
  have he : selectedEvent X times u = record ⁻¹' {u} := by
    ext ω
    exact ⟨fun hw => funext hw, fun hw k => congrFun (show record ω = u from hw) k⟩
  have hm : Measurable record := measurable_pi_lambda _ fun k => hX (times k)
  rw [he]
  exact hm (measurableSet_singleton u)

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace Ω] in
private theorem selectedEvent_snoc {n : ℕ} (times : Fin (n + 2) → ℕ) (u : Fin (n + 2) → S) :
    selectedEvent X times u =
      selectedEvent X (fun k : Fin (n + 1) => times k.castSucc) (fun k => u k.castSucc) ∩
      stateEvent X (times (Fin.last (n + 1))) (u (Fin.last (n + 1))) := by
  ext ω
  exact ⟨fun h => ⟨fun k => h k.castSucc, h (Fin.last (n + 1))⟩,
    fun ⟨hpre, hlast⟩ k => Fin.lastCases hlast (fun k => hpre k) k⟩

private theorem past_event_one_step (h : IsFiniteHomogeneousMarkov μ X P)
    {A : Set Ω} {t : ℕ} {i : S}
    (hdet : ∀ ⦃ω ν⦄, history X t ω = history X t ν → ω ∈ A → ν ∈ A)
    (hi : A ⊆ stateEvent X t i) (j : S) :
    μ.real (A ∩ stateEvent X (t + 1) j) = μ.real A * P i j := by
  classical
  letI := h.probability
  let U : Finset (Fin (t + 1) → S) :=
    Finset.univ.filter fun v => ∃ ω ∈ A, history X t ω = v
  have hsub {v : Fin (t + 1) → S} (hv : v ∈ U) : historyEvent X v ⊆ A := by
    obtain ⟨ν, hν, hn⟩ := (Finset.mem_filter.mp hv).2
    intro ω hω
    exact hdet (hn.trans (show history X t ω = v from hω).symm) hν
  have hlast {v : Fin (t + 1) → S} (hv : v ∈ U) : v (Fin.last t) = i := by
    obtain ⟨ν, hν, hn⟩ := (Finset.mem_filter.mp hv).2
    rw [← hn]
    exact hi hν
  have hsplit (B : Set Ω) :
      A ∩ B = ⋃ v ∈ U, historyEvent X v ∩ B := by
    ext ω
    constructor
    · intro hω
      exact Set.mem_iUnion.mpr ⟨history X t ω, Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω, hω.1, rfl⟩, rfl, hω.2⟩⟩
    · intro hω
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hω
      obtain ⟨hU, he, hB⟩ := Set.mem_iUnion.mp hv
      exact ⟨hsub hU he, hB⟩
  have hsum (B : Set Ω) (hB : MeasurableSet B) :
      μ.real (A ∩ B) = ∑ v ∈ U, μ.real (historyEvent X v ∩ B) := by
    rw [hsplit, measureReal_biUnion_finset]
    · intro v _ w _ hne
      apply Set.disjoint_left.mpr
      intro ω hv hw
      exact hne ((show history X t ω = v from hv.1).symm.trans
        (show history X t ω = w from hw.1))
    · intro v _
      have hh : Measurable (history X t) :=
        measurable_pi_lambda _ fun k => h.measurable_state k
      exact (hh (measurableSet_singleton v)).inter hB
  have hj : MeasurableSet (stateEvent X (t + 1) j) :=
    h.measurable_state _ (measurableSet_singleton j)
  rw [hsum _ hj]
  have ha := hsum Set.univ MeasurableSet.univ
  simp only [Set.inter_univ] at ha
  rw [ha, Finset.sum_mul]
  exact Finset.sum_congr rfl fun v hv => by rw [h.history_next, hlast hv]

/-- A Markov chain's transition over a gap of length `n`, joint with an event determined
by the observed history through time `t` and fixing its last state. -/
theorem IsFiniteHomogeneousMarkov.past_event_future_state
    (h : IsFiniteHomogeneousMarkov μ X P) {A : Set Ω} {t : ℕ} {i : S}
    (hmeas : MeasurableSet A)
    (hdet : ∀ ⦃ω ν⦄, history X t ω = history X t ν → ω ∈ A → ν ∈ A)
    (hi : A ⊆ stateEvent X t i) (n : ℕ) (j : S) :
    μ.real (A ∩ stateEvent X (t + n) j) = μ.real A * (P ^ n) i j := by
  letI := h.probability
  induction n generalizing j with
  | zero =>
    by_cases he : i = j
    · subst j
      simp [Set.inter_eq_left.mpr hi]
    · have hnull : A ∩ stateEvent X t j = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hw
        exact he ((show X t ω = i from hi hw.1).symm.trans hw.2)
      simp [hnull, he]
  | succ n ih =>
    let part (k : S) := A ∩ stateEvent X (t + n) k
    have hpmeas (k : S) : MeasurableSet (part k) :=
      hmeas.inter (h.measurable_state _ (measurableSet_singleton _))
    have hpdet (k : S) : ∀ ⦃ω ν⦄, history X (t + n) ω = history X (t + n) ν →
        ω ∈ part k → ν ∈ part k := by
      intro ω ν he hw
      refine ⟨hdet (funext fun a => state_eq_of_history_eq (by omega : (a : ℕ) ≤ t + n) he)
        hw.1, ?_⟩
      change X (t + n) ν = k
      exact (state_eq_of_history_eq le_rfl he).symm.trans hw.2
    have hsplit : A ∩ stateEvent X (t + n.succ) j =
        ⋃ k : S, part k ∩ stateEvent X (t + n + 1) j := by
      ext ω
      constructor
      · intro hw
        exact Set.mem_iUnion.mpr ⟨X (t + n) ω, ⟨hw.1, rfl⟩, hw.2⟩
      · intro hw
        obtain ⟨_, hk⟩ := Set.mem_iUnion.mp hw
        exact ⟨hk.1.1, hk.2⟩
    rw [hsplit, measureReal_iUnion_fintype]
    · simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by
        rw [past_event_one_step h (hpdet k) Set.inter_subset_right, show part k = _ from rfl,
          ih k, mul_assoc]
    · intro k l hne
      exact Set.disjoint_left.mpr fun ω hk hl =>
        hne ((show X (t + n) ω = k from hk.1.2).symm.trans hl.1.2)
    · exact fun k => (hpmeas k).inter (h.measurable_state _ (measurableSet_singleton _))

/-- The joint law at any increasing list of observation times. Each gap contributes a power of
the transition kernel. The weak monotonicity also permits repeated times. -/
theorem IsFiniteHomogeneousMarkov.selected_path_probability (h : IsFiniteHomogeneousMarkov μ X P)
    (n : ℕ) (times : Fin (n + 1) → ℕ) (ht : Monotone times) (u : Fin (n + 1) → S) :
    μ.real (selectedEvent X times u) = marginal μ X (times 0) (u 0) *
      ∏ k : Fin n, (P ^ (times k.succ - times k.castSucc)) (u k.castSucc) (u k.succ) := by
  induction n with
  | zero =>
    have hzero : selectedEvent X times u = stateEvent X (times 0) (u 0) := by
      ext ω
      refine ⟨fun hω => hω 0, fun hω k => ?_⟩
      have hk : k = 0 := Fin.ext (by omega)
      rwa [hk]
    simp [hzero, marginal]
  | succ n ih =>
    let timePrefix (k : Fin (n + 1)) := times k.castSucc
    let recordPrefix (k : Fin (n + 1)) := u k.castSucc
    let t := timePrefix (Fin.last n)
    let s := times (Fin.last (n + 1))
    have hmon : Monotone timePrefix := fun _ _ hab => ht hab
    have hts : t ≤ s := ht (Fin.le_last _)
    let A := selectedEvent X timePrefix recordPrefix
    have hdet : ∀ ⦃ω ν⦄, history X t ω = history X t ν → ω ∈ A → ν ∈ A := by
      intro ω ν he hw k
      exact (state_eq_of_history_eq (hmon (Fin.le_last k)) he).symm.trans (hw k)
    have hi : A ⊆ stateEvent X t (recordPrefix (Fin.last n)) := fun _ hw => hw (Fin.last n)
    have hnext := h.past_event_future_state (selectedEvent_measurable h.measurable_state _ _)
      hdet hi (s - t) (u (Fin.last (n + 1)))
    rw [Nat.add_sub_of_le hts] at hnext
    rw [selectedEvent_snoc, hnext, ih timePrefix hmon recordPrefix, Fin.prod_univ_castSucc,
      mul_assoc]
    rfl

/-- The actual chain has its initial stationary law at every frame. -/
theorem IsFiniteHomogeneousMarkov.stationary_marginal (h : IsFiniteHomogeneousMarkov μ X P)
    (hp : IsStationaryRow P p) (hstart : marginal μ X 0 = p) (t : ℕ) :
    marginal μ X t = p := by
  have hstat := h.stationary_iff_constant
  rw [hstart] at hstat
  exact hstat.mp hp t

/-- The backward adjacent conditional probability, whenever the conditioning
marginal is positive, is the forward joint mass divided by that marginal. -/
theorem IsFiniteHomogeneousMarkov.backward_adjacent_ratio (h : IsFiniteHomogeneousMarkov μ X P)
    (t : ℕ) (i j : S) :
    μ.real (stateEvent X (t + 1) i ∩ stateEvent X t j) / marginal μ X (t + 1) i =
      marginal μ X t j * P j i / marginal μ X (t + 1) i := by
  rw [Set.inter_comm, h.state_next]

/-- Read the original record backwards from time `N`. Statements about the window
only use reversed times at most `N`. -/
def reverseWindow {A B : Type*} (X : ℕ → A → B) (N t : ℕ) : A → B :=
  X (N - t)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem reverse_weighted_path
    (hflow : ∀ i j, p i * R i j = p j * P j i)
    (n : ℕ) (d : Fin n → ℕ) (u : Fin (n + 1) → S) :
    p (u 0) * (∏ k : Fin n, (R ^ d k) (u k.castSucc) (u k.succ)) =
      p (u (Fin.last n)) * ∏ k : Fin n, (P ^ d k) (u k.succ) (u k.castSucc) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    let v (k : Fin (n + 1)) := u k.succ
    let e (k : Fin n) := d k.succ
    let a := ∏ k : Fin n, (R ^ e k) (v k.castSucc) (v k.succ)
    let b := ∏ k : Fin n, (P ^ e k) (v k.succ) (v k.castSucc)
    let edge := (P ^ d 0) (v 0) (u 0)
    change p (u 0) * ((R ^ d 0) (u 0) (v 0) * a) =
      p (v (Fin.last n)) * (edge * b)
    calc
      _ = (p (v 0) * edge) * a := by
        rw [← mul_assoc, reverse_flow_pow hflow]
      _ = (p (v 0) * a) * edge := by ring
      _ = _ := by
        rw [show p (v 0) * a = p (v (Fin.last n)) * b from ih e v]
        ring

/-- Arbitrary selected frames of the actual reversed window have the path law of
`R` started from `p`, if `R` has the reversed stationary flows. -/
theorem IsFiniteHomogeneousMarkov.reversed_selected_path_of_flow
    (h : IsFiniteHomogeneousMarkov μ X P) (hp : IsStationaryRow P p)
    (hstart : marginal μ X 0 = p) (hflow : ∀ i j, p i * R i j = p j * P j i)
    (N n : ℕ) (times : Fin (n + 1) → ℕ) (ht : Monotone times) (hN : ∀ k, times k ≤ N)
    (u : Fin (n + 1) → S) :
    μ.real (selectedEvent (reverseWindow X N) times u) =
      p (u 0) * ∏ k : Fin n, (R ^ (times k.succ - times k.castSucc)) (u k.castSucc) (u k.succ) := by
  let forwardTimes (k : Fin (n + 1)) := N - times k.rev
  let forwardStates (k : Fin (n + 1)) := u k.rev
  have hforward : Monotone forwardTimes := fun i j hij =>
    Nat.sub_le_sub_left (ht (Fin.rev_le_rev.mpr hij)) N
  have he : selectedEvent (reverseWindow X N) times u = selectedEvent X forwardTimes forwardStates := by
    ext ω
    exact ⟨fun hω k => hω k.rev,
      fun hω k => by simpa only [forwardTimes, forwardStates, Fin.rev_rev] using hω k.rev⟩
  let gap (k : Fin n) := times k.succ - times k.castSucc
  let weight (k : Fin n) := (P ^ gap k) (u k.succ) (u k.castSucc)
  have hweight (k : Fin n) : (P ^ (forwardTimes k.succ - forwardTimes k.castSucc))
      (forwardStates k.castSucc) (forwardStates k.succ) = weight k.rev := by
    have hlow := ht (show k.rev.castSucc ≤ k.rev.succ from Nat.le_succ _)
    have hhigh := hN k.rev.succ
    have hgap : N - times k.rev.castSucc - (N - times k.rev.succ) = gap k.rev := by
      dsimp only [gap]
      omega
    simp only [forwardTimes, forwardStates, Fin.rev_succ, Fin.rev_castSucc, hgap, weight]
  have hprod : (∏ k : Fin n, (P ^ (forwardTimes k.succ - forwardTimes k.castSucc))
        (forwardStates k.castSucc) (forwardStates k.succ)) = ∏ k : Fin n, weight k := by
    calc
      _ = ∏ k : Fin n, weight k.rev := Finset.prod_congr rfl fun k _ => hweight k
      _ = _ := (show Function.Involutive (Fin.rev : Fin n → Fin n) from Fin.rev_rev).bijective.prod_comp weight
  rw [he, h.selected_path_probability n forwardTimes hforward forwardStates,
    h.stationary_marginal hp hstart, hprod]
  change p (u ((0 : Fin (n + 1)).rev)) * (∏ k : Fin n, weight k) = _
  rw [Fin.rev_zero]
  exact (reverse_weighted_path hflow n gap u).symm

/-- Stationary reversal at arbitrary selected times inside the finite window. -/
theorem IsFiniteHomogeneousMarkov.reversed_selected_path
    (h : IsFiniteHomogeneousMarkov μ X P) (hp : IsStationaryRow P p)
    (hstart : marginal μ X 0 = p) (N n : ℕ) (times : Fin (n + 1) → ℕ)
    (ht : Monotone times) (hN : ∀ k, times k ≤ N) (u : Fin (n + 1) → S) :
    μ.real (selectedEvent (reverseWindow X N) times u) = p (u 0) *
      ∏ k : Fin n, (reverseKernel P p ^ (times k.succ - times k.castSucc)) (u k.castSucc) (u k.succ) :=
  h.reversed_selected_path_of_flow hp hstart (reverseKernel_flow h.stochastic hp) N n times ht hN u

/-- The last original frame, and each other frame in the reversed window, have law `p`. -/
theorem IsFiniteHomogeneousMarkov.reversed_marginal
    (h : IsFiniteHomogeneousMarkov μ X P) (hp : IsStationaryRow P p)
    (hstart : marginal μ X 0 = p) (N t : ℕ) : marginal μ (reverseWindow X N) t = p :=
  h.stationary_marginal hp hstart (N - t)

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace Ω] in
private theorem selectedEvent_eq_historyEvent (X : ℕ → Ω → S) {n : ℕ} (u : Fin (n + 1) → S) :
    selectedEvent X Fin.val u = historyEvent X u := by
  ext ω
  exact ⟨fun hw => funext hw, fun hw k => congrFun (show history X n ω = u from hw) k⟩

/-- Complete or prefix records of a reversed window, including records of zero mass. -/
theorem IsFiniteHomogeneousMarkov.reversed_history_probability
    (h : IsFiniteHomogeneousMarkov μ X P) (hp : IsStationaryRow P p)
    (hstart : marginal μ X 0 = p) (hflow : ∀ i j, p i * R i j = p j * P j i)
    {N n : ℕ} (hn : n ≤ N) (u : Fin (n + 1) → S) :
    μ.real (historyEvent (reverseWindow X N) u) = p (u 0) *
      ∏ k : Fin n, R (u k.castSucc) (u k.succ) := by
  rw [← selectedEvent_eq_historyEvent]
  have he := h.reversed_selected_path_of_flow hp hstart hflow N n Fin.val
    (fun _ _ hab => hab) (fun k => (Nat.le_of_lt_succ k.isLt).trans hn) u
  simpa only [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_cancel_left, pow_one] using he

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace Ω] in
private theorem historyEvent_snoc' (X : ℕ → Ω → S) {t : ℕ} (u : Fin (t + 1) → S) (j : S) :
    historyEvent X (Fin.snoc u j) = historyEvent X u ∩ stateEvent X (t + 1) j := by
  ext ω
  simp only [historyEvent, stateEvent, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
    Set.mem_inter_iff]
  exact ⟨fun hw => ⟨fun k => by simpa only [Fin.snoc_castSucc] using hw k.castSucc,
      by simpa only [Fin.snoc_last] using hw (Fin.last (t + 1))⟩,
    fun ⟨hpre, hlast⟩ k => Fin.lastCases
      (by simpa only [Fin.snoc_last] using hlast)
      (fun k => by simpa only [Fin.snoc_castSucc] using hpre k) k⟩

/-- On a positive-probability reversed prefix, one additional frame has the same
conditional transition at every time strictly within the window. -/
theorem IsFiniteHomogeneousMarkov.reversed_history_conditional
    (h : IsFiniteHomogeneousMarkov μ X P) (hp : IsStationaryRow P p)
    (hstart : marginal μ X 0 = p) (hflow : ∀ i j, p i * R i j = p j * P j i)
    {N t : ℕ} (ht : t < N) (u : Fin (t + 1) → S) (j : S)
    (hu : 0 < μ.real (historyEvent (reverseWindow X N) u)) :
    μ.real (historyEvent (reverseWindow X N) u ∩ stateEvent (reverseWindow X N) (t + 1) j) /
      μ.real (historyEvent (reverseWindow X N) u) = R (u (Fin.last t)) j := by
  apply (div_eq_iff hu.ne').mpr
  rw [← historyEvent_snoc', h.reversed_history_probability hp hstart hflow (by omega : t + 1 ≤ N),
    h.reversed_history_probability hp hstart hflow ht.le, Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_apply_zero, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  ring

/-- The stationary one-step backward conditional law on a state with positive mass. -/
theorem IsFiniteHomogeneousMarkov.stationary_backward_adjacent
    (h : IsFiniteHomogeneousMarkov μ X P) (hp : IsStationaryRow P p)
    (hstart : marginal μ X 0 = p) (t : ℕ) (i j : S) (hi : 0 < p i) :
    μ.real (stateEvent X (t + 1) i ∩ stateEvent X t j) / marginal μ X (t + 1) i =
      reverseKernel P p i j := by
  rw [h.backward_adjacent_ratio, h.stationary_marginal hp hstart t,
    h.stationary_marginal hp hstart (t + 1), reverseKernel_of_pos _ _ hi]

end Records

section Reversibility

variable {S Ω : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : ℕ → Ω → S} {P : Matrix S S ℝ} {p : S → ℝ}

/-- Equality in distribution of the actual record and its reversal, at every finite horizon. -/
def HasReversibleRecords {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (X : ℕ → A → B) : Prop :=
  ∀ N, μ.map (history X N) = μ.map (history (reverseWindow X N) N)

omit [DecidableEq S] in
theorem hasReversibleRecords_iff_atoms [IsFiniteMeasure μ] (hX : ∀ t, Measurable (X t)) :
    HasReversibleRecords μ X ↔
      ∀ N (u : Fin (N + 1) → S), μ.real (historyEvent X u) =
        μ.real (historyEvent (reverseWindow X N) u) := by
  unfold HasReversibleRecords
  apply forall_congr'
  intro N
  rw [ext_iff_measureReal_singleton]
  apply forall_congr'
  intro u
  have hmeas : Measurable (history X N) := measurable_pi_lambda _ fun k => hX k
  have hrev : Measurable (history (reverseWindow X N) N) :=
    measurable_pi_lambda _ fun k => hX (N - k)
  rw [map_measureReal_apply hmeas (measurableSet_singleton u),
    map_measureReal_apply hrev (measurableSet_singleton u)]
  rfl

/-- For the chain actually started in stationarity, all finite records have the
same law under reversal exactly when the one-step stationary flows are symmetric. -/
theorem IsFiniteHomogeneousMarkov.reversible_records_iff
    (h : IsFiniteHomogeneousMarkov μ X P) (hp : IsStationaryRow P p)
    (hstart : marginal μ X 0 = p) : HasReversibleRecords μ X ↔ DetailedBalance P p := by
  letI := h.probability
  rw [hasReversibleRecords_iff_atoms h.measurable_state]
  constructor
  · intro hrecords i j
    have he := hrecords 1 ![i, j]
    rw [h.path_probability, hstart, h.reversed_history_probability hp hstart
      (reverseKernel_flow h.stochastic hp) le_rfl] at he
    have he' : p i * P i j = p i * reverseKernel P p i j := by
      simpa [Fin.prod_univ_one, Fin.isValue] using he
    exact he'.trans (reverseKernel_flow h.stochastic hp i j)
  · intro hb N u
    rw [h.path_probability, hstart, h.reversed_history_probability hp hstart hb le_rfl]

/-- In stationarity, testing symmetry of the actual law of two adjacent frames
at any chosen time is equivalent to detailed balance. -/
theorem IsFiniteHomogeneousMarkov.adjacent_symmetry_iff
    (h : IsFiniteHomogeneousMarkov μ X P) (hp : IsStationaryRow P p)
    (hstart : marginal μ X 0 = p) (t : ℕ) :
    (∀ i j, μ.real (stateEvent X t i ∩ stateEvent X (t + 1) j) =
      μ.real (stateEvent X t j ∩ stateEvent X (t + 1) i)) ↔ DetailedBalance P p := by
  simp only [h.state_next, h.stationary_marginal hp hstart, DetailedBalance]

end Reversibility

section ZeroMassExample

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 2}

private theorem closed_zero_detailedBalance (q : ℝ) :
    DetailedBalance (twoState 0 q) (pointMass (0 : Fin 2)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [pointMass, twoState]

/-- Every stochastic completion with the first row fixed at `(1,0)` preserves the
point mass at zero. This includes the original kernel with second row `(1,0)`. -/
theorem closed_zero_stationary (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    IsStationaryRow (twoState 0 q) (pointMass (0 : Fin 2)) :=
  (closed_zero_detailedBalance q).stationary (twoState_stochastic (by simp) hq)
    (pointMass_isProbabilityRow 0)

/-- The actual record is almost surely all zero, simultaneously at every time. -/
theorem closed_zero_records (h : IsFiniteHomogeneousMarkov μ X (twoState 0 1))
    (hstart : marginal μ X 0 = pointMass 0) : ∀ᵐ ω ∂μ, ∀ t, X t ω = 0 := by
  filter_upwards [ae_initial_state h 0 hstart, h.ae_stays_at_absorbing_state] with ω hzero hstay
  exact fun t => hstay 0 (by norm_num [twoState]) 0 t (Nat.zero_le t) hzero

private theorem closed_zero_reverse_flow (q : ℝ) (i j : Fin 2) :
    pointMass 0 i * twoState 0 q i j = pointMass 0 j * twoState 0 1 j i := by
  fin_cases i <;> fin_cases j <;> norm_num [pointMass, twoState]

/-- Every choice of the free row gives a concrete chain from the point mass at zero
whose finite record law is the same as the actual reversed record. -/
theorem closed_zero_reverse_law (h : IsFiniteHomogeneousMarkov μ X (twoState 0 1))
    (hstart : marginal μ X 0 = pointMass 0) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) (N : ℕ) :
    μ.map (history (reverseWindow X N) N) =
      (chainMeasure (twoState 0 q) (twoState_stochastic (by simp) hq) (pointMass 0)
        (pointMass_isProbabilityRow 0)).map (history (fun t (ω : ℕ → Fin 2) => ω t) N) := by
  let qstoch := twoState_stochastic (a := 0) (by simp) hq
  let ν := chainMeasure (twoState 0 q) qstoch (pointMass 0) (pointMass_isProbabilityRow 0)
  let Y (t : ℕ) (ω : ℕ → Fin 2) := ω t
  change μ.map (history (reverseWindow X N) N) = ν.map (history Y N)
  obtain ⟨hY, hY0⟩ := chainMeasure_spec (twoState 0 q) qstoch (pointMass 0)
    (pointMass_isProbabilityRow 0)
  letI := h.probability
  letI : IsProbabilityMeasure ν := hY.probability
  apply ext_iff_measureReal_singleton.mpr
  intro u
  have hmeas : Measurable (history (reverseWindow X N) N) :=
    measurable_pi_lambda _ fun k => h.measurable_state (N - k)
  have hymeas : Measurable (history Y N) :=
    measurable_pi_lambda _ fun k => hY.measurable_state k
  rw [map_measureReal_apply hmeas (measurableSet_singleton u),
    map_measureReal_apply hymeas (measurableSet_singleton u)]
  change μ.real (historyEvent (reverseWindow X N) u) = ν.real (historyEvent Y u)
  rw [h.reversed_history_probability (closed_zero_stationary 1 (by simp)) hstart
    (closed_zero_reverse_flow q) le_rfl, hY.path_probability, hY0]

/-- The exhibited kernels have genuinely different second rows as the parameter varies. -/
theorem closed_zero_free_row (q : ℝ) :
    twoState 0 q 1 0 = q ∧ twoState 0 q 1 1 = 1 - q := by
  simp [twoState]

end ZeroMassExample

end MathLibrary.StochasticProcesses
