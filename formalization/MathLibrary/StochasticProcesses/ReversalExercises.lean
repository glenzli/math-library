import MathLibrary.StochasticProcesses.StationaryReversal

/-!
# Exact reversal exercises

Three-state stationary reversal is computed for actual path laws. A separate
two-state example concerns a chain whose initial law is away from stationarity.
-/

open Finset MeasureTheory
open scoped BigOperators Matrix MeasureTheory

namespace MathLibrary.StochasticProcesses

section WeightedThree

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 3}

noncomputable def weightedThreeKernel : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/4,1/2,1/4;1/5,2/5,2/5;1/3,1/6,1/2]

noncomputable def weightedThreeStationary : Fin 3 → ℝ := ![4/15,5/15,6/15]

noncomputable def weightedThreeFlow : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/15,2/15,1/15;1/15,2/15,2/15;2/15,1/15,3/15]

noncomputable def weightedThreeReverse : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/4,1/4,1/2;2/5,2/5,1/5;1/6,1/3,1/2]

theorem weightedThreeKernel_stochastic : weightedThreeKernel ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [weightedThreeKernel, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
  · intro i
    fin_cases i <;> norm_num [weightedThreeKernel, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]

theorem weightedThree_flow_eq (i j : Fin 3) :
    weightedThreeStationary i * weightedThreeKernel i j = weightedThreeFlow i j := by
  fin_cases i <;> fin_cases j <;> norm_num [weightedThreeStationary, weightedThreeKernel,
    weightedThreeFlow, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem weightedThree_stationary : IsStationaryRow weightedThreeKernel weightedThreeStationary := by
  constructor
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num [weightedThreeStationary, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    · norm_num [weightedThreeStationary, Fin.sum_univ_three, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail]
  · funext j
    simp only [Matrix.vecMul, dotProduct, weightedThree_flow_eq]
    fin_cases j <;> norm_num [weightedThreeStationary, weightedThreeFlow, Fin.sum_univ_three,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem weightedThree_stationary_pos (i : Fin 3) : 0 < weightedThreeStationary i := by
  fin_cases i <;> norm_num [weightedThreeStationary, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem weightedThree_reverse : reverseKernel weightedThreeKernel weightedThreeStationary =
    weightedThreeReverse := by
  ext i j
  rw [reverseKernel_of_pos i j (weightedThree_stationary_pos i), weightedThree_flow_eq]
  fin_cases i <;> fin_cases j <;> norm_num [weightedThreeStationary, weightedThreeFlow,
    weightedThreeReverse, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem weightedThree_adjacent_mass (h : IsFiniteHomogeneousMarkov μ X weightedThreeKernel)
    (hstart : marginal μ X 0 = weightedThreeStationary) (t : ℕ) (i j : Fin 3) :
    μ.real (stateEvent X t i ∩ stateEvent X (t + 1) j) = weightedThreeFlow i j := by
  rw [h.state_next, h.stationary_marginal weightedThree_stationary hstart, weightedThree_flow_eq]

theorem weightedThree_record_probabilities (h : IsFiniteHomogeneousMarkov μ X weightedThreeKernel)
    (hstart : marginal μ X 0 = weightedThreeStationary) :
    μ.real (historyEvent X (![0,2,1] : Fin 3 → Fin 3)) = 1/90 ∧
      μ.real (historyEvent (reverseWindow X 2) (![0,2,1] : Fin 3 → Fin 3)) = 2/45 ∧
      μ.real (historyEvent X (![1,2,0] : Fin 3 → Fin 3)) = 2/45 := by
  have hflow := reverseKernel_flow weightedThreeKernel_stochastic weightedThree_stationary
  rw [h.path_probability, h.reversed_history_probability weightedThree_stationary hstart hflow
    (show 2 ≤ 2 from le_rfl), h.path_probability, hstart, weightedThree_reverse]
  norm_num [weightedThreeStationary, weightedThreeKernel, weightedThreeReverse, Fin.prod_univ_succ,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem weightedThree_not_reversible (h : IsFiniteHomogeneousMarkov μ X weightedThreeKernel)
    (hstart : marginal μ X 0 = weightedThreeStationary) : ¬ HasReversibleRecords μ X := by
  rw [h.reversible_records_iff weightedThree_stationary hstart]
  intro hb
  have he := hb 0 1
  rw [weightedThree_flow_eq, weightedThree_flow_eq] at he
  norm_num [weightedThreeFlow] at he

end WeightedThree

section Nonstationary

variable {S Ω : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
  [MeasurableSingletonClass S] [MeasurableSpace Ω]
  {μ : Measure Ω} {X : ℕ → Ω → S} {P : Matrix S S ℝ}

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace Ω] in
private theorem reverseWindow_two_history_eq (X : ℕ → Ω → S) (i j : S) :
    historyEvent (reverseWindow X 2) (![i,j] : Fin 2 → S) =
      stateEvent X 1 j ∩ stateEvent X 2 i := by
  ext ω
  simp only [historyEvent, history, stateEvent, Set.mem_preimage, Set.mem_singleton_iff,
    funext_iff, Set.mem_inter_iff]
  constructor
  · exact fun h => ⟨h 1, h 0⟩
  · rintro ⟨hj,hi⟩ k
    fin_cases k
    · exact hi
    · exact hj

omit [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace Ω] in
private theorem reverseWindow_two_history_append (X : ℕ → Ω → S) (i j k : S) :
    historyEvent (reverseWindow X 2) (![i,j] : Fin 2 → S) ∩
      stateEvent (reverseWindow X 2) 2 k = historyEvent X (![k,j,i] : Fin 3 → S) := by
  rw [reverseWindow_two_history_eq]
  ext ω
  simp only [historyEvent, history, stateEvent, Set.mem_preimage, Set.mem_singleton_iff,
    funext_iff, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨hj, hi⟩, hk⟩ t
    fin_cases t
    · exact hk
    · exact hj
    · exact hi
  · exact fun h => ⟨⟨h 1, h 2⟩, h 0⟩

/-- A two-transition reversed window has the Markov conditional property at its second
step even away from stationarity. The conditional transition uses the corresponding
two actual forward marginals. -/
theorem IsFiniteHomogeneousMarkov.reverseWindow_two_conditional (h : IsFiniteHomogeneousMarkov μ X P)
    (i j k : S) (hpos : 0 < μ.real (historyEvent (reverseWindow X 2) (![i,j] : Fin 2 → S))) :
    μ.real (historyEvent (reverseWindow X 2) (![i,j] : Fin 2 → S) ∩
        stateEvent (reverseWindow X 2) 2 k) /
      μ.real (historyEvent (reverseWindow X 2) (![i,j] : Fin 2 → S)) =
      marginal μ X 0 k * P k j / marginal μ X 1 j := by
  rw [reverseWindow_two_history_eq, h.state_next] at hpos
  have hP : P j i ≠ 0 := by
    intro he
    rw [he, mul_zero] at hpos
    exact (lt_irrefl _ hpos).elim
  rw [reverseWindow_two_history_append, reverseWindow_two_history_eq, h.state_next,
    h.path_probability]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change marginal μ X 0 k * (P k j * P j i) / (marginal μ X 1 j * P j i) =
    marginal μ X 0 k * P k j / marginal μ X 1 j
  rw [← mul_assoc, mul_div_mul_right _ _ hP]

/-- In the three-frame reverse window both conditional transitions depend only on
the latest observed state, with a kernel allowed to depend on the reversed time. -/
theorem IsFiniteHomogeneousMarkov.reverseWindow_two_markov_ratios (h : IsFiniteHomogeneousMarkov μ X P)
    (t : ℕ) (ht : t < 2) (u : Fin (t + 1) → S) (j : S)
    (hpos : 0 < μ.real (historyEvent (reverseWindow X 2) u)) :
    μ.real (historyEvent (reverseWindow X 2) u ∩ stateEvent (reverseWindow X 2) (t + 1) j) /
      μ.real (historyEvent (reverseWindow X 2) u) =
      marginal μ X (1 - t) j * P j (u (Fin.last t)) / marginal μ X (2 - t) (u (Fin.last t)) := by
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  · have he : historyEvent (reverseWindow X 2) u = stateEvent X 2 (u 0) := by
      ext ω
      constructor
      · exact fun hu => congrFun (show history (reverseWindow X 2) 0 ω = u from hu) 0
      · intro hu
        change history (reverseWindow X 2) 0 ω = u
        funext k
        have hk : k = 0 := Fin.ext (by omega)
        rw [hk]
        exact hu
    rw [he]
    exact h.backward_adjacent_ratio 1 (u 0) j
  · have he : u = ![u 0,u 1] := by
      funext k
      fin_cases k <;> rfl
    rw [he] at hpos ⊢
    exact h.reverseWindow_two_conditional (u 0) (u 1) j hpos

end Nonstationary

section NonstationaryExample

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 2}

noncomputable def lazySymmetricTwo : Matrix (Fin 2) (Fin 2) ℝ := twoState (1/4) (1/4)

noncomputable def offStationaryStart : Fin 2 → ℝ := ![3/4,1/4]

theorem lazySymmetricTwo_stochastic : lazySymmetricTwo ∈ Matrix.rowStochastic ℝ (Fin 2) :=
  twoState_stochastic (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])

theorem offStationaryStart_probability : IsProbabilityRow offStationaryStart := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [offStationaryStart]
  · norm_num [offStationaryStart, Fin.sum_univ_two]

/-- The initial row used for the reversed example is not stationary for the symmetric kernel. -/
theorem offStationaryStart_not_stationary : ¬ IsStationaryRow lazySymmetricTwo offStationaryStart := by
  intro hs
  have he := congrFun hs.2 (0 : Fin 2)
  norm_num [offStationaryStart, lazySymmetricTwo, twoState,
    Matrix.vecMul, dotProduct, Fin.sum_univ_two] at he

theorem lazySymmetricTwo_balance : DetailedBalance lazySymmetricTwo (fun _ => 1/2) := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [lazySymmetricTwo,twoState]

theorem lazySymmetricTwo_stationary :
    IsStationaryRow lazySymmetricTwo (fun _ => 1/2) :=
  lazySymmetricTwo_balance.stationary lazySymmetricTwo_stochastic
    ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩

theorem lazySymmetricTwo_reversible (h : IsFiniteHomogeneousMarkov μ X lazySymmetricTwo)
    (hstart : marginal μ X 0 = fun _ => 1/2) : HasReversibleRecords μ X :=
  (h.reversible_records_iff lazySymmetricTwo_stationary hstart).mpr lazySymmetricTwo_balance

theorem lazySymmetricTwo_offStationary_marginals (h : IsFiniteHomogeneousMarkov μ X lazySymmetricTwo)
    (hstart : marginal μ X 0 = offStationaryStart) :
    marginal μ X 1 = ![5/8,3/8] ∧ marginal μ X 2 = ![9/16,7/16] := by
  have h₁ : marginal μ X 1 = ![5/8,3/8] := by
    rw [h.marginal_succ, hstart]
    ext i
    fin_cases i <;> norm_num [offStationaryStart,lazySymmetricTwo,twoState,
      Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  refine ⟨h₁, ?_⟩
  rw [h.marginal_succ, h₁]
  ext i
  fin_cases i <;> norm_num [lazySymmetricTwo,twoState,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

theorem lazySymmetricTwo_backward_ratios (h : IsFiniteHomogeneousMarkov μ X lazySymmetricTwo)
    (hstart : marginal μ X 0 = offStationaryStart) :
    let Y := reverseWindow X 2
    μ.real (stateEvent Y 0 0 ∩ stateEvent Y 1 1) / marginal μ Y 0 0 = 1/6 ∧
      μ.real (stateEvent Y 1 0 ∩ stateEvent Y 2 1) / marginal μ Y 1 0 = 1/10 := by
  obtain ⟨h₁, h₂⟩ := lazySymmetricTwo_offStationary_marginals h hstart
  change
    μ.real (stateEvent X 2 0 ∩ stateEvent X 1 1) / marginal μ X 2 0 = 1/6 ∧
      μ.real (stateEvent X 1 0 ∩ stateEvent X 0 1) / marginal μ X 1 0 = 1/10
  rw [h.backward_adjacent_ratio 1, h.backward_adjacent_ratio 0, hstart, h₂, h₁]
  norm_num [offStationaryStart,lazySymmetricTwo,twoState]


/-- All reversed two-frame histories in the given example have positive probability. -/
theorem lazySymmetricTwo_backward_pair_positive (h : IsFiniteHomogeneousMarkov μ X lazySymmetricTwo)
    (hstart : marginal μ X 0 = offStationaryStart) (i j : Fin 2) :
    0 < μ.real (historyEvent (reverseWindow X 2) (![i,j] : Fin 2 → Fin 2)) := by
  rw [reverseWindow_two_history_eq, h.state_next, (lazySymmetricTwo_offStationary_marginals h hstart).1]
  fin_cases i <;> fin_cases j <;> norm_num [lazySymmetricTwo,twoState]

/-- Two stochastic matrices describe the actual reversed conditional transitions. -/
theorem lazySymmetricTwo_backward_markov (h : IsFiniteHomogeneousMarkov μ X lazySymmetricTwo)
    (hstart : marginal μ X 0 = offStationaryStart) :
    ∃ K : ℕ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ t < 2, K t ∈ Matrix.rowStochastic ℝ (Fin 2)) ∧
        ∀ t : ℕ, t < 2 → ∀ (u : Fin (t + 1) → Fin 2) (j : Fin 2),
          0 < μ.real (historyEvent (reverseWindow X 2) u) →
          μ.real (historyEvent (reverseWindow X 2) u ∩ stateEvent (reverseWindow X 2) (t + 1) j) /
            μ.real (historyEvent (reverseWindow X 2) u) = K t (u (Fin.last t)) j := by
  let K (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
    fun i j => marginal μ X (1 - t) j * lazySymmetricTwo j i / marginal μ X (2 - t) i
  refine ⟨K, ?_, fun t ht u j hp => h.reverseWindow_two_markov_ratios t ht u j hp⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := lazySymmetricTwo_offStationary_marginals h hstart
  rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
  · have hK : K 0 = !![5/6,1/6;5/14,9/14] := by
      ext i j
      change (marginal μ X 1 j * lazySymmetricTwo j i / marginal μ X 2 i) = _
      rw [h₁,h₂]
      fin_cases i <;> fin_cases j <;> norm_num [lazySymmetricTwo,twoState]
    rw [hK, Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> norm_num [Fin.sum_univ_two]
  · have hK : K 1 = !![9/10,1/10;1/2,1/2] := by
      ext i j
      change (marginal μ X 0 j * lazySymmetricTwo j i / marginal μ X 1 i) = _
      rw [h₁,hstart]
      fin_cases i <;> fin_cases j <;> norm_num [offStationaryStart,lazySymmetricTwo,twoState]
    rw [hK, Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- Already on these two transitions a single matrix cannot fit all one-state conditionals. -/
theorem lazySymmetricTwo_backward_no_shared_transition (h : IsFiniteHomogeneousMarkov μ X lazySymmetricTwo)
    (hstart : marginal μ X 0 = offStationaryStart) :
    let Y := reverseWindow X 2
    ¬ ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, ∀ t < 2, ∀ i j,
      0 < marginal μ Y t i →
      μ.real (stateEvent Y t i ∩ stateEvent Y (t + 1) j) / marginal μ Y t i = Q i j := by
  dsimp only
  rintro ⟨Q,hQ⟩
  obtain ⟨h₁,h₂⟩ := lazySymmetricTwo_offStationary_marginals h hstart
  obtain ⟨hfirst,hsecond⟩ := lazySymmetricTwo_backward_ratios h hstart
  have hpos0 : 0 < marginal μ (reverseWindow X 2) 0 0 := by
    change 0 < marginal μ X 2 0
    rw [h₂]
    norm_num
  have hpos1 : 0 < marginal μ (reverseWindow X 2) 1 0 := by
    change 0 < marginal μ X 1 0
    rw [h₁]
    norm_num
  rw [hQ 0 (by norm_num) 0 1 hpos0] at hfirst
  rw [hQ 1 (by norm_num) 0 1 hpos1] at hsecond
  norm_num [hfirst] at hsecond

end NonstationaryExample

end MathLibrary.StochasticProcesses
