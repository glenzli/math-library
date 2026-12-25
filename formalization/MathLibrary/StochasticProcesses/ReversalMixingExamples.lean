import MathLibrary.StochasticProcesses.StationaryReversal
import MathLibrary.StochasticProcesses.UniformMixing

/-!
# Mixing and stationary reversibility

Total-variation mixing concerns every initial row. Reversibility concerns
finite records of a process started from a stationary law.
-/

open Filter Finset MeasureTheory
open scoped BigOperators Matrix MeasureTheory Topology

namespace MathLibrary.StochasticProcesses

section Mixing

variable {S : Type*} [Fintype S] [DecidableEq S]
  {P : Matrix S S ℝ} {p : S → ℝ}

/-- Every probability row approaches the given stationary row in total variation. -/
def MixesTo (P : Matrix S S ℝ) (p : S → ℝ) : Prop :=
  IsStationaryRow P p ∧ ∀ q, IsProbabilityRow q →
    Tendsto (fun n : ℕ => tvDistance (q ᵥ* P ^ n) p) atTop (𝓝 0)

omit [DecidableEq S] in
private theorem probabilityRow_nonempty (hp : IsProbabilityRow p) : Nonempty S := by
  rcases isEmpty_or_nonempty S with h | h
  · letI := h
    have hsum := hp.2
    simp at hsum
  · exact h

theorem mixesTo_iff_coordinates (hP : P ∈ Matrix.rowStochastic ℝ S) :
    MixesTo P p ↔ IsStationaryRow P p ∧
      ∀ q, IsProbabilityRow q → ∀ i, Tendsto (fun n : ℕ => (q ᵥ* P ^ n) i) atTop (𝓝 (p i)) := by
  constructor
  · rintro ⟨hp, hmix⟩
    letI := probabilityRow_nonempty hp.1
    refine ⟨hp, fun q hq i => ?_⟩
    have hcoord (n : ℕ) : |(q ᵥ* P ^ n) i - p i| ≤ tvDistance (q ᵥ* P ^ n) p := by
      simpa only [Finset.sum_singleton] using
        abs_event_mass_sub_le_tvDistance (probabilityRow_vecMul hq (pow_mem hP n)) hp.1 {i}
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hmix q hq)
      (fun _ => abs_nonneg _) hcoord
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun q hq => tvDistance_tendsto_zero_of_coordinates _ _ (h q hq)⟩

/-- One positive matrix power forces mixing from every initial row. -/
theorem mixesTo_of_power_positive (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsStationaryRow P p)
    {m : ℕ} (hm : 0 < m) (hpos : ∀ i j, 0 < (P ^ m) i j) : MixesTo P p := by
  letI := probabilityRow_nonempty hp.1
  obtain ⟨j⟩ := probabilityRow_nonempty hp.1
  have hδ := (dobrushin_lt_one_iff (pow_mem hP m)).mpr (fun i k => ⟨j,hpos i j,hpos k j⟩)
  exact ⟨hp, fun q hq => tvDistance_stationary_tendsto_zero hP hq hp hm hδ⟩

theorem IsFiniteHomogeneousMarkov.marginal_mixesTo
    {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure Ω} {X : ℕ → Ω → S} (h : IsFiniteHomogeneousMarkov μ X P) (hmix : MixesTo P p) :
    Tendsto (fun n : ℕ => tvDistance (marginal μ X n) p) atTop (𝓝 0) := by
  have he : (fun n => tvDistance (marginal μ X n) p) =
      fun n => tvDistance (marginal μ X 0 ᵥ* P ^ n) p :=
    funext fun n => congrArg (fun q => tvDistance q p) (h.marginal_eq_pow n)
  rw [he]
  exact hmix.2 _ (h.marginal_isProbabilityRow 0)

end Mixing

noncomputable def directedThreeCycle : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,1,0;0,0,1;1,0,0]

noncomputable def directedThreeUniform : Fin 3 → ℝ := fun _ => 1/3

theorem directedThreeCycle_stochastic : directedThreeCycle ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [directedThreeCycle, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro i
    fin_cases i <;>
      norm_num [directedThreeCycle, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem directedThreeCycle_stationary : IsStationaryRow directedThreeCycle directedThreeUniform := by
  refine ⟨⟨fun _ => by norm_num [directedThreeUniform],
    by norm_num [directedThreeUniform, Fin.sum_univ_three]⟩, funext fun j => ?_⟩
  fin_cases j <;> norm_num [directedThreeCycle, directedThreeUniform, Matrix.vecMul,
    dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem directedThreeCycle_reverse : reverseKernel directedThreeCycle directedThreeUniform =
    !![0,0,1;1,0,0;0,1,0] := by
  ext i j
  rw [reverseKernel_of_pos i j (by norm_num [directedThreeUniform] : 0 < directedThreeUniform i)]
  fin_cases i <;> fin_cases j <;>
    norm_num [directedThreeCycle, directedThreeUniform, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem directedThreeCycle_entries (i j : Fin 3) :
    directedThreeCycle i j = if j = i + 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> rfl

theorem directedThreeCycle_cube : directedThreeCycle ^ 3 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pow_succ, Matrix.mul_apply,
    directedThreeCycle, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem directedThreeCycle_not_mixing : ¬ MixesTo directedThreeCycle directedThreeUniform := by
  intro hm
  have h := ((mixesTo_iff_coordinates directedThreeCycle_stochastic).mp hm).2
    (pointMass (0 : Fin 3)) (pointMass_isProbabilityRow 0) 0
  have hT : Tendsto (fun k : ℕ => 3*k) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    change k ≤ 3 * k
    omega
  have hL := h.comp hT
  have he : (fun k : ℕ => (pointMass 0 ᵥ* directedThreeCycle ^ (3*k)) 0) = fun _ => (1 : ℝ) := by
    funext k
    rw [pow_mul, directedThreeCycle_cube, one_pow, Matrix.vecMul_one]
    simp [pointMass]
  change Tendsto (fun k : ℕ => (pointMass 0 ᵥ* directedThreeCycle ^ (3*k)) 0)
    atTop (𝓝 (directedThreeUniform 0)) at hL
  rw [he] at hL
  have hbad := tendsto_nhds_unique hL (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  norm_num [directedThreeUniform] at hbad

section Actual

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 3}

/-- Almost every actual path advances at each step. Reading any finite window
backwards makes every observed transition a backward step on the cycle. -/
theorem directedThreeCycle_orientation (h : IsFiniteHomogeneousMarkov μ X directedThreeCycle) :
    ∀ᵐ ω ∂μ, (∀ t, X (t + 1) ω = X t ω + 1) ∧
      ∀ N t, t < N → reverseWindow X N (t + 1) ω = reverseWindow X N t ω - 1 := by
  letI := h.probability
  have hforward : ∀ᵐ ω ∂μ, ∀ t, X (t + 1) ω = X t ω + 1 := by
    apply ae_all_iff.mpr
    intro t
    let bad (z : {a : Fin 3 × Fin 3 // a.2 ≠ a.1 + 1}) : Set Ω :=
      stateEvent X t z.1.1 ∩ stateEvent X (t + 1) z.1.2
    have hzero (z : {a : Fin 3 × Fin 3 // a.2 ≠ a.1 + 1}) : μ (bad z) = 0 := by
      apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      change μ.real (stateEvent X t z.1.1 ∩ stateEvent X (t + 1) z.1.2) = 0
      rw [h.state_next, directedThreeCycle_entries, if_neg z.2, mul_zero]
    apply ae_iff.mpr
    refine measure_mono_null ?_ (measure_iUnion_null hzero)
    intro ω hω
    have he : X (t + 1) ω ≠ X t ω + 1 := hω
    let z : {a : Fin 3 × Fin 3 // a.2 ≠ a.1 + 1} := ⟨(X t ω, X (t + 1) ω), he⟩
    exact Set.mem_iUnion.mpr ⟨z, show ω ∈ bad z from ⟨rfl,rfl⟩⟩
  filter_upwards [hforward] with ω hf
  refine ⟨hf, fun N t ht => ?_⟩
  have hh := hf (N - (t + 1))
  have he : N - (t + 1) + 1 = N - t := by omega
  rw [he] at hh
  exact eq_sub_iff_add_eq.mpr hh.symm

theorem directedThreeCycle_directions (h : IsFiniteHomogeneousMarkov μ X directedThreeCycle)
    (hstart : marginal μ X 0 = directedThreeUniform) :
    μ.real (historyEvent X (![0,1] : Fin 2 → Fin 3)) = 1/3 ∧
      μ.real (historyEvent (reverseWindow X 1) (![0,1] : Fin 2 → Fin 3)) = 0 := by
  have hflow := reverseKernel_flow directedThreeCycle_stochastic directedThreeCycle_stationary
  rw [h.path_probability, hstart, h.reversed_history_probability directedThreeCycle_stationary hstart hflow (show 1 ≤ 1 from le_rfl),
    directedThreeCycle_reverse]
  norm_num [Fin.prod_univ_one, directedThreeCycle, directedThreeUniform]

theorem directedThreeCycle_not_reversible (h : IsFiniteHomogeneousMarkov μ X directedThreeCycle)
    (hstart : marginal μ X 0 = directedThreeUniform) : ¬ HasReversibleRecords μ X := by
  intro hrev
  letI := h.probability
  have he := ((hasReversibleRecords_iff_atoms h.measurable_state).mp hrev) 1 ![0,1]
  obtain ⟨hF,hR⟩ := directedThreeCycle_directions h hstart
  rw [hF,hR] at he
  norm_num at he

theorem directedThreeCycle_actual_returns (h : IsFiniteHomogeneousMarkov μ X directedThreeCycle)
    (hstart : marginal μ X 0 = pointMass 0) (k : ℕ) : marginal μ X (3*k) 0 = 1 := by
  rw [h.marginal_from_state 0 hstart, pow_mul, directedThreeCycle_cube, one_pow]
  simp

end Actual

/-- A directed cycle which may wait at zero. -/
noncomputable def stickyThreeCycle : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2/3,1/3,0;0,0,1;1,0,0]

noncomputable def stickyThreeStationary : Fin 3 → ℝ := ![3/5,1/5,1/5]

theorem stickyThreeCycle_stochastic : stickyThreeCycle ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [stickyThreeCycle, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro i
    fin_cases i <;>
      norm_num [stickyThreeCycle, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem stickyThreeCycle_stationary : IsStationaryRow stickyThreeCycle stickyThreeStationary := by
  constructor
  · refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> norm_num [stickyThreeStationary, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    · norm_num [stickyThreeStationary, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · funext j
    fin_cases j <;> norm_num [stickyThreeCycle, stickyThreeStationary, Matrix.vecMul,
      dotProduct, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem stickyThreeCycle_square :
    stickyThreeCycle ^ 2 = !![4/9,2/9,1/3;1,0,0;2/3,1/3,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_apply,
    stickyThreeCycle, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem stickyThreeCycle_four_positive (i j : Fin 3) : 0 < (stickyThreeCycle ^ 4) i j := by
  rw [show stickyThreeCycle ^ 4 = (stickyThreeCycle ^ 2) ^ 2 from pow_mul stickyThreeCycle 2 2,
    stickyThreeCycle_square]
  fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem stickyThreeCycle_mixes : MixesTo stickyThreeCycle stickyThreeStationary :=
  mixesTo_of_power_positive stickyThreeCycle_stochastic stickyThreeCycle_stationary (by norm_num)
    stickyThreeCycle_four_positive

section StickyActual

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 3}

theorem stickyThreeCycle_adjacent_asymmetry (h : IsFiniteHomogeneousMarkov μ X stickyThreeCycle)
    (hstart : marginal μ X 0 = stickyThreeStationary) (t : ℕ) :
    μ.real (stateEvent X t 0 ∩ stateEvent X (t + 1) 1) = 1/5 ∧
      μ.real (stateEvent X t 1 ∩ stateEvent X (t + 1) 0) = 0 := by
  simp only [h.state_next, h.stationary_marginal stickyThreeCycle_stationary hstart t]
  norm_num [stickyThreeCycle, stickyThreeStationary]

theorem stickyThreeCycle_not_reversible (h : IsFiniteHomogeneousMarkov μ X stickyThreeCycle)
    (hstart : marginal μ X 0 = stickyThreeStationary) : ¬ HasReversibleRecords μ X := by
  rw [h.reversible_records_iff stickyThreeCycle_stationary hstart]
  intro hbal
  have he := hbal 0 1
  norm_num [stickyThreeCycle, stickyThreeStationary] at he

end StickyActual

/-- The chain on a three-point line with positive holding probabilities. -/
noncomputable def threeLineHold : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/2,1/2,0;1/4,1/4,1/2;0,2/3,1/3]

noncomputable def threeLineHoldStationary : Fin 3 → ℝ := ![2/9,4/9,3/9]

theorem threeLineHold_stochastic : threeLineHold ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [threeLineHold, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro i
    fin_cases i <;>
      norm_num [threeLineHold, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

noncomputable def threeLineHoldFlow : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/9,1/9,0;1/9,1/9,2/9;0,2/9,1/9]

private theorem threeLineHold_flow (i j : Fin 3) :
    threeLineHoldStationary i * threeLineHold i j = threeLineHoldFlow i j := by
  fin_cases i <;> fin_cases j <;> norm_num [threeLineHold, threeLineHoldStationary, threeLineHoldFlow,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem threeLineHold_detailedBalance : DetailedBalance threeLineHold threeLineHoldStationary := by
  intro i j
  rw [threeLineHold_flow, threeLineHold_flow]
  fin_cases i <;> fin_cases j <;>
    norm_num [threeLineHoldFlow, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem threeLineHold_stationary : IsStationaryRow threeLineHold threeLineHoldStationary := by
  apply threeLineHold_detailedBalance.stationary threeLineHold_stochastic
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [threeLineHoldStationary, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · norm_num [threeLineHoldStationary, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem threeLineHold_asymmetric : threeLineHold 0 1 = 1/2 ∧ threeLineHold 1 0 = 1/4 := by
  norm_num [threeLineHold]

theorem threeLineHold_square_positive (i j : Fin 3) : 0 < (threeLineHold ^ 2) i j := by
  fin_cases i <;> fin_cases j <;> norm_num [pow_two, Matrix.mul_apply, threeLineHold,
    Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem threeLineHold_mixes : MixesTo threeLineHold threeLineHoldStationary :=
  mixesTo_of_power_positive threeLineHold_stochastic threeLineHold_stationary (by norm_num)
    threeLineHold_square_positive

section LineHoldActual

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 3}

theorem threeLineHold_adjacent_flow (h : IsFiniteHomogeneousMarkov μ X threeLineHold)
    (hstart : marginal μ X 0 = threeLineHoldStationary) (t : ℕ) (i j : Fin 3) :
    μ.real (stateEvent X t i ∩ stateEvent X (t + 1) j) = threeLineHoldFlow i j := by
  rw [h.state_next, h.stationary_marginal threeLineHold_stationary hstart t, threeLineHold_flow]

theorem threeLineHold_reversible (h : IsFiniteHomogeneousMarkov μ X threeLineHold)
    (hstart : marginal μ X 0 = threeLineHoldStationary) : HasReversibleRecords μ X :=
  (h.reversible_records_iff threeLineHold_stationary hstart).mpr threeLineHold_detailedBalance

theorem threeLineHold_path_pair (h : IsFiniteHomogeneousMarkov μ X threeLineHold)
    (hstart : marginal μ X 0 = threeLineHoldStationary) :
    μ.real (historyEvent X (![0,1,2] : Fin 3 → Fin 3)) = 1/18 ∧
    μ.real (historyEvent X (![2,1,0] : Fin 3 → Fin 3)) = 1/18 := by
  simp only [h.path_probability, hstart]
  norm_num [Fin.prod_univ_succ, threeLineHold, threeLineHoldStationary,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

end LineHoldActual

/-- Remove holding and renormalize the remaining transitions of the three-point line. -/
noncomputable def threeLineJump : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,1,0;1/3,0,2/3;0,1,0]

noncomputable def threeLineJumpStationary : Fin 3 → ℝ := ![1/6,3/6,2/6]

theorem threeLineJump_renormalized (i j : Fin 3) :
    0 < 1 - threeLineHold i i ∧
      threeLineJump i j = (if i = j then 0 else threeLineHold i j / (1 - threeLineHold i i)) := by
  fin_cases i <;> fin_cases j <;> norm_num [threeLineHold, threeLineJump,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem threeLineJump_stochastic : threeLineJump ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [threeLineJump, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro i
    fin_cases i <;>
      norm_num [threeLineJump, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

noncomputable def threeLineJumpFlow : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,1/6,0;1/6,0,2/6;0,2/6,0]

private theorem threeLineJump_flow (i j : Fin 3) :
    threeLineJumpStationary i * threeLineJump i j = threeLineJumpFlow i j := by
  fin_cases i <;> fin_cases j <;> norm_num [threeLineJump, threeLineJumpStationary, threeLineJumpFlow,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem threeLineJump_detailedBalance : DetailedBalance threeLineJump threeLineJumpStationary := by
  intro i j
  rw [threeLineJump_flow, threeLineJump_flow]
  fin_cases i <;> fin_cases j <;>
    norm_num [threeLineJumpFlow, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem threeLineJump_stationary : IsStationaryRow threeLineJump threeLineJumpStationary := by
  apply threeLineJump_detailedBalance.stationary threeLineJump_stochastic
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [threeLineJumpStationary, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · norm_num [threeLineJumpStationary, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem threeLineJump_square_mid : IsStationaryRow (threeLineJump ^ 2) (pointMass 1) := by
  refine ⟨pointMass_isProbabilityRow 1,funext fun i => ?_⟩
  fin_cases i <;> norm_num [pointMass, pow_two, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    threeLineJump, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem threeLineJump_even (n : ℕ) :
    pointMass 1 ᵥ* threeLineJump ^ (2*n) = pointMass 1 := by
  rw [pow_mul, stationary_vecMul_pow threeLineJump_square_mid]

theorem threeLineJump_odd (n : ℕ) :
    pointMass 1 ᵥ* threeLineJump ^ (2*n+1) = ![1/3,0,2/3] := by
  rw [pow_succ, ← Matrix.vecMul_vecMul, threeLineJump_even]
  ext i
  fin_cases i <;> norm_num [pointMass, Matrix.vecMul, dotProduct,
    threeLineJump, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

theorem threeLineJump_not_mixing : ¬ MixesTo threeLineJump threeLineJumpStationary := by
  intro hm
  have h := ((mixesTo_iff_coordinates threeLineJump_stochastic).mp hm).2
    (pointMass (1 : Fin 3)) (pointMass_isProbabilityRow 1) 1
  have hT : Tendsto (fun k : ℕ => 2*k) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    change k ≤ 2 * k
    omega
  have hE := h.comp hT
  change Tendsto (fun n : ℕ => (pointMass 1 ᵥ* threeLineJump ^ (2*n)) 1)
    atTop (𝓝 (threeLineJumpStationary 1)) at hE
  simp only [threeLineJump_even, pointMass] at hE
  have he := tendsto_nhds_unique hE
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
  norm_num [threeLineJumpStationary] at he

section LineJumpActual

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 3}

theorem threeLineJump_adjacent_flow (h : IsFiniteHomogeneousMarkov μ X threeLineJump)
    (hstart : marginal μ X 0 = threeLineJumpStationary) (t : ℕ) (i j : Fin 3) :
    μ.real (stateEvent X t i ∩ stateEvent X (t + 1) j) = threeLineJumpFlow i j := by
  rw [h.state_next, h.stationary_marginal threeLineJump_stationary hstart t, threeLineJump_flow]

theorem threeLineJump_reversible (h : IsFiniteHomogeneousMarkov μ X threeLineJump)
    (hstart : marginal μ X 0 = threeLineJumpStationary) : HasReversibleRecords μ X :=
  (h.reversible_records_iff threeLineJump_stationary hstart).mpr threeLineJump_detailedBalance

theorem threeLineJump_actual_middle (h : IsFiniteHomogeneousMarkov μ X threeLineJump)
    (hstart : marginal μ X 0 = pointMass 1) (n : ℕ) :
    marginal μ X (2*n) 1 = 1 ∧ marginal μ X (2*n+1) 1 = 0 := by
  simp only [h.marginal_eq_pow (2*n), h.marginal_eq_pow (2*n+1), hstart, threeLineJump_even, threeLineJump_odd]
  simp [pointMass]

/-- From the middle state, one full-measure set of actual paths has the
stated parity pattern at every time. -/
theorem threeLineJump_actual_parity (h : IsFiniteHomogeneousMarkov μ X threeLineJump)
    (hstart : marginal μ X 0 = pointMass 1) :
    ∀ᵐ ω ∂μ, ∀ n, X (2 * n) ω = 1 ∧ X (2 * n + 1) ω ≠ 1 := by
  letI := h.probability
  apply ae_all_iff.mpr
  intro n
  obtain ⟨he, ho⟩ := threeLineJump_actual_middle h hstart n
  have hEven : ∀ᵐ ω ∂μ, X (2 * n) ω = 1 := by
    have hm : MeasurableSet (stateEvent X (2 * n) 1) :=
      h.measurable_state _ (measurableSet_singleton _)
    apply (ae_mem_iff_measure_eq hm.nullMeasurableSet).mpr
    change μ.real (stateEvent X (2 * n) 1) = 1 at he
    rw [← ofReal_measureReal (measure_ne_top μ (stateEvent X (2 * n) 1)),
      he, ENNReal.ofReal_one, measure_univ]
  have hOdd : ∀ᵐ ω ∂μ, X (2 * n + 1) ω ≠ 1 := by
    have hn : μ (stateEvent X (2 * n + 1) 1) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top μ _)).mp ho
    exact ae_iff.mpr (by simpa only [not_not] using hn)
  exact hEven.and hOdd

end LineJumpActual

end MathLibrary.StochasticProcesses
