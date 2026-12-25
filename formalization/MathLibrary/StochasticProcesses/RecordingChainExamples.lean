import MathLibrary.StochasticProcesses.TwoStateMixingExamples

/-!
# A recording chain on pairs of successive states

The first coordinate of the next state is the current second coordinate. A second
transition sums out that saved coordinate and leaves the new pair distributed by a
power of the original kernel and one final transition.
-/

open Filter MeasureTheory
open scoped BigOperators Matrix MeasureTheory Topology

namespace MathLibrary.StochasticProcesses

section PairKernel

variable {S : Type*} [Fintype S] [DecidableEq S] {Q : Matrix S S ℝ}

/-- Save the previous and current coordinates of a chain with kernel `Q`. -/
noncomputable def recordKernel (Q : Matrix S S ℝ) : Matrix (S × S) (S × S) ℝ :=
  fun x y => if x.2 = y.1 then Q y.1 y.2 else 0

theorem recordKernel_stochastic (hQ : Q ∈ Matrix.rowStochastic ℝ S) :
    recordKernel Q ∈ Matrix.rowStochastic ℝ (S × S) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    unfold recordKernel
    split_ifs
    · exact Matrix.nonneg_of_mem_rowStochastic hQ
    · exact le_rfl
  · intro i
    rw [Fintype.sum_prod_type]
    simp_rw [recordKernel, Finset.sum_ite_irrel, Matrix.sum_row_of_mem_rowStochastic hQ, Finset.sum_const_zero]
    simp

/-- The exact probability of observing a specified pair after `n+1` recording steps. -/
theorem recordKernel_pow_succ (Q : Matrix S S ℝ) (n : ℕ) (x y : S × S) :
    (recordKernel Q ^ (n + 1)) x y = (Q ^ n) x.2 y.1 * Q y.1 y.2 := by
  induction n generalizing x y with
  | zero => simp [recordKernel, Matrix.one_apply, ite_mul]
  | succ n ih =>
    rw [pow_succ (recordKernel Q), Matrix.mul_apply, Fintype.sum_prod_type]
    calc
      _ = ∑ a : S, ∑ b : S, ((Q ^ n) x.2 a * Q a b) * (if b = y.1 then Q y.1 y.2 else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [ih]
        rfl
      _ = ∑ a : S, ((Q ^ n) x.2 a * Q a y.1) * Q y.1 y.2 := by
        apply Finset.sum_congr rfl
        intro a _
        simp [mul_ite]
      _ = _ := by rw [← Finset.sum_mul, pow_succ, Matrix.mul_apply]

/-- The pair kernel has exactly the original row distance from one step earlier. -/
theorem recordKernel_pow_row_tvDistance (hQ : Q ∈ Matrix.rowStochastic ℝ S) (n : ℕ) (x x' : S × S) :
    tvDistance ((recordKernel Q ^ (n + 1)) x) ((recordKernel Q ^ (n + 1)) x') =
      tvDistance ((Q ^ n) x.2) ((Q ^ n) x'.2) := by
  have ha (u v : S) : |Q u v| = Q u v := abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hQ)
  unfold tvDistance
  rw [Fintype.sum_prod_type]
  simp_rw [recordKernel_pow_succ, ← sub_mul, abs_mul, ha, ← Finset.mul_sum,
    Matrix.sum_row_of_mem_rowStochastic hQ, mul_one]

section RecordedPaths

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  {μ : Measure Ω} {X : ℕ → Ω → S}

/-- Recording adjacent coordinates of the actual path gives the stated homogeneous pair kernel. -/
theorem IsFiniteHomogeneousMarkov.recordedPairs (h : IsFiniteHomogeneousMarkov μ X Q) :
    IsFiniteHomogeneousMarkov μ (fun n ω => (X n ω, X (n + 1) ω)) (recordKernel Q) := by
  refine ⟨h.probability, fun n => (h.measurable_state n).prodMk (h.measurable_state (n + 1)),
    recordKernel_stochastic h.stochastic, ?_⟩
  intro t v j hp
  let Z (n : ℕ) (ω : Ω) := (X n ω, X (n + 1) ω)
  let E := historyEvent Z v
  change 0 < μ.real E at hp
  have hn : E.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he, measureReal_empty] at hp
    exact (lt_irrefl 0) hp
  obtain ⟨ω₀,hω₀⟩ := hn
  have hv₀ : history Z t ω₀ = v := hω₀
  let u := history X (t + 1) ω₀
  have he : E = historyEvent X u := by
    ext ω
    change (history Z t ω = v) ↔ history X (t + 1) ω = u
    constructor
    · intro hω
      have hpair (k : Fin (t + 1)) := congrFun (hω.trans hv₀.symm) k
      funext k
      refine Fin.lastCases ?_ (fun a => ?_) k
      · exact congrArg Prod.snd (hpair (Fin.last t))
      · exact congrArg Prod.fst (hpair a)
    · intro hω
      apply Eq.trans _ hv₀
      funext k
      exact Prod.ext (congrFun hω k.castSucc) (congrFun hω k.succ)
  have hlast {ω : Ω} (hω : ω ∈ E) : X (t + 1) ω = (v (Fin.last t)).2 :=
    congrArg Prod.snd (congrFun (show history Z t ω = v from hω) (Fin.last t))
  change μ.real (E ∩ stateEvent Z (t + 1) j) / μ.real E = _
  by_cases hj : (v (Fin.last t)).2 = j.1
  · have hjoint : E ∩ stateEvent Z (t + 1) j = historyEvent X u ∩ stateEvent X (t + 2) j.2 := by
      ext ω
      constructor
      · rintro ⟨hE, hJ⟩
        exact ⟨he ▸ hE, congrArg Prod.snd (show Z (t + 1) ω = j from hJ)⟩
      · rintro ⟨hE, hJ⟩
        have hu : ω ∈ E := he.symm ▸ hE
        exact ⟨hu, Prod.ext ((hlast hu).trans hj) (show X (t + 2) ω = j.2 from hJ)⟩
    rw [hjoint, he, recordKernel, if_pos hj]
    rw [he] at hp
    have hlast' : u (Fin.last (t + 1)) = j.1 := (hlast hω₀).trans hj
    rw [← hlast']
    exact h.conditional (t + 1) u j.2 hp
  · have hnone : E ∩ stateEvent Z (t + 1) j = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      exact hj ((hlast hω.1).symm.trans (congrArg Prod.fst (show Z (t + 1) ω = j from hω.2)))
    rw [hnone, measureReal_empty, zero_div, recordKernel, if_neg hj]

end RecordedPaths

variable [Nonempty S]

theorem recordKernel_dobrushin_pow_succ (hQ : Q ∈ Matrix.rowStochastic ℝ S) (n : ℕ) :
    dobrushin (recordKernel Q ^ (n + 1)) = dobrushin (Q ^ n) := by
  apply le_antisymm
  · apply dobrushin_le
    intro i j
    rw [recordKernel_pow_row_tvDistance hQ]
    exact tvDistance_rows_le_dobrushin (Q ^ n) i.2 j.2
  · obtain ⟨i,j,he⟩ := dobrushin_attained (Q ^ n)
    obtain ⟨x⟩ := ‹Nonempty S›
    have h := tvDistance_rows_le_dobrushin (recordKernel Q ^ (n + 1)) (x,i) (x,j)
    rw [recordKernel_pow_row_tvDistance hQ] at h
    exact he.trans_le h

end PairKernel

/-- The recorded-light example keeps its state as the ordered pair of saved bits. -/
noncomputable def lampRecord : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := recordKernel lampMatrix

theorem lampRecord_stochastic : lampRecord ∈ Matrix.rowStochastic ℝ (Fin 2 × Fin 2) :=
  recordKernel_stochastic lamp_stochastic

/-- The display order is `00, 01, 10, 11`. -/
def lampRecordDisplay : Fin 4 → Fin 2 × Fin 2 := ![(0,0),(0,1),(1,0),(1,1)]

theorem lampRecord_display_matrix (i j : Fin 4) :
    lampRecord (lampRecordDisplay i) (lampRecordDisplay j) =
      (!![3/4,1/4,0,0; 0,0,1/2,1/2; 3/4,1/4,0,0; 0,0,1/2,1/2] : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  fin_cases i <;> fin_cases j <;> norm_num [lampRecord, lampRecordDisplay, recordKernel, lampMatrix, twoState,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail]

theorem lampRecord_display_square (i j : Fin 4) :
    (lampRecord ^ 2) (lampRecordDisplay i) (lampRecordDisplay j) =
      (!![9/16,3/16,2/16,2/16; 6/16,2/16,4/16,4/16; 9/16,3/16,2/16,2/16; 6/16,2/16,4/16,4/16] :
        Matrix (Fin 4) (Fin 4) ℝ) i j := by
  change (recordKernel lampMatrix ^ (1 + 1)) _ _ = _
  rw [recordKernel_pow_succ, pow_one]
  fin_cases i <;> fin_cases j <;> norm_num [lampRecordDisplay, lampMatrix, twoState,
    Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.vecHead, Matrix.vecTail]

private theorem lamp_dobrushin_pow (n : ℕ) : dobrushin (lampMatrix ^ n) = (1 / 4) ^ n := by
  have he (i j : Fin 2) : tvDistance ((lampMatrix ^ n) i) ((lampMatrix ^ n) j) =
      (1 / 4) ^ n * tvDistance (pointMass i) (pointMass j) := by
    rw [← pointMass_vecMul (lampMatrix ^ n) i, ← pointMass_vecMul (lampMatrix ^ n) j]
    exact lamp_power_tvDistance (pointMass_isProbabilityRow i) (pointMass_isProbabilityRow j) n
  apply le_antisymm
  · apply dobrushin_le
    intro i j
    rw [he]
    exact mul_le_of_le_one_right (by positivity)
      (tvDistance_le_one (pointMass_isProbabilityRow i) (pointMass_isProbabilityRow j))
  · have h := tvDistance_rows_le_dobrushin (lampMatrix ^ n) 0 1
    rw [he, tvDistance_pointMass (by decide), mul_one] at h
    exact h

theorem lampRecord_dobrushin_pow_succ (n : ℕ) : dobrushin (lampRecord ^ (n + 1)) = (1 / 4) ^ n := by
  rw [lampRecord, recordKernel_dobrushin_pow_succ lamp_stochastic, lamp_dobrushin_pow]

/-- The common mass is one for coincident current bits, and otherwise is one minus their exact distance. -/
theorem lampRecord_commonMass_pow_succ (n : ℕ) (x y : Fin 2 × Fin 2) :
    commonMass ((lampRecord ^ (n + 1)) x) ((lampRecord ^ (n + 1)) y) =
      if x.2 = y.2 then 1 else 1 - (1 / 4) ^ n := by
  rw [commonMass_eq_one_sub_tvDistance (probabilityRow_of_stochastic (pow_mem lampRecord_stochastic _) x)
    (probabilityRow_of_stochastic (pow_mem lampRecord_stochastic _) y), lampRecord,
    recordKernel_pow_row_tvDistance lamp_stochastic]
  by_cases he : x.2 = y.2
  · rw [he, tvDistance_self]
    simp
  · have h := lamp_power_tvDistance (pointMass_isProbabilityRow x.2) (pointMass_isProbabilityRow y.2) n
    rw [pointMass_vecMul, pointMass_vecMul, tvDistance_pointMass he, mul_one] at h
    rw [if_neg he, h]

/-- The full positive-step formula, with the initial pair's leading bit irrelevant. -/
theorem lampRecord_pow_entries {n : ℕ} (hn : 1 ≤ n) (x y : Fin 2 × Fin 2) :
    (lampRecord ^ n) x y = (lampMatrix ^ (n - 1)) x.2 y.1 * lampMatrix y.1 y.2 := by
  simpa only [lampRecord, Nat.sub_add_cancel hn] using recordKernel_pow_succ lampMatrix (n - 1) x y

theorem lampRecord_dobrushin_pow {n : ℕ} (hn : 1 ≤ n) :
    dobrushin (lampRecord ^ n) = (1 / 4) ^ (n - 1) := by
  simpa only [Nat.sub_add_cancel hn] using lampRecord_dobrushin_pow_succ (n - 1)

/-- The two coefficients exhibited by the original four-state example. -/
theorem lampRecord_initial_coefficients : dobrushin lampRecord = 1 ∧ dobrushin (lampRecord ^ 2) = 1 / 4 := by
  constructor
  · simpa only [Nat.zero_add, pow_one, pow_zero] using lampRecord_dobrushin_pow_succ 0
  · simpa only [pow_one] using lampRecord_dobrushin_pow_succ 1

/-- The stationary masses in display order are one half followed by three equal masses. -/
noncomputable def lampRecordStationary (x : Fin 2 × Fin 2) : ℝ :=
  if x = (0,0) then 1 / 2 else 1 / 6

theorem lampRecord_stationary : IsStationaryRow lampRecord lampRecordStationary := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x
    unfold lampRecordStationary
    split_ifs <;> norm_num
  · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num [lampRecordStationary, Fin.sum_univ_two]
  · funext x
    rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    obtain ⟨i,j⟩ := x
    fin_cases i <;> fin_cases j <;> norm_num [lampRecordStationary, lampRecord, recordKernel, lampMatrix,
      twoState, Fin.sum_univ_two]

theorem lampRecord_stationary_unique (l : Fin 2 × Fin 2 → ℝ) (hl : IsStationaryRow lampRecord l) :
    l = lampRecordStationary := by
  have hρ : dobrushin (lampRecord ^ 2) < 1 := by rw [lampRecord_initial_coefficients.2]; norm_num
  obtain ⟨u, _, hu⟩ := stationary_exists_unique_of_block lampRecord_stochastic (by decide : 0 < (2 : ℕ)) hρ
  exact (hu l hl).trans (hu _ lampRecord_stationary).symm

section Actual

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 2 × Fin 2}

/-- One recording step preserves the old second bit as its new first coordinate. -/
theorem lampRecord_one_step_zero_off_saved_bit (h : IsFiniteHomogeneousMarkov μ X lampRecord)
    (x y : Fin 2 × Fin 2) (hi : marginal μ X 0 = pointMass x) (hy : x.2 ≠ y.1) :
    marginal μ X 1 y = 0 := by
  rw [h.marginal_from_state x hi, pow_one]
  exact if_neg hy

/-- The actual two-step-block geometric bound for the stored-light process. -/
theorem lampRecord_marginal_tvBound (h : IsFiniteHomogeneousMarkov μ X lampRecord) (n : ℕ) :
    tvDistance (marginal μ X n) lampRecordStationary ≤ (1 / 4) ^ (n / 2) := by
  have hb := marginal_tvDistance_stationary_bound h lampRecord_stationary 2 n
  rwa [lampRecord_initial_coefficients.2] at hb

theorem lampRecord_marginal_tendsto_stationary (h : IsFiniteHomogeneousMarkov μ X lampRecord) :
    Tendsto (fun n => tvDistance (marginal μ X n) lampRecordStationary) atTop (𝓝 0) := by
  have hρ : dobrushin (lampRecord ^ 2) < 1 := by rw [lampRecord_initial_coefficients.2]; norm_num
  exact marginal_tvDistance_stationary_tendsto_zero h lampRecord_stationary (by decide : 0 < (2 : ℕ)) hρ

/-- The exact matrix-power formula is also the actual point-start marginal law. -/
theorem lampRecord_marginal_pow_succ (h : IsFiniteHomogeneousMarkov μ X lampRecord)
    (x y : Fin 2 × Fin 2) (hi : marginal μ X 0 = pointMass x) (n : ℕ) :
    marginal μ X (n + 1) y = (lampMatrix ^ n) x.2 y.1 * lampMatrix y.1 y.2 := by
  rw [h.marginal_from_state x hi, lampRecord, recordKernel_pow_succ]

end Actual

end MathLibrary.StochasticProcesses
