import MathLibrary.StochasticProcesses.FirstStep

/-!
# Periodic return times and their distribution limits

A period greater than one forces exact zeros on a subsequence. This excludes a limit
having positive mass at the starting state. An absorbing third state supplies an example
where the starting state is periodic and its probability nevertheless converges to zero.
-/

open Filter MeasureTheory
open scoped BigOperators Matrix MeasureTheory Topology

namespace MathLibrary.StochasticProcesses

section General

variable {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}

theorem period_return_zero (hP : P ∈ Matrix.rowStochastic ℝ S)
    (i : S) {d : ℕ} (hp : statePeriod P i = some d) (hd : 1 < d) (m : ℕ) :
    (P ^ (m * d + 1)) i i = 0 := by
  have hn : 0 ≤ (P ^ (m * d + 1)) i i := Matrix.nonneg_of_mem_rowStochastic (pow_mem hP _)
  apply le_antisymm _ hn
  by_contra! hpos
  have hr : m * d + 1 ∈ returnLengths P i := ⟨by omega, hpos⟩
  have hm : d ∣ m * d := dvd_mul_left d m
  have hdiv := ((statePeriod_eq_some_iff P i d).mp hp).2.1.2 _ hr
  have hd1 : d ∣ 1 := (Nat.dvd_add_iff_right hm).mpr hdiv
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd Nat.one_pos hd1)) hd

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
  {μ : Measure Ω} {X : ℕ → Ω → S}

/-- At time `m*d+1` the actual law assigns zero mass to the periodic starting state. -/
theorem period_marginal_zero (h : IsFiniteHomogeneousMarkov μ X P)
    (i : S) (hi : marginal μ X 0 = pointMass i) {d : ℕ} (hp : statePeriod P i = some d)
    (hd : 1 < d) (m : ℕ) : marginal μ X (m * d + 1) i = 0 := by
  rw [h.marginal_from_state i hi]
  exact period_return_zero h.stochastic i hp hd m

/-- If the marginal on the initial periodic state converges, its limit is zero. -/
theorem period_marginal_limit_zero (h : IsFiniteHomogeneousMarkov μ X P)
    (i : S) (hi : marginal μ X 0 = pointMass i) {d : ℕ} (hp : statePeriod P i = some d)
    (hd : 1 < d) {l : ℝ} (hl : Tendsto (fun n => marginal μ X n i) atTop (𝓝 l)) : l = 0 := by
  have hf : Tendsto (fun m : ℕ => m * d + 1) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro m
    have hm : m ≤ m * d := Nat.le_mul_of_pos_right m (by omega)
    exact hm.trans (Nat.le_succ _)
  have hl' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 l) := by
    simpa only [Function.comp_def, period_marginal_zero h i hi hp hd] using hl.comp hf
  exact tendsto_nhds_unique hl' tendsto_const_nhds

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem period_two_of_even_returns (i : S)
    (h : ∀ n, n ∈ returnLengths P i ↔ 0 < n ∧ 2 ∣ n) : statePeriod P i = some 2 := by
  apply (statePeriod_eq_some_iff P i 2).mpr
  have h2 : 2 ∈ returnLengths P i := (h 2).mpr ⟨by decide, dvd_rfl⟩
  refine ⟨⟨2, h2⟩, ⟨⟨by decide, fun n hn => ((h n).mp hn).2⟩, ?_⟩⟩
  intro e he
  exact Nat.le_of_dvd (by decide : 0 < 2) (he.2 2 h2)

end General

/-- The alternating example has unit diagonal return mass at even times and zero at odd times. -/
theorem flip_return_mass (i : Fin 2) (n : ℕ) :
    (twoState 1 1 ^ n) i i = if n % 2 = 0 then 1 else 0 := by
  have hflip : twoState 1 1 ^ 2 = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [twoState, pow_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hpow (m : ℕ) : twoState 1 1 ^ (2 * m) = 1 := by
    rw [pow_mul, hflip, one_pow]
  by_cases hn : n % 2 = 0
  · have heq : n = 2 * (n / 2) := by omega
    rw [if_pos hn, heq, hpow]
    simp
  · have heq : n = 2 * (n / 2) + 1 := by omega
    rw [if_neg hn, heq, pow_succ, hpow, one_mul]
    fin_cases i <;> norm_num [twoState]

/-- The alternating two-state example has period two at either state. -/
theorem flip_statePeriod (i : Fin 2) : statePeriod (twoState 1 1) i = some 2 := by
  apply period_two_of_even_returns
  intro n
  change (0 < n ∧ 0 < (twoState 1 1 ^ n) i i) ↔ 0 < n ∧ 2 ∣ n
  rw [flip_return_mass]
  by_cases hn : n % 2 = 0
  · have hdiv : 2 ∣ n := by omega
    simp [hn, hdiv]
  · have hdiv : ¬ 2 ∣ n := by omega
    simp [hn, hdiv]

section Damped

/-- Alternation between zero and one can end by moving to the absorbing state two. -/
noncomputable def dampedFlip (q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0,q,1-q; q,0,1-q; 0,0,1]

theorem dampedFlip_stochastic {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    dampedFlip q ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [dampedFlip, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, hq, sub_nonneg.mpr hq']
  · intro i
    fin_cases i <;> norm_num [dampedFlip, Fin.sum_univ_three, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 3} {q : ℝ}

theorem dampedFlip_two_absorbing (h : IsFiniteHomogeneousMarkov μ X (dampedFlip q)) :
    ∀ᵐ ω ∂μ, ∀ n m : ℕ, n ≤ m → X n ω = 2 → X m ω = 2 := by
  filter_upwards [h.ae_stays_at_absorbing_state] with ω hω
  exact hω 2 rfl

/-- The surviving probability is carried by the state determined by the parity of the time. -/
theorem dampedFlip_marginal (h : IsFiniteHomogeneousMarkov μ X (dampedFlip q))
    (hi : marginal μ X 0 = pointMass 0) (n : ℕ) :
    marginal μ X n = if n % 2 = 0 then ![q^n,0,1-q^n] else ![0,q^n,1-q^n] := by
  induction n with
  | zero =>
    rw [hi]
    funext j
    fin_cases j <;> norm_num [pointMass]
  | succ n ih =>
    rw [h.marginal_succ, ih]
    by_cases he : n % 2 = 0
    · have ho : (n + 1) % 2 ≠ 0 := by omega
      rw [if_pos he, if_neg ho]
      funext j
      fin_cases j
      all_goals norm_num [dampedFlip, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, pow_succ]
      ring
    · have ho : (n + 1) % 2 = 0 := by omega
      rw [if_neg he, if_pos ho]
      funext j
      fin_cases j
      all_goals norm_num [dampedFlip, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, pow_succ]
      ring

theorem dampedFlip_return_mass (h : IsFiniteHomogeneousMarkov μ X (dampedFlip q))
    (hi : marginal μ X 0 = pointMass 0) (n : ℕ) :
    (dampedFlip q ^ n) 0 0 = if n % 2 = 0 then q^n else 0 := by
  have he := congrFun (dampedFlip_marginal h hi n) 0
  rw [h.marginal_from_state 0 hi] at he
  split_ifs at he ⊢ <;> exact he

theorem dampedFlip_statePeriod_zero (h : IsFiniteHomogeneousMarkov μ X (dampedFlip q))
    (hi : marginal μ X 0 = pointMass 0) (hq : 0 < q) : statePeriod (dampedFlip q) 0 = some 2 := by
  apply period_two_of_even_returns
  intro n
  change (0 < n ∧ 0 < (dampedFlip q ^ n) 0 0) ↔ 0 < n ∧ 2 ∣ n
  rw [dampedFlip_return_mass h hi]
  by_cases he : n % 2 = 0
  · have hd : 2 ∣ n := by omega
    simp [he, hd, pow_pos hq n]
  · have hd : ¬ 2 ∣ n := by omega
    simp [he, hd]

theorem dampedFlip_marginal_limit (h : IsFiniteHomogeneousMarkov μ X (dampedFlip q))
    (hi : marginal μ X 0 = pointMass 0) (hq : 0 < q) (hq' : q < 1) (j : Fin 3) :
    Tendsto (fun n => marginal μ X n j) atTop (𝓝 (pointMass 2 j)) := by
  have hpower : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_pos hq])
  have hbound (n : ℕ) : marginal μ X n 0 ≤ q ^ n ∧ marginal μ X n 1 ≤ q ^ n := by
    rw [dampedFlip_marginal h hi n]
    split_ifs <;> simp [pow_nonneg hq.le]
  fin_cases j
  · change Tendsto (fun n => marginal μ X n 0) atTop (𝓝 (pointMass 2 0))
    have hone (n : ℕ) : 0 ≤ marginal μ X n 0 := (h.marginal_isProbabilityRow n).1 _
    have hlim : Tendsto (fun n => marginal μ X n 0) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpower hone fun n => (hbound n).1
    simpa [pointMass] using hlim
  · change Tendsto (fun n => marginal μ X n 1) atTop (𝓝 (pointMass 2 1))
    have hone (n : ℕ) : 0 ≤ marginal μ X n 1 := (h.marginal_isProbabilityRow n).1 _
    have hlim : Tendsto (fun n => marginal μ X n 1) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpower hone fun n => (hbound n).2
    simpa [pointMass] using hlim
  · have hm (n : ℕ) : marginal μ X n 2 = 1 - q ^ n := by
      rw [dampedFlip_marginal h hi n]
      split_ifs <;> rfl
    have hl : Tendsto (fun n : ℕ => (1 : ℝ) - q ^ n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hpower
    simpa [hm, pointMass] using hl

end Damped

end MathLibrary.StochasticProcesses
