import MathLibrary.StochasticProcesses.UniformMixing
import MathLibrary.StochasticProcesses.PeriodLimits

/-!
# Exact total variation in two states

The difference of two probability rows has opposite coordinates. The single nontrivial
coordinate evolves by a scalar multiplier, including at the identity and flip endpoints.
-/

open Filter MeasureTheory Set
open scoped BigOperators Matrix MeasureTheory Topology

namespace MathLibrary.StochasticProcesses

theorem tvDistance_fin_two {p q : Fin 2 → ℝ} (hp : IsProbabilityRow p) (hq : IsProbabilityRow q) :
    tvDistance p q = |p 1 - q 1| := by
  have hp' : p 0 + p 1 = 1 := by simpa [Fin.sum_univ_two] using hp.2
  have hq' : q 0 + q 1 = 1 := by simpa [Fin.sum_univ_two] using hq.2
  have he : p 0 - q 0 = -(p 1 - q 1) := by linarith
  unfold tvDistance
  rw [Fin.sum_univ_two, he, abs_neg]
  ring

/-- The two-state transition has coefficient equal to the absolute value of its scalar multiplier. -/
theorem dobrushin_twoState {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    dobrushin (twoState a b) = |1 - a - b| := by
  have hP := twoState_stochastic ha hb
  have h01 : tvDistance (twoState a b 0) (twoState a b 1) = |1 - a - b| := by
    rw [tvDistance_fin_two (probabilityRow_of_stochastic hP 0) (probabilityRow_of_stochastic hP 1)]
    change |a - (1 - b)| = |1 - a - b|
    rw [abs_sub_comm]
    congr 1
    ring
  refine le_antisymm (dobrushin_le fun i j => ?_) (h01 ▸ tvDistance_rows_le_dobrushin (twoState a b) 0 1)
  fin_cases i <;> fin_cases j
  · exact (tvDistance_self _).trans_le (abs_nonneg _)
  · exact h01.le
  · exact (tvDistance_symm _ _).trans_le h01.le
  · exact (tvDistance_self _).trans_le (abs_nonneg _)

private theorem twoState_power_coordinate_sub {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    {p q : Fin 2 → ℝ} (hp : IsProbabilityRow p) (hq : IsProbabilityRow q) (n : ℕ) :
    (p ᵥ* twoState a b ^ n) 1 - (q ᵥ* twoState a b ^ n) 1 =
      (1 - a - b) ^ n * (p 1 - q 1) := by
  have hP := twoState_stochastic ha hb
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (twoState a b), ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      twoState_row_update a b (probabilityRow_vecMul hp (pow_mem hP n)),
      twoState_row_update a b (probabilityRow_vecMul hq (pow_mem hP n))]
    calc
      _ = (1 - a - b) * ((p ᵥ* twoState a b ^ n) 1 - (q ᵥ* twoState a b ^ n) 1) := by ring
      _ = _ := by rw [ih, pow_succ]; ring

/-- The formula holds even at `n = 0` and at the two nonmixing parameter endpoints. -/
theorem twoState_power_tvDistance {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    {p q : Fin 2 → ℝ} (hp : IsProbabilityRow p) (hq : IsProbabilityRow q) (n : ℕ) :
    tvDistance (p ᵥ* twoState a b ^ n) (q ᵥ* twoState a b ^ n) =
      |1 - a - b| ^ n * |p 1 - q 1| := by
  have hP := twoState_stochastic ha hb
  rw [tvDistance_fin_two (probabilityRow_vecMul hp (pow_mem hP n)) (probabilityRow_vecMul hq (pow_mem hP n)),
    twoState_power_coordinate_sub ha hb hp hq, abs_mul, abs_pow]

section Actual

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} {X : ℕ → Ω → Fin 2} {Y : ℕ → Ξ → Fin 2} {a b : ℝ}

theorem twoState_marginal_tvDistance (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hX : IsFiniteHomogeneousMarkov μ X (twoState a b))
    (hY : IsFiniteHomogeneousMarkov ν Y (twoState a b)) (n : ℕ) :
    tvDistance (marginal μ X n) (marginal ν Y n) =
      |1 - a - b| ^ n * |marginal μ X 0 1 - marginal ν Y 0 1| := by
  rw [hX.marginal_eq_pow, hY.marginal_eq_pow]
  exact twoState_power_tvDistance ha hb (hX.marginal_isProbabilityRow 0) (hY.marginal_isProbabilityRow 0) n

end Actual

/-- In the strict regime, every initial row converges to the explicitly given stationary row. -/
theorem twoState_uniform_limit {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hs : 0 < a + b) (ht : a + b < 2) {p : Fin 2 → ℝ} (hp : IsProbabilityRow p) :
    Tendsto (fun n => tvDistance (p ᵥ* twoState a b ^ n) ![b / (a + b), a / (a + b)]) atTop (𝓝 0) := by
  have hρ : dobrushin (twoState a b ^ (1 : ℕ)) < 1 := by
    rw [pow_one, dobrushin_twoState ha hb, abs_lt]
    constructor <;> linarith
  exact tvDistance_stationary_tendsto_zero (twoState_stochastic ha hb) hp
    ((twoState_stationary a b ha.1 hb.1 hs _).mpr rfl) (by decide : 0 < (1 : ℕ)) hρ

/-- The two distinct point starts stay a unit distance apart at each nonmixing endpoint. -/
theorem twoState_boundary_point_distance {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hab : a + b = 0 ∨ a + b = 2) (n : ℕ) :
    tvDistance (pointMass 0 ᵥ* twoState a b ^ n) (pointMass 1 ᵥ* twoState a b ^ n) = 1 := by
  have h : |1 - a - b| = 1 := by
    rcases hab with hz | ht
    · have he : 1 - a - b = 1 := by linarith
      simp [he]
    · have he : 1 - a - b = -1 := by linarith
      norm_num [he]
  rw [twoState_power_tvDistance ha hb (pointMass_isProbabilityRow 0) (pointMass_isProbabilityRow 1), h]
  simp [pointMass]

/-- All initial probability rows have a common limit exactly in the strict regime. -/
theorem twoState_common_limit_iff {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    (∃ l : Fin 2 → ℝ, IsProbabilityRow l ∧ ∀ p, IsProbabilityRow p →
      Tendsto (fun n => tvDistance (p ᵥ* twoState a b ^ n) l) atTop (𝓝 0)) ↔ 0 < a + b ∧ a + b < 2 := by
  constructor
  · rintro ⟨l, _, hl⟩
    by_contra hnot
    have hab : a + b = 0 ∨ a + b = 2 := by
      rw [not_and_or, not_lt, not_lt] at hnot
      rcases hnot with h | h
      · left
        linarith [ha.1, hb.1]
      · right
        linarith [ha.2, hb.2]
    have h₀ := hl (pointMass 0) (pointMass_isProbabilityRow 0)
    have h₁ := hl (pointMass 1) (pointMass_isProbabilityRow 1)
    have ht : Tendsto (fun n => tvDistance (pointMass 0 ᵥ* twoState a b ^ n) l +
        tvDistance (pointMass 1 ᵥ* twoState a b ^ n) l) atTop (𝓝 0) := by
      simpa only [add_zero] using h₀.add h₁
    have hb' (n : ℕ) : (1 : ℝ) ≤ tvDistance (pointMass 0 ᵥ* twoState a b ^ n) l +
        tvDistance (pointMass 1 ᵥ* twoState a b ^ n) l := by
      rw [← twoState_boundary_point_distance ha hb hab n]
      exact (tvDistance_triangle _ l _).trans_eq (congrArg (fun d => _ + d) (tvDistance_symm _ _))
    exact (not_le_of_gt zero_lt_one) (ge_of_tendsto' ht hb')
  · rintro ⟨hs,ht⟩
    refine ⟨![b / (a + b), a / (a + b)], ?_, fun p hp => twoState_uniform_limit ha hb hs ht hp⟩
    exact ((twoState_stationary a b ha.1 hb.1 hs _).mpr rfl).1

/-- The two-state recording light in the textbook. -/
noncomputable def lampMatrix : Matrix (Fin 2) (Fin 2) ℝ := twoState (1 / 4) (1 / 2)

theorem lamp_stochastic : lampMatrix ∈ Matrix.rowStochastic ℝ (Fin 2) :=
  twoState_stochastic (by norm_num [mem_Icc]) (by norm_num [mem_Icc])

theorem lamp_dobrushin : dobrushin lampMatrix = 1 / 4 := by
  rw [lampMatrix, dobrushin_twoState (by norm_num [mem_Icc]) (by norm_num [mem_Icc])]
  norm_num

theorem lamp_commonMass : commonMass (lampMatrix 0) (lampMatrix 1) = 3 / 4 := by
  norm_num [commonMass, lampMatrix, twoState, Fin.sum_univ_two, min_def]

theorem lamp_row_update {p : Fin 2 → ℝ} (hp : IsProbabilityRow p) :
    (p ᵥ* lampMatrix) 1 = 1 / 4 + (1 / 4) * p 1 := by
  rw [lampMatrix, twoState_row_update _ _ hp]
  ring

theorem lamp_power_tvDistance {p q : Fin 2 → ℝ} (hp : IsProbabilityRow p) (hq : IsProbabilityRow q) (n : ℕ) :
    tvDistance (p ᵥ* lampMatrix ^ n) (q ᵥ* lampMatrix ^ n) = (1 / 4) ^ n * tvDistance p q := by
  rw [tvDistance_fin_two hp hq, lampMatrix, twoState_power_tvDistance (by norm_num [mem_Icc]) (by norm_num [mem_Icc]) hp hq]
  norm_num

section Actual

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {μ : Measure Ω} {ν : Measure Ξ} {X : ℕ → Ω → Fin 2} {Y : ℕ → Ξ → Fin 2}

theorem lamp_marginal_tvDistance (hX : IsFiniteHomogeneousMarkov μ X lampMatrix)
    (hY : IsFiniteHomogeneousMarkov ν Y lampMatrix) (n : ℕ) :
    tvDistance (marginal μ X n) (marginal ν Y n) =
      (1 / 4) ^ n * tvDistance (marginal μ X 0) (marginal ν Y 0) := by
  rw [hX.marginal_eq_pow, hY.marginal_eq_pow]
  exact lamp_power_tvDistance (hX.marginal_isProbabilityRow 0) (hY.marginal_isProbabilityRow 0) n

/-- Starting the two lamps at different points gives exact distance `(1/4)^n`. -/
theorem lamp_point_marginal_tvDistance (hX : IsFiniteHomogeneousMarkov μ X lampMatrix)
    (hY : IsFiniteHomogeneousMarkov ν Y lampMatrix)
    (h₀ : marginal μ X 0 = pointMass 0) (h₁ : marginal ν Y 0 = pointMass 1) (n : ℕ) :
    tvDistance (marginal μ X n) (marginal ν Y n) = (1 / 4) ^ n := by
  rw [lamp_marginal_tvDistance hX hY, h₀, h₁, tvDistance_pointMass (by decide), mul_one]

theorem lamp_two_day_marginals (h : IsFiniteHomogeneousMarkov μ X lampMatrix)
    (i : Fin 2) (hi : marginal μ X 0 = pointMass i) :
    marginal μ X 1 1 = ![1 / 4, 1 / 2] i ∧ marginal μ X 2 1 = ![5 / 16, 3 / 8] i := by
  rw [h.marginal_from_state i hi, h.marginal_from_state i hi]
  fin_cases i <;> norm_num [lampMatrix, twoState, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The flip stays at distance one half from its stationary law for the actual zero start. -/
theorem flip_marginal_tvDistance_half (h : IsFiniteHomogeneousMarkov μ X (twoState 1 1))
    (hi : marginal μ X 0 = pointMass 0) (n : ℕ) :
    tvDistance (marginal μ X n) (![1 / 2, 1 / 2] : Fin 2 → ℝ) = 1 / 2 := by
  have hp : IsProbabilityRow (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  have hz := congrFun (flip_marginals h (n / 2)).1 1
  have ho := congrFun (flip_marginals h (n / 2)).2 1
  rw [hi] at hz ho
  have h₀ : marginal μ X (2 * (n / 2)) 1 = 0 := by simpa [pointMass] using hz
  have h₁ : marginal μ X (2 * (n / 2) + 1) 1 = 1 := by simpa [pointMass] using ho
  rw [tvDistance_fin_two (h.marginal_isProbabilityRow n) hp]
  by_cases he : n % 2 = 0
  · have hn : n = 2 * (n / 2) := by omega
    rw [hn, h₀]
    norm_num
  · have hn : n = 2 * (n / 2) + 1 := by omega
    rw [hn, h₁]
    norm_num

end Actual

/-- No positive power of the flip has a strictly contracting coefficient. -/
theorem flip_dobrushin_pow (n : ℕ) : dobrushin (twoState 1 1 ^ n) = 1 := by
  let Q := twoState 1 1 ^ n
  have hF : twoState 1 1 ∈ Matrix.rowStochastic ℝ (Fin 2) :=
    twoState_stochastic (by norm_num [mem_Icc]) (by norm_num [mem_Icc])
  have hQ : Q ∈ Matrix.rowStochastic ℝ (Fin 2) := pow_mem hF n
  change dobrushin Q = 1
  refine le_antisymm (dobrushin_le_one hQ) ?_
  have h0 : Q 0 1 = 1 - Q 0 0 := by
    have h := Matrix.sum_row_of_mem_rowStochastic hQ 0
    rw [Fin.sum_univ_two] at h
    linarith
  have he : tvDistance (Q 0) (Q 1) = 1 := by
    rw [tvDistance_fin_two (probabilityRow_of_stochastic hQ 0) (probabilityRow_of_stochastic hQ 1),h0]
    change |1 - (twoState 1 1 ^ n) 0 0 - (twoState 1 1 ^ n) 1 1| = 1
    rw [flip_return_mass, flip_return_mass]
    split_ifs <;> norm_num
  rw [← he]
  exact tvDistance_rows_le_dobrushin Q 0 1

end MathLibrary.StochasticProcesses
