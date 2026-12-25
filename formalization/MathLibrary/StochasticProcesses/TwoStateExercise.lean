import MathLibrary.StochasticProcesses.FiniteChains

/-!
# A prescribed stationary law in two states

The stationary mass one third determines one line of parameters. The sign of the
remaining multiplier distinguishes the three possible convergent trajectories from state one.
-/

open Filter MeasureTheory Set
open scoped Matrix MeasureTheory Topology

namespace MathLibrary.StochasticProcesses

private theorem thirdRow_probability : IsProbabilityRow (![2 / 3, 1 / 3] : Fin 2 → ℝ) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]

theorem twoState_stationary_third_iff (a b : ℝ) :
    IsStationaryRow (twoState a b) (![2 / 3, 1 / 3] : Fin 2 → ℝ) ↔ b = 2 * a := by
  rw [twoState_stationary_iff a b thirdRow_probability]
  change (a + b) * (1 / 3) = a ↔ b = 2 * a
  constructor <;> intro h <;> linarith

/-- These are all legal parameter pairs having stationary mass one third at state one. -/
theorem twoState_stationary_third_pairs (a b : ℝ) :
    (a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ IsStationaryRow (twoState a b) (![2 / 3, 1 / 3] : Fin 2 → ℝ)) ↔
      0 ≤ a ∧ a ≤ 1 / 2 ∧ b = 2 * a := by
  rw [twoState_stationary_third_iff]
  constructor
  · rintro ⟨ha, hb, h⟩
    exact ⟨ha.1, by linarith [hb.2], h⟩
  · rintro ⟨ha, ha', rfl⟩
    exact ⟨⟨ha, by linarith⟩, ⟨by positivity, by linarith⟩, rfl⟩

theorem twoState_third_unique_iff {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1)
    (hthird : IsStationaryRow (twoState a b) (![2 / 3, 1 / 3] : Fin 2 → ℝ)) :
      (∃! p : Fin 2 → ℝ, IsStationaryRow (twoState a b) p) ↔ 0 < a := by
  have hab := (twoState_stationary_third_iff a b).mp hthird
  constructor
  · rintro ⟨p, _, hu⟩
    by_contra! hn
    have hI := twoState_zero a b ha.1 hb.1 (by linarith [ha.1])
    have hpoint (i : Fin 2) : IsStationaryRow (twoState a b) (pointMass i) := by
      refine ⟨pointMass_isProbabilityRow i, ?_⟩
      simp [hI]
    have he := (hu (pointMass 0) (hpoint 0)).trans (hu (pointMass 1) (hpoint 1)).symm
    have habsurd := congrFun he 0
    norm_num [pointMass] at habsurd
  · intro hp
    have hsum : 0 < a + b := by linarith
    refine ⟨![2 / 3, 1 / 3], hthird, fun p h => ?_⟩
    exact ((twoState_stationary a b ha.1 hb.1 hsum p).mp h).trans
      (((twoState_stationary a b ha.1 hb.1 hsum _).mp hthird).symm)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 2} {a b : ℝ}

/-- Under the identity transition matrix, a point start at state one keeps unit mass there. -/
theorem twoState_one_identity_mass (h : IsFiniteHomogeneousMarkov μ X (twoState a b))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b = 0) (hi : marginal μ X 0 = pointMass 1) (n : ℕ) :
    marginal μ X n 1 = 1 := by
  rw [h.marginal_from_state 1 hi, twoState_zero a b ha hb hs, one_pow]
  simp

/-- From state one a limit of one third is possible exactly on the nonidentity stationary line. -/
theorem twoState_one_limit_third_iff (h : IsFiniteHomogeneousMarkov μ X (twoState a b))
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hi : marginal μ X 0 = pointMass 1) :
    Tendsto (fun n => marginal μ X n 1) atTop (𝓝 (1 / 3 : ℝ)) ↔ b = 2 * a ∧ 0 < a := by
  constructor
  · intro hlimit
    have hs (n : ℕ) : marginal μ X (n + 1) 1 = a + (1 - a - b) * marginal μ X n 1 := by
      rw [h.marginal_succ, twoState_row_update a b (h.marginal_isProbabilityRow n)]
    have hleft : Tendsto (fun n => marginal μ X (n + 1) 1) atTop (𝓝 (1 / 3 : ℝ)) :=
      hlimit.comp (tendsto_add_atTop_nat 1)
    have hright : Tendsto (fun n => marginal μ X (n + 1) 1) atTop (𝓝 (a + (1 - a - b) * (1 / 3 : ℝ))) := by
      simpa only [hs] using tendsto_const_nhds.add (hlimit.const_mul (1 - a - b))
    have hab : b = 2 * a := by linarith [tendsto_nhds_unique hleft hright]
    refine ⟨hab, ?_⟩
    by_contra! hn
    have hconst := twoState_one_identity_mass h ha.1 hb.1 (by linarith [ha.1]) hi
    have h' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 / 3 : ℝ)) := by
      simpa only [hconst] using hlimit
    have hfalse := tendsto_nhds_unique h' tendsto_const_nhds
    norm_num at hfalse
  · rintro ⟨hab, hpos⟩
    have hsum : 0 < a + b := by linarith [hb.1]
    have hsum' : a + b < 2 := by linarith [hb.2]
    have he : a / (a + b) = 1 / 3 := by
      apply (div_eq_iff hsum.ne').mpr
      linarith
    have hl := twoState_marginal_limit a b h hsum hsum' (1 : Fin 2)
    simpa [he] using hl

/-- On the stationary line, the deviation from one third is a signed geometric sequence. -/
theorem twoState_one_third_bias (h : IsFiniteHomogeneousMarkov μ X (twoState a (2 * a)))
    (hi : marginal μ X 0 = pointMass 1) (ha : 0 < a) (n : ℕ) :
    marginal μ X n 1 - 1 / 3 = (2 / 3) * (1 - 3 * a) ^ n := by
  have hsum : 0 < a + 2 * a := by linarith
  have he : a / (a + 2 * a) = 1 / 3 := by
    apply (div_eq_iff hsum.ne').mpr
    ring
  have hm : 1 - a - 2 * a = 1 - 3 * a := by ring
  rw [twoState_marginal_formula a (2 * a) h hsum, hi, he, hm]
  norm_num [pointMass]
  ring

theorem twoState_one_third_decreasing (h : IsFiniteHomogeneousMarkov μ X (twoState a (2 * a)))
    (hi : marginal μ X 0 = pointMass 1) (ha : 0 < a) (ha' : a < 1 / 3) :
    StrictAnti (fun n => marginal μ X n 1) ∧ ∀ n, 1 / 3 < marginal μ X n 1 := by
  have hm : 0 < 1 - 3 * a := by linarith
  have hg (n : ℕ) := twoState_one_third_bias h hi ha n
  constructor
  · apply strictAnti_nat_of_succ_lt
    intro n
    have hn : 0 < (1 - 3 * a) ^ n := pow_pos hm n
    have hnext := hg (n + 1)
    rw [pow_succ] at hnext
    have hx := mul_pos (show 0 < 3 * a by positivity) hn
    linarith [hg n, hnext, hx]
  · intro n
    have hp : 0 < (1 - 3 * a) ^ n := pow_pos hm n
    linarith [hg n]

theorem twoState_one_third_reached_step_one (h : IsFiniteHomogeneousMarkov μ X (twoState a (2 * a)))
    (hi : marginal μ X 0 = pointMass 1) (ha : a = 1 / 3) (n : ℕ) (hn : 0 < n) :
    marginal μ X n 1 = 1 / 3 := by
  have hg := twoState_one_third_bias h hi (by linarith) n
  have hm : 1 - 3 * a = 0 := by linarith
  rw [hm, zero_pow hn.ne', mul_zero] at hg
  exact sub_eq_zero.mp hg

theorem twoState_one_third_alternating (h : IsFiniteHomogeneousMarkov μ X (twoState a (2 * a)))
    (hi : marginal μ X 0 = pointMass 1) (ha : 1 / 3 < a) (n : ℕ) :
    1 / 3 < marginal μ X (2 * n) 1 ∧ marginal μ X (2 * n + 1) 1 < 1 / 3 := by
  have hneg : 1 - 3 * a < 0 := by linarith
  have hpow : 0 < (1 - 3 * a) ^ (2 * n) := by
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hneg.ne) n
  have hodd : (1 - 3 * a) ^ (2 * n + 1) < 0 := by
    rw [pow_succ]
    exact mul_neg_of_pos_of_neg hpow hneg
  have hp : 0 < a := by linarith
  constructor
  · linarith [twoState_one_third_bias h hi hp (2 * n)]
  · linarith [twoState_one_third_bias h hi hp (2 * n + 1)]

end MathLibrary.StochasticProcesses
