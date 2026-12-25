import MathLibrary.StochasticProcesses.TotalVariation

/-!
# Block contraction and uniform mixing of finite chains

The distance along a common transition orbit has a Cauchy bound independent of the gap
between the two observation times. Coordinate limits give a probability row fixed by
one transition, and a strict block gives uniqueness.
-/

open Filter MeasureTheory
open scoped BigOperators Matrix MeasureTheory Topology

namespace MathLibrary.StochasticProcesses

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
  {P : Matrix S S ℝ} {p q : S → ℝ}

/-- Each complete block contributes one coefficient factor. -/
theorem tvDistance_pow_complete_blocks (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hp : IsProbabilityRow p) (hq : IsProbabilityRow q) (m k : ℕ) :
    tvDistance (p ᵥ* P ^ (m * k)) (q ᵥ* P ^ (m * k)) ≤
      dobrushin (P ^ m) ^ k * tvDistance p q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    have hstep := tvDistance_vecMul_le_dobrushin (pow_mem hP m)
      (probabilityRow_vecMul hp (pow_mem hP (m * k))) (probabilityRow_vecMul hq (pow_mem hP (m * k)))
    calc
      _ ≤ _ := hstep
      _ ≤ dobrushin (P ^ m) * (dobrushin (P ^ m) ^ k * tvDistance p q) :=
        mul_le_mul_of_nonneg_left ih (dobrushin_nonneg _)
      _ = _ := by rw [pow_succ]; ring

/-- The remainder of a block cannot increase distance. -/
theorem tvDistance_pow_blocks (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hp : IsProbabilityRow p) (hq : IsProbabilityRow q) (m n : ℕ) :
    tvDistance (p ᵥ* P ^ n) (q ᵥ* P ^ n) ≤ dobrushin (P ^ m) ^ (n / m) * tvDistance p q := by
  let b := m * (n / m)
  let r := n % m
  have hn : b + r = n := Nat.div_add_mod n m
  have he (v : S → ℝ) : v ᵥ* P ^ n = (v ᵥ* P ^ b) ᵥ* P ^ r := by
    rw [Matrix.vecMul_vecMul, ← pow_add, hn]
  rw [he p, he q]
  calc
    _ ≤ dobrushin (P ^ r) * tvDistance (p ᵥ* P ^ b) (q ᵥ* P ^ b) :=
      tvDistance_vecMul_le_dobrushin (pow_mem hP r)
        (probabilityRow_vecMul hp (pow_mem hP b)) (probabilityRow_vecMul hq (pow_mem hP b))
    _ ≤ tvDistance (p ᵥ* P ^ b) (q ᵥ* P ^ b) :=
      mul_le_of_le_one_left (tvDistance_nonneg _ _) (dobrushin_le_one (pow_mem hP r))
    _ ≤ _ := tvDistance_pow_complete_blocks hP hp hq m (n / m)

/-- The dependence on the separation `t` disappears from the Cauchy bound. -/
theorem tvDistance_pow_add_le (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsProbabilityRow p) (m n t : ℕ) :
    tvDistance (p ᵥ* P ^ (n + t)) (p ᵥ* P ^ n) ≤ dobrushin (P ^ m) ^ (n / m) := by
  have ht : p ᵥ* P ^ (n + t) = (p ᵥ* P ^ t) ᵥ* P ^ n := by
    rw [Nat.add_comm n t, pow_add, Matrix.vecMul_vecMul]
  rw [ht]
  have hp' := probabilityRow_vecMul hp (pow_mem hP t)
  exact (tvDistance_pow_blocks hP hp' hp m n).trans
    (mul_le_of_le_one_right (pow_nonneg (dobrushin_nonneg _) _) (tvDistance_le_one hp' hp))

private theorem tendsto_block_factor_zero {m : ℕ} (hm : 0 < m) (hρ : dobrushin (P ^ m) < 1) :
    Tendsto (fun n : ℕ => dobrushin (P ^ m) ^ (n / m)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun n : ℕ => n / m) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    exact (eventually_ge_atTop (k * m)).mono fun n hn => (Nat.le_div_iff_mul_le hm).mpr hn
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (dobrushin_nonneg (P ^ m)) hρ).comp hdiv

omit [Nonempty S] in
/-- A probability-row limit under repeated multiplication is stationary. -/
theorem stationary_of_pow_coordinate_limit (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hp : IsProbabilityRow p) {l : S → ℝ}
    (hl : ∀ x, Tendsto (fun n => (p ᵥ* P ^ n) x) atTop (𝓝 (l x))) : IsStationaryRow P l := by
  have hrow (n : ℕ) : IsProbabilityRow (p ᵥ* P ^ n) := probabilityRow_vecMul hp (pow_mem hP n)
  refine ⟨⟨fun x => ge_of_tendsto' (hl x) (fun n => (hrow n).1 x), ?_⟩, ?_⟩
  · have he : (fun n : ℕ => ∑ x, (p ᵥ* P ^ n) x) = fun _ => 1 := funext fun n => (hrow n).2
    have hs := tendsto_finset_sum Finset.univ (fun x _ => hl x)
    rw [he] at hs
    exact tendsto_nhds_unique hs tendsto_const_nhds
  · funext x
    have hn : Tendsto (fun n => (p ᵥ* P ^ (n + 1)) x) atTop (𝓝 (l x)) :=
      (hl x).comp (tendsto_add_atTop_nat 1)
    have he (n : ℕ) : (p ᵥ* P ^ (n + 1)) x = ∑ y, (p ᵥ* P ^ n) y * P y x := by
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      rfl
    have hm : Tendsto (fun n => (p ᵥ* P ^ (n + 1)) x) atTop (𝓝 ((l ᵥ* P) x)) := by
      simp_rw [he]
      exact tendsto_finset_sum Finset.univ (fun y _ => (hl y).mul_const (P y x))
    exact tendsto_nhds_unique hm hn

omit [DecidableEq S] [Nonempty S] in
/-- On a finite state set, convergence of each coordinate implies total variation convergence. -/
theorem tvDistance_tendsto_zero_of_coordinates (u : ℕ → S → ℝ) (l : S → ℝ)
    (h : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (l x))) :
    Tendsto (fun n => tvDistance (u n) l) atTop (𝓝 0) := by
  have hx (x : S) : Tendsto (fun n => |u n x - l x|) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => l x) atTop (𝓝 (l x)) := tendsto_const_nhds
    simpa only [sub_self, abs_zero] using ((h x).sub hc).abs
  have hs := tendsto_finset_sum Finset.univ (fun x _ => hx x)
  simpa [tvDistance] using hs.div_const (2 : ℝ)

private theorem cauchy_pow_coordinate (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsProbabilityRow p)
    {m : ℕ} (hm : 0 < m) (hρ : dobrushin (P ^ m) < 1) (x : S) :
    CauchySeq (fun n => (p ᵥ* P ^ n) x) := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_block_factor_zero hm hρ).eventually (Iio_mem_nhds hε))
  refine ⟨N, fun n hn => ?_⟩
  have hb : dobrushin (P ^ m) ^ (N / m) < ε := hN N le_rfl
  have he : N + (n - N) = n := by omega
  have ht := tvDistance_pow_add_le hP hp m N (n - N)
  rw [he] at ht
  have hc := abs_event_mass_sub_le_tvDistance
    (probabilityRow_vecMul hp (pow_mem hP n)) (probabilityRow_vecMul hp (pow_mem hP N)) {x}
  rw [Real.dist_eq]
  have hcoord : |(p ᵥ* P ^ n) x - (p ᵥ* P ^ N) x| ≤ tvDistance (p ᵥ* P ^ n) (p ᵥ* P ^ N) := by
    simpa only [Finset.sum_singleton] using hc
  exact hcoord.trans_lt (ht.trans_lt hb)

/-- The block condition constructs a probability limit without assuming stationarity. -/
theorem pow_tendsto_stationary_of_block (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : IsProbabilityRow p)
    {m : ℕ} (hm : 0 < m) (hρ : dobrushin (P ^ m) < 1) :
    ∃ l : S → ℝ, IsStationaryRow P l ∧ Tendsto (fun n => tvDistance (p ᵥ* P ^ n) l) atTop (𝓝 0) := by
  have hx (x : S) : ∃ l : ℝ, Tendsto (fun n => (p ᵥ* P ^ n) x) atTop (𝓝 l) :=
    cauchySeq_tendsto_of_complete (cauchy_pow_coordinate hP hp hm hρ x)
  choose l hl using hx
  exact ⟨l, stationary_of_pow_coordinate_limit hP hp hl, tvDistance_tendsto_zero_of_coordinates _ _ hl⟩

omit [Nonempty S] in
/-- A stationary row is fixed by every power of the transition matrix. -/
theorem stationary_vecMul_pow (hp : IsStationaryRow P p) (n : ℕ) : p ᵥ* P ^ n = p := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hp.2]

/-- A strictly contracting block forces a unique stationary probability row. -/
theorem stationary_exists_unique_of_block (hP : P ∈ Matrix.rowStochastic ℝ S)
    {m : ℕ} (hm : 0 < m) (hρ : dobrushin (P ^ m) < 1) : ∃! l, IsStationaryRow P l := by
  obtain ⟨x⟩ := ‹Nonempty S›
  obtain ⟨l, hl, _⟩ := pow_tendsto_stationary_of_block hP (pointMass_isProbabilityRow x) hm hρ
  refine ⟨l, hl, fun l' h' => ?_⟩
  have hstep := tvDistance_vecMul_le_dobrushin (pow_mem hP m) h'.1 hl.1
  rw [stationary_vecMul_pow h', stationary_vecMul_pow hl] at hstep
  apply (tvDistance_eq_zero_iff l' l).mp
  by_contra! hn
  have hp := lt_of_le_of_ne (tvDistance_nonneg l' l) hn.symm
  exact (not_lt_of_ge hstep) (mul_lt_of_lt_one_left hp hρ)

/-- A fixed probability row is approached at the indicated block rate. -/
theorem tvDistance_stationary_bound (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hp : IsProbabilityRow p) (hq : IsStationaryRow P q) (m n : ℕ) :
    tvDistance (p ᵥ* P ^ n) q ≤ dobrushin (P ^ m) ^ (n / m) * tvDistance p q ∧
      tvDistance (p ᵥ* P ^ n) q ≤ dobrushin (P ^ m) ^ (n / m) := by
  have h := tvDistance_pow_blocks hP hp hq.1 m n
  rw [stationary_vecMul_pow hq] at h
  exact ⟨h, h.trans (mul_le_of_le_one_right (pow_nonneg (dobrushin_nonneg _) _) (tvDistance_le_one hp hq.1))⟩

/-- Every probability row converges in total variation to the stationary row under the block condition. -/
theorem tvDistance_stationary_tendsto_zero (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hp : IsProbabilityRow p) (hq : IsStationaryRow P q)
    {m : ℕ} (hm : 0 < m) (hρ : dobrushin (P ^ m) < 1) :
    Tendsto (fun n => tvDistance (p ᵥ* P ^ n) q) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (tendsto_block_factor_zero hm hρ)
    (fun _ => tvDistance_nonneg _ _) (fun n => (tvDistance_stationary_bound hP hp hq m n).2)

/-- If a block gives zero coefficient, its stationary row is reached at the first block or later. -/
theorem pow_eq_stationary_of_zero_block (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hp : IsProbabilityRow p) (hq : IsStationaryRow P q) {m n : ℕ}
    (hm : 0 < m) (hn : m ≤ n) (hρ : dobrushin (P ^ m) = 0) : p ᵥ* P ^ n = q := by
  have h := (tvDistance_stationary_bound hP hp hq m n).2
  rw [hρ, zero_pow (Nat.div_pos hn hm).ne'] at h
  exact (tvDistance_eq_zero_iff _ _).mp (le_antisymm h (tvDistance_nonneg _ _))

/-- A common lower bound in one column of the block gives a bound on its coefficient. -/
theorem dobrushin_le_one_sub_of_column {Q : Matrix S S ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ S)
    (z : S) {ε : ℝ} (hz : ∀ x, ε ≤ Q x z) : dobrushin Q ≤ 1 - ε := by
  obtain ⟨⟨i,j⟩,he⟩ := (dobrushin_commonMass_min hQ).1
  change commonMass (Q i) (Q j) = 1 - dobrushin Q at he
  have hz' : ε ≤ min (Q i z) (Q j z) := le_min (hz i) (hz j)
  have hmin : min (Q i z) (Q j z) ≤ commonMass (Q i) (Q j) := by
    unfold commonMass
    exact Finset.single_le_sum (f := fun x => min (Q i x) (Q j x))
      (fun _ _ => le_min (Matrix.nonneg_of_mem_rowStochastic hQ)
        (Matrix.nonneg_of_mem_rowStochastic hQ)) (Finset.mem_univ z)
  linarith [hz'.trans hmin]

/-- A uniform column lower bound supplies a stationary row and a geometric error bound. -/
theorem stationary_rate_of_block_column (hP : P ∈ Matrix.rowStochastic ℝ S)
    {m : ℕ} (hm : 0 < m) (z : S) {ε : ℝ} (hε : 0 < ε) (hz : ∀ x, ε ≤ (P ^ m) x z) :
    ∃ l, IsStationaryRow P l ∧ (∀ l', IsStationaryRow P l' → l' = l) ∧
      ∀ p, IsProbabilityRow p → ∀ n, tvDistance (p ᵥ* P ^ n) l ≤ (1 - ε) ^ (n / m) := by
  have hρ := dobrushin_le_one_sub_of_column (pow_mem hP m) z hz
  obtain ⟨l, hl, hu⟩ := stationary_exists_unique_of_block hP hm (by linarith)
  refine ⟨l, hl, hu, fun p hp n => ?_⟩
  exact (tvDistance_stationary_bound hP hp hl m n).2.trans
    (pow_le_pow_left₀ (dobrushin_nonneg _) hρ _)

/-- A unit lower bound in one column makes the stationary law exact after one block. -/
theorem pow_eq_stationary_of_block_unit_column (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hp : IsProbabilityRow p) (hq : IsStationaryRow P q) {m n : ℕ}
    (hm : 0 < m) (hn : m ≤ n) (z : S) (hz : ∀ x, 1 ≤ (P ^ m) x z) : p ᵥ* P ^ n = q := by
  have hρ : dobrushin (P ^ m) = 0 := by
    apply le_antisymm _ (dobrushin_nonneg _)
    simpa only [sub_self] using dobrushin_le_one_sub_of_column (pow_mem hP m) z hz
  exact pow_eq_stationary_of_zero_block hP hp hq hm hn hρ

/-- With blocks of length three and column mass at least `1/4`, time thirty suffices. -/
theorem quarter_column_rate_after_thirty (n : ℕ) (hn : 30 ≤ n) :
    (1 - (1 / 4 : ℝ)) ^ (n / 3) < 1 / 16 := by
  have hm : 10 ≤ n / 3 := by omega
  have he : 1 - (1 / 4 : ℝ) = 3 / 4 := by norm_num
  rw [he]
  calc
    _ ≤ (3 / 4 : ℝ) ^ 10 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    _ = 59049 / 1048576 := by norm_num
    _ < 1 / 16 := by norm_num

section Actual

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  {μ : Measure Ω} {ν : Measure Ξ} {X : ℕ → Ω → S} {Y : ℕ → Ξ → S}

/-- The block estimate applies to actual marginals, including on distinct sample spaces. -/
theorem marginal_tvDistance_block (hX : IsFiniteHomogeneousMarkov μ X P)
    (hY : IsFiniteHomogeneousMarkov ν Y P) (m n : ℕ) :
    tvDistance (marginal μ X n) (marginal ν Y n) ≤
      dobrushin (P ^ m) ^ (n / m) * tvDistance (marginal μ X 0) (marginal ν Y 0) := by
  rw [hX.marginal_eq_pow, hY.marginal_eq_pow]
  exact tvDistance_pow_blocks hX.stochastic (hX.marginal_isProbabilityRow 0) (hY.marginal_isProbabilityRow 0) m n

/-- The same error bound compares an actual marginal to the stationary row. -/
theorem marginal_tvDistance_stationary_bound (hX : IsFiniteHomogeneousMarkov μ X P)
    (hq : IsStationaryRow P q) (m n : ℕ) :
    tvDistance (marginal μ X n) q ≤ dobrushin (P ^ m) ^ (n / m) := by
  rw [hX.marginal_eq_pow]
  exact (tvDistance_stationary_bound hX.stochastic (hX.marginal_isProbabilityRow 0) hq m n).2

theorem marginal_tvDistance_stationary_tendsto_zero (hX : IsFiniteHomogeneousMarkov μ X P)
    (hq : IsStationaryRow P q) {m : ℕ} (hm : 0 < m) (hρ : dobrushin (P ^ m) < 1) :
    Tendsto (fun n => tvDistance (marginal μ X n) q) atTop (𝓝 0) := by
  have h : (fun n => tvDistance (marginal μ X n) q) =
      fun n => tvDistance (marginal μ X 0 ᵥ* P ^ n) q :=
    funext fun n => congrArg (fun p => tvDistance p q) (hX.marginal_eq_pow n)
  rw [h]
  exact tvDistance_stationary_tendsto_zero hX.stochastic (hX.marginal_isProbabilityRow 0) hq hm hρ

/-- With coefficient zero, every actual time marginal from the first complete block is stationary. -/
theorem marginal_eq_stationary_of_zero_block (hX : IsFiniteHomogeneousMarkov μ X P)
    (hq : IsStationaryRow P q) {m n : ℕ} (hm : 0 < m) (hn : m ≤ n)
    (hρ : dobrushin (P ^ m) = 0) : marginal μ X n = q := by
  rw [hX.marginal_eq_pow]
  exact pow_eq_stationary_of_zero_block hX.stochastic (hX.marginal_isProbabilityRow 0) hq hm hn hρ

end Actual

end MathLibrary.StochasticProcesses
