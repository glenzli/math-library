import MathLibrary.StochasticProcesses.FiniteChains
import Mathlib.Data.Real.ENatENNReal
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Probability.Process.HittingTime

/-!
# Absorption in finite Markov chains

Positive paths give a common time at which every initial state has some mass in the
absorbing set. A row bound on survival can then be iterated without independent blocks.
-/

open Filter Finset MeasureTheory
open scoped BigOperators ENat ENNReal Matrix MeasureTheory Topology

namespace MathLibrary.StochasticProcesses

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A positive-probability walk of exactly `n` transitions. The length-zero walk is stationary. -/
def PositiveWalk (P : Matrix S S ℝ) : ℕ → S → S → Prop
  | 0, i, j => i = j
  | n + 1, i, j => ∃ k, 0 < P i k ∧ PositiveWalk P n k j

/-- The specified nonempty set consists of absorbing states and is reachable from its complement. -/
structure IsAbsorbingSet (P : Matrix S S ℝ) (A : Set S) : Prop where
  nonempty : A.Nonempty
  self_loop : ∀ a ∈ A, P a a = 1
  reaches : ∀ i ∉ A, ∃ n > 0, ∃ a ∈ A, PositiveWalk P n i a

variable {P : Matrix S S ℝ} {A : Set S}

private theorem transition_eq_pointMass (hP : P ∈ Matrix.rowStochastic ℝ S)
    {i : S} (hi : P i i = 1) (j : S) : P i j = pointMass i j := by
  by_cases hji : j = i
  · simpa [pointMass, hji] using hi
  · have hs := Finset.sum_erase_add (s := Finset.univ) (f := P i) (Finset.mem_univ i)
    have hz : ∑ k ∈ Finset.univ.erase i, P i k = 0 := by
      rw [hi, Matrix.sum_row_of_mem_rowStochastic hP] at hs
      linarith
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      Matrix.nonneg_of_mem_rowStochastic hP (i := i) (j := k))).mp hz j (by simp [hji])
    simpa [pointMass, hji] using hj

private theorem pow_eq_pointMass (hP : P ∈ Matrix.rowStochastic ℝ S)
    {i : S} (hi : P i i = 1) (n : ℕ) (j : S) : (P ^ n) i j = pointMass i j := by
  induction n with
  | zero => simp [Matrix.one_apply, pointMass, eq_comm]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    simpa [transition_eq_pointMass hP hi, pointMass, ite_mul] using ih

theorem positiveWalk_iff_pow_pos (hP : P ∈ Matrix.rowStochastic ℝ S) (n : ℕ) (i j : S) :
    PositiveWalk P n i j ↔ 0 < (P ^ n) i j := by
  induction n generalizing i with
  | zero =>
    simp only [PositiveWalk, pow_zero, Matrix.one_apply]
    split <;> simp_all
  | succ n ih =>
    rw [PositiveWalk, pow_succ', Matrix.mul_apply]
    have hnonneg k : 0 ≤ P i k * (P ^ n) k j := mul_nonneg
      (Matrix.nonneg_of_mem_rowStochastic hP)
      (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP n))
    constructor
    · rintro ⟨k, hik, hkj⟩
      have hterm : 0 < P i k * (P ^ n) k j := mul_pos hik ((ih k).mp hkj)
      exact hterm.trans_le (Finset.single_le_sum (fun a _ => hnonneg a) (Finset.mem_univ k))
    · intro hpos
      by_contra hzero
      have hterms : ∀ k, P i k * (P ^ n) k j = 0 := by
        intro k
        rcases eq_or_lt_of_le (hnonneg k) with hz | hp
        · exact hz.symm
        · exfalso
          rcases mul_pos_iff.mp hp with ⟨hik, hkj⟩ | ⟨hik, _⟩
          · exact hzero ⟨k, hik, (ih k).mpr hkj⟩
          · exact (not_lt_of_ge (Matrix.nonneg_of_mem_rowStochastic hP)) hik
      simp [hterms] at hpos

private noncomputable def outside (A : Set S) (j : S) : ℝ :=
  @ite ℝ (j ∈ A) (Classical.propDecidable _) 0 1

/-- Mass outside `A` at time `n` in the row of `P^n` started at `i`. -/
noncomputable def survivalMass (P : Matrix S S ℝ) (A : Set S) (n : ℕ) (i : S) : ℝ :=
  (P ^ n *ᵥ outside A) i

omit [Fintype S] [DecidableEq S] in
private theorem outside_nonneg (A : Set S) (j : S) : 0 ≤ outside A j := by
  unfold outside
  split <;> norm_num

omit [Fintype S] [DecidableEq S] in
private theorem outside_le_one (A : Set S) (j : S) : outside A j ≤ 1 := by
  unfold outside
  split <;> norm_num

theorem survivalMass_nonneg (hP : P ∈ Matrix.rowStochastic ℝ S) (n : ℕ) (i : S) :
    0 ≤ survivalMass P A n i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP n))
    (outside_nonneg A j)

theorem survivalMass_le_one (hP : P ∈ Matrix.rowStochastic ℝ S) (n : ℕ) (i : S) :
    survivalMass P A n i ≤ 1 := by
  unfold survivalMass Matrix.mulVec dotProduct
  calc
    (∑ j, (P ^ n) i j * outside A j) ≤ ∑ j, (P ^ n) i j * 1 :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (outside_le_one A j)
        (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP n))
    _ = 1 := by simpa using Matrix.sum_row_of_mem_rowStochastic (pow_mem hP n) i

theorem survivalMass_eq_zero (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hA : IsAbsorbingSet P A) {a : S} (ha : a ∈ A) (n : ℕ) :
    survivalMass P A n a = 0 := by
  simp only [survivalMass, Matrix.mulVec, dotProduct, pow_eq_pointMass hP (hA.self_loop a ha),
    pointMass, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    outside, if_pos ha]

private theorem pow_pos_after_absorption (hP : P ∈ Matrix.rowStochastic ℝ S)
    {i a : S} {n M : ℕ} (hn : 0 < (P ^ n) i a) (ha : P a a = 1) (hnM : n ≤ M) :
    0 < (P ^ M) i a := by
  rw [← Nat.add_sub_of_le hnM, pow_add, Matrix.mul_apply]
  have hterm : 0 < (P ^ n) i a * (P ^ (M - n)) a a := by
    simpa [pow_eq_pointMass hP ha, pointMass] using hn
  have hnn (j : S) : 0 ≤ (P ^ n) i j * (P ^ (M - n)) j a :=
    mul_nonneg (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP n))
      (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP (M - n)))
  exact hterm.trans_le (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ a))

private theorem exists_survival_block (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hA : IsAbsorbingSet P A) :
    ∃ M > 0, ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i, survivalMass P A M i ≤ ρ := by
  classical
  have hex (i : S) : ∃ n, ∃ a ∈ A, 0 < (P ^ n) i a := by
    by_cases hi : i ∈ A
    · exact ⟨0, i, hi, by simp⟩
    · obtain ⟨n, _, a, ha, hp⟩ := hA.reaches i hi
      exact ⟨n, a, ha, (positiveWalk_iff_pow_pos hP n i a).mp hp⟩
  choose n a ha hpos using hex
  obtain ⟨m, hm⟩ := Finite.exists_le n
  let M := max 1 m
  have hlt (i : S) : survivalMass P A M i < 1 := by
    have hi := pow_pos_after_absorption hP (M := M) (hpos i) (hA.self_loop (a i) (ha i))
      ((hm i).trans (le_max_right _ _))
    have hb (j : S) : 0 ≤ (P ^ M) i j :=
      Matrix.nonneg_of_mem_rowStochastic (pow_mem hP M)
    unfold survivalMass Matrix.mulVec dotProduct
    calc
      (∑ j, (P ^ M) i j * outside A j) < ∑ j, (P ^ M) i j * 1 :=
        Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (outside_le_one A j) (hb j))
          ⟨a i, Finset.mem_univ _, by simpa [outside, ha i] using hi⟩
      _ = 1 := by simpa using Matrix.sum_row_of_mem_rowStochastic (pow_mem hP M) i
  letI : Nonempty S := ⟨hA.nonempty.choose⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (survivalMass P A M)
    Finset.univ_nonempty
  exact ⟨M, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), survivalMass P A M i,
    survivalMass_nonneg hP _ _, hlt i, fun j => hi j (Finset.mem_univ j)⟩

private theorem survivalMass_block_succ (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hA : IsAbsorbingSet P A) {M : ℕ} {ρ : ℝ} (hb : ∀ i, survivalMass P A M i ≤ ρ)
    (n : ℕ) (i : S) :
    survivalMass P A (n + M) i ≤ survivalMass P A n i * ρ := by
  have hcut (j : S) : survivalMass P A M j ≤ outside A j * ρ := by
    by_cases hj : j ∈ A
    · simp [outside, hj, survivalMass_eq_zero hP hA hj]
    · simpa [outside, hj] using hb j
  simp only [survivalMass, pow_add, ← Matrix.mulVec_mulVec]
  change (∑ j, (P ^ n) i j * survivalMass P A M j) ≤ (∑ j, (P ^ n) i j * outside A j) * ρ
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcut j) (Matrix.nonneg_of_mem_rowStochastic (pow_mem hP n))

/-- A common one-block survival bound iterates along multiples of that same block. -/
theorem survivalMass_geometric_of_block (hP : P ∈ Matrix.rowStochastic ℝ S)
    (hA : IsAbsorbingSet P A) {M : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hb : ∀ i, survivalMass P A M i ≤ ρ) (k : ℕ) (i : S) :
    survivalMass P A (k * M) i ≤ ρ ^ k := by
  induction k with
  | zero => simpa using survivalMass_le_one (A := A) hP 0 i
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    exact (survivalMass_block_succ hP hA hb (k * M) i).trans
      (mul_le_mul_of_nonneg_right ih hρ)

/-- Uniform geometric block estimate derived from the positive-path assumption. -/
theorem survivalMass_geometric (hP : P ∈ Matrix.rowStochastic ℝ S) (hA : IsAbsorbingSet P A) :
    ∃ M > 0, ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      (∀ i, survivalMass P A M i ≤ 1 - ε) ∧
      (∀ k i, survivalMass P A (k * M) i ≤ (1 - ε) ^ k) := by
  obtain ⟨M, hM, ρ, hρ, hρ₁, hb⟩ := exists_survival_block hP hA
  refine ⟨M, hM, 1 - ρ, sub_pos.mpr hρ₁, by linarith, ?_, ?_⟩
  · simpa using hb
  · simpa using survivalMass_geometric_of_block hP hA hρ hb

section Process

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSingletonClass S]
variable {μ : Measure Ω} {X : ℕ → Ω → S}

/-- Membership in a specified absorbing set is pathwise persistent outside a null set. -/
theorem IsFiniteHomogeneousMarkov.ae_absorption_persists (h : IsFiniteHomogeneousMarkov μ X P)
    (hA : IsAbsorbingSet P A) : ∀ᵐ ω ∂μ, Monotone fun n => X n ω ∈ A := by
  letI := h.probability
  let bad (k : ℕ) (i : A) (j : ↥(Aᶜ : Set S)) := stateEvent X k i ∩ stateEvent X (k + 1) j
  have hz (k : ℕ) (i : A) (j : ↥(Aᶜ : Set S)) : μ (bad k i j) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    change μ.real (stateEvent X k i ∩ stateEvent X (k + 1) j) = 0
    have hji : (j : S) ≠ i := fun he => j.property (he.symm ▸ i.property)
    rw [h.state_next, transition_eq_pointMass h.stochastic (hA.self_loop i i.property),
      pointMass, if_neg hji, mul_zero]
  have hb : ∀ᵐ ω ∂μ, ω ∉ ⋃ k, ⋃ i, ⋃ j, bad k i j := by
    apply ae_iff.mpr
    simpa only [not_not] using measure_iUnion_null (fun k =>
      measure_iUnion_null (fun i => measure_iUnion_null (hz k i)))
  filter_upwards [hb] with ω hω
  apply monotone_nat_of_le_succ
  intro k hi
  change X k ω ∈ A at hi
  by_contra hj
  exact hω (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨⟨X k ω, hi⟩,
    Set.mem_iUnion.mpr ⟨⟨X (k + 1) ω, hj⟩, rfl, rfl⟩⟩⟩)

private theorem measurableSet_missed (h : IsFiniteHomogeneousMarkov μ X P) (n : ℕ) :
    MeasurableSet {ω | (n : WithTop ℕ) < hittingAfter X A 0 ω} := by
  have hb : {ω | (n : WithTop ℕ) < hittingAfter X A 0 ω} =
      (⋃ k : Set.Icc (0 : ℕ) n, X k ⁻¹' A)ᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_preimage,
      ← not_le, SetCoe.exists, exists_prop]
    exact not_congr hittingAfter_le_iff
  rw [hb]
  exact (MeasurableSet.iUnion fun k : Set.Icc (0 : ℕ) n =>
    h.measurable_state k.val (Set.to_countable A).measurableSet).compl

/-- Under a point start, survival up to a fixed time equals the outside mass of the power row. -/
theorem IsFiniteHomogeneousMarkov.hitting_tail_eq_survivalMass (h : IsFiniteHomogeneousMarkov μ X P)
    (hA : IsAbsorbingSet P A) (i : S) (hi : marginal μ X 0 = pointMass i) (n : ℕ) :
    μ.real {ω | (n : WithTop ℕ) < hittingAfter X A 0 ω} = survivalMass P A n i := by
  let E : Set Ω := {ω | X n ω ∉ A}
  have hE : MeasurableSet E :=
    (h.measurable_state n ((Set.to_countable A).measurableSet)).compl
  have hp : {ω | (n : WithTop ℕ) < hittingAfter X A 0 ω} =ᵐ[μ] E := by
    filter_upwards [h.ae_absorption_persists hA] with ω hω
    apply propext
    change (n : WithTop ℕ) < hittingAfter X A 0 ω ↔ X n ω ∉ A
    rw [← not_le]
    have hc : hittingAfter X A 0 ω ≤ (n : WithTop ℕ) ↔ ∃ k ∈ Set.Icc 0 n, X k ω ∈ A :=
      hittingAfter_le_iff
    rw [hc]
    exact not_congr ⟨fun ⟨k, hk, ha⟩ => hω hk.2 ha, fun ha => ⟨n, ⟨Nat.zero_le _, le_rfl⟩, ha⟩⟩
  have h₁ := h.integral_from_state i hi n (outside A)
  have hf : (fun ω => outside A (X n ω)) = E.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases ha : X n ω ∈ A <;> simp [outside, Set.indicator, E, ha]
  rw [hf, integral_indicator_const 1 hE, smul_eq_mul, mul_one, ← Matrix.toLin'_pow,
    Matrix.toLin'_apply] at h₁
  exact (measureReal_congr hp).trans h₁

private theorem rounded_waiting_bound (T : ℕ∞) {M : ℕ} (hM : 0 < M) :
    (T : ℝ≥0∞) ≤ ∑' k : ℕ, if (↑(k * M) : ℕ∞) < T then (M : ℝ≥0∞) else 0 := by
  classical
  rcases eq_or_ne T ⊤ with rfl | hT
  · have he : (fun k : ℕ => if (↑(k * M) : ℕ∞) < ⊤ then (M : ℝ≥0∞) else 0) =
        fun _ => (M : ℝ≥0∞) :=
      funext fun k => if_pos (show (↑(k * M) : ℕ∞) < ⊤ from WithTop.coe_lt_top _)
    have hne : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM.ne'
    rw [ENat.toENNReal_top, he, ENNReal.tsum_const_eq_top_of_ne_zero hne]
  · lift T to ℕ using hT with m
    by_cases hm : m = 0
    · simp [hm]
    let N := (m - 1) / M + 1
    have hmN : m ≤ N * M := by
      have h := (Nat.div_lt_iff_lt_mul hM).mp (show (m - 1) / M < N from Nat.lt_succ_self _)
      omega
    have hk (k : ℕ) (h : k ∈ Finset.range N) : k * M < m := by
      have hq : k ≤ (m - 1) / M := by
        have := Finset.mem_range.mp h
        omega
      have := (Nat.le_div_iff_mul_le hM).mp hq
      omega
    calc
      (((m : ℕ∞)) : ℝ≥0∞) = (m : ℝ≥0∞) := ENat.toENNReal_coe m
      _ ≤ ((N * M : ℕ) : ℝ≥0∞) := by exact_mod_cast hmN
      _ = ∑ k ∈ Finset.range N, if (↑(k * M) : ℕ∞) < (m : ℕ∞) then (M : ℝ≥0∞) else 0 := by
        symm
        calc
          _ = ∑ _k ∈ Finset.range N, (M : ℝ≥0∞) :=
            Finset.sum_congr rfl (fun k h =>
              if_pos (show (↑(k * M) : ℕ∞) < (m : ℕ∞) from WithTop.coe_lt_coe.mpr (hk k h)))
          _ = _ := by simp [nsmul_eq_mul]
      _ ≤ _ := ENNReal.sum_le_tsum _

private theorem hitting_mean_le_of_block (h : IsFiniteHomogeneousMarkov μ X P)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hb : ∀ k : ℕ, μ.real {ω | (↑(k * M) : WithTop ℕ) < hittingAfter X A 0 ω} ≤ (1 - ε) ^ k) :
    (∫⁻ ω, ENat.toENNReal (hittingAfter X A 0 ω) ∂μ) ≤ ENNReal.ofReal ((M : ℝ) / ε) := by
  letI := h.probability
  let missed (k : ℕ) : Set Ω := {ω | (↑(k * M) : ℕ∞) < hittingAfter X A 0 ω}
  have hmeas (k : ℕ) : MeasurableSet (missed k) := measurableSet_missed h (k * M)
  let F (k : ℕ) := (missed k).indicator (fun _ => (M : ℝ≥0∞))
  have hF (k : ℕ) : AEMeasurable (F k) μ :=
    (measurable_const.indicator (hmeas k)).aemeasurable
  have hnn : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁
  have hlt : 1 - ε < 1 := by linarith
  calc
    (∫⁻ ω, ENat.toENNReal (hittingAfter X A 0 ω) ∂μ) ≤ ∫⁻ ω, ∑' k, F k ω ∂μ :=
      lintegral_mono fun ω => by
        have hFun : (fun k => F k ω) = fun k : ℕ =>
            if (↑(k * M) : ℕ∞) < hittingAfter X A 0 ω then (M : ℝ≥0∞) else 0 := by
          funext k
          by_cases hk : (↑(k * M) : ℕ∞) < hittingAfter X A 0 ω
          · exact (Set.indicator_of_mem (show ω ∈ missed k from hk) _).trans (if_pos hk).symm
          · exact (Set.indicator_of_notMem (show ω ∉ missed k from hk) _).trans (if_neg hk).symm
        rw [hFun]
        exact rounded_waiting_bound (hittingAfter X A 0 ω) hM
    _ = ∑' k, (∫⁻ ω, F k ω ∂μ) := lintegral_tsum hF
    _ ≤ ∑' k : ℕ, (M : ℝ≥0∞) * ENNReal.ofReal ((1 - ε) ^ k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      dsimp only [F]
      rw [lintegral_indicator_const (hmeas k), ← ofReal_measureReal (measure_ne_top μ (missed k))]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hb k)) _
    _ = ENNReal.ofReal ((M : ℝ) / ε) := by
      rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg hnn k)
        (summable_geometric_of_lt_one hnn hlt), tsum_geometric_of_lt_one hnn hlt, sub_sub_cancel,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg M), div_eq_mul_inv]

/-- A specified uniform block yields its own probability and mean bounds on each actual
point-started chain. -/
theorem finite_absorption_of_block (hP : P ∈ Matrix.rowStochastic ℝ S) (hA : IsAbsorbingSet P A)
    {M : ℕ} (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hblock : ∀ i, survivalMass P A M i ≤ 1 - ε) (i : S) (h : IsFiniteHomogeneousMarkov μ X P)
    (hi : marginal μ X 0 = pointMass i) :
    ε ≤ μ.real {ω | hittingAfter X A 0 ω ≤ (M : WithTop ℕ)} ∧
      (∀ k : ℕ, μ.real {ω | (↑(k * M) : WithTop ℕ) < hittingAfter X A 0 ω} ≤ (1 - ε) ^ k) ∧
      (∀ᵐ ω ∂μ, hittingAfter X A 0 ω ≠ ⊤) ∧
      (∫⁻ ω, ENat.toENNReal (hittingAfter X A 0 ω) ∂μ) ≤ ENNReal.ofReal ((M : ℝ) / ε) := by
  letI := h.probability
  have hb (k : ℕ) : μ.real {ω | (↑(k * M) : WithTop ℕ) < hittingAfter X A 0 ω} ≤ (1 - ε) ^ k :=
    (h.hitting_tail_eq_survivalMass hA i hi _).trans_le
      (survivalMass_geometric_of_block hP hA (sub_nonneg.mpr hε₁) hblock k i)
  refine ⟨?_, hb, ?_, hitting_mean_le_of_block h hM hε hε₁ hb⟩
  · have hcompl : {ω | hittingAfter X A 0 ω ≤ (M : WithTop ℕ)} =
        {ω | (M : WithTop ℕ) < hittingAfter X A 0 ω}ᶜ := by ext; simp
    rw [hcompl, measureReal_compl (measurableSet_missed h M), probReal_univ]
    have hbound := (h.hitting_tail_eq_survivalMass hA i hi M).trans_le (hblock i)
    linarith
  · apply ae_iff.mpr
    have hsub (k : ℕ) : {ω | ¬ hittingAfter X A 0 ω ≠ ⊤} ⊆
        {ω | (↑(k * M) : WithTop ℕ) < hittingAfter X A 0 ω} := by
      intro ω hω
      have he : hittingAfter X A 0 ω = ⊤ := not_not.mp hω
      change (↑(k * M) : WithTop ℕ) < hittingAfter X A 0 ω
      rw [he]
      exact WithTop.coe_lt_top _
    have hlimit := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (show |1 - ε| < 1 by rw [abs_of_nonneg (sub_nonneg.mpr hε₁)]; linarith)
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp (le_antisymm
      (ge_of_tendsto' hlimit fun k => (measureReal_mono (hsub k)).trans (hb k))
      measureReal_nonneg)

/-- The same block and probability bound apply to every point start. Hitting is almost surely
finite and the nonnegative expectation is at most the block length divided by the bound. -/
theorem finite_absorption_geometric (hP : P ∈ Matrix.rowStochastic ℝ S) (hA : IsAbsorbingSet P A) :
    ∃ M : ℕ, 0 < M ∧ ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ (i : S) (μ : Measure Ω) (X : ℕ → Ω → S), IsFiniteHomogeneousMarkov μ X P →
        marginal μ X 0 = pointMass i →
        ε ≤ μ.real {ω | hittingAfter X A 0 ω ≤ (M : WithTop ℕ)} ∧
        (∀ k : ℕ, μ.real {ω | (↑(k * M) : WithTop ℕ) < hittingAfter X A 0 ω} ≤ (1 - ε) ^ k) ∧
        (∀ᵐ ω ∂μ, hittingAfter X A 0 ω ≠ ⊤) ∧
        (∫⁻ ω, ENat.toENNReal (hittingAfter X A 0 ω) ∂μ) ≤ ENNReal.ofReal ((M : ℝ) / ε) := by
  obtain ⟨M, hM, ε, hε, hε₁, hblock, _⟩ := survivalMass_geometric hP hA
  exact ⟨M, hM, ε, hε, hε₁, fun i _ _ => finite_absorption_of_block hP hA hM hε hε₁ hblock i⟩

end Process

section Dirichlet

private theorem harmonic_zero (hP : P ∈ Matrix.rowStochastic ℝ S) (hA : IsAbsorbingSet P A)
    {d : S → ℝ} (hdA : ∀ a ∈ A, d a = 0) (hdC : ∀ i ∉ A, d i = (P *ᵥ d) i) : d = 0 := by
  have hd : P *ᵥ d = d := by
    funext i
    by_cases hi : i ∈ A
    · simp [Matrix.mulVec, dotProduct, transition_eq_pointMass hP (hA.self_loop i hi),
        pointMass, ite_mul]
    · exact (hdC i hi).symm
  have hn (n : ℕ) : (P ^ n) *ᵥ d = d := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, hd]
  let D : ℝ := ∑ j, |d j|
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => abs_nonneg (d j)
  have hcut (j : S) : |d j| ≤ outside A j * D := by
    by_cases hj : j ∈ A
    · simp [outside, hj, hdA j hj]
    · simpa [outside, hj, D] using
        (Finset.single_le_sum (fun j _ => abs_nonneg (d j)) (Finset.mem_univ j))
  have hb (n : ℕ) (i : S) : |d i| ≤ survivalMass P A n i * D := by
    have hnonneg (j : S) : 0 ≤ (P ^ n) i j :=
      Matrix.nonneg_of_mem_rowStochastic (pow_mem hP n)
    calc
      |d i| = |∑ j, (P ^ n) i j * d j| := congrArg abs (congrFun (hn n).symm i)
      _ ≤ ∑ j, |(P ^ n) i j * d j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, ((P ^ n) i j * outside A j) * D := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (hnonneg j), mul_assoc]
        exact mul_le_mul_of_nonneg_left (hcut j) (hnonneg j)
      _ = survivalMass P A n i * D := by rw [← Finset.sum_mul]; rfl
  obtain ⟨M, _, ε, hε, hε₁, _, ht⟩ := survivalMass_geometric hP hA
  have hlim := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (show |1 - ε| < 1 by rw [abs_of_nonneg (sub_nonneg.mpr hε₁)]; linarith)).mul_const D
  rw [zero_mul] at hlim
  funext i
  exact abs_eq_zero.mp (le_antisymm
    (ge_of_tendsto' hlim fun k => (hb (k * M) i).trans (mul_le_mul_of_nonneg_right (ht k i) hD))
    (abs_nonneg _))

private noncomputable def boundaryOperator (P : Matrix S S ℝ) (A : Set S) :
    (S → ℝ) →ₗ[ℝ] (S → ℝ) := by
  classical
  exact LinearMap.pi fun i => if i ∈ A then LinearMap.proj i
    else LinearMap.proj i - (LinearMap.proj i).comp P.toLin'

private theorem boundaryOperator_apply (P : Matrix S S ℝ) (A : Set S) (x : S → ℝ) (i : S) :
    boundaryOperator P A x i = @ite ℝ (i ∈ A) (Classical.propDecidable _) (x i)
      (x i - (P *ᵥ x) i) := by
  classical
  by_cases hi : i ∈ A <;> simp [boundaryOperator, hi]

/-- With arbitrary real boundary values and interior forcing, the first-step system has exactly
one solution. This includes absorption probabilities and the first and second moment systems. -/
theorem first_step_unique (hP : P ∈ Matrix.rowStochastic ℝ S) (hA : IsAbsorbingSet P A)
    (boundary forcing : S → ℝ) :
    ∃! x : S → ℝ, (∀ a ∈ A, x a = boundary a) ∧
      (∀ i ∉ A, x i = forcing i + (P *ᵥ x) i) := by
  classical
  let B := boundaryOperator P A
  let g (i : S) := if i ∈ A then boundary i else forcing i
  have hzero (d : S → ℝ) (hBd : B d = 0) : d = 0 := by
    apply harmonic_zero hP hA
    · intro a ha
      simpa [B, boundaryOperator_apply, ha] using congrFun hBd a
    · intro i hi
      exact sub_eq_zero.mp (by simpa [B, boundaryOperator_apply, hi] using congrFun hBd i)
  have hinj : Function.Injective B := by
    intro x y hxy
    have hsub := hzero (x - y) (by rw [map_sub, hxy, sub_self])
    exact sub_eq_zero.mp hsub
  obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.mp hinj g
  have hiff (y : S → ℝ) : B y = g ↔ (∀ a ∈ A, y a = boundary a) ∧
      (∀ i ∉ A, y i = forcing i + (P *ᵥ y) i) := by
    constructor
    · intro hy
      refine ⟨fun a ha => ?_, fun i hi => ?_⟩
      · simpa [B, boundaryOperator_apply, g, ha] using congrFun hy a
      · have he : y i - (P *ᵥ y) i = forcing i := by
          simpa [B, boundaryOperator_apply, g, hi] using congrFun hy i
        linarith
    · rintro ⟨ha, hc⟩
      funext i
      by_cases hi : i ∈ A
      · simpa [B, boundaryOperator_apply, g, hi] using ha i hi
      · simp [B, boundaryOperator_apply, g, hi, hc i hi]
  exact ⟨x, (hiff x).mp hx, fun y hy => hinj ((hiff y).mpr hy |>.trans hx.symm)⟩

end Dirichlet

section ClosedPair

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Fin 3}

/-- State 0 is absorbing and states 1 and 2 communicate deterministically with one another. -/
noncomputable def closedPair : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

theorem closedPair_stochastic : closedPair ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [closedPair]
  · intro i
    fin_cases i <;> norm_num [closedPair, Fin.sum_univ_succ]

private theorem closedPair_column_zero (n : ℕ) (i : Fin 3) : (closedPair ^ n) i 0 = pointMass 0 i := by
  have hcol (j : Fin 3) : closedPair j 0 = pointMass 0 j := by
    fin_cases j <;> norm_num [closedPair, pointMass]
  induction n with
  | zero => simp [Matrix.one_apply, pointMass]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]
    simpa [hcol, pointMass, mul_ite] using ih

theorem closedPair_not_reachable : ¬ IsAbsorbingSet closedPair {0} := by
  intro hA
  obtain ⟨n, _, a, ha, hp⟩ := hA.reaches 1 (by decide)
  have he : a = 0 := ha
  subst a
  have hpos := (positiveWalk_iff_pow_pos closedPair_stochastic n 1 0).mp hp
  rw [closedPair_column_zero] at hpos
  norm_num [pointMass] at hpos

/-- Starting in the closed pair leaves the designated absorbing state unreachable a.s. -/
theorem closedPair_hitting_infinite (h : IsFiniteHomogeneousMarkov μ X closedPair) (i : Fin 3)
    (hi : i ≠ 0) (hstart : marginal μ X 0 = pointMass i) :
    ∀ᵐ ω ∂μ, hittingAfter X ({0} : Set (Fin 3)) 0 ω = ⊤ := by
  letI := h.probability
  have hz (n : ℕ) : μ (stateEvent X n 0) = 0 := by
    apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
    change marginal μ X n 0 = 0
    rw [h.marginal_from_state i hstart, closedPair_column_zero]
    simp [pointMass, hi]
  have hae : ∀ᵐ ω ∂μ, ∀ n, X n ω ≠ 0 := ae_all_iff.mpr fun n =>
    ae_iff.mpr <| by simpa only [not_not] using hz n
  filter_upwards [hae] with ω hω
  exact hittingAfter_eq_top_iff.mpr fun n _ => hω n

theorem closedPair_probability_system (f : Fin 3 → ℝ) :
    (f 0 = 1 ∧ ∀ i ≠ 0, f i = (closedPair *ᵥ f) i) ↔ f 0 = 1 ∧ f 1 = f 2 := by
  have h1 : (closedPair *ᵥ f) 1 = f 2 := by
    norm_num [closedPair, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
  have h2 : (closedPair *ᵥ f) 2 = f 1 := by
    norm_num [closedPair, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail]
  constructor
  · rintro ⟨h0, hc⟩
    exact ⟨h0, (hc 1 (by decide)).trans h1⟩
  · rintro ⟨h0, he⟩
    refine ⟨h0, fun i hi => ?_⟩
    fin_cases i
    · exact False.elim (hi rfl)
    · exact he.trans h1.symm
    · exact he.symm.trans h2.symm

theorem closedPair_no_finite_mean_system :
    ¬ ∃ f : Fin 3 → ℝ, f 0 = 0 ∧ ∀ i ≠ 0, f i = 1 + (closedPair *ᵥ f) i := by
  rintro ⟨f, _, hf⟩
  have h1 := hf 1 (by decide)
  have h2 := hf 2 (by decide)
  simp [closedPair, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail] at h1 h2
  linarith

end ClosedPair

end MathLibrary.StochasticProcesses
