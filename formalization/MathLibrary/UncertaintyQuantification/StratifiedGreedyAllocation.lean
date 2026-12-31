import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace MathLibrary.UncertaintyQuantification

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Variance as a function of the fixed coefficients and sample counts. -/
def stratifiedVariance (a : ι → ℝ) (n : ι → ℕ) : ℝ := ∑ i, a i / (n i : ℝ)

/-- The decrease from giving one more sample to a stratum with `n` samples. -/
def marginalGain (a : ℝ) (n : ℕ) : ℝ := a / ((n : ℝ) * ((n : ℝ) + 1))

/-- Increase one coordinate of a sample allocation. -/
def bumpStratum (n : ι → ℕ) (j : ι) : ι → ℕ := fun i => n i + if i = j then 1 else 0

omit [Fintype ι] in
theorem le_bumpStratum (n : ι → ℕ) (j i : ι) : n i ≤ bumpStratum n j i :=
  Nat.le_add_right _ _

theorem bumpStratum_total (n : ι → ℕ) (j : ι) :
    (∑ i, bumpStratum n j i) = (∑ i, n i) + 1 := by
  simp [bumpStratum, Finset.sum_add_distrib]

theorem marginalGain_antitone {a : ℝ} (ha : 0 ≤ a) {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) : marginalGain a n ≤ marginalGain a m := by
  have hmReal : (0 : ℝ) < m := by exact_mod_cast hm
  have hmnReal : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact div_le_div_of_nonneg_left ha (mul_pos hmReal (by linarith))
    (mul_le_mul hmnReal (by linarith) (by linarith) (hmReal.le.trans hmnReal))

theorem stratifiedVariance_bump (a : ι → ℝ) (n : ι → ℕ) (j : ι) (hn : 0 < n j) :
    stratifiedVariance a (bumpStratum n j) + marginalGain (a j) (n j) = stratifiedVariance a n := by
  have hNew := Finset.sum_erase_add (Finset.univ : Finset ι)
    (fun i => a i / (bumpStratum n j i : ℝ)) (Finset.mem_univ j)
  have hOld := Finset.sum_erase_add (Finset.univ : Finset ι)
    (fun i => a i / (n i : ℝ)) (Finset.mem_univ j)
  have hOthers : (∑ i ∈ (Finset.univ : Finset ι).erase j, a i / (bumpStratum n j i : ℝ)) =
      ∑ i ∈ (Finset.univ : Finset ι).erase j, a i / (n i : ℝ) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [bumpStratum, (Finset.mem_erase.mp hi).1]
  have hnReal : (0 : ℝ) < n j := by exact_mod_cast hn
  have hPoint : a j / ((n j : ℝ) + 1) + marginalGain (a j) (n j) = a j / (n j : ℝ) := by
    have hAdd : (n j : ℝ) + 1 ≠ 0 := by linarith
    unfold marginalGain
    field_simp [hnReal.ne', hAdd]
  have hBump : bumpStratum n j j = n j + 1 := by simp [bumpStratum]
  unfold stratifiedVariance
  rw [← hNew, ← hOld, hOthers, add_assoc]
  dsimp only
  rw [hBump, Nat.cast_add, Nat.cast_one, hPoint]

/-- A greedy run makes the indicated number of increments, allowing any maximal
marginal gain at each step. -/
inductive StratifiedGreedyRun (a : ι → ℝ) : ℕ → (ι → ℕ) → (ι → ℕ) → Prop where
  | nil (n : ι → ℕ) : StratifiedGreedyRun a 0 n n
  | cons {k : ℕ} {n result : ι → ℕ} (j : ι)
      (maximal : ∀ i, marginalGain (a i) (n i) ≤ marginalGain (a j) (n j))
      (rest : StratifiedGreedyRun a k (bumpStratum n j) result) :
      StratifiedGreedyRun a (k + 1) n result

namespace StratifiedGreedyRun

variable {a : ι → ℝ}

theorem exists_run [Nonempty ι] (k : ℕ) (n : ι → ℕ) : ∃ result, StratifiedGreedyRun a k n result := by
  induction k generalizing n with
  | zero => exact ⟨n, .nil n⟩
  | succ k ih =>
      obtain ⟨j, _, hMax⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
        (fun i => marginalGain (a i) (n i)) Finset.univ_nonempty
      obtain ⟨result, hRest⟩ := ih (bumpStratum n j)
      exact ⟨result, .cons j (fun i => hMax i (Finset.mem_univ i)) hRest⟩

theorem total {k : ℕ} {n result : ι → ℕ} (run : StratifiedGreedyRun a k n result) :
    (∑ i, result i) = (∑ i, n i) + k := by
  induction run with
  | nil => simp
  | cons j maximal rest ih =>
      rw [ih, bumpStratum_total]
      omega

omit [Fintype ι] in
theorem start_le_result {k : ℕ} {n result : ι → ℕ} (run : StratifiedGreedyRun a k n result) :
    ∀ i, n i ≤ result i := by
  induction run with
  | nil => exact fun _ => le_rfl
  | cons j maximal rest ih => exact fun i => (le_bumpStratum _ j i).trans (ih i)

theorem minimizes {k : ℕ} {n result : ι → ℕ} (ha : ∀ i, 0 ≤ a i)
    (run : StratifiedGreedyRun a k n result) :
    ∀ m : ι → ℕ, (∀ i, 0 < n i) → (∀ i, n i ≤ m i) →
      (∑ i, m i) = (∑ i, n i) + k → stratifiedVariance a result ≤ stratifiedVariance a m := by
  induction run with
  | nil n =>
      intro m hPos hGe hBudget
      have hEq : n = m := by
        funext i
        by_contra h
        have hStrict := (hGe i).lt_of_ne h
        have hSum := Finset.sum_lt_sum (fun i _ => hGe i) ⟨i, Finset.mem_univ i, hStrict⟩
        omega
      rw [hEq]
  | @cons k n result j hMax rest ih =>
      intro m hPos hGe hBudget
      have hNewPos (i : ι) : 0 < bumpStratum n j i := (hPos i).trans_le (le_bumpStratum n j i)
      by_cases hStrict : n j < m j
      · apply ih m hNewPos
        · intro i
          by_cases hi : i = j
          · subst i
            simpa [bumpStratum] using hStrict
          · simpa [bumpStratum, hi] using hGe i
        · rw [bumpStratum_total]
          omega
      · have hJ : m j = n j := le_antisymm (le_of_not_gt hStrict) (hGe j)
        have hSum : (∑ i, n i) < ∑ i, m i := by omega
        obtain ⟨l, _, hL⟩ := Finset.exists_lt_of_sum_lt hSum
        have hlne : l ≠ j := by
          intro h
          subst l
          omega
        let lower : ι → ℕ := fun i => if i = l then m i - 1 else m i
        have hOriginal : bumpStratum lower l = m := by
          funext i
          by_cases hi : i = l
          · subst i
            simp [bumpStratum, lower, Nat.sub_add_cancel (show 1 ≤ m l by omega)]
          · simp [bumpStratum, lower, hi]
        have hLowerGe (i : ι) : n i ≤ lower i := by
          by_cases hi : i = l
          · subst i
            simp only [lower, if_pos rfl]
            omega
          · simpa [lower, hi] using hGe i
        have hLowerJ : lower j = n j := by simp [lower, Ne.symm hlne, hJ]
        have hReplacementGe (i : ι) : bumpStratum n j i ≤ bumpStratum lower j i :=
          Nat.add_le_add_right (hLowerGe i) _
        have hReplacementBudget : (∑ i, bumpStratum lower j i) = (∑ i, bumpStratum n j i) + k := by
          have hTotal : (∑ i, m i) = (∑ i, lower i) + 1 := hOriginal ▸ bumpStratum_total lower l
          rw [bumpStratum_total, bumpStratum_total]
          omega
        have hGain := (marginalGain_antitone (ha l) (hPos l) (hLowerGe l)).trans (hMax l)
        rw [← hLowerJ] at hGain
        have hDropped := stratifiedVariance_bump a lower l ((hPos l).trans_le (hLowerGe l))
        rw [hOriginal] at hDropped
        have hAdded := stratifiedVariance_bump a lower j ((hPos j).trans_le (hLowerGe j))
        have hVariance : stratifiedVariance a (bumpStratum lower j) ≤ stratifiedVariance a m := by
          linarith
        exact (ih (bumpStratum lower j) hNewPos hReplacementGe hReplacementBudget).trans hVariance

end StratifiedGreedyRun

/-- Math Workspace anchor: h-4b7997bd505ba1c0

Proposition 6.3. Starting with one sample per stratum, every sequence of maximal
marginal choices yields an optimal integer allocation at the given total budget. -/
theorem stratified_greedy_integer_optimal [Nonempty ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (N : ℕ) (hBudget : Fintype.card ι ≤ N) :
    let start : ι → ℕ := fun _ => 1
    let k := N - Fintype.card ι
    (∃ result, StratifiedGreedyRun a k start result) ∧
    ∀ result, StratifiedGreedyRun a k start result →
      (∀ i, 1 ≤ result i) ∧ (∑ i, result i) = N ∧
        ∀ alternative, (∀ i, 1 ≤ alternative i) → (∑ i, alternative i) = N →
          stratifiedVariance a result ≤ stratifiedVariance a alternative := by
  let start : ι → ℕ := fun _ => 1
  let k := N - Fintype.card ι
  have hStartTotal : (∑ i, start i) = Fintype.card ι := by simp [start]
  have hN : (∑ i, start i) + k = N := by
    rw [hStartTotal]
    exact Nat.add_sub_of_le hBudget
  refine ⟨StratifiedGreedyRun.exists_run k start, ?_⟩
  intro result hRun
  change StratifiedGreedyRun a k start result at hRun
  refine ⟨hRun.start_le_result, hRun.total.trans hN, ?_⟩
  intro alternative hPositive hTotal
  exact hRun.minimizes ha alternative (fun _ => Nat.one_pos) hPositive (hTotal.trans hN.symm)

end

end MathLibrary.UncertaintyQuantification
