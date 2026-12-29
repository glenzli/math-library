import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Rates.Rows
import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Rates.Budget

/-! # Weighted Smolyak node, integral error, and budget rates -/

open Finset

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- Math Workspace anchor: h-74bd17f402fcc0dd
Bounds for the true cardinality are obtained from disjoint birth blocks. -/
theorem weighted_candidates_le_work {d : ℕ} {rate : Fin d → ℝ} (pos : ∀ j, 0 < rate j) (L : ℝ) :
    ((weightedCandidates (smoothnessWeight rate) L).card : ℝ) ≤ (2 : ℝ) ^ d * ∑' l, workTerm rate L l := by
  let cut := weightedIndices (smoothnessWeight rate) L
  have wpos (j : Fin d) : 0 < smoothnessWeight rate j := by
    unfold smoothnessWeight
    linarith [pos j]
  have work_eq : (∑' l, workTerm rate L l) = ∑ l ∈ cut, (2 : ℝ) ^ totalLevel l := by
    rw [tsum_eq_sum (s := cut) (f := workTerm rate L) (fun l hl => if_neg hl)]
    exact sum_congr rfl (fun l hl => if_pos hl)
  have birth (l : Fin d → ℕ) : (∏ i, birthSize (l i)) ≤ 2 ^ d * 2 ^ totalLevel l := by
    have h := birthBlock_work_bound l
    simpa only [Fintype.card_piFinset, birthGrid_card] using h
  rw [weightedCandidates_card wpos, work_eq, mul_sum]
  push_cast
  exact sum_le_sum (fun l _ => by exact_mod_cast birth l)

/-- Math Workspace anchor: h-74bd17f402fcc0dd
The original two bounds use a common constant depending only on the dimension and rate vector. -/
theorem anisotropic_smolyak_rates {d : ℕ} (rate : Fin (d + 1) → ℝ) (pos : ∀ j, 0 < rate j) :
    let s := minimumRate rate
    let e := slowCount s rate - 1
    ∃ C > 0,
      (∀ L : ℝ, 0 ≤ L →
        ((weightedCandidates (smoothnessWeight rate) L).card : ℝ) ≤
          C * (2 : ℝ) ^ (L / (1 + s)) * (1 + L) ^ e) ∧
      (∀ (A : ℝ), 0 < A → ∀ f : (Fin (d + 1) → ℝ) → ℝ,
        ContinuousOn f (unitCube (d + 1)) → AnisotropicEnvelope rate A f →
        ∀ L : ℝ, 0 ≤ L →
          |cubeIntegral f - weightedRule rate L f| ≤
            C * A * (2 : ℝ) ^ (-(s / (1 + s)) * L) * (1 + L) ^ e) := by
  dsimp only
  let s := minimumRate rate
  let e := slowCount s rate - 1
  let w := 1 + s
  obtain ⟨p, hp⟩ := minimumRate_attains rate
  let r := fun j : Fin d => rate (p.succAbove j)
  have pos_s : 0 < s := show 0 < minimumRate rate from hp ▸ pos p
  have wone : 1 ≤ w := by dsimp [w]; linarith
  have wpos : 0 < w := zero_lt_one.trans_le wone
  have e_count : slowCount s r = e := by
    have equality := slowCount_split hp
    change slowCount s rate = 1 + slowCount s r at equality
    dsimp [e]
    omega
  let B := ∏ j, coordinateConstant s (r j)
  have Bpos : 0 < B := prod_pos (fun j _ => coordinateConstant_pos pos_s
    (minimumRate_le rate (p.succAbove j)))
  let K := (2 : ℝ) ^ (d + 1) * (2 * B)
  let E := geometricConstant s * B
  have Kpos : 0 < K := by dsimp [K]; positivity
  have Epos : 0 < E := mul_pos (geometricConstant_pos pos_s) Bpos
  have factor (L : ℝ) (hL : 0 ≤ L) :
      Summable (fun q : Fin d → ℕ => ∏ j, coordinateFactor s (r j) (L / w) (q j)) ∧
      (∑' q : Fin d → ℕ, ∏ j, coordinateFactor s (r j) (L / w) (q j)) ≤ B * (1 + L) ^ e := by
    obtain ⟨a, b⟩ := factor_series r pos_s
      (fun j => minimumRate_le rate (p.succAbove j)) (div_nonneg hL wpos.le)
    refine ⟨a, b.trans ?_⟩
    rw [e_count]
    have div_le : L / w ≤ L := (div_le_iff₀ wpos).mpr (by simpa using mul_le_mul_of_nonneg_left wone hL)
    gcongr
  refine ⟨K + E, by positivity, ?_, ?_⟩
  · intro L hL
    let P := (1 + L) ^ e
    let M := (2 : ℝ) ^ (L / w)
    have wterm := workTerm_summable rate L
    have bound : (∑' l, workTerm rate L l) ≤ (2 * M) * (B * P) := by
      rw [tsum_axis wterm p]
      calc
        _ ≤ ∑' q : Fin d → ℕ, (2 * M) * ∏ j, coordinateFactor s (r j) (L / w) (q j) :=
          Summable.tsum_le_tsum (work_row_le pos_s (minimumRate_le rate) p hp)
            (summable_axis_rows wterm p) ((factor L hL).1.mul_left _)
        _ ≤ _ := by
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (factor L hL).2 (by dsimp [M]; positivity)
    change ((weightedCandidates (smoothnessWeight rate) L).card : ℝ) ≤ (K + E) * M * P
    calc
      _ ≤ (2 : ℝ) ^ (d + 1) * ∑' l, workTerm rate L l := weighted_candidates_le_work pos L
      _ ≤ (2 : ℝ) ^ (d + 1) * ((2 * M) * (B * P)) :=
        mul_le_mul_of_nonneg_left bound (by positivity)
      _ = K * M * P := by dsimp [K]; ring
      _ ≤ _ := by gcongr; linarith
  · intro A hA f cont envelope L hL
    let P := (1 + L) ^ e
    let M := (2 : ℝ) ^ (-(s / w) * L)
    have wterm := weightedTail_summable pos L
    have bound : (∑' l, weightedTail rate L l) ≤ (geometricConstant s * M) * (B * P) := by
      rw [tsum_axis wterm p]
      calc
        _ ≤ ∑' q : Fin d → ℕ, (geometricConstant s * M) * ∏ j, coordinateFactor s (r j) (L / w) (q j) :=
          Summable.tsum_le_tsum (error_row_le pos_s hL (minimumRate_le rate) p hp)
            (summable_axis_rows wterm p) ((factor L hL).1.mul_left _)
        _ ≤ _ := by
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (factor L hL).2
            (mul_nonneg (geometricConstant_pos pos_s).le (by dsimp [M]; positivity))
    change |cubeIntegral f - weightedRule rate L f| ≤ (K + E) * A * M * P
    calc
      _ ≤ A * ∑' l, weightedTail rate L l := weightedRule_error_envelope pos cont envelope L
      _ ≤ A * ((geometricConstant s * M) * (B * P)) := mul_le_mul_of_nonneg_left bound hA.le
      _ = E * A * M * P := by dsimp [E]; ring
      _ ≤ _ := by gcongr; linarith

/-- Math Workspace anchor: h-74bd17f402fcc0dd
For every sufficiently large natural node budget, an actual weighted cutoff has the advertised error. -/
theorem anisotropic_smolyak_budget {d : ℕ} (rate : Fin (d + 1) → ℝ) (pos : ∀ j, 0 < rate j) :
    let s := minimumRate rate
    let e := slowCount s rate - 1
    ∃ D > 0, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ L : ℝ,
      0 ≤ L ∧ (weightedCandidates (smoothnessWeight rate) L).card ≤ N ∧
      ∀ (A : ℝ), 0 < A → ∀ f : (Fin (d + 1) → ℝ) → ℝ,
        ContinuousOn f (unitCube (d + 1)) → AnisotropicEnvelope rate A f →
        |cubeIntegral f - weightedRule rate L f| ≤
          D * A * (N : ℝ) ^ (-s) * (1 + Real.log (N : ℝ)) ^ ((1 + s) * e) := by
  dsimp only
  let s := minimumRate rate
  let e := slowCount s rate - 1
  obtain ⟨p, hp⟩ := minimumRate_attains rate
  have spos : 0 < s := show 0 < minimumRate rate from hp ▸ pos p
  obtain ⟨C, _, cost, error⟩ := anisotropic_smolyak_rates rate pos
  obtain ⟨D, Dpos, select⟩ := exponential_budget (C := C) spos e
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max C 1)
  refine ⟨D, Dpos, N₀, ?_⟩
  intro N hN
  obtain ⟨L, L₀, nBound, eBound⟩ := select N (hN₀.trans (Nat.cast_le.mpr hN))
  have allowed := (cost L L₀).trans nBound
  refine ⟨L, L₀, Nat.cast_le.mp allowed, ?_⟩
  intro A Apos f cont envelope
  calc
    _ ≤ C * A * (2 : ℝ) ^ (-(s / (1 + s)) * L) * (1 + L) ^ e := error A Apos f cont envelope L L₀
    _ = A * (C * (2 : ℝ) ^ (-(s / (1 + s)) * L) * (1 + L) ^ e) := by ring
    _ ≤ A * (D * (N : ℝ) ^ (-s) * (1 + Real.log (N : ℝ)) ^ ((1 + s) * e)) :=
      mul_le_mul_of_nonneg_left eBound Apos.le
    _ = _ := by ring

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
