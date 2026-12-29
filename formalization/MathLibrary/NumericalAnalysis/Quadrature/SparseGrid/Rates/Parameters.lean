import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Continuous.Envelope
import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Rates.Scalar

/-! # Separating one slow direction and collecting the other coordinate factors -/

open Finset

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- The minimum smoothness over a nonempty list of coordinate rates. -/
def minimumRate {d : ℕ} (rate : Fin (d + 1) → ℝ) : ℝ :=
  (univ.image rate).min' (univ_nonempty.image _)

/-- The number of directions attaining a specified smoothness. -/
def slowCount {d : ℕ} (s : ℝ) (rate : Fin d → ℝ) : ℕ :=
  (univ.filter (fun i => rate i = s)).card

theorem minimumRate_le {d : ℕ} (rate : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    minimumRate rate ≤ rate i :=
  Finset.min'_le _ _ (mem_image_of_mem _ (mem_univ _))

theorem minimumRate_attains {d : ℕ} (rate : Fin (d + 1) → ℝ) :
    ∃ i, rate i = minimumRate rate := by
  obtain ⟨i, _, hi⟩ := mem_image.mp
    (Finset.min'_mem (univ.image rate) (univ_nonempty.image _))
  exact ⟨i, hi⟩

theorem slowCount_split {d : ℕ} {rate : Fin (d + 1) → ℝ} {s : ℝ} {pivot : Fin (d + 1)}
    (hs : rate pivot = s) : slowCount s rate = 1 + slowCount s (fun j => rate (pivot.succAbove j)) := by
  have count {n : ℕ} (u : Fin n → ℝ) :
      (∑ i : Fin n, if u i = s then (1 : ℕ) else 0) = slowCount s u :=
    Finset.sum_boole (R := ℕ) (fun i => u i = s) univ
  rw [← count rate, Fin.sum_univ_succAbove _ pivot, if_pos hs]
  congr 1
  exact count _

private def axisOrder {d : ℕ} (pivot : Fin (d + 1)) : (Fin d → ℕ) × ℕ ≃ (Fin (d + 1) → ℕ) :=
  (Equiv.prodComm (Fin d → ℕ) ℕ).trans (Fin.insertNthEquiv (fun _ : Fin (d + 1) => ℕ) pivot)

/-- Reorder tensor levels so that a chosen coordinate is summed first. -/
theorem tsum_axis {d : ℕ} {f : (Fin (d + 1) → ℕ) → ℝ} (hf : Summable f)
    (pivot : Fin (d + 1)) :
    (∑' l, f l) =
      ∑' q : Fin d → ℕ, ∑' n : ℕ, f (pivot.insertNth n q) := by
  let e := axisOrder pivot
  have sum_p : Summable (f ∘ e) := e.summable_iff.mpr hf
  exact (e.tsum_eq f).symm.trans sum_p.tsum_prod

theorem summable_axis_rows {d : ℕ} {f : (Fin (d + 1) → ℕ) → ℝ} (hf : Summable f)
    (pivot : Fin (d + 1)) :
    Summable (fun q : Fin d → ℕ => ∑' n : ℕ, f (pivot.insertNth n q)) := by
  let e := axisOrder pivot
  have h : Summable (f ∘ e) := e.summable_iff.mpr hf
  exact h.prod

theorem weightedLevel_insert {d : ℕ} (a : Fin (d + 1) → ℝ) (pivot : Fin (d + 1))
    (n : ℕ) (q : Fin d → ℕ) :
    weightedLevel a (pivot.insertNth n q) = a pivot * n +
      weightedLevel (fun i => a (pivot.succAbove i)) q := by
  unfold weightedLevel
  rw [Fin.sum_univ_succAbove _ pivot]
  simp

theorem totalLevel_insert {d : ℕ} (pivot : Fin (d + 1)) (n : ℕ) (q : Fin d → ℕ) :
    totalLevel (pivot.insertNth n q) = n + totalLevel q := by
  unfold totalLevel
  rw [Fin.sum_univ_succAbove _ pivot]
  simp

/-- Fast coordinates have the same relative exponent gap in the work and error bounds. -/
def rateGap (s r : ℝ) : ℝ := (r - s) / (1 + s)

def coordinateFactor (s r X : ℝ) (n : ℕ) : ℝ :=
  if r = s then slowGuard s X n else decay (rateGap s r) n

def coordinateConstant (s r : ℝ) : ℝ :=
  if r = s then 1 + geometricConstant s else geometricConstant (rateGap s r)

theorem coordinateConstant_pos {s r : ℝ} (hs : 0 < s) (hr : s ≤ r) :
    0 < coordinateConstant s r := by
  unfold coordinateConstant
  split_ifs with h
  · linarith [geometricConstant_pos hs]
  · exact geometricConstant_pos (div_pos (sub_pos.mpr (lt_of_le_of_ne hr (Ne.symm h))) (by linarith))

theorem factor_nonneg (s r X : ℝ) (n : ℕ) : 0 ≤ coordinateFactor s r X n := by
  unfold coordinateFactor slowGuard decay
  split_ifs <;> positivity

set_option maxHeartbeats 600000 in
theorem factor_series {d : ℕ} {s X : ℝ} (r : Fin d → ℝ) (hs : 0 < s)
    (hr : ∀ j, s ≤ r j) (hX : 0 ≤ X) :
    Summable (fun l : Fin d → ℕ => ∏ j, coordinateFactor s (r j) X (l j)) ∧
    (∑' l : Fin d → ℕ, ∏ j, coordinateFactor s (r j) X (l j)) ≤
      (∏ j, coordinateConstant s (r j)) * (1 + X) ^ slowCount s r := by
  let b := fun j : Fin d => if r j = s then 1 + X else 1
  have axis (j : Fin d) : Summable (fun n => coordinateFactor s (r j) X n) ∧
      (∑' n, coordinateFactor s (r j) X n) ≤ coordinateConstant s (r j) * b j := by
    by_cases h : r j = s
    · simp only [coordinateFactor, coordinateConstant, b, if_pos h]
      exact slowGuard_sum_bound hs hX
    · simp only [coordinateFactor, coordinateConstant, b, if_neg h, mul_one]
      have gap : 0 < rateGap s (r j) := div_pos (sub_pos.mpr (lt_of_le_of_ne (hr j) (Ne.symm h))) (show 0 < 1 + s by linarith)
      exact ⟨decay_summable gap, (decay_tsum gap).le⟩
  have hsum (j : Fin d) : Summable (coordinateFactor s (r j) X) := (axis j).1
  obtain ⟨series, value⟩ := finite_tuple_series (fun j => coordinateFactor s (r j) X)
    (fun j n => factor_nonneg s (r j) X n) hsum
  refine ⟨series, ?_⟩
  rw [value]
  calc
    _ ≤ ∏ j, coordinateConstant s (r j) * b j :=
      Finset.prod_le_prod (fun j _ => tsum_nonneg (factor_nonneg s (r j) X)) (fun j _ => (axis j).2)
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      congr 1
      unfold b slowCount
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private theorem excess_add_le {a b X : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 ≤ X) :
    max (a - X) 0 + max (b - X) 0 ≤ max (a + b - X) 0 := by
  rcases le_total (a - X) 0 with az | az <;> rcases le_total (b - X) 0 with bz | bz
  · rw [max_eq_right az, max_eq_right bz, add_zero]
    exact le_max_right _ _
  · rw [max_eq_right az, max_eq_left bz, zero_add]
    exact (by linarith : b - X ≤ a + b - X).trans (le_max_left _ _)
  · rw [max_eq_left az, max_eq_right bz, add_zero]
    exact (by linarith : a - X ≤ a + b - X).trans (le_max_left _ _)
  · rw [max_eq_left az, max_eq_left bz]
    exact (by linarith : a - X + (b - X) ≤ a + b - X).trans (le_max_left _ _)

theorem sum_excess_le {ι : Type*} (F : Finset ι) (a : ι → ℝ) {X : ℝ}
    (hX : 0 ≤ X) (ha : ∀ i, 0 ≤ a i) :
    (∑ i ∈ F, max (a i - X) 0) ≤ max ((∑ i ∈ F, a i) - X) 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add_right ih _).trans (excess_add_le (ha i) (sum_nonneg (fun j _ => ha j)) hX)

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
