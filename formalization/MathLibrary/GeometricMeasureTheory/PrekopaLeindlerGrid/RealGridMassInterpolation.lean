import MathLibrary.GeometricMeasureTheory.PrekopaLeindlerGrid.StepMassInterpolation
import MathLibrary.GeometricMeasureTheory.PrekopaLeindlerGrid.GridStepFunctions
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Tuple.Basic

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Set

private theorem mem_adjacent_grid_interval {n : ℕ} (q : Fin (n + 1) ↪o ℝ) {x : ℝ}
    (hx : x ∉ range q) (hLeft : ∃ j, q j < x) (hRight : ∃ j, x < q j) :
    ∃ i : Fin n, x ∈ Ioo (q i.castSucc) (q i.succ) := by
  classical
  let j := Fin.find (fun k => x < q k) hRight
  have hj : x < q j := Fin.find_spec hRight
  obtain ⟨k, hk⟩ := hLeft
  have hjPos : 0 < j.val := by
    by_contra! h
    have hjk : j ≤ k := by change j.val ≤ k.val; omega
    exact (hj.trans_le (q.monotone hjk)).not_gt hk
  let i : Fin n := ⟨j.val - 1, by have h := j.isLt; omega⟩
  have hiSucc : i.succ = j := by
    apply Fin.ext
    change j.val - 1 + 1 = j.val
    omega
  have hiLt : i.castSucc < j := by
    change j.val - 1 < j.val
    omega
  have hi : q i.castSucc ≤ x := le_of_not_gt (Fin.find_min hRight hiLt)
  exact ⟨i, lt_of_le_of_ne hi (fun h => hx ⟨i.castSucc, h⟩), hiSucc.symm ▸ hj⟩

private theorem adjacent_grid_points_same {n : ℕ} (q : Fin (n + 1) ↪o ℝ) {C : Finset ℝ}
    (hC : (C : Set ℝ) ⊆ range q) {i : Fin n} {x y : ℝ}
    (hx : x ∈ Ioo (q i.castSucc) (q i.succ)) (hy : y ∈ Ioo (q i.castSucc) (q i.succ)) :
    same_real_grid_cell C x y := by
  intro c hc
  obtain ⟨j, rfl⟩ := hC hc
  have hSide : j ≤ i.castSucc ∨ i.succ ≤ j := by
    change j.val ≤ i.val ∨ i.val + 1 ≤ j.val
    omega
  rcases hSide with h | h
  · have h1 := (q.monotone h).trans_lt hx.1
    have h2 := (q.monotone h).trans_lt hy.1
    exact ⟨iff_of_false h1.not_gt h2.not_gt, iff_of_true h1 h2⟩
  · have h1 := hx.2.trans_le (q.monotone h)
    have h2 := hy.2.trans_le (q.monotone h)
    exact ⟨iff_of_true h1 h2, iff_of_false h1.not_gt h2.not_gt⟩

/-- The textbook finite cuts give genuine sorted bounded interval representatives.
Cut-point values are discarded only under real Lebesgue integration. -/
theorem RealGridStep.nonempty_orderedStepCells {f : ℝ → ℝ} (hf : RealGridStep f) :
    Nonempty (OrderedStepCells f) := by
  classical
  obtain ⟨hn, _, ⟨R, _, hOutside⟩, C, hConst⟩ := hf
  let D : Finset ℝ := insert (-R - 1) (insert (R + 1) C)
  let n := D.card - 1
  have hCard : D.card = n + 1 := by
    have hPos : 0 < D.card := Finset.card_pos.mpr ⟨-R - 1, by simp [D]⟩
    change D.card = D.card - 1 + 1
    omega
  let q := D.orderEmbOfFin hCard
  have hRange : range q = (D : Set ℝ) := D.range_orderEmbOfFin hCard
  have hL (i : Fin n) : q i.castSucc < q i.succ := q.strictMono (by
    change i.val < i.val + 1
    omega)
  let mid : Fin n → ℝ := fun i => (q i.castSucc + q i.succ) / 2
  have hMid (i : Fin n) : mid i ∈ Ioo (q i.castSucc) (q i.succ) := by
    have hh := hL i
    change q i.castSucc < (q i.castSucc + q i.succ) / 2 ∧
      (q i.castSucc + q i.succ) / 2 < q i.succ
    exact ⟨by linarith, by linarith⟩
  have hC : (C : Set ℝ) ⊆ range q := by
    rw [hRange]
    intro c hc
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc)
  refine ⟨⟨n, fun i => q i.castSucc, fun i => q i.succ, fun i => f (mid i), hL, ?_,
    fun i => hn (mid i), ?_, ?_⟩⟩
  · intro i j hij
    apply q.monotone
    change i.val + 1 ≤ j.val
    change i.val < j.val at hij
    omega
  · intro i x hx
    exact hConst _ _ (adjacent_grid_points_same q hC hx (hMid i))
  · have hAvoid : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ (D : Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp (D.finite_toSet.measure_zero volume)
    filter_upwards [hAvoid] with x hx hgap
    apply hOutside
    intro hInside
    have hxRange : x ∉ range q := hRange.symm ▸ hx
    have hLeft : ∃ i, q i < x := by
      have h : -R - 1 ∈ range q := by rw [hRange]; simp [D]
      obtain ⟨j, hj⟩ := h
      refine ⟨j, ?_⟩
      rw [hj]
      have h := hInside.1
      linarith
    have hRight : ∃ i, x < q i := by
      have h : R + 1 ∈ range q := by rw [hRange]; simp [D]
      obtain ⟨j, hj⟩ := h
      refine ⟨j, ?_⟩
      rw [hj]
      have h := hInside.2
      linarith
    obtain ⟨i, hi⟩ := mem_adjacent_grid_interval q hxRange hLeft hRight
    exact hgap (mem_iUnion.mpr ⟨i, hi⟩)

/-- The one-dimensional Prékopa–Leindler inequality for actual finite real
grids, with the hypothesis holding at every pair of real arguments.

Math Workspace anchor: h-209adae5d596b7c3
-/
theorem integral_rpow_mul_le_of_realGridStep {f g h : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hf : RealGridStep f) (hg : RealGridStep g) (hh : RealGridStep h)
    (hPoint : ∀ x y : ℝ, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) :
    (∫ x, f x) ^ (1 - t) * (∫ x, g x) ^ t ≤ ∫ x, h x := by
  obtain ⟨P⟩ := hf.nonempty_orderedStepCells
  obtain ⟨Q⟩ := hg.nonempty_orderedStepCells
  obtain ⟨H⟩ := hh.nonempty_orderedStepCells
  exact P.integral_rpow_mul_le_of_ordered_step_cells Q ht ht' H.integrable hh.1 hPoint

end MathLibrary.GeometricMeasureTheory
