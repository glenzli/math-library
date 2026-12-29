import MathLibrary.GeometricMeasureTheory.PrekopaLeindlerGrid.GridStepFunctions
import Mathlib.MeasureTheory.Constructions.Pi

open Filter MeasureTheory Set
open scoped ENNReal

namespace MathLibrary.GeometricMeasureTheory

private theorem measurable_of_finite_grid_tests {X Y ι : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Finite ι]
    {f : X → Y} (A B : ι → Set X)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    (hconst : ∀ x y, (∀ i, (x ∈ A i ↔ y ∈ A i) ∧ (x ∈ B i ↔ y ∈ B i)) → f x = f y) :
    Measurable f := by
  classical
  let cell (w : ι → Bool × Bool) : Set X :=
    ⋂ i, (if (w i).1 then A i else (A i)ᶜ) ∩ (if (w i).2 then B i else (B i)ᶜ)
  have hCell (w : ι → Bool × Bool) : MeasurableSet (cell w) := by
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.inter
    · split
      · exact hA i
      · exact (hA i).compl
    · split
      · exact hB i
      · exact (hB i).compl
  have hSame (w : ι → Bool × Bool) {x y : X} (hx : x ∈ cell w) (hy : y ∈ cell w) :
      f x = f y := by
    apply hconst x y
    intro i
    have hwx := mem_iInter.1 hx i
    have hwy := mem_iInter.1 hy i
    constructor
    · cases h : (w i).1
      · exact iff_of_false (by simpa [h] using hwx.1) (by simpa [h] using hwy.1)
      · exact iff_of_true (by simpa [h] using hwx.1) (by simpa [h] using hwy.1)
    · cases h : (w i).2
      · exact iff_of_false (by simpa [h] using hwx.2) (by simpa [h] using hwy.2)
      · exact iff_of_true (by simpa [h] using hwx.2) (by simpa [h] using hwy.2)
  intro s _
  let selected (w : ι → Bool × Bool) : Set X := if ∃ x ∈ cell w, f x ∈ s then cell w else ∅
  have heq : f ⁻¹' s = ⋃ w : ι → Bool × Bool, selected w := by
    ext x
    constructor
    · intro hx
      let w : ι → Bool × Bool := fun i => (decide (x ∈ A i), decide (x ∈ B i))
      have hxw : x ∈ cell w := by
        apply mem_iInter.2
        intro i
        by_cases hi : x ∈ A i <;> by_cases hj : x ∈ B i <;> simp [w, hi, hj]
      have hs : ∃ y ∈ cell w, f y ∈ s := ⟨x, hxw, hx⟩
      exact mem_iUnion.2 ⟨w, by simpa only [selected, if_pos hs] using hxw⟩
    · intro hx
      obtain ⟨w, hw⟩ := mem_iUnion.1 hx
      by_cases hs : ∃ x ∈ cell w, f x ∈ s
      · have hwx : x ∈ cell w := by simpa only [selected, if_pos hs] using hw
        obtain ⟨y, hy, hys⟩ := hs
        change f x ∈ s
        rw [hSame w hwx hy]
        exact hys
      · simp only [selected, if_neg hs, mem_empty_iff_false] at hw
  rw [heq]
  apply MeasurableSet.iUnion
  intro w
  by_cases hs : ∃ x ∈ cell w, f x ∈ s
  · simpa only [selected, if_pos hs] using hCell w
  · simp only [selected, if_neg hs, MeasurableSet.empty]

theorem RealGridStep.measurable {f : ℝ → ℝ} (hf : RealGridStep f) : Measurable f := by
  obtain ⟨_, _, _, C, hc⟩ := hf
  refine measurable_of_finite_grid_tests (fun c : C => Iio (c : ℝ)) (fun c : C => Ioi (c : ℝ))
    (fun _ => measurableSet_Iio) (fun _ => measurableSet_Ioi) ?_
  intro x y hxy
  exact hc x y (fun c h => hxy ⟨c, h⟩)

theorem EuclideanGridStep.measurable {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : EuclideanGridStep f) : Measurable f := by
  obtain ⟨C, hc⟩ := hf.constant_on_cells
  let ι := Σ i : Fin d, C i
  let A (j : ι) : Set (Fin d → ℝ) := {x | x j.1 < j.2.val}
  let B (j : ι) : Set (Fin d → ℝ) := {x | j.2.val < x j.1}
  have hA (j : ι) : MeasurableSet (A j) := measurableSet_Iio.preimage (measurable_pi_apply j.1)
  have hB (j : ι) : MeasurableSet (B j) := measurableSet_Ioi.preimage (measurable_pi_apply j.1)
  exact measurable_of_finite_grid_tests A B hA hB
    (fun x y hxy => hc x y (fun i c h => hxy ⟨i, ⟨c, h⟩⟩))

private theorem integrable_nonnegative_bounded_support {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Measurable f) (hNonneg : ∀ x, 0 ≤ f x)
    {B : ℝ} (hB : ∀ x, f x ≤ B) {s : Set X} (hs : MeasurableSet s) (hFin : μ s ≠ ∞)
    (hZero : ∀ x ∉ s, f x = 0) : Integrable f μ := by
  have hDom : Integrable (s.indicator fun _ : X => B) μ :=
    (integrable_indicator_iff hs).2 (integrableOn_const hFin)
  refine hDom.mono' hf.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg x)]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact hB x
  · simp only [indicator_of_notMem hx, hZero x hx, le_refl]

theorem RealGridStep.integrable {f : ℝ → ℝ} (hf : RealGridStep f) : Integrable f := by
  have hMeas := hf.measurable
  obtain ⟨hNonneg, ⟨B, hB⟩, ⟨R, _, hZero⟩, _⟩ := hf
  exact integrable_nonnegative_bounded_support hMeas hNonneg hB measurableSet_Icc
    isCompact_Icc.measure_lt_top.ne hZero

theorem EuclideanGridStep.integrable {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : EuclideanGridStep f) :
    Integrable f := by
  classical
  obtain ⟨B, hB⟩ := hf.bounded
  obtain ⟨R, _, hZero⟩ := hf.bounded_support
  let s : Set (Fin d → ℝ) := univ.pi (fun _ => Icc (-R) R)
  have hs : MeasurableSet s := MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Icc)
  have hFinite : (volume : Measure (Fin d → ℝ)) s ≠ ∞ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
  apply integrable_nonnegative_bounded_support hf.measurable hf.nonnegative hB hs hFinite
  intro x hx
  apply hZero x
  by_contra! noOutside
  exact hx (mem_pi.2 fun i _ => noOutside i)

end MathLibrary.GeometricMeasureTheory
