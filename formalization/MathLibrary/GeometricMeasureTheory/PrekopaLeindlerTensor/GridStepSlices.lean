import MathLibrary.GeometricMeasureTheory.PrekopaLeindlerTensor.GridStepMeasurability
import Mathlib.MeasureTheory.Integral.Prod

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal

/-- Fix the actual last coordinate, including at every grid cut. -/
def grid_step_section {d : ℕ} (f : (Fin (d + 1) → ℝ) → ℝ) (s : ℝ) (x : Fin d → ℝ) : ℝ :=
  f ((Fin.last d).insertNth s x)

/-- Lebesgue integral over the remaining real coordinates. -/
noncomputable def grid_step_marginal {d : ℕ} (f : (Fin (d + 1) → ℝ) → ℝ) (s : ℝ) : ℝ :=
  ∫ x, grid_step_section f s x

private theorem grid_step_section_zero_of_outside {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    {R : ℝ} (hZero : ∀ w, (∃ i, w i ∉ Icc (-R) R) → f w = 0) (s : ℝ)
    {x : Fin d → ℝ} (hx : ∃ i, x i ∉ Icc (-R) R) : grid_step_section f s x = 0 := by
  obtain ⟨i, hi⟩ := hx
  exact hZero _ ⟨(Fin.last d).succAbove i, by simpa only [Fin.insertNth_apply_succAbove] using hi⟩

/-- Every fixed slice is a grid step function, including at last-coordinate cuts.

Math Workspace anchor: h-cb267d74d23b0cf3
-/
theorem EuclideanGridStep.section {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : EuclideanGridStep f) (s : ℝ) : EuclideanGridStep (grid_step_section f s) := by
  obtain ⟨B, hB⟩ := hf.bounded
  obtain ⟨R, hR, hZero⟩ := hf.bounded_support
  obtain ⟨C, hC⟩ := hf.constant_on_cells
  refine ⟨fun x => hf.nonnegative _, ⟨B, fun x => hB _⟩,
    ⟨R, hR, fun _ hx => grid_step_section_zero_of_outside hZero s hx⟩,
    ⟨fun i => C ((Fin.last d).succAbove i), ?_⟩⟩
  intro x y hxy
  apply hC
  intro i
  by_cases hi : i = Fin.last d
  · subst i
    simp only [Fin.insertNth_apply_same]
    exact fun _ _ => ⟨Iff.rfl, Iff.rfl⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simpa only [Fin.insertNth_apply_succAbove] using hxy j

/-- Integrating out the first coordinates gives an actual real grid step function
on the retained coordinate, with the original cut cells.

Math Workspace anchor: h-cb267d74d23b0cf3
-/
theorem EuclideanGridStep.marginal {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : EuclideanGridStep f) : RealGridStep (grid_step_marginal f) := by
  obtain ⟨B, hB⟩ := hf.bounded
  obtain ⟨R, hR, hZero⟩ := hf.bounded_support
  obtain ⟨C, hC⟩ := hf.constant_on_cells
  let K : Set (Fin d → ℝ) := univ.pi (fun _ => Icc (-R) R)
  let D := K.indicator (fun _ : Fin d → ℝ => B)
  have hKMeas : MeasurableSet K := MeasurableSet.pi countable_univ fun _ _ => measurableSet_Icc
  have hKFin : (volume : Measure (Fin d → ℝ)) K ≠ ∞ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
  have hDInt : Integrable D := (integrable_indicator_iff hKMeas).2 (integrableOn_const hKFin)
  refine ⟨fun s => integral_nonneg (hf.section s).nonnegative, ⟨∫ x, D x, ?_⟩,
    ⟨R, hR, ?_⟩, ⟨C (Fin.last d), ?_⟩⟩
  · intro s
    apply integral_mono (hf.section s).integrable hDInt
    intro x
    by_cases hx : x ∈ K
    · change grid_step_section f s x ≤ K.indicator (fun _ => B) x
      rw [indicator_of_mem hx]
      exact hB _
    · have hOut : ∃ i, x i ∉ Icc (-R) R := by
        by_contra! hInside
        exact hx (mem_pi.2 fun i _ => hInside i)
      have hZ := grid_step_section_zero_of_outside hZero s hOut
      simp only [D, indicator_of_notMem hx, hZ, le_refl]
  · intro s hs
    have hz : grid_step_section f s = 0 := by
      funext x
      exact hZero _ ⟨Fin.last d, by simpa only [Fin.insertNth_apply_same] using hs⟩
    simp [grid_step_marginal, hz]
  · intro s t hst
    unfold grid_step_marginal
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    apply hC
    intro i
    by_cases hi : i = Fin.last d
    · subst i
      simpa only [Fin.insertNth_apply_same] using hst
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      simp only [Fin.insertNth_apply_succAbove]
      exact fun _ _ => ⟨Iff.rfl, Iff.rfl⟩

/-- Product Lebesgue Fubini for the actual last-coordinate marginal.

Math Workspace anchor: h-cb267d74d23b0cf3
-/
theorem grid_step_integral_eq_marginal {d : ℕ} {f : (Fin (d + 1) → ℝ) → ℝ}
    (hf : EuclideanGridStep f) : (∫ x, f x) = ∫ s, grid_step_marginal f s := by
  let e : ℝ × (Fin d → ℝ) ≃ᵐ (Fin (d + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) (Fin.last d)).symm
  have he : MeasurePreserving e ((volume : Measure ℝ).prod volume) volume :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => (volume : Measure ℝ)) (Fin.last d)).symm
  have hInt : Integrable (f ∘ e) ((volume : Measure ℝ).prod volume) :=
    he.integrable_comp_of_integrable hf.integrable
  calc
    _ = ∫ p : ℝ × (Fin d → ℝ), f (e p) ∂(volume : Measure ℝ).prod volume := (he.integral_comp' f).symm
    _ = ∫ s, ∫ x, f (e (s, x)) := integral_prod (f ∘ e) hInt
    _ = _ := by rfl

end MathLibrary.GeometricMeasureTheory
