import MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
import MathLibrary.ApproximationTheory.WeightedSparseMergedGain

namespace MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SparseMergedNoiseGain
open MathLibrary.ApproximationTheory.WeightedSparseGridNoise
open MathLibrary.ApproximationTheory.WeightedSparseMergedGain
open MathLibrary.ApproximationTheory.MinimalLayerWeights
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open scoped BigOperators Classical
noncomputable section

def iWeight {d : ℕ} (w : Fin d → ℕ) (L : ℕ) (x : Fin d → ℝ) : ℝ :=
  xWeight (fun i => (w i : ℝ)) (L : ℝ) x

def iCoeff {d : ℕ} (w : Fin d → ℕ) (t : ℕ) : ℝ :=
  ∑ u ∈ iIndex w t, ∏ i, gV (u i)

def iEligible {d : ℕ} (w j : Fin d → ℕ) (L : ℕ) : Finset (Fin d → ℕ) :=
  (iIndex w L).filter (fun l => ∀ i, j i ≤ l i)

theorem i_eligible_mem {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (j l : Fin d → ℕ) (L : ℕ) :
    l ∈ iEligible w j L ↔ iCost w l ≤ L ∧ ∀ i, j i ≤ l i := by
  simp only [iEligible, Finset.mem_filter, i_index_mem hw]

theorem i_shift_forward {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (j l : Fin d → ℕ) (L : ℕ) (hl : l ∈ iEligible w j L) :
    l - j ∈ iIndex w (L - iCost w j) := by
  have H := (i_eligible_mem hw j l L).mp hl
  have he := i_cost_add w j (l - j)
  rw [k_add_sub H.2] at he
  exact (i_index_mem hw _ _).mpr (by omega)

theorem i_shift_backward {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (j u : Fin d → ℕ) (L : ℕ) (hj : iCost w j ≤ L)
    (hu : u ∈ iIndex w (L - iCost w j)) :
    j + u ∈ iEligible w j L := by
  apply (i_eligible_mem hw j (j + u) L).mpr
  refine ⟨?_, fun i => ?_⟩
  · rw [i_cost_add]
    have H := (i_index_mem hw _ _).mp hu
    omega
  · change j i ≤ j i + u i
    omega

theorem i_shift_sum {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (j : Fin d → ℕ) (L : ℕ) (hj : iCost w j ≤ L) :
    (∑ l ∈ iEligible w j L, ∏ i, gV (l i - j i)) =
      ∑ u ∈ iIndex w (L - iCost w j), ∏ i, gV (u i) := by
  refine Finset.sum_bij' (fun l _ => l - j) (fun u _ => j + u)
    (fun l hl => i_shift_forward hw j l L hl) (fun u hu => i_shift_backward hw j u L hj hu) ?_ ?_ ?_
  · intro l hl
    exact k_add_sub ((i_eligible_mem hw j l L).mp hl).2
  · intro u _
    exact k_sub_add j u
  · intro l _
    rfl

theorem i_weight_definition {d : ℕ} (w : Fin d → ℕ) (L : ℕ) (x : Fin d → ℝ) :
    iWeight w L x = ∑ l ∈ iIndex w L, ∏ i, bDWeight (l i) (x i) := rfl

/-- Math Workspace anchor: h-b6430776d46643fb -/
theorem i_weight_actual {d : ℕ} {w j : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (L : ℕ) {x : Fin d → ℝ} (hx : ∀ i, x i ∈ rH (j i)) (hj : iCost w j ≤ L) :
    iWeight w L x = (1/2 : ℝ) ^ mLevel j * iCoeff w (L - iCost w j) := by
  rw [i_weight_definition]
  calc
    _ = ∑ l ∈ iEligible w j L, ∏ i, bDWeight (l i) (x i) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro l hl hn
      apply k_tensor_zero hx
      intro H
      exact hn (Finset.mem_filter.mpr ⟨hl, H⟩)
    _ = ∑ l ∈ iEligible w j L, (1/2 : ℝ) ^ mLevel j * ∏ i, gV (l i - j i) :=
      Finset.sum_congr rfl (fun l hl => k_tensor_factor hx ((i_eligible_mem hw _ _ _).mp hl).2)
    _ = _ := by unfold iCoeff; rw [← Finset.mul_sum, i_shift_sum hw j L hj]

theorem i_weight_off_grid {d : ℕ} (w : Fin d → ℕ) (L : ℕ) (x : Fin d → ℝ)
    (hx : x ∉ iGrid w L) : iWeight w L x = 0 := x_weight_off hx

theorem i_weight_merged_rule {d : ℕ} (w : Fin d → ℕ) (L : ℕ) (f : (Fin d → ℝ) → ℂ) :
    iRule w L f = ∑ x ∈ iGrid w L, (iWeight w L x : ℂ) * f x :=
  x_merged (fun i => (w i : ℝ)) (L : ℝ) f

theorem i_weight_at_node {d : ℕ} {w j : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (L : ℕ) (x : Fin d → ℝ) (hx : ∀ i, x i ∈ rH (j i)) (hj : iCost w j ≤ L) :
    iRule w L (fun y => if y = x then 1 else 0) =
      (((1/2 : ℝ) ^ mLevel j * iCoeff w (L - iCost w j) : ℝ) : ℂ) := by
  have hgrid : x ∈ iGrid w L := (i_grid_minimum_iff hw L hx).mpr hj
  calc
    _ = (iWeight w L x : ℂ) := x_weight_point x hgrid
    _ = _ := by rw [i_weight_actual hw L hx hj]

/-- Math Workspace anchor: h-b6430776d46643fb -/
theorem integer_weighted_merged_complete {d : ℕ} {w : Fin d → ℕ}
    (hw : ∀ i, 0 < w i) (L : ℕ) :
    gV 0 = 1 ∧ (∀ u : ℕ, 0 < u → gV u = -(1/2 : ℝ) ^ u) ∧
    (∀ u : ℕ, PowerSeries.coeff u gSeries = gV u) ∧
    gSeries = (1 - PowerSeries.X) * gDen⁻¹ ∧
    (∀ j : ℕ, ∀ x ∈ rH j, ∀ l : ℕ,
      bDWeight l x = if j ≤ l then (1/2 : ℝ) ^ j * gV (l - j) else 0) ∧
    (∀ t : ℕ, iCoeff w t = ∑ u ∈ iIndex w t, ∏ i, gV (u i)) ∧
    (∀ j : Fin d → ℕ, ∀ x : Fin d → ℝ, (∀ i, x i ∈ rH (j i)) →
      iCost w j ≤ L → iWeight w L x = (1/2 : ℝ) ^ mLevel j * iCoeff w (L - iCost w j)) ∧
    (∀ f : (Fin d → ℝ) → ℂ, iRule w L f = ∑ x ∈ iGrid w L, (iWeight w L x : ℂ) * f x) :=
  ⟨by simp [gV], fun u hu => by simp [gV, hu.ne'], g_coeff, g_formal_fraction,
    fun _ _ hx l => g_normalized_all hx l, fun _ => rfl,
    fun _ _ hx hj => i_weight_actual hw L hx hj, i_weight_merged_rule w L⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
