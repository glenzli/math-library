import MathLibrary.ApproximationTheory.IntegerWeightedCoefficientSeries
import MathLibrary.ApproximationTheory.MinimalLayerCountSeries

namespace MathLibrary.ApproximationTheory.IntegerWeightedCountSeries
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.MinimalLayerWeights
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientSeries
open scoped BigOperators Classical
noncomputable section

def iLayerGrid {d : ℕ} (w : Fin d → ℕ) (q : ℕ) : Finset (Fin d → ℝ) :=
  (iExact w q).biUnion rHGrid

def iLayerCount {d : ℕ} (w : Fin d → ℕ) (q : ℕ) : ℕ := (iLayerGrid w q).card

def iB {d : ℕ} (w : Fin d → ℕ) (q : ℕ) : ℝ :=
  ∑ j ∈ iExact w q, ∏ i, pHNorm (j i)

def iBSeries {d : ℕ} (w : Fin d → ℕ) : PowerSeries ℝ := PowerSeries.mk (iB w)

def iBProduct {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) : PowerSeries ℝ :=
  ∏ i, PowerSeries.expand (w i) (hw i).ne' pHSeries

theorem i_layer_mem {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (q : ℕ) (x : Fin d → ℝ) :
    x ∈ iLayerGrid w q ↔ ∃ j : Fin d → ℕ, iCost w j = q ∧ ∀ i, x i ∈ rH (j i) := by
  simp only [iLayerGrid, Finset.mem_biUnion, i_exact_mem hw, rHGrid, Fintype.mem_piFinset]

theorem i_layer_disjoint {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    {q s : ℕ} (h : q ≠ s) : Disjoint (iLayerGrid w q) (iLayerGrid w s) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨j, hj, hjx⟩ := (i_layer_mem hw q x).mp hx
  obtain ⟨l, hl, hlx⟩ := (i_layer_mem hw s x).mp hy
  have H : j = l := funext (fun i => r_H_unique (hjx i) (hlx i))
  rw [H] at hj
  exact h (hj.symm.trans hl)

theorem i_layer_union {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) (L : ℕ) :
    iGrid w L = (Finset.range (L + 1)).biUnion (iLayerGrid w) := by
  ext x
  rw [i_grid_unique hw]
  constructor
  · rintro ⟨j, ⟨hj, hxj⟩, _⟩
    exact Finset.mem_biUnion.mpr ⟨iCost w j, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj),
      (i_layer_mem hw _ x).mpr ⟨j, rfl, hxj⟩⟩
  · intro h
    obtain ⟨q, hq, hx⟩ := Finset.mem_biUnion.mp h
    obtain ⟨j, hj, hxj⟩ := (i_layer_mem hw q x).mp hx
    refine ⟨j, ⟨hj.trans_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)), hxj⟩, ?_⟩
    intro l hl
    funext i
    exact r_H_unique (hl.2 i) (hxj i)

theorem i_layer_count_sum {d : ℕ} (w : Fin d → ℕ) (q : ℕ) :
    iLayerCount w q = ∑ j ∈ iExact w q, ∏ i, rHn (j i) := by
  unfold iLayerCount iLayerGrid
  rw [Finset.card_biUnion (fun _ _ _ _ h => r_HGrid_disjoint h)]
  exact Finset.sum_congr rfl (fun j _ => r_HGrid_card j)

theorem i_B_actual_counts {d : ℕ} (w : Fin d → ℕ) (q : ℕ) :
    iB w q = ∑ j ∈ iExact w q, ∏ i, ((1/2 : ℝ) ^ j i * ((rH (j i)).card : ℝ)) := by
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.prod_congr rfl (fun i _ => by rw [r_H_card]; rfl)

/-- Math Workspace anchor: h-a1bd9b25247b415f -/
theorem i_B_actual_layer_sum {d : ℕ} (w : Fin d → ℕ) (q : ℕ) :
    iB w q = ∑ j ∈ iExact w q, (1/2 : ℝ) ^ mLevel j * ((rHGrid j).card : ℝ) := by
  unfold iB
  apply Finset.sum_congr rfl
  intro j _
  rw [r_HGrid_card]
  exact p_product_normalized (q := mLevel j) rfl

theorem i_B_nonneg {d : ℕ} (w : Fin d → ℕ) (q : ℕ) : 0 ≤ iB w q := by
  unfold iB
  exact Finset.sum_nonneg (fun j _ => Finset.prod_nonneg (fun i _ => by unfold pHNorm; positivity))

theorem i_B_expanded_coeff {p : ℕ} (hp : 0 < p) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.expand p hp.ne' pHSeries) =
      if p ∣ k then pHNorm (k / p) else 0 := by
  rw [PowerSeries.coeff_expand, p_H_coeff]

theorem i_B_product_coeff {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) (q : ℕ) :
    PowerSeries.coeff q (iBProduct w hw) = iB w q := by
  unfold iBProduct iB
  rw [PowerSeries.coeff_prod _ q Finset.univ]
  calc
    _ = ∑ l ∈ iDegree w q, ∏ i, PowerSeries.coeff (l i) (PowerSeries.expand (w i) (hw i).ne' pHSeries) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro l hl hn
      have H : ¬ ∀ i, w i ∣ l i := fun h => hn (Finset.mem_filter.mpr ⟨hl, h⟩)
      push Not at H
      obtain ⟨i, hi⟩ := H
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [i_B_expanded_coeff (hw i), if_neg hi])
    _ = _ := by
      refine Finset.sum_bij' (fun l _ i => l i / w i)
        (fun u _ => Finsupp.equivFunOnFinite.symm (fun i => w i * u i))
        (fun l hl => i_degree_forward hw q l hl) (fun u hu => i_degree_backward hw q u hu) ?_ ?_ ?_
      · intro l hl
        ext i
        change w i * (l i / w i) = l i
        rw [Nat.mul_comm, Nat.div_mul_cancel ((Finset.mem_filter.mp hl).2 i)]
      · intro u _
        funext i
        change (w i * u i) / w i = u i
        exact Nat.mul_div_cancel_left _ (hw i)
      · intro l hl
        exact Finset.prod_congr rfl (fun i _ => by
          rw [i_B_expanded_coeff (hw i), if_pos ((Finset.mem_filter.mp hl).2 i)])

theorem i_Bseries_product {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) :
    iBSeries w = iBProduct w hw := by
  ext q
  rw [iBSeries, PowerSeries.coeff_mk, i_B_product_coeff w hw]

theorem i_B_expand_xsub {p : ℕ} (hp : 0 < p) :
    PowerSeries.expand p hp.ne' (1 - PowerSeries.X : PowerSeries ℝ) = 1 - PowerSeries.X ^ p := by
  rw [map_sub, map_one, PowerSeries.expand_X]

theorem i_B_expand_inverse {p : ℕ} (hp : 0 < p) :
    PowerSeries.expand p hp.ne' (1 - PowerSeries.X : PowerSeries ℝ)⁻¹ =
      (1 - PowerSeries.X ^ p)⁻¹ := by
  rw [← i_B_expand_xsub hp]
  have h : PowerSeries.constantCoeff (1 - PowerSeries.X : PowerSeries ℝ) ≠ 0 := by simp
  apply (PowerSeries.eq_inv_iff_mul_eq_one (by rw [PowerSeries.constantCoeff_expand]; exact h)).mpr
  rw [← map_mul, PowerSeries.inv_mul_cancel _ h, map_one]

theorem i_B_factor_geometric {p : ℕ} (hp : 0 < p) :
    PowerSeries.expand p hp.ne' pHSeries =
      1 + PowerSeries.C (1/2 : ℝ) * PowerSeries.X ^ p * (1 - PowerSeries.X ^ p)⁻¹ := by
  rw [p_Hseries_geometric, map_add, map_one, map_mul, map_mul,
    PowerSeries.expand_C, PowerSeries.expand_X, i_B_expand_inverse hp]

theorem i_B_factor_fraction {p : ℕ} (hp : 0 < p) :
    PowerSeries.expand p hp.ne' pHSeries = iDen p * (1 - PowerSeries.X ^ p)⁻¹ := by
  rw [p_Hseries_fraction, map_mul, i_expand_den hp, i_B_expand_inverse hp]

theorem i_Bseries_geometric {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) :
    iBSeries w = ∏ i, (1 + PowerSeries.C (1/2 : ℝ) * PowerSeries.X ^ w i * (1 - PowerSeries.X ^ w i)⁻¹) := by
  rw [i_Bseries_product w hw]
  exact Finset.prod_congr rfl (fun i _ => i_B_factor_geometric (hw i))

/-- Math Workspace anchor: h-a1bd9b25247b415f -/
theorem i_Bseries_fraction {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) :
    iBSeries w = (∏ i, iDen (w i)) * ∏ i, (1 - PowerSeries.X ^ w i)⁻¹ := by
  rw [i_Bseries_product w hw, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => i_B_factor_fraction (hw i))

/-- Math Workspace anchor: h-a1bd9b25247b415f -/
theorem integer_weighted_countseries_complete {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) :
    (∀ q : ℕ, ∀ x : Fin d → ℝ, x ∈ iLayerGrid w q ↔
      ∃ j : Fin d → ℕ, iCost w j = q ∧ ∀ i, x i ∈ rH (j i)) ∧
    (∀ q s : ℕ, q ≠ s → Disjoint (iLayerGrid w q) (iLayerGrid w s)) ∧
    (∀ L : ℕ, iGrid w L = (Finset.range (L + 1)).biUnion (iLayerGrid w)) ∧
    (∀ q : ℕ, iLayerCount w q = ∑ j ∈ iExact w q, ∏ i, rHn (j i)) ∧
    (∀ q : ℕ, iB w q = ∑ j ∈ iExact w q, ∏ i, ((1/2 : ℝ) ^ j i * ((rH (j i)).card : ℝ))) ∧
    (∀ q : ℕ, iB w q = ∑ j ∈ iExact w q, (1/2 : ℝ) ^ mLevel j * ((rHGrid j).card : ℝ)) ∧
    pHNorm 0 = 1 ∧ (∀ j : ℕ, 0 < j → pHNorm j = 1/2) ∧
    (∀ q : ℕ, PowerSeries.coeff q (iBSeries w) = iB w q) ∧
    iBSeries w = ∏ i, (1 + PowerSeries.C (1/2 : ℝ) * PowerSeries.X ^ w i * (1 - PowerSeries.X ^ w i)⁻¹) ∧
    iBSeries w = (∏ i, (1 - PowerSeries.C (1/2 : ℝ) * PowerSeries.X ^ w i)) *
      ∏ i, (1 - PowerSeries.X ^ w i)⁻¹ :=
  ⟨i_layer_mem hw, fun _ _ h => i_layer_disjoint hw h, i_layer_union hw, i_layer_count_sum w,
    i_B_actual_counts w, i_B_actual_layer_sum w, p_H_zero, fun _ h => p_H_pos h,
    fun q => PowerSeries.coeff_mk q (iB w), i_Bseries_geometric w hw, i_Bseries_fraction w hw⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedCountSeries
