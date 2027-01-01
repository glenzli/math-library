import MathLibrary.ApproximationTheory.IntegerWeightedVariance
import MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
import Mathlib.Data.Fintype.EquivFin

namespace MathLibrary.ApproximationTheory.IntegerWeightedVarianceGrouping
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakTail
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientSeries
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open MathLibrary.ApproximationTheory.IntegerWeightedVariance
open scoped BigOperators Classical
noncomputable section

def iHigh {d : ℕ} (w : Fin d → ℕ) : Finset (Fin d) :=
  Finset.univ.filter (fun i => w i = iMax w)

def iLow {d : ℕ} (w : Fin d → ℕ) : Finset (Fin d) :=
  Finset.univ.filter (fun i => w i ≠ iMax w)

def iMCount {d : ℕ} (w : Fin d → ℕ) : ℕ := (iHigh w).card

theorem i_high_mem {d : ℕ} (w : Fin d → ℕ) (i : Fin d) :
    i ∈ iHigh w ↔ w i = iMax w := by simp [iHigh]

theorem i_low_mem {d : ℕ} (w : Fin d → ℕ) (i : Fin d) :
    i ∈ iLow w ↔ w i ≠ iMax w := by simp [iLow]

theorem i_high_partition {d : ℕ} (w : Fin d → ℕ) :
    Disjoint (iHigh w) (iLow w) ∧ iHigh w ∪ iLow w = Finset.univ := by
  exact ⟨Finset.disjoint_filter_filter_not _ _ _, Finset.filter_union_filter_not_eq _ _⟩

/-- Math Workspace anchor: h-72d1501162974498 -/
theorem i_M_count_pos {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    0 < iMCount w := by
  obtain ⟨i, hi⟩ := i_max_attained hd hw
  exact Finset.card_pos.mpr ⟨i, (i_high_mem w i).mpr hi⟩

theorem i_low_less_max {d : ℕ} (w : Fin d → ℕ) (i : ↥(iLow w)) : w i < iMax w :=
  lt_of_le_of_ne (i_max_ge w i) ((i_low_mem w i).mp i.property)

def iHighEquiv {d : ℕ} (w : Fin d → ℕ) : ↥(iHigh w) ≃ Fin (iMCount w) :=
  Fintype.equivFinOfCardEq (Fintype.card_coe (iHigh w))

def iLowProj {d : ℕ} (w : Fin d → ℕ) (l : Fin d → ℕ) : ↥(iLow w) → ℕ :=
  fun i => l i

def iHighProj {d : ℕ} (w : Fin d → ℕ) (l : Fin d → ℕ) : Fin (iMCount w) → ℕ :=
  fun i => l ((iHighEquiv w).symm i : Fin d)

def iFill {d : ℕ} (w : Fin d → ℕ) (u : ↥(iLow w) → ℕ)
    (v : Fin (iMCount w) → ℕ) : Fin d → ℕ :=
  fun i => if h : i ∈ iHigh w then v (iHighEquiv w ⟨i,h⟩)
    else u ⟨i, (i_low_mem w i).mpr (fun h' => h ((i_high_mem w i).mpr h'))⟩

theorem i_fill_high_at {d : ℕ} (w : Fin d → ℕ) (u : ↥(iLow w) → ℕ)
    (v : Fin (iMCount w) → ℕ) (i : ↥(iHigh w)) : iFill w u v i = v (iHighEquiv w i) := by
  unfold iFill
  rw [dif_pos i.property]

theorem i_fill_low_at {d : ℕ} (w : Fin d → ℕ) (u : ↥(iLow w) → ℕ)
    (v : Fin (iMCount w) → ℕ) (i : ↥(iLow w)) : iFill w u v i = u i := by
  unfold iFill
  have hi : (i : Fin d) ∉ iHigh w := fun h => ((i_low_mem w i).mp i.property) ((i_high_mem w i).mp h)
  rw [dif_neg hi]

theorem i_low_fill {d : ℕ} (w : Fin d → ℕ) (u : ↥(iLow w) → ℕ) (v : Fin (iMCount w) → ℕ) :
    iLowProj w (iFill w u v) = u := funext (i_fill_low_at w u v)

theorem i_high_fill {d : ℕ} (w : Fin d → ℕ) (u : ↥(iLow w) → ℕ) (v : Fin (iMCount w) → ℕ) :
    iHighProj w (iFill w u v) = v := by
  funext i
  unfold iHighProj
  rw [i_fill_high_at, Equiv.apply_symm_apply]

theorem i_fill_project {d : ℕ} (w : Fin d → ℕ) (l : Fin d → ℕ) :
    iFill w (iLowProj w l) (iHighProj w l) = l := by
  funext i
  by_cases hi : i ∈ iHigh w
  · rw [iFill, dif_pos hi, iHighProj, Equiv.symm_apply_apply]
  · rw [iFill, dif_neg hi, iLowProj]

def iSplit {d : ℕ} (w : Fin d → ℕ) :
    ((↥(iLow w) → ℕ) × (Fin (iMCount w) → ℕ)) ≃ (Fin d → ℕ) where
  toFun p := iFill w p.1 p.2
  invFun l := (iLowProj w l, iHighProj w l)
  left_inv p := Prod.ext (i_low_fill w p.1 p.2) (i_high_fill w p.1 p.2)
  right_inv := i_fill_project w

def iLowCost {d : ℕ} (w : Fin d → ℕ) (u : ↥(iLow w) → ℕ) : ℕ :=
  ∑ i : ↥(iLow w), w i * u i

def iLowDensity {d : ℕ} (w : Fin d → ℕ) (u : ↥(iLow w) → ℕ) : ℝ :=
  ∏ i : ↥(iLow w), (1/2 : ℝ)^(2*u i) * (rHn (u i) : ℝ)

theorem i_sum_split {d : ℕ} (w : Fin d → ℕ) (g : Fin d → ℕ) :
    (∑ i, g i) = (∑ i : ↥(iHigh w), g i) + ∑ i : ↥(iLow w), g i := by
  calc
    _ = ∑ i ∈ iHigh w ∪ iLow w, g i := by rw [(i_high_partition w).2]
    _ = (∑ i ∈ iHigh w, g i) + ∑ i ∈ iLow w, g i := Finset.sum_union (i_high_partition w).1
    _ = _ := by
      change _ = (∑ i ∈ (iHigh w).attach, g i) + ∑ i ∈ (iLow w).attach, g i
      rw [Finset.sum_attach, Finset.sum_attach]

theorem i_prod_split {d : ℕ} (w : Fin d → ℕ) (g : Fin d → ℝ) :
    (∏ i, g i) = (∏ i : ↥(iHigh w), g i) * ∏ i : ↥(iLow w), g i := by
  calc
    _ = ∏ i ∈ iHigh w ∪ iLow w, g i := by rw [(i_high_partition w).2]
    _ = (∏ i ∈ iHigh w, g i) * ∏ i ∈ iLow w, g i := Finset.prod_union (i_high_partition w).1
    _ = _ := by
      change _ = (∏ i ∈ (iHigh w).attach, g i) * ∏ i ∈ (iLow w).attach, g i
      rw [Finset.prod_attach, Finset.prod_attach]

theorem i_high_level {d : ℕ} (w : Fin d → ℕ) (l : Fin d → ℕ) :
    (∑ i : ↥(iHigh w), l i) = mLevel (iHighProj w l) := by
  unfold mLevel
  exact Fintype.sum_equiv (iHighEquiv w) _ _ (fun i => by rw [iHighProj, Equiv.symm_apply_apply])

/-- Math Workspace anchor: h-72d1501162974498 -/
theorem i_cost_group {d : ℕ} (w : Fin d → ℕ) (l : Fin d → ℕ) :
    iCost w l = iLowCost w (iLowProj w l) + iMax w * mLevel (iHighProj w l) := by
  unfold iCost
  rw [i_sum_split w]
  have H : (∑ i : ↥(iHigh w), w i * l i) = iMax w * (∑ i : ↥(iHigh w), l i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(i_high_mem w i).mp i.property]
  rw [H, i_high_level]
  exact Nat.add_comm _ _

/-- Math Workspace anchor: h-72d1501162974498 -/
theorem i_density_group {d : ℕ} (w : Fin d → ℕ) (l : Fin d → ℕ) :
    iSquareDensity l = iLowDensity w (iLowProj w l) * iSquareDensity (iHighProj w l) := by
  unfold iSquareDensity iLowDensity
  rw [i_prod_split w]
  have H : (∏ i : ↥(iHigh w), (1/2 : ℝ)^(2*l i) * (rHn (l i) : ℝ)) =
      ∏ i : Fin (iMCount w), (1/2 : ℝ)^(2*iHighProj w l i) * (rHn (iHighProj w l i) : ℝ) :=
    Fintype.prod_equiv (iHighEquiv w) _ _ (fun i => by rw [iHighProj, Equiv.symm_apply_apply])
  rw [H]
  exact mul_comm _ _

def iLowIndex {d : ℕ} (w : Fin d → ℕ) (L : ℕ) : Finset (↥(iLow w) → ℕ) :=
  (Fintype.piFinset (fun _ : ↥(iLow w) => Finset.range (L+1))).filter (fun u => iLowCost w u ≤ L)

def iHighBudget {d : ℕ} (w : Fin d → ℕ) (L : ℕ) (u : ↥(iLow w) → ℕ) : ℕ :=
  (L - iLowCost w u) / iMax w

def iGroupPairs {d : ℕ} (w : Fin d → ℕ) (L : ℕ) :
    Finset (Σ _ : (↥(iLow w) → ℕ), (Fin (iMCount w) → ℕ)) :=
  (iLowIndex w L).sigma (fun u => oSparse (iMCount w) (iHighBudget w L u))

def iGroupSplit {d : ℕ} (w : Fin d → ℕ) :
    (Fin d → ℕ) ≃ (Σ _ : (↥(iLow w) → ℕ), (Fin (iMCount w) → ℕ)) :=
  (iSplit w).symm.trans (Equiv.sigmaEquivProd _ _).symm

theorem i_low_coord_le {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (u : ↥(iLow w) → ℕ) (i : ↥(iLow w)) : u i ≤ iLowCost w u := by
  calc
    _ ≤ w i * u i := by
      simpa using Nat.mul_le_mul_right (u i) (show 1 ≤ w i from hw i)
    _ ≤ _ := Finset.single_le_sum (fun (k : ↥(iLow w)) _ => Nat.zero_le (w k * u k)) (Finset.mem_univ i)

theorem i_low_index_mem {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (L : ℕ) (u : ↥(iLow w) → ℕ) : u ∈ iLowIndex w L ↔ iLowCost w u ≤ L := by
  simp only [iLowIndex, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨And.right, fun h => ⟨fun i => (i_low_coord_le hw u i).trans h, h⟩⟩

theorem i_group_pair_mem {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (hM : 0 < iMax w) (L : ℕ) (l : Fin d → ℕ) :
    l ∈ iIndex w L ↔ iGroupSplit w l ∈ iGroupPairs w L := by
  rw [i_index_mem hw, i_cost_group]
  change iLowCost w (iLowProj w l) + iMax w * mLevel (iHighProj w l) ≤ L ↔
    (Sigma.mk (iLowProj w l) (iHighProj w l)) ∈ iGroupPairs w L
  rw [iGroupPairs, Finset.mem_sigma, i_low_index_mem hw, o_sparse_mem, iHighBudget,
    Nat.le_div_iff_mul_le hM, Nat.mul_comm (mLevel (iHighProj w l)) (iMax w)]
  change iLowCost w (iLowProj w l) + iMax w * mLevel (iHighProj w l) ≤ L ↔
    iLowCost w (iLowProj w l) ≤ L ∧ iMax w * mLevel (iHighProj w l) ≤ L - iLowCost w (iLowProj w l)
  omega

/-- Math Workspace anchor: h-72d1501162974498 -/
theorem i_high_density_sum (m q : ℕ) :
    ∑ v ∈ mExact m q, iSquareDensity v = (1/2 : ℝ)^q * pB m q := by
  rw [p_B_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have he := (m_exact_mem v).mp hv
  rw [i_square_density_card, r_HGrid_card, p_product_normalized he, he, pow_two]
  ring

theorem i_high_inner_sum {d : ℕ} (w : Fin d → ℕ) (L : ℕ) (u : ↥(iLow w) → ℕ) :
    (∑ v ∈ oSparse (iMCount w) (iHighBudget w L u),
      iSquareDensity v * (iCoeff w (L - iLowCost w u - iMax w * mLevel v))^2) =
      ∑ q ∈ Finset.range (iHighBudget w L u + 1),
        (1/2 : ℝ)^q * pB (iMCount w) q * (iCoeff w (L - iLowCost w u - iMax w * q))^2 := by
  let B := iHighBudget w L u
  let m := iMCount w
  have hm : ∀ v ∈ oSparse m B, mLevel v ∈ Finset.range (B+1) :=
    fun v hv => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((o_sparse_mem v).mp hv))
  calc
    _ = ∑ q ∈ Finset.range (B+1), ∑ v ∈ (oSparse m B).filter (fun v => mLevel v = q),
        iSquareDensity v * (iCoeff w (L - iLowCost w u - iMax w * mLevel v))^2 :=
      (Finset.sum_fiberwise_of_maps_to hm _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      have hqB : q ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have H : (oSparse m B).filter (fun v => mLevel v = q) = mExact m q := by
        ext v
        simp only [Finset.mem_filter, o_sparse_mem, m_exact_mem]
        exact ⟨And.right, fun h => ⟨h.trans_le hqB, h⟩⟩
      rw [H]
      calc
        _ = ∑ v ∈ mExact m q, iSquareDensity v * (iCoeff w (L - iLowCost w u - iMax w * q))^2 :=
          Finset.sum_congr rfl (fun v hv => by rw [(m_exact_mem v).mp hv])
        _ = _ := by rw [← Finset.sum_mul, i_high_density_sum]

/-- Math Workspace anchor: h-72d1501162974498 -/
theorem i_S_grouped {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) (hM : 0 < iMax w) (L : ℕ) :
    iS w L = ∑ u ∈ iLowIndex w L, iLowDensity w u *
      (∑ q ∈ Finset.range (iHighBudget w L u + 1),
        (1/2 : ℝ)^q * pB (iMCount w) q * (iCoeff w (L - iLowCost w u - iMax w * q))^2) := by
  rw [i_S_index hw]
  calc
    _ = ∑ p ∈ iGroupPairs w L, iLowDensity w p.1 * iSquareDensity p.2 *
        (iCoeff w (L - iLowCost w p.1 - iMax w * mLevel p.2))^2 := by
      apply Finset.sum_equiv (iGroupSplit w) (i_group_pair_mem hw hM L)
      intro l _
      change iSquareDensity l * (iCoeff w (L - iCost w l))^2 =
        iLowDensity w (iLowProj w l) * iSquareDensity (iHighProj w l) *
          (iCoeff w (L - iLowCost w (iLowProj w l) - iMax w * mLevel (iHighProj w l)))^2
      rw [i_cost_group, i_density_group, Nat.sub_sub]
    _ = ∑ u ∈ iLowIndex w L, ∑ v ∈ oSparse (iMCount w) (iHighBudget w L u),
        iLowDensity w u * iSquareDensity v * (iCoeff w (L - iLowCost w u - iMax w * mLevel v))^2 :=
      Finset.sum_sigma _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      calc
        _ = ∑ v ∈ oSparse (iMCount w) (iHighBudget w L u), iLowDensity w u *
              (iSquareDensity v * (iCoeff w (L - iLowCost w u - iMax w * mLevel v))^2) :=
          Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
        _ = _ := by rw [← Finset.mul_sum, i_high_inner_sum]

theorem i_low_empty_cost {d : ℕ} {w : Fin d → ℕ} (h : iLow w = ∅) (u : ↥(iLow w) → ℕ) :
    iLowCost w u = 0 := by
  unfold iLowCost
  apply Finset.sum_eq_zero
  intro i _
  exact False.elim (by simpa [h] using i.property)

theorem i_low_empty_density {d : ℕ} {w : Fin d → ℕ} (h : iLow w = ∅) (u : ↥(iLow w) → ℕ) :
    iLowDensity w u = 1 := by
  unfold iLowDensity
  apply Finset.prod_eq_one
  intro i _
  exact False.elim (by simpa [h] using i.property)

theorem i_low_empty_index {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (h : iLow w = ∅) (L : ℕ) : iLowIndex w L = {fun _ => 0} := by
  ext u
  rw [i_low_index_mem hw, i_low_empty_cost h, Finset.mem_singleton]
  refine ⟨fun _ => ?_, fun _ => Nat.zero_le _⟩
  funext i
  exact False.elim (by simpa [h] using i.property)

theorem i_low_empty_all_max {d : ℕ} {w : Fin d → ℕ} (h : iLow w = ∅) (i : Fin d) :
    w i = iMax w := by
  by_contra hne
  have H := (i_low_mem w i).mpr hne
  simp [h] at H

theorem i_low_empty_primitive {d : ℕ} {w : Fin d → ℕ} (h : iLow w = ∅) (hg : iGCD w = 1) :
    iMax w = 1 := by
  have H : iMax w ∣ iGCD w := by
    unfold iGCD
    apply Finset.dvd_gcd
    intro i _
    rw [i_low_empty_all_max h i]
  rw [hg] at H
  exact Nat.dvd_one.mp H

theorem i_low_empty_m {d : ℕ} {w : Fin d → ℕ} (h : iLow w = ∅) : iMCount w = d := by
  have H : iHigh w = Finset.univ := by
    ext i
    simp [i_high_mem, i_low_empty_all_max h i]
  simp [iMCount, H]

theorem i_low_empty_coeff {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (h : iLow w = ∅) (hg : iGCD w = 1) (t : ℕ) : iCoeff w t = kCoeff d t := by
  have H : iIndex w t = oSparse d t := by
    ext j
    rw [i_index_mem hw, o_sparse_mem]
    simp [iCost, mLevel, i_low_empty_all_max h, i_low_empty_primitive h hg]
  rw [iCoeff, H, kCoeff]

/-- Math Workspace anchor: h-72d1501162974498 -/
theorem i_low_empty_equal_weight {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (h : iLow w = ∅) (hg : iGCD w = 1) (L : ℕ) :
    iS w L = ∑ q ∈ Finset.range (L+1), (1/2 : ℝ)^q * pB d q * (kCoeff d (L-q))^2 := by
  rw [i_S_grouped hw (by rw [i_low_empty_primitive h hg]; decide), i_low_empty_index hw h,
    Finset.sum_singleton, i_low_empty_density h, one_mul, iHighBudget, i_low_empty_cost h,
    i_low_empty_primitive h hg, Nat.sub_zero, Nat.div_one, i_low_empty_m h]
  simp only [Nat.one_mul, i_low_empty_coeff hw h hg]

/-- Math Workspace anchor: h-72d1501162974498 -/
theorem i_max_weight_group_complete {d : ℕ} (hd : 0 < d) (w : Fin d → ℕ)
    (hw : ∀ i, 0 < w i) (hg : iGCD w = 1) :
    0 < iMax w ∧ 0 < iMCount w ∧ Disjoint (iHigh w) (iLow w) ∧ iHigh w ∪ iLow w = Finset.univ ∧
    (∀ i : ↥(iLow w), w i < iMax w) ∧
    (∀ l : Fin d → ℕ, iCost w l = iLowCost w (iLowProj w l) + iMax w * mLevel (iHighProj w l)) ∧
    (∀ l : Fin d → ℕ, iSquareDensity l = iLowDensity w (iLowProj w l) * iSquareDensity (iHighProj w l)) ∧
    (∀ q : ℕ, (∑ v ∈ mExact (iMCount w) q, iSquareDensity v) = (1/2 : ℝ)^q * pB (iMCount w) q) ∧
    (∀ L : ℕ, iS w L = ∑ u ∈ iLowIndex w L, iLowDensity w u *
      (∑ q ∈ Finset.range (iHighBudget w L u + 1),
        (1/2 : ℝ)^q * pB (iMCount w) q * (iCoeff w (L - iLowCost w u - iMax w * q))^2)) ∧
    (iLow w = ∅ → iMax w = 1 ∧ (∀ L : ℕ, iS w L =
      ∑ q ∈ Finset.range (L+1), (1/2 : ℝ)^q * pB d q * (kCoeff d (L-q))^2)) :=
  ⟨i_max_pos hd hw, i_M_count_pos hd hw, (i_high_partition w).1, (i_high_partition w).2,
    i_low_less_max w, i_cost_group w, i_density_group w, i_high_density_sum (iMCount w),
    i_S_grouped hw (i_max_pos hd hw), fun h => ⟨i_low_empty_primitive h hg, i_low_empty_equal_weight hw h hg⟩⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedVarianceGrouping
