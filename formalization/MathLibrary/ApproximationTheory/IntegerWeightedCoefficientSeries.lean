import MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
import MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
import Mathlib.RingTheory.PowerSeries.Expand

namespace MathLibrary.ApproximationTheory.IntegerWeightedCoefficientSeries
open MathLibrary.ApproximationTheory.MinimalLayerWeights
open MathLibrary.ApproximationTheory.MinimalLayerCoefficientSeries
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open scoped BigOperators Classical
noncomputable section

def iExact {d : ℕ} (w : Fin d → ℕ) (n : ℕ) : Finset (Fin d → ℕ) :=
  (iIndex w n).filter (fun u => iCost w u = n)

def iDegree {d : ℕ} (w : Fin d → ℕ) (n : ℕ) : Finset (Fin d →₀ ℕ) :=
  (Finset.finsuppAntidiag Finset.univ n).filter (fun l => ∀ i, w i ∣ l i)

def iPSeries {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) : PowerSeries ℝ :=
  ∏ i, PowerSeries.expand (w i) (hw i).ne' gSeries

def iCSeries {d : ℕ} (w : Fin d → ℕ) : PowerSeries ℝ :=
  PowerSeries.mk (iCoeff w)

theorem i_exact_mem {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (n : ℕ) (u : Fin d → ℕ) : u ∈ iExact w n ↔ iCost w u = n := by
  simp only [iExact, Finset.mem_filter, i_index_mem hw]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

theorem i_degree_forward {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (n : ℕ) (l : Fin d →₀ ℕ) (hl : l ∈ iDegree w n) :
    (fun i => l i / w i) ∈ iExact w n := by
  obtain ⟨ha, hd⟩ := Finset.mem_filter.mp hl
  have hs := (Finset.mem_finsuppAntidiag.mp ha).1
  apply (i_exact_mem hw n _).mpr
  unfold iCost
  calc
    _ = ∑ i, l i := Finset.sum_congr rfl (fun i _ => by rw [Nat.mul_comm, Nat.div_mul_cancel (hd i)])
    _ = n := hs

theorem i_degree_backward {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    (n : ℕ) (u : Fin d → ℕ) (hu : u ∈ iExact w n) :
    Finsupp.equivFunOnFinite.symm (fun i => w i * u i) ∈ iDegree w n := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_finsuppAntidiag.mpr ⟨?_, Finset.subset_univ _⟩, ?_⟩
  · simpa only [Finsupp.coe_equivFunOnFinite_symm, iCost] using (i_exact_mem hw n u).mp hu
  · intro i
    change w i ∣ w i * u i
    exact dvd_mul_right _ _

theorem i_expanded_coeff {p : ℕ} (hp : 0 < p) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.expand p hp.ne' gSeries) =
      if p ∣ k then gV (k / p) else 0 := by
  rw [PowerSeries.coeff_expand, g_coeff]

theorem i_product_layer {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) (n : ℕ) :
    PowerSeries.coeff n (iPSeries w hw) = ∑ u ∈ iExact w n, ∏ i, gV (u i) := by
  unfold iPSeries
  rw [PowerSeries.coeff_prod _ n Finset.univ]
  calc
    _ = ∑ l ∈ iDegree w n, ∏ i, PowerSeries.coeff (l i) (PowerSeries.expand (w i) (hw i).ne' gSeries) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro l hl hn
      have H : ¬ ∀ i, w i ∣ l i := fun h => hn (Finset.mem_filter.mpr ⟨hl, h⟩)
      push Not at H
      obtain ⟨i, hi⟩ := H
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [i_expanded_coeff (hw i), if_neg hi])
    _ = _ := by
      refine Finset.sum_bij' (fun l _ i => l i / w i)
        (fun u _ => Finsupp.equivFunOnFinite.symm (fun i => w i * u i))
        (fun l hl => i_degree_forward hw n l hl) (fun u hu => i_degree_backward hw n u hu) ?_ ?_ ?_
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
          rw [i_expanded_coeff (hw i), if_pos ((Finset.mem_filter.mp hl).2 i)])

theorem i_coeff_cumulative {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) (t : ℕ) :
    iCoeff w t = ∑ n ∈ Finset.range (t + 1), PowerSeries.coeff n (iPSeries w hw) := by
  have hm : ∀ u ∈ iIndex w t, iCost w u ∈ Finset.range (t + 1) := fun u hu =>
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((i_index_mem hw t u).mp hu))
  unfold iCoeff
  calc
    _ = ∑ n ∈ Finset.range (t + 1), ∑ u ∈ (iIndex w t).filter (fun u => iCost w u = n), ∏ i, gV (u i) :=
      (Finset.sum_fiberwise_of_maps_to hm (fun u => ∏ i, gV (u i))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      have hnt := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      have H : (iIndex w t).filter (fun u => iCost w u = n) = iExact w n := by
        ext u
        rw [Finset.mem_filter, i_index_mem hw, i_exact_mem hw]
        exact ⟨fun h => h.2, fun h => ⟨h.trans_le hnt, h⟩⟩
      rw [H, ← i_product_layer]

theorem i_cseries_product {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) :
    iCSeries w = iPSeries w hw * mGeo := by
  ext n
  rw [iCSeries, PowerSeries.coeff_mk, i_coeff_cumulative w hw, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a (iPSeries w hw) * PowerSeries.coeff b mGeo) n]
  simp [mGeo, PowerSeries.coeff_mk]

def iDen (p : ℕ) : PowerSeries ℝ :=
  1 - PowerSeries.C (1/2 : ℝ) * PowerSeries.X ^ p

theorem i_expand_den {p : ℕ} (hp : 0 < p) :
    PowerSeries.expand p hp.ne' gDen = iDen p := by
  simp only [gDen, iDen, map_sub, map_one, map_mul, PowerSeries.expand_C, PowerSeries.expand_X]

theorem i_expand_den_inverse {p : ℕ} (hp : 0 < p) :
    PowerSeries.expand p hp.ne' gDen⁻¹ = (PowerSeries.expand p hp.ne' gDen)⁻¹ := by
  have h0 : PowerSeries.constantCoeff (PowerSeries.expand p hp.ne' gDen) ≠ 0 := by
    rw [PowerSeries.constantCoeff_expand, g_den_constant]
    norm_num
  apply (PowerSeries.eq_inv_iff_mul_eq_one h0).mpr
  rw [← map_mul, PowerSeries.inv_mul_cancel _ (by rw [g_den_constant]; norm_num), map_one]

theorem i_factor_fraction {p : ℕ} (hp : 0 < p) :
    PowerSeries.expand p hp.ne' gSeries = (1 - PowerSeries.X ^ p) * (iDen p)⁻¹ := by
  rw [g_formal_fraction, map_mul, map_sub, map_one, PowerSeries.expand_X,
    i_expand_den_inverse hp, i_expand_den hp]

/-- Math Workspace anchor: h-04f045c04aba163d -/
theorem i_cseries_rational {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) :
    iCSeries w = (1 - PowerSeries.X)⁻¹ *
      ∏ i, (1 - PowerSeries.X ^ w i) * (iDen (w i))⁻¹ := by
  rw [i_cseries_product w hw, m_geo_inv, mul_comm]
  unfold iPSeries
  exact congrArg (fun f : PowerSeries ℝ => (1 - PowerSeries.X)⁻¹ * f)
    (Finset.prod_congr rfl (fun i _ => i_factor_fraction (hw i)))

/-- Math Workspace anchor: h-04f045c04aba163d -/
theorem integer_weighted_series_complete {d : ℕ} (w : Fin d → ℕ) (hw : ∀ i, 0 < w i) :
    (∀ n : ℕ, PowerSeries.coeff n (iPSeries w hw) = ∑ u ∈ iExact w n, ∏ i, gV (u i)) ∧
    (∀ n : ℕ, iCoeff w n = ∑ q ∈ Finset.range (n + 1), PowerSeries.coeff q (iPSeries w hw)) ∧
    (∀ t : ℕ, PowerSeries.coeff t (iCSeries w) = iCoeff w t) ∧
    iCSeries w = (1 - PowerSeries.X)⁻¹ *
      ∏ i, (1 - PowerSeries.X ^ w i) * (1 - PowerSeries.C (1/2 : ℝ) * PowerSeries.X ^ w i)⁻¹ :=
  ⟨i_product_layer w hw, i_coeff_cumulative w hw, fun t => PowerSeries.coeff_mk t (iCoeff w),
    i_cseries_rational w hw⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedCoefficientSeries
