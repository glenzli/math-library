import MathLibrary.ApproximationTheory.IntegerWeightedVarianceResidues
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MathLibrary.ApproximationTheory.IntegerWeightedVarianceSummability
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SmolyakGridLower
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceGrouping
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceResidues
open scoped BigOperators Classical
noncomputable section

def iResidCoordinate (M a n : ℕ) : ℝ :=
  (1/2 : ℝ)^(2*n)*(rHn n : ℝ)*(2 : ℝ)^((a : ℝ)*(n : ℝ)/(M : ℝ))

theorem i_resid_coord_nonneg (M a n : ℕ) : 0 ≤ iResidCoordinate M a n := by
  unfold iResidCoordinate
  positivity

theorem i_resid_coord_pos (M a n : ℕ) : 0 < iResidCoordinate M a n := by
  have hn : 0 < rHn n := by cases n <;> simp [rHn]
  unfold iResidCoordinate
  positivity

/-- Math Workspace anchor: h-46c6d7c0f4e68521 -/
theorem i_resid_coord_zero (M a : ℕ) : iResidCoordinate M a 0 = 1 := by
  simp [iResidCoordinate, rHn]

/-- Math Workspace anchor: h-46c6d7c0f4e68521 -/
theorem i_resid_coord_exact {M a n : ℕ} (hn : 0 < n) :
    iResidCoordinate M a n = (1/2 : ℝ)*(2 : ℝ)^(-(1-(a : ℝ)/(M : ℝ))*(n : ℝ)) := by
  have H : 0 < (2 : ℝ) := by norm_num
  have half : (1/2 : ℝ) = (2 : ℝ)^(-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    norm_num
  unfold iResidCoordinate
  rw [s_Hn_positive hn, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast (1/2 : ℝ) (2*n), ← Real.rpow_natCast (2 : ℝ) (n-1), half,
    ← Real.rpow_mul H.le, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
    ← Real.rpow_add H, ← Real.rpow_add H, ← Real.rpow_add H]
  congr 1
  ring

theorem i_resid_coord_decay {M a : ℕ} (hM : 0 < M) (ha : a<M) :
    0 < 1-(a : ℝ)/(M : ℝ) := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have har : (a : ℝ) < (M : ℝ) := by exact_mod_cast ha
  apply sub_pos.mpr
  exact (div_lt_one hMr).mpr har

/-- Math Workspace anchor: h-46c6d7c0f4e68521 -/
theorem i_resid_coord_summable {M a : ℕ} (hM : 0 < M) (ha : a<M) :
    Summable (iResidCoordinate M a) := by
  let r : ℝ := (2 : ℝ)^(-(1-(a : ℝ)/(M : ℝ)))
  have hr0 : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (i_resid_coord_decay hM ha))
  have hs := (summable_geometric_of_lt_one hr0.le hr1).mul_left ((1/2 : ℝ)*r)
  apply (summable_nat_add_iff 1).mp
  apply hs.congr
  intro n
  rw [i_resid_coord_exact (by omega : 0 < n+1), Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]
  change (1/2 : ℝ)*r*r^n=(1/2 : ℝ)*r^(n+1)
  rw [pow_succ]
  ring

/-- Math Workspace anchor: h-46c6d7c0f4e68521 -/
theorem i_residual_E_product {d : ℕ} (w : Fin d → ℕ) (u : ↥(iLow w) → ℕ) :
    iResidE w u = ∏ i : ↥(iLow w), iResidCoordinate (iMax w) (w i) (u i) := by
  unfold iResidE iLowCost iLowDensity iResidCoordinate
  simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_div]
  rw [Real.rpow_sum_of_pos (by norm_num : 0 < (2 : ℝ)), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  ring

/-- Math Workspace anchor: h-46c6d7c0f4e68521 -/
theorem i_residual_product_summable {ι : Type*} [Fintype ι]
    (f : ι → ℕ → ℝ) (hn : ∀ i n, 0 ≤ f i n) (hs : ∀ i, Summable (f i)) :
    Summable (fun u : ι → ℕ => ∏ i, f i (u i)) := by
  classical
  refine summable_of_sum_le (c := ∏ i, ∑' n, f i n)
    (fun u => Finset.prod_nonneg (fun i _ => hn i (u i))) ?_
  intro s
  let box : ι → Finset ℕ := fun i => s.image (fun u => u i)
  have hsub : s ⊆ Fintype.piFinset box := by
    intro u hu
    exact Fintype.mem_piFinset.mpr (fun i => Finset.mem_image.mpr ⟨u,hu,rfl⟩)
  calc
    _ ≤ ∑ u ∈ Fintype.piFinset box, ∏ i, f i (u i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => Finset.prod_nonneg (fun i _ => hn i (u i)))
    _ = ∏ i, ∑ n ∈ box i, f i n := (Finset.prod_univ_sum box f).symm
    _ ≤ _ := Finset.prod_le_prod
      (fun i _ => Finset.sum_nonneg (fun n _ => hn i n))
      (fun i _ => (hs i).sum_le_tsum (box i) (fun n _ => hn i n))

/-- Math Workspace anchor: h-46c6d7c0f4e68521 -/
theorem i_residual_E_summable {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    Summable (iResidE w) := by
  apply (i_residual_product_summable (fun i : ↥(iLow w) => iResidCoordinate (iMax w) (w i))
    (fun i n => i_resid_coord_nonneg (iMax w) (w i) n)
    (fun i => i_resid_coord_summable (i_max_pos hd hw) (i_low_less_max w i))).congr
  intro u
  exact (i_residual_E_product w u).symm

theorem i_residual_E_pos {d : ℕ} (w : Fin d → ℕ) (u : ↥(iLow w) → ℕ) : 0 < iResidE w u := by
  rw [i_residual_E_product]
  exact Finset.prod_pos (fun i _ => i_resid_coord_pos (iMax w) (w i) (u i))

theorem i_residual_F_nonneg {d : ℕ} (w : Fin d → ℕ) (t : ℕ) : 0 ≤ iResidF w t := by
  unfold iResidF
  positivity

/-- Math Workspace anchor: h-46c6d7c0f4e68521 -/
theorem i_residual_F_summable {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    Summable (iResidF w) :=
  i_square_summable hd hw

/-- Math Workspace anchor: h-46c6d7c0f4e68521 -/
theorem i_residual_EF_summable {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) :
    Summable (fun p : (↥(iLow w) → ℕ) × ℕ => iResidE w p.1 * iResidF w p.2) :=
  (i_residual_E_summable hd hw).mul_of_nonneg (i_residual_F_summable hd hw)
    (fun u => (i_residual_E_pos w u).le) (i_residual_F_nonneg w)

end
end MathLibrary.ApproximationTheory.IntegerWeightedVarianceSummability
