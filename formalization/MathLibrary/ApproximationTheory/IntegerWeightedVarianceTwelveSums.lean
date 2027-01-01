import MathLibrary.ApproximationTheory.IntegerWeightedVarianceLimit
import MathLibrary.ApproximationTheory.IntegerWeightedTwelveCoefficients
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace MathLibrary.ApproximationTheory.IntegerWeightedVarianceTwelveSums
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientDecay
open MathLibrary.ApproximationTheory.IntegerWeightedMergedWeights
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceGrouping
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceResidues
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceSummability
open MathLibrary.ApproximationTheory.IntegerWeightedVarianceLimit
open MathLibrary.ApproximationTheory.IntegerWeightedTwelveCoefficients
open scoped BigOperators Classical
noncomputable section

/-- Math Workspace anchor: h-d7d8547ed1622776 -/
theorem i_w12_M : iMax iW12=2 := by
  unfold iMax
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> norm_num [iW12]
  · simpa only [i_w12_one] using (Finset.le_sup (f := iW12) (Finset.mem_univ (1 : Fin 2)))

theorem i_w12_high : iHigh iW12 = {1} := by
  ext i
  rw [i_high_mem,i_w12_M]
  fin_cases i <;> norm_num [iW12]

theorem i_w12_low : iLow iW12 = {0} := by
  ext i
  rw [i_low_mem,i_w12_M]
  fin_cases i <;> norm_num [iW12]

/-- Math Workspace anchor: h-d7d8547ed1622776 -/
theorem i_w12_m : iMCount iW12=1 := by simp [iMCount,i_w12_high]

/-- Math Workspace anchor: h-d7d8547ed1622776 -/
theorem i_w12_K : iResidK (iMCount iW12) (iMax iW12)=1/2 := by norm_num [iResidK,i_w12_m,i_w12_M]

def iW12Low0 : ↥(iLow iW12) := ⟨0,by simp [i_w12_low]⟩

theorem i_w12_low_unique (i : ↥(iLow iW12)) : i=iW12Low0 := by
  apply Subtype.ext
  have H : (i.val ∈ iLow iW12) = (i.val ∈ ({0} : Finset (Fin 2))) :=
    congrArg (fun s : Finset (Fin 2) => i.val ∈ s) i_w12_low
  exact Finset.mem_singleton.mp (H.mp i.property)

theorem i_w12_low_univ : (Finset.univ : Finset (↥(iLow iW12))) = {iW12Low0} := by
  ext i
  simp [i_w12_low_unique i]

def iW12LowEquiv : (↥(iLow iW12) → ℕ) ≃ ℕ where
  toFun u := u iW12Low0
  invFun n := fun _ => n
  left_inv u := by funext i; change u iW12Low0=u i; rw [i_w12_low_unique i]
  right_inv _ := rfl

def iE12 (n : ℕ) : ℝ := iResidE iW12 (fun _ => n)
def iF12 (n : ℕ) : ℝ := iResidF iW12 n

theorem i_e12_coord (n : ℕ) : iE12 n=iResidCoordinate 2 1 n := by
  simp only [iE12,i_residual_E_product,i_w12_M,i_w12_low_univ,Finset.prod_singleton,show iW12 iW12Low0=1 from rfl]

theorem i_e12_cost (n : ℕ) : iLowCost iW12 (fun _ => n)=n := by
  unfold iLowCost
  rw [i_w12_low_univ,Finset.sum_singleton]
  change 1*n=n
  exact one_mul n

/-- Math Workspace anchor: h-d7d8547ed1622776 -/
theorem i_e12_actual (u : ↥(iLow iW12) → ℕ) : iResidE iW12 u=iE12 (iW12LowEquiv u) := by
  have h : u=fun _ => iW12LowEquiv u := (iW12LowEquiv.left_inv u).symm
  exact congrArg (iResidE iW12) h

/-- Math Workspace anchor: h-d7d8547ed1622776 -/
theorem i_e12_actual_cost (u : ↥(iLow iW12) → ℕ) : iLowCost iW12 u=iW12LowEquiv u := by
  have h : u=fun _ => iW12LowEquiv u := (iW12LowEquiv.left_inv u).symm
  calc
    _ = iLowCost iW12 (fun _ => iW12LowEquiv u) := congrArg (iLowCost iW12) h
    _ = _ := i_e12_cost _

/-- Math Workspace anchor: h-d7d8547ed1622776 -/
theorem i_e12_zero : iE12 0=1 := by rw [i_e12_coord,i_resid_coord_zero]

/-- Math Workspace anchor: h-d7d8547ed1622776 -/
theorem i_e12_pos_exact {n : ℕ} (hn : 0<n) :
    iE12 n=(1/2 : ℝ)*(2 : ℝ)^(-((n : ℝ)/2)) := by
  rw [i_e12_coord,i_resid_coord_exact hn]
  have h : -(1-((1 : ℕ) : ℝ)/((2 : ℕ) : ℝ))*(n : ℝ) = -((n : ℝ)/2) := by push_cast; ring
  rw [h]

theorem i_e12_even_tail (k : ℕ) : iE12 (2*(k+1)) = (1/4 : ℝ)*(1/2 : ℝ)^k := by
  rw [i_e12_pos_exact (by omega : 0<2*(k+1))]
  have h : -(((2*(k+1) : ℕ) : ℝ)/2) = -((k+1 : ℕ) : ℝ) := by push_cast; ring
  rw [h,Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),Real.rpow_natCast,← inv_pow]
  have h2 : (2 : ℝ)⁻¹=(1/2 : ℝ) := by norm_num
  rw [h2,pow_succ]
  ring

theorem i_e12_odd (k : ℕ) : iE12 (2*k+1)=((1/2 : ℝ)/Real.sqrt 2)*(1/2 : ℝ)^k := by
  rw [i_e12_pos_exact (by omega : 0<2*k+1)]
  have h : -(((2*k+1 : ℕ) : ℝ)/2) = -(k : ℝ)+(-(1/2 : ℝ)) := by push_cast; ring
  have h2 : (2 : ℝ)^(-(1/2 : ℝ))=(Real.sqrt 2)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),← Real.sqrt_eq_rpow]
  have hk : (2 : ℝ)^(-(k : ℝ))=(1/2 : ℝ)^k := by
    rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),Real.rpow_natCast,← inv_pow]
    norm_num
  rw [h,Real.rpow_add (by norm_num : 0 < (2 : ℝ)), h2,hk]
  ring

theorem i_e12_summable : Summable iE12 :=
  (i_resid_coord_summable (M := 2) (a := 1) (by decide) (by decide)).congr (fun n => (i_e12_coord n).symm)

theorem i_e12_even_summable : Summable (fun k : ℕ => iE12 (2*k)) :=
  i_e12_summable.comp_injective (fun a b h => by omega)

theorem i_e12_odd_summable : Summable (fun k : ℕ => iE12 (2*k+1)) :=
  i_e12_summable.comp_injective (fun a b h => by omega)

/-- Math Workspace anchor: h-d7d8547ed1622776 -/
theorem i_e12_even_sum : (∑' k : ℕ, iE12 (2*k))=3/2 := by
  have he : (fun k : ℕ => iE12 (2*(k+1)))=(fun k : ℕ => (1/4 : ℝ)*(1/2 : ℝ)^k) := funext i_e12_even_tail
  rw [i_e12_even_summable.tsum_eq_zero_add, mul_zero,i_e12_zero,he,tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)]
  norm_num

/-- Math Workspace anchor: h-d7d8547ed1622776 -/
theorem i_e12_odd_sum : (∑' k : ℕ, iE12 (2*k+1))=1/Real.sqrt 2 := by
  simp_rw [i_e12_odd]
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)]
  ring

theorem i_f12_even_raw (k : ℕ) : iF12 (2*k)=(2 : ℝ)^k*(iCoeff iW12 (2*k))^2 := by
  unfold iF12 iResidF
  rw [i_w12_M]
  have h : (((2*k : ℕ) : ℝ)/((2 : ℕ) : ℝ))=(k : ℝ) := by push_cast; ring
  rw [h,Real.rpow_natCast]

/-- Math Workspace anchor: h-d7d8547ed1622776 -/
theorem i_f12_even_expand (k : ℕ) :
    iF12 (2*k)=9*(1/8 : ℝ)^k-12*(1/4 : ℝ)^k+4*(1/2 : ℝ)^k := by
  rw [i_f12_even_raw,i_c12_even]
  calc
    _ = 9*((2 : ℝ)^k*(1/4 : ℝ)^k*(1/4 : ℝ)^k) -
      12*((2 : ℝ)^k*(1/4 : ℝ)^k*(1/2 : ℝ)^k) +
      4*((2 : ℝ)^k*(1/2 : ℝ)^k*(1/2 : ℝ)^k) := by ring
    _ = _ := by simp only [← mul_pow]; norm_num

theorem i_f12_odd (k : ℕ) :
    iF12 (2*k+1)=Real.sqrt 2/4*iF12 (2*k) := by
  rw [i_f12_even_raw,iF12,iResidF,i_w12_M,i_c12_odd]
  have h : (((2*k+1 : ℕ) : ℝ)/((2 : ℕ) : ℝ))=(k : ℝ)+(1/2 : ℝ) := by push_cast; ring
  rw [h,Real.rpow_add (by norm_num : 0 < (2 : ℝ)),Real.rpow_natCast,← Real.sqrt_eq_rpow]
  ring

theorem i_f12_summable : Summable iF12 :=
  i_residual_F_summable (by decide : 0<2) i_w12_pos

theorem i_f12_even_summable : Summable (fun k : ℕ => iF12 (2*k)) :=
  i_f12_summable.comp_injective (fun a b h => by omega)

theorem i_f12_odd_summable : Summable (fun k : ℕ => iF12 (2*k+1)) :=
  i_f12_summable.comp_injective (fun a b h => by omega)

/-- Math Workspace anchor: h-d7d8547ed1622776 -/
theorem i_f12_even_sum : (∑' k : ℕ, iF12 (2*k))=16/7 := by
  have h1 := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/8 : ℝ)) (by norm_num)).mul_left (9 : ℝ)
  have h2 := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/4 : ℝ)) (by norm_num)).mul_left (12 : ℝ)
  have h3 := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_left (4 : ℝ)
  simp_rw [i_f12_even_expand]
  rw [(h1.sub h2).tsum_add h3, h1.tsum_sub h2]
  simp only [tsum_mul_left]
  rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/8 : ℝ)) (by norm_num),
    tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/4 : ℝ)) (by norm_num),
    tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)]
  norm_num

/-- Math Workspace anchor: h-d7d8547ed1622776 -/
theorem i_f12_odd_sum :
    (∑' k : ℕ, iF12 (2*k+1))=Real.sqrt 2/4*(∑' k : ℕ, iF12 (2*k)) := by
  simp_rw [i_f12_odd]
  rw [tsum_mul_left]

/-- Math Workspace anchor: h-d7d8547ed1622776 -/
theorem i_twelve_resid_sums_complete :
    iMax iW12=2 ∧ iMCount iW12=1 ∧ iResidK (iMCount iW12) (iMax iW12)=1/2 ∧
    iE12 0=1 ∧ (∀ n>0, iE12 n=(1/2 : ℝ)*(2 : ℝ)^(-((n : ℝ)/2))) ∧
    (∑' k : ℕ, iE12 (2*k))=3/2 ∧ (∑' k : ℕ, iE12 (2*k+1))=1/Real.sqrt 2 ∧
    (∀ k, iF12 (2*k)=(2 : ℝ)^k*(iCoeff iW12 (2*k))^2) ∧
    (∀ k, iF12 (2*k)=9*(1/8 : ℝ)^k-12*(1/4 : ℝ)^k+4*(1/2 : ℝ)^k) ∧
    (∑' k : ℕ, iF12 (2*k))=16/7 ∧
    (∑' k : ℕ, iF12 (2*k+1))=Real.sqrt 2/4*(∑' k : ℕ, iF12 (2*k)) :=
  ⟨i_w12_M,i_w12_m,i_w12_K,i_e12_zero,fun _ h => i_e12_pos_exact h,
    i_e12_even_sum,i_e12_odd_sum,i_f12_even_raw,i_f12_even_expand,i_f12_even_sum,i_f12_odd_sum⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedVarianceTwelveSums
