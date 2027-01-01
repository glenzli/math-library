import MathLibrary.ApproximationTheory.WeightedSparseGridNoise
import MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
import Mathlib.Algebra.GCDMonoid.Finset

namespace MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.SmolyakDyadicMode
open MathLibrary.ApproximationTheory.SmolyakTensorDifference
open MathLibrary.ApproximationTheory.SmolyakGrid
open MathLibrary.ApproximationTheory.SmolyakRectangle
open MathLibrary.ApproximationTheory.AnisotropicWeightedBudget
open MathLibrary.ApproximationTheory.WeightedSparseCombination
open MathLibrary.ApproximationTheory.WeightedSparseGridNoise
open MathLibrary.ApproximationTheory.MinimalLayerWeights
open MathLibrary.ApproximationTheory.MinimalLayerMergedWeights
open Set Function
open scoped BigOperators Classical
noncomputable section

def iCost {d : ℕ} (w l : Fin d→ℕ) : ℕ := ∑ i,w i*l i

def iIndex {d : ℕ} (w : Fin d→ℕ) (L : ℕ) : Finset (Fin d→ℕ) :=
  uIndex (fun i=>(w i:ℝ)) (L:ℝ)

def iRule {d : ℕ} (w : Fin d→ℕ) (L : ℕ) (f : (Fin d→ℝ)→ℂ) : ℂ :=
  uRule (fun i=>(w i:ℝ)) (L:ℝ) f

def iGrid {d : ℕ} (w : Fin d→ℕ) (L : ℕ) : Finset (Fin d→ℝ) :=
  wGrid (fun i=>(w i:ℝ)) (L:ℝ)

def iGCD {d : ℕ} (w : Fin d→ℕ) : ℕ := (Finset.univ:Finset (Fin d)).gcd w

def iPrimitive {d : ℕ} (w : Fin d→ℕ) : Fin d→ℕ := fun i=>w i/iGCD w

theorem i_cost_cast {d : ℕ} (w l : Fin d→ℕ) :
    (iCost w l:ℝ)=jCost (fun i=>(w i:ℝ)) l := by
  simp [iCost,jCost,Nat.cast_sum,Nat.cast_mul]

theorem i_cost_mono {d : ℕ} (w : Fin d→ℕ) {a b : Fin d→ℕ}
    (hab : ∀ i,a i ≤ b i) : iCost w a ≤ iCost w b :=
  Finset.sum_le_sum (fun i _=>Nat.mul_le_mul_left (w i) (hab i))

theorem i_cost_add {d : ℕ} (w a b : Fin d→ℕ) :
    iCost w (a+b)=iCost w a+iCost w b := by
  simp [iCost,Pi.add_apply,Nat.mul_add,Finset.sum_add_distrib]

theorem i_index_mem {d : ℕ} {w : Fin d→ℕ} (hw : ∀ i,0 < w i) (L : ℕ) (l : Fin d→ℕ) :
    l∈iIndex w L ↔ iCost w l ≤ L := by
  have hw' : ∀ i,0 < (w i:ℝ) := fun i=>Nat.cast_pos.mpr (hw i)
  rw [iIndex,u_index_mem hw' (Nat.cast_nonneg L),←i_cost_cast]
  norm_cast

theorem i_rule_actual {d : ℕ} (w : Fin d→ℕ) (L : ℕ) (f : (Fin d→ℝ)→ℂ) :
    iRule w L f=∑ l∈iIndex w L,mD l f := rfl

theorem i_grid_actual {d : ℕ} (w : Fin d→ℕ) (L : ℕ) :
    iGrid w L=(iIndex w L).biUnion mGrid := rfl

theorem i_grid_mem {d : ℕ} {w : Fin d→ℕ} (hw : ∀ i,0 < w i) (L : ℕ) (x : Fin d→ℝ) :
    x∈iGrid w L ↔ ∃ l : Fin d→ℕ,iCost w l ≤ L ∧ x∈mGrid l := by
  rw [i_grid_actual]
  simp only [Finset.mem_biUnion,i_index_mem hw]

/-- Math Workspace anchor: h-86e8c14103b2c246 -/
theorem i_grid_unique {d : ℕ} {w : Fin d→ℕ} (hw : ∀ i,0 < w i) (L : ℕ) (x : Fin d→ℝ) :
    x∈iGrid w L ↔ ∃! j : Fin d→ℕ,iCost w j ≤ L ∧ ∀ i,x i∈rH (j i) := by
  constructor
  · intro hx
    obtain ⟨l,hl,hxl⟩ := (i_grid_mem hw L x).mp hx
    choose j hj hxj using (fun i : Fin d=>r_H_cover (l i) (Fintype.mem_piFinset.mp hxl i))
    refine ⟨j,⟨(i_cost_mono w hj).trans hl,hxj⟩,?_⟩
    intro j' hj'
    funext i
    exact r_H_unique (hj'.2 i) (hxj i)
  · rintro ⟨j,⟨hj,hxj⟩,_⟩
    exact (i_grid_mem hw L x).mpr ⟨j,hj,(k_tensor_mem hxj j).mpr (fun _=>le_rfl)⟩

theorem i_grid_minimum_iff {d : ℕ} {w j : Fin d→ℕ} (hw : ∀ i,0 < w i)
    (L : ℕ) {x : Fin d→ℝ} (hx : ∀ i,x i∈rH (j i)) :
    x∈iGrid w L ↔ iCost w j ≤ L := by
  constructor
  · intro H
    obtain ⟨l,hl,hxl⟩ := (i_grid_mem hw L x).mp H
    exact (i_cost_mono w ((k_tensor_mem hx l).mp hxl)).trans hl
  · intro hj
    exact (i_grid_mem hw L x).mpr ⟨j,hj,(k_tensor_mem hx j).mpr (fun _=>le_rfl)⟩

theorem i_grid_exact_layers {d : ℕ} {w : Fin d→ℕ} (hw : ∀ i,0 < w i) (L : ℕ) :
    iGrid w L=(iIndex w L).biUnion rHGrid := by
  ext x
  rw [i_grid_unique hw]
  constructor
  · rintro ⟨j,⟨hj,hx⟩,_⟩
    exact Finset.mem_biUnion.mpr ⟨j,(i_index_mem hw L j).mpr hj,Fintype.mem_piFinset.mpr hx⟩
  · intro hx
    obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp hx
    refine ⟨j,⟨(i_index_mem hw L j).mp hj,Fintype.mem_piFinset.mp hxj⟩,?_⟩
    intro j' hj'
    funext i
    exact r_H_unique (hj'.2 i) (Fintype.mem_piFinset.mp hxj i)

theorem i_cost_divisor {d : ℕ} (w l : Fin d→ℕ) (g : ℕ) (hg : ∀ i,g∣w i) :
    iCost w l=iCost (fun i=>w i/g) l*g := by
  unfold iCost
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _=((w i/g)*g)*l i := by rw [Nat.div_mul_cancel (hg i)]
    _=_ := by ring

theorem i_divisor_positive {d : ℕ} {w : Fin d→ℕ} (hw : ∀ i,0 < w i) {g : ℕ}
    (hg : 0 < g) (hdvd : ∀ i,g∣w i) (i : Fin d) : 0 < w i/g :=
  Nat.div_pos (Nat.le_of_dvd (hw i) (hdvd i)) hg

theorem i_divisor_index {d : ℕ} {w : Fin d→ℕ} (hw : ∀ i,0 < w i) {g : ℕ}
    (hg : 0 < g) (hdvd : ∀ i,g∣w i) (L : ℕ) :
    iIndex w L=iIndex (fun i=>w i/g) (L/g) := by
  ext l
  rw [i_index_mem hw,i_index_mem (i_divisor_positive hw hg hdvd),Nat.le_div_iff_mul_le hg,
    i_cost_divisor w l g hdvd]

theorem i_divisor_rule {d : ℕ} {w : Fin d→ℕ} (hw : ∀ i,0 < w i) {g : ℕ}
    (hg : 0 < g) (hdvd : ∀ i,g∣w i) (L : ℕ) (f : (Fin d→ℝ)→ℂ) :
    iRule w L f=iRule (fun i=>w i/g) (L/g) f := by
  rw [i_rule_actual,i_rule_actual,i_divisor_index hw hg hdvd]

theorem i_divisor_grid {d : ℕ} {w : Fin d→ℕ} (hw : ∀ i,0 < w i) {g : ℕ}
    (hg : 0 < g) (hdvd : ∀ i,g∣w i) (L : ℕ) :
    iGrid w L=iGrid (fun i=>w i/g) (L/g) := by
  rw [i_grid_actual,i_grid_actual,i_divisor_index hw hg hdvd]

theorem i_gcd_dvd {d : ℕ} (w : Fin d→ℕ) (i : Fin d) : iGCD w∣w i :=
  Finset.gcd_dvd (Finset.mem_univ i)

theorem i_gcd_positive {d : ℕ} (hd : 0 < d) {w : Fin d→ℕ} (hw : ∀ i,0 < w i) :
    0 < iGCD w := by
  apply Nat.pos_of_ne_zero
  intro he
  let i : Fin d := ⟨0,hd⟩
  have hz : w i=0 := (Finset.gcd_eq_zero_iff.mp he) i (Finset.mem_univ i)
  exact (hw i).ne' hz

theorem i_primitive_positive {d : ℕ} (hd : 0 < d) {w : Fin d→ℕ} (hw : ∀ i,0 < w i) (i : Fin d) :
    0 < iPrimitive w i := i_divisor_positive hw (i_gcd_positive hd hw) (i_gcd_dvd w) i

theorem i_primitive_gcd {d : ℕ} (hd : 0 < d) {w : Fin d→ℕ} (hw : ∀ i,0 < w i) :
    iGCD (iPrimitive w)=1 := by
  let i : Fin d := ⟨0,hd⟩
  exact Finset.gcd_div_eq_one (f:=w) (Finset.mem_univ i) (hw i).ne'

/-- Math Workspace anchor: h-86e8c14103b2c246 -/
theorem i_gcd_normalization {d : ℕ} (hd : 0 < d) {w : Fin d→ℕ} (hw : ∀ i,0 < w i) (L : ℕ) :
    0 < iGCD w ∧ (∀ i,0 < iPrimitive w i) ∧ iGCD (iPrimitive w)=1 ∧
    iIndex w L=iIndex (iPrimitive w) (L/iGCD w) ∧
    (∀ f : (Fin d→ℝ)→ℂ,iRule w L f=iRule (iPrimitive w) (L/iGCD w) f) ∧
    iGrid w L=iGrid (iPrimitive w) (L/iGCD w) :=
  ⟨i_gcd_positive hd hw,i_primitive_positive hd hw,i_primitive_gcd hd hw,
    i_divisor_index hw (i_gcd_positive hd hw) (i_gcd_dvd w) L,
    i_divisor_rule hw (i_gcd_positive hd hw) (i_gcd_dvd w) L,
    i_divisor_grid hw (i_gcd_positive hd hw) (i_gcd_dvd w) L⟩

/-- Math Workspace anchor: h-86e8c14103b2c246 -/
theorem integer_weighted_complete {d : ℕ} (hd : 0 < d) {w : Fin d→ℕ} (hw : ∀ i,0 < w i) (L : ℕ) :
    (rH 0).card=1 ∧ (∀ j:ℕ,0 < j → (rH j).card=2^(j-1)) ∧
    (∀ l : Fin d→ℕ,l∈iIndex w L↔iCost w l ≤ L) ∧
    (∀ f : (Fin d→ℝ)→ℂ,iRule w L f=∑ l∈iIndex w L,mD l f) ∧
    iGrid w L=(iIndex w L).biUnion mGrid ∧
    (∀ x : Fin d→ℝ,x∈iGrid w L ↔ ∃! j : Fin d→ℕ,iCost w j ≤ L ∧ ∀ i,x i∈rH (j i)) ∧
    (∀ j : Fin d→ℕ,∀ x : Fin d→ℝ,(∀ i,x i∈rH (j i)) → (x∈iGrid w L↔iCost w j ≤ L)) ∧
    (∀ j l : Fin d→ℕ,∀ x : Fin d→ℝ,(∀ i,x i∈rH (j i)) → (x∈mGrid l↔∀ i,j i ≤ l i)) ∧
    iGrid w L=(iIndex w L).biUnion rHGrid ∧
    (∀ g : ℕ,0 < g → (∀ i,g∣w i) → iIndex w L=iIndex (fun i=>w i/g) (L/g)) ∧
    0 < iGCD w ∧ (∀ i,0 < iPrimitive w i) ∧ iGCD (iPrimitive w)=1 ∧
    iIndex w L=iIndex (iPrimitive w) (L/iGCD w) ∧
    (∀ f : (Fin d→ℝ)→ℂ,iRule w L f=iRule (iPrimitive w) (L/iGCD w) f) ∧
    iGrid w L=iGrid (iPrimitive w) (L/iGCD w) := by
  refine ⟨r_H_card 0,fun _ h=>g_count_positive h,i_index_mem hw L,i_rule_actual w L,
    i_grid_actual w L,i_grid_unique hw L,fun _ _ hx=>i_grid_minimum_iff hw L hx,
    fun _ l _ hx=>k_tensor_mem hx l,i_grid_exact_layers hw L,
    fun _ hg hdiv=>i_divisor_index hw hg hdiv L,?_⟩
  exact i_gcd_normalization hd hw L

end
end MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
