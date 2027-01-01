import MathLibrary.ApproximationTheory.IntegerWeightedCountPoles
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Data.Nat.Factorial.Basic

namespace MathLibrary.ApproximationTheory.IntegerWeightedCountGrowth
open MathLibrary.ApproximationTheory.MinimalLayerCountSeries
open MathLibrary.ApproximationTheory.IntegerWeightedSparseIndex
open MathLibrary.ApproximationTheory.IntegerWeightedCoefficientSeries
open MathLibrary.ApproximationTheory.IntegerWeightedCountSeries
open MathLibrary.ApproximationTheory.IntegerWeightedCountPoles
open Filter Asymptotics
open scoped BigOperators Classical Topology
noncomputable section

def iK {d : ℕ} (w : Fin d → ℕ) : ℝ := iA w / ((d - 1).factorial : ℝ)

theorem i_K_positive {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) : 0 < iK w := by
  unfold iK
  exact div_pos (i_A_positive hw) (Nat.cast_pos.mpr (Nat.factorial_pos _))

theorem i_exact_coord_le {d : ℕ} {w : Fin d → ℕ} (hw : ∀ i, 0 < w i)
    {q : ℕ} {j : Fin d → ℕ} (hj : j ∈ iExact w q) (i : Fin d) : j i ≤ q := by
  have ha : j i ≤ w i * j i := by
    simpa using Nat.mul_le_mul_right (j i) (show 1 ≤ w i from hw i)
  have hb : w i * j i ≤ iCost w j :=
    Finset.single_le_sum (fun k _ => Nat.zero_le (w k * j k)) (Finset.mem_univ i)
  rw [(i_exact_mem hw q j).mp hj] at hb
  exact ha.trans hb

def iExactPrefix {d : ℕ} {w : Fin (d + 1) → ℕ} (hw : ∀ i, 0 < w i) (q : ℕ) :
    {j : Fin (d + 1) → ℕ // j ∈ iExact w q} → (Fin d → Fin (q + 1)) :=
  fun j i => ⟨j.val i.castSucc, Nat.lt_succ_iff.mpr (i_exact_coord_le hw j.property i.castSucc)⟩

theorem i_exact_prefix_injective {d : ℕ} {w : Fin (d + 1) → ℕ} (hw : ∀ i, 0 < w i) (q : ℕ) :
    Function.Injective (iExactPrefix hw q) := by
  intro j k H
  apply Subtype.ext
  have he : ∀ i : Fin d, j.val i.castSucc = k.val i.castSucc := fun i =>
    congrArg Fin.val (congrFun H i)
  have hsum : (∑ i : Fin d, w i.castSucc * j.val i.castSucc) =
      ∑ i : Fin d, w i.castSucc * k.val i.castSucc :=
    Finset.sum_congr rfl (fun i _ => by rw [he i])
  have hj := (i_exact_mem hw q j.val).mp j.property
  have hk := (i_exact_mem hw q k.val).mp k.property
  unfold iCost at hj hk
  rw [Fin.sum_univ_castSucc] at hj hk
  rw [hsum] at hj
  have hlast : w (Fin.last d) * j.val (Fin.last d) = w (Fin.last d) * k.val (Fin.last d) := by omega
  have hv : j.val (Fin.last d) = k.val (Fin.last d) :=
    Nat.eq_of_mul_eq_mul_left (hw (Fin.last d)) hlast
  funext i
  exact Fin.lastCases hv he i

theorem i_exact_card_upper {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) (q : ℕ) :
    (iExact w q).card ≤ (q + 1) ^ (d - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have H := Fintype.card_le_of_injective (iExactPrefix hw q) (i_exact_prefix_injective hw q)
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Nat.succ_sub_one] using H

theorem i_Hnorm_nonneg (j : ℕ) : 0 ≤ pHNorm j := by unfold pHNorm; positivity

theorem i_Hnorm_le_one (j : ℕ) : pHNorm j ≤ 1 := by
  by_cases h : j = 0
  · simp [h, p_H_zero]
  · rw [p_H_pos (Nat.pos_of_ne_zero h)]
    norm_num

theorem i_B_le_count {d : ℕ} (w : Fin d → ℕ) (q : ℕ) :
    iB w q ≤ ((iExact w q).card : ℝ) := by
  unfold iB
  calc
    _ ≤ ∑ _ ∈ iExact w q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ ∏ _ : Fin d, (1 : ℝ) := Finset.prod_le_prod
          (fun i _ => i_Hnorm_nonneg (j i)) (fun i _ => i_Hnorm_le_one (j i))
        _ = 1 := Finset.prod_const_one
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Math Workspace anchor: h-b03b00a5b8ad7468 -/
theorem i_B_growth_upper {d : ℕ} (hd : 0 < d) {w : Fin d → ℕ} (hw : ∀ i, 0 < w i) (q : ℕ) :
    iB w q ≤ ((q : ℝ) + 1) ^ (d - 1) := by
  have H : (((iExact w q).card : ℕ) : ℝ) ≤ ((q : ℝ) + 1) ^ (d - 1) := by
    exact_mod_cast i_exact_card_upper hd hw q
  exact (i_B_le_count w q).trans H

theorem i_dim_one_weight {w : Fin 1 → ℕ} (hg : iGCD w = 1) : w 0 = 1 := by
  have H : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim _ _
  unfold iGCD at hg
  rw [H, Finset.gcd_singleton] at hg
  simpa using hg

theorem i_dim_one_exact {w : Fin 1 → ℕ} (hw : ∀ i, 0 < w i) (hg : iGCD w = 1) (q : ℕ) :
    iExact w q = {fun _ => q} := by
  ext j
  rw [i_exact_mem hw, Finset.mem_singleton]
  have hcost : iCost w j = j 0 := by simp [iCost, i_dim_one_weight hg]
  rw [hcost]
  constructor
  · intro h
    funext i
    simpa only [show i = 0 from Subsingleton.elim _ _] using h
  · intro h
    exact congrFun h 0

theorem i_dim_one_B {w : Fin 1 → ℕ} (hw : ∀ i, 0 < w i) (hg : iGCD w = 1) (q : ℕ) :
    iB w q = pHNorm q := by
  rw [iB, i_dim_one_exact hw hg, Finset.sum_singleton, Fin.prod_univ_one]

theorem i_dim_one_B_zero {w : Fin 1 → ℕ} (hw : ∀ i, 0 < w i) (hg : iGCD w = 1) :
    iB w 0 = 1 := by rw [i_dim_one_B hw hg, p_H_zero]

theorem i_dim_one_B_pos {w : Fin 1 → ℕ} (hw : ∀ i, 0 < w i) (hg : iGCD w = 1)
    {q : ℕ} (hq : 0 < q) : iB w q = 1/2 := by rw [i_dim_one_B hw hg, p_H_pos hq]

theorem i_dim_one_K {w : Fin 1 → ℕ} (hg : iGCD w = 1) : iK w = 1/2 := by
  simp [iK, iA, i_dim_one_weight hg]

/-- Math Workspace anchor: h-b03b00a5b8ad7468 -/
theorem i_dim_one_limit {w : Fin 1 → ℕ} (hw : ∀ i, 0 < w i) (hg : iGCD w = 1) :
    Tendsto (fun q : ℕ => iB w q / (q : ℝ) ^ (1 - 1 : ℕ)) atTop (𝓝 (iK w)) := by
  rw [i_dim_one_K hg]
  apply (tendsto_const_nhds (x := (1/2 : ℝ))).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with q hq
  simp [i_dim_one_B_pos hw hg (show 0 < q from hq)]

theorem i_dim_one_equiv {w : Fin 1 → ℕ} (hw : ∀ i, 0 < w i) (hg : iGCD w = 1) :
    (fun q : ℕ => iB w q) ~[atTop] (fun q : ℕ => iK w * (q : ℝ) ^ (1 - 1 : ℕ)) := by
  apply Filter.EventuallyEq.isEquivalent
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with q hq
  simp [i_dim_one_B_pos hw hg (show 0 < q from hq), i_dim_one_K hg]

/-- Math Workspace anchor: h-b03b00a5b8ad7468 -/
theorem integer_weighted_growth_complete :
    (∀ w : Fin 1 → ℕ, (∀ i, 0 < w i) → iGCD w = 1 →
      w 0 = 1 ∧ iB w 0 = 1 ∧ (∀ q : ℕ, 0 < q → iB w q = 1/2) ∧
      iK w = 1/2 ∧ Tendsto (fun q : ℕ => iB w q / (q : ℝ) ^ (1 - 1 : ℕ)) atTop (𝓝 (iK w)) ∧
      (fun q : ℕ => iB w q) ~[atTop] (fun q : ℕ => iK w * (q : ℝ) ^ (1 - 1 : ℕ))) ∧
    (∀ d : ℕ, 0 < d → ∀ w : Fin d → ℕ, (∀ i, 0 < w i) →
      ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 ≤ iB w q ∧ iB w q ≤ C * ((q : ℝ) + 1) ^ (d - 1)) :=
  ⟨fun w hw hg => ⟨i_dim_one_weight hg, i_dim_one_B_zero hw hg,
    fun _ hq => i_dim_one_B_pos hw hg hq, i_dim_one_K hg, i_dim_one_limit hw hg, i_dim_one_equiv hw hg⟩,
    fun d hd w hw => ⟨1, zero_lt_one, fun q => ⟨i_B_nonneg w q, by simpa only [one_mul] using i_B_growth_upper hd hw q⟩⟩⟩

end
end MathLibrary.ApproximationTheory.IntegerWeightedCountGrowth
