import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Fin

namespace MathLibrary.LinearAlgebra

open scoped BigOperators Matrix

/-- A real matrix with nonnegative entries and row and column sums at most one. -/
def DoublySubstochastic {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ D i j) ∧ (∀ i, ∑ j, D i j ≤ 1) ∧ (∀ j, ∑ i, D i j ≤ 1)

private def padded {n : ℕ} (a : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then a ⟨i, hi⟩ else 0

private def gap {n : ℕ} (a : Fin n → ℝ) (p : Fin n) : ℝ :=
  a p - padded a (p.val + 1)

private theorem sum_gaps {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    (∑ p ∈ Finset.Ici i, gap a p) = a i := by
  calc
    _ = ∑ j ∈ Finset.Ico i.val n, (padded a j - padded a (j + 1)) := by
      refine Finset.sum_bij (fun p _ ↦ p.val) ?_ ?_ ?_ ?_
      · intro p hp
        have hip : i ≤ p := Finset.mem_Ici.mp hp
        change i.val ≤ p.val at hip
        exact Finset.mem_Ico.mpr ⟨hip, p.isLt⟩
      · intro p _ q _ hpq
        exact Fin.ext hpq
      · intro j hj
        obtain ⟨hjlo, hjhi⟩ := Finset.mem_Ico.mp hj
        exact ⟨⟨j, hjhi⟩, Finset.mem_Ici.mpr hjlo, rfl⟩
      · intro p _
        simp only [gap, padded, dif_pos p.isLt]
    _ = a i := by
      have ht := congrArg Neg.neg (Finset.sum_Ico_sub (padded a) i.isLt.le)
      simpa only [← Finset.sum_neg_distrib, neg_sub, padded, dif_pos i.isLt,
        dif_neg (lt_irrefl n), sub_zero] using ht

private theorem gap_nonneg {n : ℕ} {a : Fin n → ℝ}
    (ha : Antitone a) (h₀ : ∀ i, 0 ≤ a i) (p : Fin n) : 0 ≤ gap a p := by
  by_cases h : p.val + 1 < n
  · simp only [gap, padded, dif_pos h, sub_nonneg]
    exact ha (show p ≤ (⟨p.val + 1, h⟩ : Fin n) from Nat.le_succ _)
  · simpa only [gap, padded, dif_neg h, sub_zero] using h₀ p

private theorem gap_pos {n : ℕ} {a : Fin n → ℝ}
    (ha : StrictAnti a) (h₀ : ∀ i, 0 < a i) (p : Fin n) : 0 < gap a p := by
  by_cases h : p.val + 1 < n
  · simp only [gap, padded, dif_pos h, sub_pos]
    exact ha (show p < (⟨p.val + 1, h⟩ : Fin n) from Nat.lt_succ_self _)
  · simpa only [gap, padded, dif_neg h, sub_zero] using h₀ p

private def prefix_sum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) : ℝ :=
  ∑ i ∈ Finset.Iic p, ∑ j ∈ Finset.Iic q, D i j

private theorem prefix_sum_transpose {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n) :
    prefix_sum D p q = prefix_sum Dᵀ q p := Finset.sum_comm

private theorem prefix_sum_le_rows {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hn : ∀ i j, 0 ≤ D i j) (hr : ∀ i, ∑ j, D i j ≤ 1) (p q : Fin n) :
    prefix_sum D p q ≤ ((Finset.Iic p).card : ℝ) := by
  calc
    _ ≤ ∑ i ∈ Finset.Iic p, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ hn i j).trans (hr i)
    _ = _ := by simp

private theorem prefix_sum_le_cols {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hn : ∀ i j, 0 ≤ D i j) (hc : ∀ j, ∑ i, D i j ≤ 1) (p q : Fin n) :
    prefix_sum D p q ≤ ((Finset.Iic q).card : ℝ) := by
  rw [prefix_sum_transpose]
  exact prefix_sum_le_rows (D := Dᵀ) (fun j i ↦ hn i j) hc q p

private theorem prefix_sum_one_of_le {n : ℕ} {p q : Fin n} (hpq : p ≤ q) :
    prefix_sum (1 : Matrix (Fin n) (Fin n) ℝ) p q = ((Finset.Iic p).card : ℝ) := by
  calc
    _ = ∑ i ∈ Finset.Iic p, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiq : i ∈ Finset.Iic q := Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hi).trans hpq)
      rw [Finset.sum_eq_single_of_mem i hiq]
      · exact Matrix.one_apply_eq i
      · intro j _ hji
        simp [Ne.symm hji]
    _ = _ := by simp

private theorem prefix_sum_le_one {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : DoublySubstochastic D) (p q : Fin n) :
    prefix_sum D p q ≤ prefix_sum (1 : Matrix (Fin n) (Fin n) ℝ) p q := by
  rcases le_total p q with hpq | hqp
  · rw [prefix_sum_one_of_le hpq]
    exact prefix_sum_le_rows hD.1 hD.2.1 p q
  · rw [prefix_sum_transpose (1 : Matrix (Fin n) (Fin n) ℝ) p q,
      Matrix.transpose_one, prefix_sum_one_of_le hqp]
    exact prefix_sum_le_cols hD.1 hD.2.2 p q

private theorem sum_tail_mul {n : ℕ} (d f : Fin n → ℝ) :
    (∑ i, (∑ p ∈ Finset.Ici i, d p) * f i) =
      ∑ p, d p * ∑ i ∈ Finset.Iic p, f i := by
  have hIci (i : Fin n) : Finset.Ici i = Finset.univ.filter (fun p ↦ i ≤ p) := by
    ext p
    simp
  have hIic (p : Fin n) : Finset.Iic p = Finset.univ.filter (fun i ↦ i ≤ p) := by
    ext i
    simp
  calc
    _ = ∑ i, ∑ p, (if i ≤ p then d p else 0) * f i := by
      simp_rw [hIci, Finset.sum_filter, Finset.sum_mul]
    _ = ∑ p, ∑ i, (if i ≤ p then d p else 0) * f i := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hIic, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i ≤ p <;> simp [hi]

private def weighted_sum {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, a i * b j * D i j

private theorem weighted_sum_one {n : ℕ} (a b : Fin n → ℝ) :
    weighted_sum (1 : Matrix (Fin n) (Fin n) ℝ) a b = ∑ i, a i * b i := by
  unfold weighted_sum
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Matrix.one_apply_eq, mul_one]
  · intro j _ hji
    simp [Ne.symm hji]

private theorem weighted_sum_eq_prefix {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin n → ℝ) :
    weighted_sum D a b = ∑ p, ∑ q, gap a p * gap b q * prefix_sum D p q := by
  calc
    weighted_sum D a b = ∑ i, a i * (∑ j, b j * D i j) := by
      simp only [weighted_sum, mul_assoc, Finset.mul_sum]
    _ = ∑ p, gap a p * ∑ i ∈ Finset.Iic p, ∑ j, b j * D i j := by
      simpa only [sum_gaps] using sum_tail_mul (gap a) (fun i ↦ ∑ j, b j * D i j)
    _ = ∑ p, gap a p * ∑ i ∈ Finset.Iic p, ∑ q, gap b q * ∑ j ∈ Finset.Iic q, D i j := by
      have h (i : Fin n) : (∑ j, b j * D i j) = ∑ q, gap b q * ∑ j ∈ Finset.Iic q, D i j := by
        simpa only [sum_gaps] using sum_tail_mul (gap b) (D i)
      simp only [h]
    _ = _ := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      simp only [prefix_sum]
      simp_rw [Finset.mul_sum, mul_assoc]

private theorem eq_of_prefix_sums {n : ℕ} {f g : Fin n → ℝ}
    (h : ∀ k, (∑ i ∈ Finset.Iic k, f i) = ∑ i ∈ Finset.Iic k, g i) : f = g := by
  funext k
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    have hIic : Finset.Iic k = insert k (Finset.Iio k) := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, le_iff_eq_or_lt]
    have hk : k ∉ Finset.Iio k := by simp
    have hless : (∑ i ∈ Finset.Iio k, f i) = ∑ i ∈ Finset.Iio k, g i :=
      Finset.sum_congr rfl fun i hi ↦ ih i (Finset.mem_Iio.mp hi)
    have hk_sum := h k
    rw [hIic, Finset.sum_insert hk, Finset.sum_insert hk, hless] at hk_sum
    exact add_right_cancel hk_sum

/-- Math Workspace anchor: h-f49ddef87607ab98. Decreasing nonnegative weights
give the diagonal rearrangement upper bound for a doubly substochastic matrix. -/
theorem doubly_substochastic_rearrangement {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : DoublySubstochastic D) {a b : Fin n → ℝ} (ha : Antitone a) (hb : Antitone b)
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ i, 0 ≤ b i) :
    (∑ i, ∑ j, a i * b j * D i j) ≤ ∑ i, a i * b i := by
  change weighted_sum D a b ≤ _
  rw [← weighted_sum_one, weighted_sum_eq_prefix, weighted_sum_eq_prefix]
  refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (prefix_sum_le_one hD p q)
    (mul_nonneg (gap_nonneg ha ha₀ p) (gap_nonneg hb hb₀ q))

/-- Math Workspace anchor: h-f49ddef87607ab98. Strictly decreasing positive
weights attain the upper bound precisely at the identity. -/
theorem doubly_substochastic_rearrangement_eq_iff {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : DoublySubstochastic D) {a b : Fin n → ℝ} (ha : StrictAnti a) (hb : StrictAnti b)
    (ha₀ : ∀ i, 0 < a i) (hb₀ : ∀ i, 0 < b i) :
    (∑ i, ∑ j, a i * b j * D i j) = (∑ i, a i * b i) ↔ D = 1 := by
  change weighted_sum D a b = _ ↔ _
  constructor
  · intro heq
    rw [← weighted_sum_one, weighted_sum_eq_prefix, weighted_sum_eq_prefix] at heq
    have hbound (p q : Fin n) :
        gap a p * gap b q * prefix_sum D p q ≤ gap a p * gap b q * prefix_sum 1 p q :=
      mul_le_mul_of_nonneg_left (prefix_sum_le_one hD p q)
        (mul_pos (gap_pos ha ha₀ p) (gap_pos hb hb₀ q)).le
    have hprefix (p q : Fin n) : prefix_sum D p q = prefix_sum 1 p q := by
      by_contra hne
      have hstrict : gap a p * gap b q * prefix_sum D p q <
          gap a p * gap b q * prefix_sum 1 p q :=
        mul_lt_mul_of_pos_left (lt_of_le_of_ne (prefix_sum_le_one hD p q) hne)
          (mul_pos (gap_pos ha ha₀ p) (gap_pos hb hb₀ q))
      have hrow := Finset.sum_lt_sum (fun j _ ↦ hbound p j)
        ⟨q, Finset.mem_univ q, hstrict⟩
      have htotal := Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ hbound i j))
        ⟨p, Finset.mem_univ p, hrow⟩
      exact (ne_of_lt htotal) heq
    have hrows (q : Fin n) :
        (fun i ↦ ∑ j ∈ Finset.Iic q, D i j) =
          (fun i ↦ ∑ j ∈ Finset.Iic q, (1 : Matrix (Fin n) (Fin n) ℝ) i j) :=
      eq_of_prefix_sums fun p ↦ hprefix p q
    apply Matrix.ext
    intro i j
    exact congrFun (eq_of_prefix_sums (fun q ↦ congrFun (hrows q) i)) j
  · rintro rfl
    exact weighted_sum_one a b

end MathLibrary.LinearAlgebra
