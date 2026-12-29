import MathLibrary.NumericalAnalysis.Quadrature.SparseGrid.Rates.Parameters

/-! # Work and error bounds on one pivot row -/

open Finset

namespace MathLibrary.NumericalAnalysis.Quadrature.SparseGrid

noncomputable section

/-- Weighted membership restricts the distinguished coordinate to a real interval. -/
def pivotCutoff {d : ℕ} (s : ℝ) (r : Fin d → ℝ) (L : ℝ) (q : Fin d → ℕ) : ℝ :=
  (L - weightedLevel (smoothnessWeight r) q) / (1 + s)

/-- Finite dyadic work over the included real weighted levels. -/
def workTerm {d : ℕ} (rate : Fin d → ℝ) (L : ℝ) (l : Fin d → ℕ) : ℝ :=
  if l ∈ weightedIndices (smoothnessWeight rate) L then (2 : ℝ) ^ totalLevel l else 0

theorem workTerm_summable {d : ℕ} (rate : Fin d → ℝ) (L : ℝ) :
    Summable (workTerm rate L) := by
  unfold workTerm
  apply summable_of_hasFiniteSupport
  apply (weightedIndices (smoothnessWeight rate) L).finite_toSet.subset
  intro l hl
  by_contra! h
  exact hl (if_neg h)

theorem workTerm_nonneg {d : ℕ} (rate : Fin d → ℝ) (L : ℝ) (l : Fin d → ℕ) :
    0 ≤ workTerm rate L l := by
  unfold workTerm
  split_ifs <;> positivity

private theorem weight_pos {d : ℕ} {rate : Fin d → ℝ} (hr : ∀ j, 0 < rate j) (i : Fin d) :
    0 < smoothnessWeight rate i := by unfold smoothnessWeight; linarith [hr i]

private theorem pivot_cut {d : ℕ} {s : ℝ} (hs : 0 < s) {rate : Fin (d + 1) → ℝ}
    (p : Fin (d + 1)) (hp : rate p = s) (L : ℝ) (q : Fin d → ℕ) (n : ℕ) :
    weightedLevel (smoothnessWeight rate) (p.insertNth n q) ≤ L ↔
      (n : ℝ) ≤ pivotCutoff s (fun j => rate (p.succAbove j)) L q := by
  rw [weightedLevel_insert, pivotCutoff, le_div_iff₀ (by linarith : 0 < 1 + s)]
  change (rate p + 1) * (n : ℝ) + weightedLevel
    (smoothnessWeight (fun j => rate (p.succAbove j))) q ≤ L ↔ _
  rw [hp]
  constructor <;> intro h <;> linarith

private theorem included_row_eq {d : ℕ} {s : ℝ} (hs : 0 < s) {rate : Fin (d + 1) → ℝ}
    (hr : ∀ j, 0 < rate j) (p : Fin (d + 1)) (hp : rate p = s) (L : ℝ) (q : Fin d → ℕ) :
    (∑' n : ℕ, workTerm rate L (p.insertNth n q)) =
      (2 : ℝ) ^ totalLevel q *
        ∑' n : ℕ, if (n : ℝ) ≤ pivotCutoff s (fun j => rate (p.succAbove j)) L q
          then (2 : ℝ) ^ n else 0 := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [workTerm, weightedIndices_mem (weight_pos hr), pivot_cut hs p hp, totalLevel_insert]
  split_ifs <;> simp [pow_add, mul_comm]

private theorem excluded_row_eq {d : ℕ} {s : ℝ} (hs : 0 < s) {rate : Fin (d + 1) → ℝ}
    (p : Fin (d + 1)) (hp : rate p = s) (L : ℝ) (q : Fin d → ℕ) :
    (∑' n : ℕ, weightedTail rate L (p.insertNth n q)) =
      rateEnvelope (fun j => rate (p.succAbove j)) q *
        ∑' n : ℕ, if pivotCutoff s (fun j => rate (p.succAbove j)) L q < (n : ℝ)
          then decay s n else 0 := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  have cut := not_congr (pivot_cut hs p hp L q n)
  simp only [not_le] at cut
  simp only [weightedTail, cut]
  split_ifs
  · rw [rateEnvelope, weightedLevel_insert, hp, rateEnvelope, decay,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  · rw [mul_zero]

/-- Math Workspace anchor: h-74bd17f402fcc0dd
The work row retains only coordinates that fit the weighted cutoff. -/
theorem work_row_le {d : ℕ} {s L : ℝ} (hs : 0 < s)
    {rate : Fin (d + 1) → ℝ} (hmin : ∀ j, s ≤ rate j) (p : Fin (d + 1)) (hp : rate p = s)
    (q : Fin d → ℕ) :
    (∑' n : ℕ, workTerm rate L (p.insertNth n q)) ≤
      (2 * (2 : ℝ) ^ (L / (1 + s))) *
        ∏ j, coordinateFactor s (rate (p.succAbove j)) (L / (1 + s)) (q j) := by
  let r := fun j : Fin d => rate (p.succAbove j)
  let w := 1 + s
  let V := weightedLevel (smoothnessWeight r) q
  let t := pivotCutoff s r L q
  let X := L / w
  have wpos : 0 < w := by dsimp [w]; linarith
  have t_def : t = (L - V) / w := rfl
  have hr (i : Fin (d + 1)) : 0 < rate i := hs.trans_le (hmin i)
  rw [included_row_eq hs hr p hp]
  change (2 : ℝ) ^ totalLevel q * (∑' n : ℕ, if (n : ℝ) ≤ t then (2 : ℝ) ^ n else 0) ≤
    (2 * (2 : ℝ) ^ X) * ∏ j, coordinateFactor s (r j) X (q j)
  by_cases hV : V ≤ L
  · have ht : 0 ≤ t := by rw [t_def]; exact div_nonneg (sub_nonneg.mpr hV) wpos.le
    have cut (n : ℕ) : (n : ℝ) ≤ t ↔ n ∈ range (⌊t⌋₊ + 1) := by
      rw [mem_range, Nat.lt_succ_iff]
      exact (Nat.le_floor_iff ht).symm
    have finite_eq : (∑' n : ℕ, if (n : ℝ) ≤ t then (2 : ℝ) ^ n else 0) =
        ∑ n ∈ range (⌊t⌋₊ + 1), (2 : ℝ) ^ n := by
      rw [tsum_eq_sum (s := range (⌊t⌋₊ + 1)) (fun n hn => if_neg (fun h => hn ((cut n).mp h)))]
      exact sum_congr rfl (fun n hn => if_pos ((cut n).mpr hn))
    rw [finite_eq]
    have factor_eq (j : Fin d) : coordinateFactor s (r j) X (q j) = decay (rateGap s (r j)) (q j) := by
      by_cases hj : r j = s
      · have single := Finset.single_le_sum
          (s := univ) (f := fun i => smoothnessWeight r i * (q i : ℝ))
          (fun i _ => mul_nonneg (weight_pos (fun k => hr (p.succAbove k)) i).le (Nat.cast_nonneg _))
          (mem_univ j)
        have mul_le : w * (q j : ℝ) ≤ L := by
          change smoothnessWeight r j * (q j : ℝ) ≤ V at single
          unfold smoothnessWeight at single
          rw [hj] at single
          dsimp [w]
          linarith
        have q_le : (q j : ℝ) ≤ X := (le_div_iff₀ wpos).mpr (by rwa [mul_comm])
        rw [coordinateFactor, if_pos hj, slowGuard_eq_one q_le, decay, rateGap, hj, sub_self,
          zero_div, neg_zero, zero_mul, Real.rpow_zero]
      · exact if_neg hj
    calc
      _ ≤ (2 : ℝ) ^ totalLevel q * (2 * (2 : ℝ) ^ t) :=
        mul_le_mul_of_nonneg_left (row_cost_le ht) (by positivity)
      _ = _ := by
        simp_rw [factor_eq, decay, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [← Real.rpow_natCast]
        calc
          _ = 2 * (2 : ℝ) ^ ((totalLevel q : ℝ) + t) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            ring
          _ = 2 * (2 : ℝ) ^ (X + ∑ j, -rateGap s (r j) * (q j : ℝ)) := by
            congr 2
            have gap (j : Fin d) :
                -rateGap s (r j) * (q j : ℝ) =
                  (q j : ℝ) - smoothnessWeight r j * (q j : ℝ) / w := by
              dsimp [rateGap, w, smoothnessWeight]
              field_simp
              ring
            simp_rw [gap, Finset.sum_sub_distrib, ← Finset.sum_div]
            simp only [totalLevel, Nat.cast_sum, t_def, X, V, weightedLevel, sub_div]
            ring
          _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring
  · have ht : t < 0 := by rw [t_def]; exact div_neg_of_neg_of_pos (sub_neg.mpr (lt_of_not_ge hV)) wpos
    have excluded (n : ℕ) : ¬ (n : ℝ) ≤ t := fun h => (not_le_of_gt ht) ((Nat.cast_nonneg n).trans h)
    simp_rw [if_neg (excluded _), tsum_zero, mul_zero]
    exact mul_nonneg (by positivity) (prod_nonneg (fun j _ => factor_nonneg s (r j) X (q j)))

/-- Math Workspace anchor: h-74bd17f402fcc0dd
The excluded row decays with the same gap in fast coordinates, including the case V > L. -/
theorem error_row_le {d : ℕ} {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L)
    {rate : Fin (d + 1) → ℝ} (hmin : ∀ j, s ≤ rate j) (p : Fin (d + 1)) (hp : rate p = s)
    (q : Fin d → ℕ) :
    (∑' n : ℕ, weightedTail rate L (p.insertNth n q)) ≤
      (geometricConstant s * (2 : ℝ) ^ (-(s / (1 + s)) * L)) *
        ∏ j, coordinateFactor s (rate (p.succAbove j)) (L / (1 + s)) (q j) := by
  let r := fun j : Fin d => rate (p.succAbove j)
  let w := 1 + s
  let V := weightedLevel (smoothnessWeight r) q
  let t := pivotCutoff s r L q
  let X := L / w
  let slow := univ.filter (fun j => r j = s)
  let excess := ∑ j ∈ slow, max ((q j : ℝ) - X) 0
  have wpos : 0 < w := by dsimp [w]; linarith
  have X₀ : 0 ≤ X := div_nonneg hL wpos.le
  have sr (j : Fin d) : 0 < r j := hs.trans_le (hmin (p.succAbove j))
  have t_def : t = (L - V) / w := rfl
  have budget : w * (∑ j ∈ slow, (q j : ℝ)) ≤ V := by
    rw [mul_sum]
    calc
      _ = ∑ j ∈ slow, smoothnessWeight r j * (q j : ℝ) := by
        apply sum_congr rfl
        intro j hj
        have eq := (mem_filter.mp hj).2
        unfold smoothnessWeight w
        rw [eq, add_comm]
      _ ≤ V := sum_le_sum_of_subset_of_nonneg (filter_subset _ univ)
        (fun i _ _ => mul_nonneg (weight_pos sr i).le (Nat.cast_nonneg _))
  have excess_le : excess ≤ max (-t) 0 := by
    apply (sum_excess_le slow (fun j => (q j : ℝ)) X₀ (fun _ => Nat.cast_nonneg _)).trans
    apply max_le_max_right
    have q_le : (∑ j ∈ slow, (q j : ℝ)) ≤ V / w := (le_div_iff₀ wpos).mpr (by rwa [mul_comm])
    rw [t_def, ← neg_div, neg_sub, sub_div]
    exact sub_le_sub_right q_le _
  have exponent (j : Fin d) :
      coordinateFactor s (r j) X (q j) = (2 : ℝ) ^
        (-rateGap s (r j) * (q j : ℝ) + if r j = s then -s * max ((q j : ℝ) - X) 0 else 0) := by
    unfold coordinateFactor
    by_cases hj : r j = s
    · rw [if_pos hj, if_pos hj, rateGap, hj, sub_self, zero_div, neg_zero, zero_mul, zero_add]
      rfl
    · rw [if_neg hj, if_neg hj, add_zero]
      rfl
  have exponent_sum : (∑ j, -rateGap s (r j) * (q j : ℝ)) =
      -weightedLevel r q + (s / w) * V := by
    have step (j : Fin d) :
        -rateGap s (r j) * (q j : ℝ) =
          -(r j * (q j : ℝ)) + (s / w) * (smoothnessWeight r j * (q j : ℝ)) := by
      dsimp [rateGap, smoothnessWeight, w]
      field_simp
      ring
    simp_rw [step, sum_add_distrib, sum_neg_distrib, ← mul_sum]
    rfl
  have t_id : max t 0 = t + max (-t) 0 := by
    rcases le_total 0 t with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), add_neg_cancel]
  have exponent_le : -weightedLevel r q + (-s * max t 0) ≤
      -(s / w) * L + ∑ j, (-rateGap s (r j) * (q j : ℝ) +
        if r j = s then -s * max ((q j : ℝ) - X) 0 else 0) := by
    rw [sum_add_distrib, exponent_sum, ← sum_filter, ← mul_sum, t_id]
    change -weightedLevel r q + (-s * (t + max (-t) 0)) ≤
      -(s / w) * L + (-weightedLevel r q + (s / w) * V + -s * excess)
    have id : -s * t = -(s / w) * L + (s / w) * V := by rw [t_def]; ring
    have below := mul_le_mul_of_nonpos_left excess_le (neg_nonpos.mpr hs.le)
    linarith
  rw [excluded_row_eq hs p hp]
  change rateEnvelope r q * (∑' n : ℕ, if t < (n : ℝ) then decay s n else 0) ≤
    (geometricConstant s * (2 : ℝ) ^ (-(s / w) * L)) *
      ∏ j, coordinateFactor s (r j) X (q j)
  calc
    _ ≤ rateEnvelope r q * (geometricConstant s * (2 : ℝ) ^ (-s * max t 0)) :=
      mul_le_mul_of_nonneg_left (row_tail_le hs t) (by unfold rateEnvelope; positivity)
    _ = geometricConstant s * (2 : ℝ) ^ (-weightedLevel r q + (-s * max t 0)) := by
      rw [rateEnvelope, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ geometricConstant s * (2 : ℝ) ^ (-(s / w) * L + ∑ j, (-rateGap s (r j) * (q j : ℝ) +
        if r j = s then -s * max ((q j : ℝ) - X) 0 else 0)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) exponent_le)
        (geometricConstant_pos hs).le
    _ = _ := by
      simp_rw [exponent, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_assoc]

end
end MathLibrary.NumericalAnalysis.Quadrature.SparseGrid
