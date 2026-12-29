import MathLibrary.Analysis.WhitneyCantorStaircase
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace MathLibrary.GeometricMeasureTheory

open Set MathLibrary.Analysis.Whitney

private theorem cantor_retained_interval_subset_unit (p : List Bool) :
    cantorRetainedInterval p ⊆ Icc 0 1 := by
  intro x hx
  apply preCantorSet_subset_unitInterval (n := p.length)
  rw [preCantorSet_eq_word_intervals]
  exact ⟨p, rfl, hx⟩

private theorem cantor_interval_cons_mem (d : Bool) (p : List Bool) (x : ℝ) :
    x ∈ cantorRetainedInterval (d :: p) ↔
      3 * x - (cond d (2 : ℝ) 0) ∈ cantorRetainedInterval p := by
  simp only [cantorRetainedInterval, mem_Icc, cantorPrefixValue, show (3 : ℝ) - 1 = 2 by norm_num,
    div_le_iff₀ (by norm_num : (0 : ℝ) < 3), le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A point encoded by ternary digits zero and two belongs to exactly the
retained interval specified by its initial word. -/
theorem cantor_ofDigits_mem_retained_interval_iff (s : ℕ → Bool) (p : List Bool) :
    Real.ofDigits (fun j => cond (s j) (2 : Fin 3) 0) ∈ cantorRetainedInterval p ↔
      ∀ i : Fin p.length, s i = p.get i := by
  induction p generalizing s with
  | nil =>
    constructor
    · intro _ i
      exact i.elim0
    · intro _
      change _ ∈ Icc (0 : ℝ) 1
      exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
  | cons d p ih =>
    let x := Real.ofDigits (fun j => cond (s (j + 1)) (2 : Fin 3) 0)
    have hx : x ∈ Icc 0 1 := ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
    have hCast : (((cond (s 0) (2 : Fin 3) 0 : Fin 3) : ℕ) : ℝ) = cond (s 0) 2 0 := by
      cases hs : s 0 <;> norm_num [hs]
    have hHead : Real.ofDigits (fun j => cond (s j) (2 : Fin 3) 0) =
        ((cond (s 0) (2 : ℝ) 0) + x) / 3 := by
      calc
        _ = (cond (s 0) (2 : ℝ) 0) * 3⁻¹ + 3⁻¹ * x := by
          simpa [Real.ofDigitsTerm, x, hCast] using
            Real.ofDigits_eq_sum_add_ofDigits (fun j => cond (s j) (2 : Fin 3) 0) 1
        _ = _ := by ring
    rw [cantor_interval_cons_mem, hHead, show (3 : ℝ) *
        ((cond (s 0) 2 0 + x) / 3) - cond d 2 0 = cond (s 0) 2 0 + x - cond d 2 0 by ring]
    have hPrefix : (cond (s 0) (2 : ℝ) 0) + x - cond d 2 0 ∈ cantorRetainedInterval p ↔
        s 0 = d ∧ x ∈ cantorRetainedInterval p := by
      by_cases hd : s 0 = d
      · simp [hd]
      · refine iff_of_false (fun hm => ?_) (fun h => hd h.1)
        have hUnit := cantor_retained_interval_subset_unit p hm
        have hl := hUnit.1
        have hr := hUnit.2
        cases hs : s 0 <;> cases d <;> simp_all <;> linarith [hx.1, hx.2]
    rw [hPrefix, show x ∈ cantorRetainedInterval p ↔
      ∀ i : Fin p.length, s (i + 1) = p.get i from ih (fun j => s (j + 1))]
    simp [List.get_eq_getElem, Fin.forall_fin_succ]

/-- The standard prefix map equals the finite ternary digit sum plus the
rescaled tail. For a word of length zero the finite sum is empty.

Math Workspace anchor: h-4326db665ca39e03
-/
theorem cantor_prefix_three_eq_digit_sum (p : List Bool) (x : ℝ) :
    cantorPrefixValue 3 p x =
      (∑ j : Fin p.length, (cond (p.get j) (2 : ℝ) 0) / (3 : ℝ)^(j.val + 1)) +
        (3⁻¹ : ℝ)^p.length * x := by
  induction p with
  | nil => simp [cantorPrefixValue]
  | cons d p ih =>
    simp only [cantorPrefixValue, show (3 : ℝ) - 1 = 2 by norm_num, List.length_cons]
    rw [ih]
    let term (j : Fin (p.length + 1)) := (cond ((d :: p).get j) (2 : ℝ) 0) / (3 : ℝ)^(j.val + 1)
    change _ = (∑ j, term j) + _
    rw [Fin.sum_univ_succ term]
    simp only [term, List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ,
      Fin.val_zero, zero_add, pow_one, Fin.val_succ]
    have hsum :
        (∑ j : Fin p.length, (cond (p.get j) (2 : ℝ) 0) / (3 : ℝ)^(j.val + 1)) / 3 =
          ∑ j : Fin p.length, (cond (p.get j) (2 : ℝ) 0) / (3 : ℝ)^(j.val + 1 + 1) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      simp only [pow_succ, div_div]
    simp only [List.get_eq_getElem] at hsum
    rw [← hsum, pow_succ ((3 : ℝ)⁻¹) p.length]
    ring

/-- The closed interval already representing the word in the library has the
left endpoint and length specified by the textbook digit formula.

Math Workspace anchor: h-4326db665ca39e03
-/
theorem cantor_retained_interval_eq_Icc_digit_sum (p : List Bool) :
    let a := ∑ j : Fin p.length, (cond (p.get j) (2 : ℝ) 0) / (3 : ℝ)^(j.val + 1)
    cantorRetainedInterval p = Icc a (a + (3⁻¹ : ℝ)^p.length) := by
  dsimp only [cantorRetainedInterval]
  rw [cantor_prefix_three_eq_digit_sum p 0, cantor_prefix_three_eq_digit_sum p 1]
  simp only [mul_zero, mul_one, add_zero]

/-- Distinct retained intervals at the same level are separated by at least
the length of each interval. This includes points at the interval endpoints.

Math Workspace anchor: h-dcece83f6e808178
-/
theorem cantor_retained_interval_separation {p q : List Bool} {x y : ℝ}
    (hlen : p.length = q.length) (hpq : p ≠ q)
    (hx : x ∈ cantorRetainedInterval p) (hy : y ∈ cantorRetainedInterval q) :
    (3⁻¹ : ℝ)^p.length ≤ dist x y := by
  induction p generalizing q x y with
  | nil =>
    have hq : q = [] := List.length_eq_zero_iff.mp hlen.symm
    exact (hpq hq.symm).elim
  | cons d p ih =>
    rcases q with _ | ⟨e, q⟩
    · simp at hlen
    have hlen' : p.length = q.length := Nat.succ.inj hlen
    have hx' := (cantor_interval_cons_mem d p x).mp hx
    have hy' := (cantor_interval_cons_mem e q y).mp hy
    rw [List.length_cons, pow_succ]
    by_cases hde : d = e
    · subst e
      have hpq' : p ≠ q := fun h => hpq (congrArg (List.cons d) h)
      have htail := ih hlen' hpq' hx' hy'
      have hd :
          dist (3 * x - cond d (2 : ℝ) 0) (3 * y - cond d 2 0) = 3 * dist x y := by
        rw [Real.dist_eq, Real.dist_eq, show (3 * x - cond d (2 : ℝ) 0) -
          (3 * y - cond d 2 0) = 3 * (x - y) by ring, abs_mul, abs_of_nonneg (by norm_num)]
      rw [hd] at htail
      calc
        _ ≤ (3 * dist x y) * (3⁻¹ : ℝ) :=
          mul_le_mul_of_nonneg_right htail (by norm_num)
        _ = _ := by ring
    · have hu := cantor_retained_interval_subset_unit p hx'
      have hv := cantor_retained_interval_subset_unit q hy'
      have hnear : (3⁻¹ : ℝ) ≤ dist x y := by
        rw [Real.dist_eq]
        have hxl := hu.1
        have hxr := hu.2
        have hyl := hv.1
        have hyr := hv.2
        cases d <;> cases e
        · exact (hde rfl).elim
        · simp only [Bool.cond_false, Bool.cond_true, sub_zero] at hxr hyl
          exact (show (3⁻¹ : ℝ) ≤ -(x - y) by linarith).trans (neg_le_abs _)
        · simp only [Bool.cond_false, Bool.cond_true, sub_zero] at hxl hyr
          exact (show (3⁻¹ : ℝ) ≤ x - y by linarith).trans (le_abs_self _)
        · exact (hde rfl).elim
      calc
        _ ≤ 1 * (3⁻¹ : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
        _ ≤ _ := by simpa only [one_mul] using hnear

private theorem cantor_one_mem : (1 : ℝ) ∈ cantorSet := by
  rw [cantorSet, mem_iInter]
  intro n
  induction n with
  | zero => exact ⟨by norm_num, le_rfl⟩
  | succ n ih =>
    rw [preCantorSet_succ]
    exact Or.inr ⟨1, ih, by norm_num⟩

/-- The endpoints of any retained interval both belong to the corresponding
cylinder in the standard Cantor set.

Math Workspace anchor: h-dcece83f6e808178
-/
theorem cantor_cylinder_endpoints_mem (p : List Bool) :
    cantorPrefixValue 3 p 0 ∈ cantorSet ∩ cantorRetainedInterval p ∧
      cantorPrefixValue 3 p 1 ∈ cantorSet ∩ cantorRetainedInterval p := by
  rw [show cantorSet ∩ cantorRetainedInterval p = cantorPrefixValue 3 p '' cantorSet by
    rw [cantor_prefix_image, inter_comm]]
  exact ⟨mem_image_of_mem _ zero_mem_cantorSet, mem_image_of_mem _ cantor_one_mem⟩

/-- The actual extended diameter of the points retained forever in a word
interval is its exact length.

Math Workspace anchor: h-dcece83f6e808178
-/
theorem ediam_cantor_cylinder (p : List Bool) :
    Metric.ediam (cantorSet ∩ cantorRetainedInterval p) =
      ENNReal.ofReal ((3⁻¹ : ℝ)^p.length) := by
  have hwidth : cantorPrefixValue 3 p 1 - cantorPrefixValue 3 p 0 = (3⁻¹ : ℝ)^p.length := by
    rw [cantor_prefix_three_eq_digit_sum p 1, cantor_prefix_three_eq_digit_sum p 0]
    ring
  apply le_antisymm
  · have hsub : cantorSet ∩ cantorRetainedInterval p ⊆ cantorRetainedInterval p :=
      inter_subset_right
    simpa only [cantorRetainedInterval, Real.ediam_Icc, hwidth] using Metric.ediam_mono hsub
  · obtain ⟨hleft, hright⟩ := cantor_cylinder_endpoints_mem p
    have h := Metric.edist_le_ediam_of_mem hright hleft
    rwa [edist_dist, Real.dist_eq, hwidth, abs_of_nonneg (by positivity)] at h

/-- The finite real diameter agrees with the cylinder length convention.

Math Workspace anchor: h-dcece83f6e808178
-/
theorem diam_cantor_cylinder (p : List Bool) :
    Metric.diam (cantorSet ∩ cantorRetainedInterval p) = (3⁻¹ : ℝ)^p.length := by
  rw [Metric.diam, ediam_cantor_cylinder, ENNReal.toReal_ofReal (by positivity)]

private theorem cantor_prefix_three_append (p q : List Bool) (x : ℝ) :
    cantorPrefixValue 3 (p ++ q) x = cantorPrefixValue 3 p (cantorPrefixValue 3 q x) := by
  induction p with
  | nil => rfl
  | cons d p ih => simp only [List.cons_append, cantorPrefixValue, ih]

/-- Appending a bit retains exactly the left or right closed third of the
word interval, with its stated endpoint and next-level length.

Math Workspace anchor: h-dcece83f6e808178
-/
theorem cantor_retained_interval_child (p : List Bool) (d : Bool) :
    let l := (3⁻¹ : ℝ)^(p.length + 1)
    let a := cantorPrefixValue 3 p 0 + cond d (2 * l) 0
    cantorRetainedInterval (p ++ [d]) = Icc a (a + l) := by
  let l := (3⁻¹ : ℝ)^(p.length + 1)
  let a := cantorPrefixValue 3 p 0 + cond d (2 * l) 0
  have hAffine (x : ℝ) : cantorPrefixValue 3 p x =
      cantorPrefixValue 3 p 0 + (3⁻¹ : ℝ)^p.length * x := by
    rw [cantor_prefix_three_eq_digit_sum p x, cantor_prefix_three_eq_digit_sum p 0]
    ring
  have hleft : cantorPrefixValue 3 (p ++ [d]) 0 = a := by
    rw [cantor_prefix_three_append, hAffine]
    cases d <;> simp [cantorPrefixValue, a, l, pow_succ]
    all_goals ring
  have hright : cantorPrefixValue 3 (p ++ [d]) 1 = a + l := by
    rw [cantor_prefix_three_append, hAffine]
    cases d <;> simp [cantorPrefixValue, a, l, pow_succ]
    all_goals ring
  exact congrArg₂ Icc hleft hright

end MathLibrary.GeometricMeasureTheory
