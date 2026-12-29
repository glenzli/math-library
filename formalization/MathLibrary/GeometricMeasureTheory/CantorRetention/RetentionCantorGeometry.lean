import MathLibrary.Analysis.WhitneyCantorStaircase
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Closed intervals for the two-end retention construction
-/

namespace MathLibrary.GeometricMeasureTheory

open Set MathLibrary.Analysis.Whitney

local notation "prefix" => cantorPrefixValue

theorem retention_prefix_cons {a : ℝ} (ha : 0 < a) (d : Bool) (w : List Bool) (x : ℝ) :
    prefix a⁻¹ (d :: w) x = cond d (1 - a) 0 + a * prefix a⁻¹ w x := by
  rw [cantorPrefixValue, div_eq_mul_inv, inv_inv, add_mul, mul_comm (prefix a⁻¹ w x)]
  cases d
  · simp only [Bool.cond_false, zero_mul]
  · simp only [Bool.cond_true, sub_mul, inv_mul_cancel₀ ha.ne', one_mul]

theorem retention_prefix_affine {a : ℝ} (ha : 0 < a) (w : List Bool) (x : ℝ) :
    prefix a⁻¹ w x = prefix a⁻¹ w 0 + a ^ w.length * x := by
  induction w with
  | nil => simp [cantorPrefixValue]
  | cons d w ih =>
    rw [retention_prefix_cons ha, retention_prefix_cons ha d w 0, ih, List.length_cons, pow_succ]
    ring

private theorem retention_prefix_append (a : ℝ) (w v : List Bool) (x : ℝ) :
    prefix a⁻¹ (w ++ v) x = prefix a⁻¹ w (prefix a⁻¹ v x) := by
  induction w with
  | nil => rfl
  | cons d w ih => simp only [List.cons_append, cantorPrefixValue, ih]

/-- A word specifies the closed interval obtained by retaining the indicated
end at each step, starting from the unit interval.

Math Workspace anchor: h-290982d5499652ae
-/
noncomputable def retentionCantorInterval (a : ℝ) (w : List Bool) : Set ℝ :=
  Icc (prefix a⁻¹ w 0) (prefix a⁻¹ w 1)

@[simp] theorem retentionCantorInterval_nil (a : ℝ) :
    retentionCantorInterval a [] = Icc 0 1 := rfl

/-- The exact left endpoint is the finite weighted sum from the solution.

Math Workspace anchor: h-290982d5499652ae
-/
theorem retention_prefix_left_endpoint {a : ℝ} (ha : 0 < a) (w : List Bool) :
    prefix a⁻¹ w 0 = ∑ i : Fin w.length, cond (w.get i) (1 - a) 0 * a ^ i.val := by
  induction w with
  | nil => simp [cantorPrefixValue]
  | cons d w ih =>
    rw [retention_prefix_cons ha, ih]
    let term (j : Fin (w.length + 1)) := cond ((d :: w).get j) (1 - a) 0 * a ^ j.val
    change _ = ∑ j, term j
    rw [Fin.sum_univ_succ term]
    simp only [term, List.get_eq_getElem, List.getElem_cons_zero, Fin.val_zero, pow_zero,
      mul_one, List.getElem_cons_succ, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem retentionCantorInterval_eq_Icc {a : ℝ} (ha : 0 < a) (w : List Bool) :
    retentionCantorInterval a w = Icc (prefix a⁻¹ w 0) (prefix a⁻¹ w 0 + a ^ w.length) := by
  unfold retentionCantorInterval
  rw [retention_prefix_affine ha w 1, mul_one]

theorem retentionCantorInterval_nonempty {a : ℝ} (ha : 0 < a) (w : List Bool) :
    (retentionCantorInterval a w).Nonempty := by
  rw [retentionCantorInterval_eq_Icc ha]
  exact nonempty_Icc.mpr (le_add_of_nonneg_right (pow_nonneg ha.le _))

theorem ediam_retentionCantorInterval {a : ℝ} (ha : 0 < a) (w : List Bool) :
    Metric.ediam (retentionCantorInterval a w) = ENNReal.ofReal (a ^ w.length) := by
  rw [retentionCantorInterval_eq_Icc ha, Real.ediam_Icc, add_sub_cancel_left]

/-- Appending either digit retains a closed end interval of exactly the
prescribed fraction of the parent length.

Math Workspace anchor: h-290982d5499652ae
-/
theorem retentionCantorInterval_children {a : ℝ} (ha : 0 < a) (w : List Bool) :
    let l := prefix a⁻¹ w 0
    let r := a ^ w.length
    retentionCantorInterval a (w ++ [false]) = Icc l (l + a * r) ∧
      retentionCantorInterval a (w ++ [true]) = Icc (l + (1 - a) * r) (l + r) := by
  have hfalse (x : ℝ) : prefix a⁻¹ [false] x = a * x := by
    rw [retention_prefix_cons ha]
    simp [cantorPrefixValue]
  have htrue (x : ℝ) : prefix a⁻¹ [true] x = 1 - a + a * x := by
    rw [retention_prefix_cons ha]
    rfl
  constructor
  · unfold retentionCantorInterval
    simp only [retention_prefix_append, hfalse, mul_zero, mul_one]
    rw [retention_prefix_affine ha w a, mul_comm (a ^ w.length) a]
  · unfold retentionCantorInterval
    simp only [retention_prefix_append, htrue, mul_zero, mul_one, add_zero, sub_add_cancel]
    rw [retention_prefix_affine ha w (1 - a), retention_prefix_affine ha w 1,
      mul_comm (a ^ w.length) (1 - a), mul_one]

theorem retentionCantorInterval_cons_mem {a : ℝ} (ha : 0 < a) (d : Bool) (w : List Bool)
    (x : ℝ) : x ∈ retentionCantorInterval a (d :: w) ↔
      (x - cond d (1 - a) 0) / a ∈ retentionCantorInterval a w := by
  simp only [retentionCantorInterval, mem_Icc, retention_prefix_cons ha, le_div_iff₀ ha,
    div_le_iff₀ ha]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem retentionCantorInterval_cons_image {a : ℝ} (ha : 0 < a) (d : Bool) (w : List Bool)
    {x : ℝ} (hx : x ∈ retentionCantorInterval a w) :
    cond d (1 - a) 0 + a * x ∈ retentionCantorInterval a (d :: w) := by
  rw [retentionCantorInterval_cons_mem ha, add_comm, add_sub_cancel_right, mul_div_cancel_left₀ _ ha.ne']
  exact hx

theorem retentionCantorInterval_subset_unit {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (w : List Bool) : retentionCantorInterval a w ⊆ Icc 0 1 := by
  induction w with
  | nil => rw [retentionCantorInterval_nil]
  | cons d w ih =>
    intro x hx
    have h := ih ((retentionCantorInterval_cons_mem ha d w x).mp hx)
    have hlo := (le_div_iff₀ ha).mp h.1
    have hhi := (div_le_iff₀ ha).mp h.2
    cases d <;> simp only [Bool.cond_false, Bool.cond_true, sub_zero, zero_mul, one_mul] at hlo hhi
    all_goals exact ⟨by linarith, by linarith⟩

/-- The closed stage at depth n consists of the retained intervals of length n words. -/
def retentionCantorLevel (a : ℝ) (n : ℕ) : Set ℝ :=
  {x | ∃ w : List Bool, w.length = n ∧ x ∈ retentionCantorInterval a w}

/-- The retained set is the actual intersection of every stage.

Math Workspace anchor: h-290982d5499652ae
-/
def retentionCantorSet (a : ℝ) : Set ℝ :=
  ⋂ n : ℕ, retentionCantorLevel a n

theorem retentionCantorLevel_eq_iUnion (a : ℝ) (n : ℕ) :
    retentionCantorLevel a n = ⋃ w : Fin n → Bool, retentionCantorInterval a (List.ofFn w) := by
  ext x
  simp only [retentionCantorLevel, mem_setOf_eq, mem_iUnion]
  constructor
  · rintro ⟨w, rfl, hx⟩
    exact ⟨w.get, by simpa only [List.ofFn_get]⟩
  · rintro ⟨w, hx⟩
    exact ⟨List.ofFn w, List.length_ofFn, hx⟩

theorem isClosed_retentionCantorSet (a : ℝ) : IsClosed (retentionCantorSet a) := by
  apply isClosed_iInter
  intro n
  rw [retentionCantorLevel_eq_iUnion]
  exact isClosed_iUnion_of_finite (fun _ => isClosed_Icc)

theorem retentionCantorSet_subset_level (a : ℝ) (n : ℕ) :
    retentionCantorSet a ⊆ retentionCantorLevel a n :=
  iInter_subset _ n

/-- The minimum same-level separation is bounded below by the gap
created when a parent at the preceding depth was split.

Math Workspace anchor: h-290982d5499652ae
-/
theorem retentionCantorInterval_separation {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 2)
    {p q : List Bool} {x y : ℝ} (hlen : p.length = q.length) (hpq : p ≠ q)
    (hx : x ∈ retentionCantorInterval a p) (hy : y ∈ retentionCantorInterval a q) :
    (1 - 2 * a) * a ^ (p.length - 1) ≤ dist x y := by
  induction p generalizing q x y with
  | nil =>
    have hq := List.length_eq_zero_iff.mp hlen.symm
    exact (hpq hq.symm).elim
  | cons d p ih =>
    rcases q with _ | ⟨e, q⟩
    · simp at hlen
    have hlen' := Nat.succ.inj hlen
    have hx' := (retentionCantorInterval_cons_mem ha d p x).mp hx
    have hy' := (retentionCantorInterval_cons_mem ha e q y).mp hy
    simp only [List.length_cons, Nat.add_sub_cancel]
    by_cases hde : d = e
    · subst e
      have hpq' : p ≠ q := fun h => hpq (congrArg (List.cons d) h)
      have hpos : 0 < p.length := by
        by_contra! h
        have hp := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
        have hq := List.length_eq_zero_iff.mp (hlen'.symm.trans (Nat.eq_zero_of_le_zero h))
        exact hpq' (hp.trans hq.symm)
      have htail := ih hlen' hpq' hx' hy'
      have hd :
          dist ((x - cond d (1 - a) 0) / a) ((y - cond d (1 - a) 0) / a) = dist x y / a := by
        rw [Real.dist_eq, Real.dist_eq, ← sub_div,
          show x - cond d (1 - a) 0 - (y - cond d (1 - a) 0) = x - y by ring,
          abs_div, abs_of_pos ha]
      rw [hd, le_div_iff₀ ha, mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt hpos)] at htail
      exact htail
    · have hle : a ≤ 1 := by linarith
      have hu := retentionCantorInterval_subset_unit ha hle p hx'
      have hv := retentionCantorInterval_subset_unit ha hle q hy'
      have hxlo := (le_div_iff₀ ha).mp hu.1
      have hxhi := (div_le_iff₀ ha).mp hu.2
      have hylo := (le_div_iff₀ ha).mp hv.1
      have hyhi := (div_le_iff₀ ha).mp hv.2
      have hgap : 1 - 2 * a ≤ dist x y := by
        rw [Real.dist_eq]
        cases d <;> cases e
        · exact (hde rfl).elim
        · simp only [Bool.cond_false, Bool.cond_true, sub_zero, one_mul, zero_mul] at hxhi hylo
          exact (show 1 - 2 * a ≤ -(x - y) by linarith).trans (neg_le_abs _)
        · simp only [Bool.cond_false, Bool.cond_true, sub_zero, one_mul, zero_mul] at hxlo hyhi
          exact (show 1 - 2 * a ≤ x - y by linarith).trans (le_abs_self _)
        · exact (hde rfl).elim
      exact (mul_le_of_le_one_right (by linarith) (pow_le_one₀ ha.le hle)).trans hgap

end MathLibrary.GeometricMeasureTheory
