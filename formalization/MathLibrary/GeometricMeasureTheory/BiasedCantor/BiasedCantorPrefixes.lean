import Mathlib.Analysis.Real.OfDigits
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace MathLibrary.GeometricMeasureTheory

open MeasureTheory Set
open scoped ENNReal

/-- The left bit has relative weight p and the right bit has relative weight 1-p. -/
noncomputable def cantorBiasedWeight (p : ℝ) (d : Bool) : ℝ := cond d (1 - p) p

private noncomputable def cantorBiasedOffset (p : ℝ) (d : Bool) : ℝ := cond d p 0

/-- The relative length of a finite word's parameter cell. -/
noncomputable def cantorBiasedWordWeight (p : ℝ) : List Bool → ℝ
  | [] => 1
  | d :: w => cantorBiasedWeight p d * cantorBiasedWordWeight p w

private noncomputable def cantorBiasedLower (p : ℝ) : List Bool → ℝ
  | [] => 0
  | d :: w => cantorBiasedWeight p d * cantorBiasedLower p w + cantorBiasedOffset p d

/-- The half-open real parameter cell of a finite bit word. -/
noncomputable def cantorBiasedParameterInterval (p : ℝ) (w : List Bool) : Set ℝ :=
  Ico (cantorBiasedLower p w) (cantorBiasedLower p w + cantorBiasedWordWeight p w)

theorem cantorBiasedWeight_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (d : Bool) :
    0 < cantorBiasedWeight p d := by
  cases d
  · exact hp.1
  · exact sub_pos.2 hp.2

theorem cantorBiasedWordWeight_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (w : List Bool) :
    0 < cantorBiasedWordWeight p w := by
  induction w with
  | nil => exact zero_lt_one
  | cons d w ih => exact mul_pos (cantorBiasedWeight_pos hp d) ih

theorem cantorBiasedWordWeight_append (p : ℝ) (w v : List Bool) :
    cantorBiasedWordWeight p (w ++ v) =
      cantorBiasedWordWeight p w * cantorBiasedWordWeight p v := by
  induction w with
  | nil => simp [cantorBiasedWordWeight]
  | cons d w ih => simp [cantorBiasedWordWeight, ih, mul_assoc]

private theorem cantorBiasedLower_append (p : ℝ) (w v : List Bool) :
    cantorBiasedLower p (w ++ v) =
      cantorBiasedLower p w + cantorBiasedWordWeight p w * cantorBiasedLower p v := by
  induction w with
  | nil => simp [cantorBiasedLower, cantorBiasedWordWeight]
  | cons d w ih =>
    simp only [List.cons_append, cantorBiasedLower, cantorBiasedWordWeight, ih]
    ring

private theorem count_false_add_count_true (w : List Bool) :
    w.count false + w.count true = w.length := by
  induction w with
  | nil => simp
  | cons d w ih =>
    cases d <;> simp <;> omega

/-- A word with the specified number of zeros gets the product of the two child weights.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem cantorBiasedWordWeight_eq_counts (p : ℝ) (w : List Bool) :
    cantorBiasedWordWeight p w = p ^ w.count false * (1 - p) ^ (w.length - w.count false) := by
  have hProduct : cantorBiasedWordWeight p w = p ^ w.count false * (1 - p) ^ w.count true := by
    induction w with
    | nil => simp [cantorBiasedWordWeight]
    | cons d w ih =>
      cases d <;> simp [cantorBiasedWordWeight, cantorBiasedWeight, ih, pow_succ] <;> ring
  have hLength := count_false_add_count_true w
  rw [hProduct, show w.length - w.count false = w.count true by omega]

/-- The children split the parent parameter cell at its left endpoint plus p times its length.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem cantorBiasedParameterInterval_children (p : ℝ) (w : List Bool) :
    let a := cantorBiasedLower p w
    let len := cantorBiasedWordWeight p w
    cantorBiasedParameterInterval p (w ++ [false]) = Ico a (a + p * len) ∧
    cantorBiasedParameterInterval p (w ++ [true]) = Ico (a + p * len) (a + len) := by
  dsimp only [cantorBiasedParameterInterval]
  rw [cantorBiasedLower_append, cantorBiasedWordWeight_append, cantorBiasedLower_append,
    cantorBiasedWordWeight_append]
  simp only [cantorBiasedLower, cantorBiasedWordWeight, cantorBiasedWeight, cantorBiasedOffset,
    Bool.cond_false, Bool.cond_true, mul_zero, mul_one, zero_add, add_zero]
  constructor
  · congr 1; ring
  · congr 1 <;> ring

/-- Normalize inside the selected child so further bits can use the same cut. -/
noncomputable def cantorBiasedStep (p u : ℝ) : ℝ :=
  if u < p then u / p else (u - p) / (1 - p)

/-- The bits of the actual half-open recursive partition. Indices start at zero. -/
noncomputable def cantorBiasedBits (p u : ℝ) (i : ℕ) : Bool :=
  decide (p ≤ (cantorBiasedStep p)^[i] u)

private theorem cantorBiasedBits_zero (p u : ℝ) :
    cantorBiasedBits p u 0 = decide (p ≤ u) := rfl

private theorem cantorBiasedBits_succ (p u : ℝ) (i : ℕ) :
    cantorBiasedBits p u (i+1) = cantorBiasedBits p (cantorBiasedStep p u) i := by
  have hi := Function.iterate_succ_apply (f := cantorBiasedStep p) i u
  by_cases h : p ≤ (cantorBiasedStep p)^[i] (cantorBiasedStep p u) <;> simp [cantorBiasedBits, hi, h]

private theorem measurable_cantorBiasedStep (p : ℝ) : Measurable (cantorBiasedStep p) := by
  unfold cantorBiasedStep
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    (measurable_id.div_const _) ((measurable_id.sub measurable_const).div_const _)

/-- The digit map is Borel.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem measurable_cantorBiasedBits (p : ℝ) : Measurable (cantorBiasedBits p) := by
  refine measurable_pi_lambda _ fun i => measurable_to_bool ?_
  change MeasurableSet ((fun u => cantorBiasedBits p u i) ⁻¹' {true})
  have eq : (fun u => cantorBiasedBits p u i) ⁻¹' {true} =
      {u | p ≤ (cantorBiasedStep p)^[i] u} := by
    ext u
    simp [cantorBiasedBits]
  rw [eq]
  exact measurableSet_le measurable_const ((measurable_cantorBiasedStep p).iterate i)

private theorem cantorBiasedStep_mem_unit {p u : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ico (0 : ℝ) 1) : cantorBiasedStep p u ∈ Ico (0 : ℝ) 1 := by
  unfold cantorBiasedStep
  split_ifs with h
  · exact ⟨div_nonneg hu.1 hp.1.le, (div_lt_one hp.1).2 h⟩
  · exact ⟨div_nonneg (sub_nonneg.2 (le_of_not_gt h)) (sub_nonneg.2 hp.2.le),
      (div_lt_one (sub_pos.2 hp.2)).2 (by linarith only [hu.2])⟩

private noncomputable def biasedBranchMap (p : ℝ) (d : Bool) (v : ℝ) : ℝ :=
  cantorBiasedWeight p d * v + cantorBiasedOffset p d

private theorem image_biasedBranchMap_parameterInterval {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (d : Bool) (w : List Bool) :
    biasedBranchMap p d '' cantorBiasedParameterInterval p w =
      cantorBiasedParameterInterval p (d :: w) := by
  simp only [biasedBranchMap, cantorBiasedParameterInterval, cantorBiasedLower, cantorBiasedWordWeight]
  rw [image_affine_Ico (cantorBiasedWeight_pos hp d)]
  congr 1
  ring

private theorem biasedBranchMap_mem_unit {p v : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (d : Bool)
    (hv : v ∈ Ico (0 : ℝ) 1) : biasedBranchMap p d v ∈ Ico (0 : ℝ) 1 := by
  cases d
  · have hNonneg := mul_nonneg hp.1.le hv.1
    have hLt := mul_lt_mul_of_pos_left hv.2 hp.1
    simpa only [biasedBranchMap, cantorBiasedWeight, cantorBiasedOffset, Bool.cond_false, add_zero]
      using (show p * v ∈ Ico (0 : ℝ) 1 from ⟨hNonneg, by linarith only [hLt, hp.2]⟩)
  · have hw : 0 < 1 - p := sub_pos.2 hp.2
    have hNonneg := mul_nonneg hw.le hv.1
    have hLt := mul_lt_mul_of_pos_left hv.2 hw
    simpa only [biasedBranchMap, cantorBiasedWeight, cantorBiasedOffset, Bool.cond_true]
      using (show (1-p)*v+p ∈ Ico (0 : ℝ) 1 from
        ⟨by linarith only [hp.1, hNonneg], by linarith only [hLt]⟩)

private theorem parameterInterval_subset_unit {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (w : List Bool) :
    cantorBiasedParameterInterval p w ⊆ Ico (0 : ℝ) 1 := by
  induction w with
  | nil => simp [cantorBiasedParameterInterval, cantorBiasedLower, cantorBiasedWordWeight]
  | cons d w ih =>
    rw [← image_biasedBranchMap_parameterInterval hp]
    rintro _ ⟨v,hv,rfl⟩
    exact biasedBranchMap_mem_unit hp d (ih hv)

private theorem branchMap_first_bit {p v : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (d : Bool)
    (hv : v ∈ Ico (0 : ℝ) 1) : cantorBiasedBits p (biasedBranchMap p d v) 0 = d := by
  rw [cantorBiasedBits_zero]
  cases d
  · have hl : p * v < p := by simpa only [mul_one] using mul_lt_mul_of_pos_left hv.2 hp.1
    simp [biasedBranchMap, cantorBiasedWeight, cantorBiasedOffset, not_le.2 hl]
  · have hr : p ≤ (1-p)*v+p := by linarith only [mul_nonneg (sub_nonneg.2 hp.2.le) hv.1]
    simp [biasedBranchMap, cantorBiasedWeight, cantorBiasedOffset, hr]

private theorem step_branchMap {p v : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (d : Bool)
    (hv : v ∈ Ico (0 : ℝ) 1) : cantorBiasedStep p (biasedBranchMap p d v) = v := by
  cases d
  · have hl : p * v < p := by simpa only [mul_one] using mul_lt_mul_of_pos_left hv.2 hp.1
    simp only [biasedBranchMap, cantorBiasedWeight, cantorBiasedOffset, Bool.cond_false,
      add_zero, cantorBiasedStep, if_pos hl]
    field_simp [hp.1.ne']
  · have hw : 0 < 1-p := sub_pos.2 hp.2
    have hr : ¬ (1-p)*v+p < p := by linarith only [mul_nonneg hw.le hv.1]
    simp only [biasedBranchMap, cantorBiasedWeight, cantorBiasedOffset, Bool.cond_true,
      cantorBiasedStep, if_neg hr, add_sub_cancel_right]
    field_simp [hw.ne']

private theorem branchMap_step {p u : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {d : Bool}
    (h : cantorBiasedBits p u 0 = d) : biasedBranchMap p d (cantorBiasedStep p u) = u := by
  rw [cantorBiasedBits_zero] at h
  cases d
  · have hl : u < p := lt_of_not_ge (of_decide_eq_false h)
    simp only [biasedBranchMap, cantorBiasedWeight, cantorBiasedOffset, Bool.cond_false, add_zero,
      cantorBiasedStep, if_pos hl]
    field_simp [hp.1.ne']
  · have hr : ¬ u < p := not_lt_of_ge (of_decide_eq_true h)
    simp only [biasedBranchMap, cantorBiasedWeight, cantorBiasedOffset, Bool.cond_true,
      cantorBiasedStep, if_neg hr]
    field_simp [(sub_pos.2 hp.2).ne']
    ring

/-- The half-open real parameter cell is exactly the source set for its
finite digit word, including the genuine cut-point convention.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem cantorBiasedBits_prefix_preimage {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (w : List Bool) :
    {u | ∀ i : Fin w.length, cantorBiasedBits p u i = w.get i} ∩ Ico (0 : ℝ) 1 =
      cantorBiasedParameterInterval p w := by
  induction w with
  | nil => simp [cantorBiasedParameterInterval, cantorBiasedLower, cantorBiasedWordWeight]
  | cons d w ih =>
    have hPrefix (u : ℝ) : (∀ i : Fin (d::w).length, cantorBiasedBits p u i = (d::w).get i) ↔
        cantorBiasedBits p u 0 = d ∧
          ∀ i : Fin w.length, cantorBiasedBits p (cantorBiasedStep p u) i = w.get i := by
      change (∀ i : Fin (w.length + 1), cantorBiasedBits p u i = (d::w).get i) ↔ _
      have hGet (i : Fin w.length) : (d :: w).get i.succ = w.get i := rfl
      simp only [Fin.forall_fin_succ, Fin.val_zero, List.get_cons_zero, Fin.val_succ,
        hGet, cantorBiasedBits_succ]
    ext u
    rw [← image_biasedBranchMap_parameterInterval hp, mem_inter_iff]
    constructor
    · rintro ⟨hPrefixU, hu⟩
      have hBits := (hPrefix u).1 hPrefixU
      have hTail : cantorBiasedStep p u ∈ cantorBiasedParameterInterval p w := by
        rw [← ih]
        exact ⟨hBits.2, cantorBiasedStep_mem_unit hp hu⟩
      exact ⟨_, hTail, branchMap_step hp hBits.1⟩
    · rintro ⟨v, hv, rfl⟩
      have hvUnit := parameterInterval_subset_unit hp w hv
      constructor
      · refine (hPrefix _).2 ⟨branchMap_first_bit hp d hvUnit, ?_⟩
        rw [step_branchMap hp d hvUnit]
        rw [← ih] at hv
        exact hv.1
      · exact biasedBranchMap_mem_unit hp d hvUnit

/-- At each finite level, every half-open parameter belongs to exactly one word cell.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem existsUnique_cantorBiasedParameterInterval {p u : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hu : u ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    ∃! w : List Bool, w.length = n ∧ u ∈ cantorBiasedParameterInterval p w := by
  have hCharacterization (w : List Bool) :
      u ∈ cantorBiasedParameterInterval p w ↔ ∀ i : Fin w.length, cantorBiasedBits p u i = w.get i := by
    rw [← cantorBiasedBits_prefix_preimage hp]
    exact ⟨fun h => h.1, fun h => ⟨h, hu⟩⟩
  let w := List.ofFn fun i : Fin n => cantorBiasedBits p u i
  have hwLength : w.length = n := List.length_ofFn
  have hwBits : ∀ i : Fin w.length, cantorBiasedBits p u i = w.get i := by
    intro i
    simp [w]
  refine ⟨w, ⟨hwLength, (hCharacterization w).2 hwBits⟩, fun v hv => ?_⟩
  apply List.ext_get (hv.1.trans hwLength.symm)
  intro i hi hj
  exact ((hCharacterization v).1 hv.2 ⟨i, hi⟩).symm.trans (hwBits ⟨i, hj⟩)

/-- The Lebesgue length is the product of the actual relative child lengths.

Math Workspace anchor: h-2304b2ff6b8eee84
-/
theorem volume_cantorBiasedParameterInterval (p : ℝ) (w : List Bool) :
    volume (cantorBiasedParameterInterval p w) = ENNReal.ofReal (cantorBiasedWordWeight p w) := by
  rw [cantorBiasedParameterInterval, Real.volume_Ico, add_sub_cancel_left]

end MathLibrary.GeometricMeasureTheory
