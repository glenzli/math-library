import MathLibrary.Probability.FiniteConditioning
import Mathlib.Tactic

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory ProbabilityTheory

namespace MathLibrary.Probability

noncomputable section

/-- A workshop label (甲,乙,丙), together with whether the item is defective. -/
abbrev WorkshopItem := Fin 3 × Bool

def workshopShare (i : Fin 3) : ℝ := ![1 / 2, 1 / 3, 1 / 6] i

def workshopObservedRate (i : Fin 3) : ℝ := ![1 / 50, 1 / 25, 1 / 10] i

private theorem workshopShare_pos (i : Fin 3) : 0 < workshopShare i := by
  fin_cases i <;> norm_num [workshopShare, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem workshopObservedRate_nonneg (i : Fin 3) : 0 ≤ workshopObservedRate i := by
  fin_cases i <;> norm_num [workshopObservedRate, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private theorem workshopObservedRate_le_one (i : Fin 3) : workshopObservedRate i ≤ 1 := by
  fin_cases i <;> norm_num [workshopObservedRate, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

private def workshopWeight (q : Fin 3 → ℝ) (w : WorkshopItem) : ℝ :=
  workshopShare w.1 * (if w.2 then q w.1 else 1 - q w.1)

private theorem workshopWeight_nonneg {q : Fin 3 → ℝ} (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∀ i, q i ≤ 1) (w : WorkshopItem) : 0 ≤ workshopWeight q w := by
  apply mul_nonneg (workshopShare_pos w.1).le
  split
  · exact hq0 w.1
  · exact sub_nonneg.mpr (hq1 w.1)

private theorem workshopWeight_sum (q : Fin 3 → ℝ) : (∑ w, workshopWeight q w) = 1 := by
  rw [Fintype.sum_prod_type]
  have h i : (∑ b : Bool, workshopWeight q (i,b)) = workshopShare i := by
    rw [Fintype.sum_bool]
    simp only [workshopWeight, Bool.false_eq_true, if_true, if_false]
    ring
  simp_rw [h]
  rw [Fin.sum_univ_three]
  norm_num [workshopShare, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- The actual law on the six records, with specified conditional defect rates. -/
def workshopPMF (q : Fin 3 → ℝ) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    PMF WorkshopItem :=
  PMF.ofFintype (fun w ↦ ENNReal.ofReal (workshopWeight q w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ workshopWeight_nonneg hq0 hq1 w),
      workshopWeight_sum, ENNReal.ofReal_one])

def workshopOrigin (i : Fin 3) : Set WorkshopItem := {w | w.1 = i}

def workshopDefective : Set WorkshopItem := {w | w.2 = true}

theorem workshop_cell {q : Fin 3 → ℝ} (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (i : Fin 3) (d : Bool) :
    (workshopPMF q hq0 hq1).toMeasure.real {(i,d)} =
      workshopShare i * (if d then q i else 1 - q i) := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (workshopWeight_nonneg hq0 hq1 (i,d))

private theorem workshopOrigin_inter_defective (i : Fin 3) :
    workshopOrigin i ∩ workshopDefective = {(i,true)} := by
  ext ⟨j,b⟩
  simp [workshopOrigin, workshopDefective]

/-- The origin probabilities, joint defective masses, and within-workshop rates. -/
theorem workshop_input_masses {q : Fin 3 → ℝ} (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∀ i, q i ≤ 1) (i : Fin 3) :
    let μ := (workshopPMF q hq0 hq1).toMeasure
    μ.real (workshopOrigin i) = workshopShare i ∧
    μ.real (workshopOrigin i ∩ workshopDefective) = workshopShare i * q i ∧
    (μ[|workshopOrigin i]).real workshopDefective = q i := by
  let μ := (workshopPMF q hq0 hq1).toMeasure
  let B := workshopOrigin i
  let D := workshopDefective
  have hUnion : B = {(i,true)} ∪ {(i,false)} := by
    ext ⟨j,b⟩
    cases b <;> simp [B, workshopOrigin]
  have hEmpty : ({(i,true)} : Set WorkshopItem) ∩ {(i,false)} = ∅ := by
    ext ⟨j,b⟩
    cases b <;> simp
  have hShare : μ.real B = workshopShare i := by
    rw [hUnion]
    have h := measureReal_union_add_inter (μ := μ) (s := {(i,true)}) (t := {(i,false)})
      (measurableSet_singleton _)
    rw [hEmpty, measureReal_empty, add_zero] at h
    change _ = ((workshopPMF q hq0 hq1).toMeasure).real {(i,true)} +
      ((workshopPMF q hq0 hq1).toMeasure).real {(i,false)} at h
    rw [workshop_cell hq0 hq1 i true, workshop_cell hq0 hq1 i false] at h
    simpa only [h, Bool.false_eq_true, if_false, if_true] using
      (show workshopShare i * q i + workshopShare i * (1 - q i) = workshopShare i by ring)
  have hJoint : μ.real (B ∩ D) = workshopShare i * q i := by
    change μ.real (workshopOrigin i ∩ workshopDefective) = _
    rw [workshopOrigin_inter_defective]
    exact workshop_cell hq0 hq1 i true
  refine ⟨hShare,hJoint,?_⟩
  change (μ[|B]).real D = _
  have hRatio : (μ[|B]).real D = μ.real (B ∩ D) / μ.real B := by
    simp only [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
      ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
  rw [hRatio,hShare,hJoint]
  field_simp [(workshopShare_pos i).ne']

private theorem workshop_origin_pairwise : Pairwise (fun i j ↦ Disjoint (workshopOrigin i) (workshopOrigin j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro w hi hj
  exact hij ((show w.1 = i from hi).symm.trans (show w.1 = j from hj))

private theorem workshop_origin_cover : (⋃ i, workshopOrigin i) = univ := by
  ext w
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨w.1,rfl⟩

/-- Apply total probability to the three workshop groups. -/
theorem workshop_total_defective {q : Fin 3 → ℝ} (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∀ i, q i ≤ 1) :
    (workshopPMF q hq0 hq1).toMeasure.real workshopDefective =
      ∑ i, workshopShare i * q i := by
  have h := measure_real_eq_sum_mul_cond (workshopPMF q hq0 hq1).toMeasure workshopOrigin
    (fun _ ↦ MeasurableSet.of_discrete) workshop_origin_pairwise workshop_origin_cover
    (D := workshopDefective) MeasurableSet.of_discrete
  simpa [(workshop_input_masses hq0 hq1 _).1, (workshop_input_masses hq0 hq1 _).2.2,
    workshopShare_pos] using h

/-- Apply Bayes on the actual workshop partition, when the observation has positive mass. -/
theorem workshop_posterior_formula {q : Fin 3 → ℝ} (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∀ i, q i ≤ 1) (i : Fin 3)
    (hd : 0 < (workshopPMF q hq0 hq1).toMeasure.real workshopDefective) :
    (((workshopPMF q hq0 hq1).toMeasure)[|workshopDefective]).real (workshopOrigin i) =
      (workshopShare i * q i) / ∑ j, workshopShare j * q j := by
  have h := conditional_real_eq_bayes_finite_partition (workshopPMF q hq0 hq1).toMeasure workshopOrigin
    (fun _ ↦ MeasurableSet.of_discrete) workshop_origin_pairwise workshop_origin_cover
    (D := workshopDefective) MeasurableSet.of_discrete hd i
  simpa [(workshop_input_masses hq0 hq1 _).1, (workshop_input_masses hq0 hq1 _).2.2,
    workshopShare_pos] using h

def workshopObservedLaw : Measure WorkshopItem :=
  (workshopPMF workshopObservedRate workshopObservedRate_nonneg workshopObservedRate_le_one).toMeasure

/-- The observed defect mass is one twenty-fifth; the third workshop has the
largest posterior among the three although it supplies the fewest items. -/
theorem workshop_observed_posterior :
    workshopObservedLaw.real workshopDefective = 1 / 25 ∧
    0 < workshopObservedLaw.real workshopDefective ∧
    (∀ i, (workshopObservedLaw[|workshopDefective]).real (workshopOrigin i) =
      (![1 / 4, 1 / 3, 5 / 12] : Fin 3 → ℝ) i) ∧
    (∀ i ≠ 2, (workshopObservedLaw[|workshopDefective]).real (workshopOrigin i) <
      (workshopObservedLaw[|workshopDefective]).real (workshopOrigin 2)) ∧
    (∀ i ≠ 2, workshopShare 2 < workshopShare i) := by
  have hSum : (∑ i, workshopShare i * workshopObservedRate i) = 1 / 25 := by
    rw [Fin.sum_univ_three]
    norm_num [workshopShare, workshopObservedRate, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  have hDefect : workshopObservedLaw.real workshopDefective = 1 / 25 :=
    (workshop_total_defective workshopObservedRate_nonneg workshopObservedRate_le_one).trans hSum
  have hPos : 0 < workshopObservedLaw.real workshopDefective := by rw [hDefect]; norm_num
  have hPosterior (i : Fin 3) :
      (workshopObservedLaw[|workshopDefective]).real (workshopOrigin i) =
        (![1 / 4, 1 / 3, 5 / 12] : Fin 3 → ℝ) i := by
    change (((workshopPMF workshopObservedRate workshopObservedRate_nonneg
      workshopObservedRate_le_one).toMeasure)[|workshopDefective]).real (workshopOrigin i) = _
    rw [workshop_posterior_formula _ _ _ hPos, hSum]
    fin_cases i <;> norm_num [workshopShare, workshopObservedRate, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  refine ⟨hDefect,hPos,hPosterior,?_,?_⟩
  · intro i hi
    rw [hPosterior,hPosterior]
    fin_cases i
    · norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    · norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    · exact (hi rfl).elim
  · intro i hi
    fin_cases i
    · norm_num [workshopShare, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    · norm_num [workshopShare, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
    · exact (hi rfl).elim

def workshopZeroDefectLaw : Measure WorkshopItem :=
  (workshopPMF (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)).toMeasure

/-- Zero rates make the defect event and every joint defect mass zero. -/
theorem workshop_zero_defect_boundary :
    workshopZeroDefectLaw.real workshopDefective = 0 ∧
    (∀ i, workshopZeroDefectLaw.real (workshopOrigin i ∩ workshopDefective) = 0) ∧
    ¬ 0 < workshopZeroDefectLaw.real workshopDefective := by
  have hZero : workshopZeroDefectLaw.real workshopDefective = 0 := by
    unfold workshopZeroDefectLaw
    rw [workshop_total_defective]
    simp
  refine ⟨hZero,?_,?_⟩
  · intro i
    unfold workshopZeroDefectLaw
    simpa only [mul_zero] using (workshop_input_masses (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) i).2.1
  · rw [hZero]
    exact lt_irrefl 0

end

end MathLibrary.Probability
