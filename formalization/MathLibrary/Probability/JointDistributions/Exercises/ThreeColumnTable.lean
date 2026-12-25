import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic

/-!
# The three-column table of exercise 4.1
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace MathLibrary.Probability.JointDistributions.Exercises

/-- The coefficient of the common table weight in the six cells. -/
def threeColumnCoefficient (w : Fin 2 × Fin 3) : ℕ :=
  if w.2 = 2 then 0 else if w.2 = 1 then 2 else if w.1 = 0 then 1 else 3

theorem threeColumn_normalization (a : ℝ) :
    (∑ w : Fin 2 × Fin 3, a * (threeColumnCoefficient w : ℝ)) = 1 ↔ a = 1 / 8 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  norm_num [threeColumnCoefficient, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide]
  constructor <;> intro h <;> linarith

private noncomputable def threeColumnPMF : PMF (Fin 2 × Fin 3) :=
  PMF.ofFintype (fun w ↦ ENNReal.ofReal ((threeColumnCoefficient w : ℝ) / 8)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    rw [← ENNReal.ofReal_one]
    congr 1
    have h := (threeColumn_normalization (1 / 8)).mpr rfl
    simpa only [div_eq_mul_inv, one_mul, mul_comm (8 : ℝ)⁻¹] using h)

/-- The normalized law specified by the table. -/
noncomputable def threeColumnLaw : Measure (Fin 2 × Fin 3) := threeColumnPMF.toMeasure

instance threeColumn_isProbabilityMeasure : IsProbabilityMeasure threeColumnLaw :=
  PMF.toMeasure.isProbabilityMeasure threeColumnPMF

private theorem threeColumn_event (P : Fin 2 × Fin 3 → Prop) [DecidablePred P] :
    threeColumnLaw.real {w | P w} =
      ∑ w, if P w then (threeColumnCoefficient w : ℝ) / 8 else 0 := by
  have hset : {w | P w} = (Finset.univ.filter P : Set (Fin 2 × Fin 3)) := by ext w; simp
  rw [hset, threeColumnLaw, measureReal_def, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun w _ ↦ threeColumnPMF.apply_ne_top w), Finset.sum_filter]
  refine Finset.sum_congr rfl (fun w _ ↦ ?_)
  split_ifs
  · exact ENNReal.toReal_ofReal (by positivity)
  · rfl

/-- The actual probability of every cell in the normalized table. -/
theorem threeColumn_cell (w : Fin 2 × Fin 3) :
    threeColumnLaw.real {w} = (threeColumnCoefficient w : ℝ) / 8 := by
  rw [threeColumnLaw, measureReal_def,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (by positivity)

/-- The specified columns include a genuine zero-mass conditioning event. -/
theorem threeColumn_marginals :
    threeColumnLaw.real {w | w.1 = 0} = 3 / 8 ∧
      threeColumnLaw.real {w | w.1 = 1} = 5 / 8 ∧
      threeColumnLaw.real {w | w.2 = 0} = 1 / 2 ∧
      threeColumnLaw.real {w | w.2 = 1} = 1 / 2 ∧
      threeColumnLaw.real {w | w.2 = 2} = 0 := by
  simp only [threeColumn_event, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  norm_num [threeColumnCoefficient, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide]

private theorem threeColumn_cond_event
    (A B : Set (Fin 2 × Fin 3)) :
    (threeColumnLaw[|A]).real B =
      threeColumnLaw.real (A ∩ B) / threeColumnLaw.real A := by
  simp only [measureReal_def, cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

/-- The two positive conditioning rows, dependence, and the zero-column obstruction. -/
theorem threeColumn_conditionals_and_dependence :
    let X₀ : Set (Fin 2 × Fin 3) := {w | w.1 = 0}
    let X₁ : Set (Fin 2 × Fin 3) := {w | w.1 = 1}
    let Y₀ : Set (Fin 2 × Fin 3) := {w | w.2 = 0}
    let Y₁ : Set (Fin 2 × Fin 3) := {w | w.2 = 1}
    let Y₂ : Set (Fin 2 × Fin 3) := {w | w.2 = 2}
    0 < threeColumnLaw.real Y₁ ∧ 0 < threeColumnLaw.real X₀ ∧
      (threeColumnLaw[|Y₁]).real X₀ = 1 / 2 ∧ (threeColumnLaw[|Y₁]).real X₁ = 1 / 2 ∧
      (threeColumnLaw[|X₀]).real Y₀ = 1 / 3 ∧ (threeColumnLaw[|X₀]).real Y₁ = 2 / 3 ∧
      (threeColumnLaw[|X₀]).real Y₂ = 0 ∧ ¬ IndepFun Prod.fst Prod.snd threeColumnLaw ∧
      ¬ 0 < threeColumnLaw.real Y₂ := by
  dsimp only
  obtain ⟨hx0, hx1, hy0, hy1, hy2⟩ := threeColumn_marginals
  have h01 : threeColumnLaw.real {w | w.1 = 0 ∧ w.2 = 1} = 1 / 4 := by
    rw [threeColumn_event]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, threeColumnCoefficient, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide]
  have h10 : threeColumnLaw.real {w | w.2 = 1 ∧ w.1 = 0} = 1 / 4 := by
    simpa [and_comm] using h01
  have h11 : threeColumnLaw.real {w | w.2 = 1 ∧ w.1 = 1} = 1 / 4 := by
    rw [threeColumn_event]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, threeColumnCoefficient, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide]
  have h00 : threeColumnLaw.real {w | w.1 = 0 ∧ w.2 = 0} = 1 / 8 := by
    rw [threeColumn_event]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, threeColumnCoefficient, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide]
  have h02 : threeColumnLaw.real {w | w.1 = 0 ∧ w.2 = 2} = 0 := by
    rw [threeColumn_event]
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, threeColumnCoefficient, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 2 by decide]
  have hInter (P Q : Fin 2 × Fin 3 → Prop) :
      {w | P w} ∩ {w | Q w} = {w | P w ∧ Q w} := rfl
  simp only [threeColumn_cond_event, hInter, hx0, hy1, hy2, h00, h01, h02, h10, h11]
  norm_num
  intro hInd
  have h := congrArg ENNReal.toReal
    (hInd.measure_inter_preimage_eq_mul {0} {1} (measurableSet_singleton _) (measurableSet_singleton _))
  simp only [ENNReal.toReal_mul, ← measureReal_def] at h
  change threeColumnLaw.real {w | w.1 = 0 ∧ w.2 = 1} =
    threeColumnLaw.real {w | w.1 = 0} * threeColumnLaw.real {w | w.2 = 1} at h
  rw [h01,hx0,hy1] at h
  norm_num at h

end MathLibrary.Probability.JointDistributions.Exercises
