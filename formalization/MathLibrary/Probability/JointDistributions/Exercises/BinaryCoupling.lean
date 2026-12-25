import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# Bernoulli couplings with the fixed marginals of exercise 4.2
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

namespace MathLibrary.Probability.JointDistributions.Exercises

/-- The four cell masses with prescribed top-right corner mass `t`. -/
noncomputable def fixedMarginalCell (t : ℝ) (w : Bool × Bool) : ℝ :=
  match w with
  | (true, true) => t
  | (true, false) => 1 / 2 - t
  | (false, true) => 2 / 3 - t
  | (false, false) => t - 1 / 6

private theorem cell_nonnegative {t : ℝ} (h : t ∈ Icc (1 / 6) (1 / 2)) (w : Bool × Bool) :
    0 ≤ fixedMarginalCell t w := by
  rcases w with ⟨x,y⟩
  cases x <;> cases y <;> simp [fixedMarginalCell] <;> linarith [h.1,h.2]

/-- Every admissible corner value gives a genuine four-cell probability mass function. -/
noncomputable def fixedMarginalCoupling (t : ℝ) (h : t ∈ Icc (1 / 6) (1 / 2)) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun w ↦ ENNReal.ofReal (fixedMarginalCell t w)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ cell_nonnegative h w)]
    have hSum : (∑ w, fixedMarginalCell t w) = 1 := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, fixedMarginalCell]
      ring
    rw [hSum, ENNReal.ofReal_one])

private theorem fixedMarginalCoupling_cell (t : ℝ) (h : t ∈ Icc (1 / 6) (1 / 2)) (w : Bool × Bool) :
    (fixedMarginalCoupling t h).toMeasure.real {w} = fixedMarginalCell t w := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (cell_nonnegative h w)

private theorem first_row (μ : Measure (Bool × Bool)) [IsFiniteMeasure μ] (a : Bool) :
    μ.real {w | w.1 = a} = μ.real {(a,true)} + μ.real {(a,false)} := by
  have h : {w : Bool × Bool | w.1 = a} = {(a,true)} ∪ {(a,false)} := by
    ext w
    rcases w with ⟨i,j⟩
    cases j <;> simp
  rw [h, measureReal_union (disjoint_singleton.mpr (by simp)) (measurableSet_singleton _)]

private theorem second_column (μ : Measure (Bool × Bool)) [IsFiniteMeasure μ] (b : Bool) :
    μ.real {w | w.2 = b} = μ.real {(true,b)} + μ.real {(false,b)} := by
  have h : {w : Bool × Bool | w.2 = b} = {(true,b)} ∪ {(false,b)} := by
    ext w
    rcases w with ⟨i,j⟩
    cases i <;> simp
  rw [h, measureReal_union (disjoint_singleton.mpr (by simp)) (measurableSet_singleton _)]

/-- The construction works at both endpoints and fixes the requested two marginals. -/
theorem fixedMarginalCoupling_realizes (t : ℝ) (ht : t ∈ Icc (1 / 6) (1 / 2)) :
    let μ := (fixedMarginalCoupling t ht).toMeasure
    μ.real {w | w.1 = true} = 1 / 2 ∧ μ.real {w | w.2 = true} = 2 / 3 ∧
      μ.real {(true,true)} = t := by
  dsimp only
  rw [first_row, second_column]
  simp only [fixedMarginalCoupling_cell, fixedMarginalCell]
  constructor
  · ring
  constructor
  · ring
  · trivial

/-- Fixed margins determine the whole table from one corner and constrain that corner. -/
theorem fixedMarginalCoupling_characterization (μ : Measure (Bool × Bool)) [IsProbabilityMeasure μ]
    (hX : μ.real {w | w.1 = true} = 1 / 2) (hY : μ.real {w | w.2 = true} = 2 / 3) :
    let t := μ.real {(true,true)}
    (∀ w, μ.real {w} = fixedMarginalCell t w) ∧ t ∈ Icc (1 / 6) (1 / 2) ∧
      (IndepFun Prod.fst Prod.snd μ ↔ t = 1 / 3) ∧
      μ.real {w | w.1 = w.2} = 2 * t - 1 / 6 ∧
      1 / 6 ≤ μ.real {w | w.1 = w.2} ∧ μ.real {w | w.1 = w.2} ≤ 5 / 6 := by
  let t := μ.real {(true,true)}
  have h10 : μ.real {(true,false)} = 1 / 2 - t := by
    have h := first_row μ true
    rw [hX] at h
    change 1 / 2 = t + μ.real {(true,false)} at h
    linarith
  have h01 : μ.real {(false,true)} = 2 / 3 - t := by
    have h := second_column μ true
    rw [hY] at h
    change 2 / 3 = t + μ.real {(false,true)} at h
    linarith
  have hTotal : ∑ w : Bool × Bool, μ.real {w} = 1 := by
    rw [← measureReal_iUnion_fintype (f := fun w ↦ {w})
      (fun _ _ h ↦ disjoint_singleton.mpr h) (fun _ ↦ measurableSet_singleton _)]
    have hU : (⋃ w : Bool × Bool, ({w} : Set (Bool × Bool))) = univ := by
      ext w
      simp
    rw [hU, probReal_univ]
  have h00 : μ.real {(false,false)} = t - 1 / 6 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hTotal
    change t + _ + (_ + _) = 1 at hTotal
    linarith
  have hBounds : t ∈ Icc (1 / 6) (1 / 2) := by
    have h00' : 0 ≤ μ.real {(false,false)} := measureReal_nonneg
    have h10' : 0 ≤ μ.real {(true,false)} := measureReal_nonneg
    rw [h00] at h00'
    rw [h10] at h10'
    exact ⟨by linarith, by linarith⟩
  have hCells (w : Bool × Bool) : μ.real {w} = fixedMarginalCell t w := by
    rcases w with ⟨a,b⟩
    cases a <;> cases b <;> simp [fixedMarginalCell, h10, h01, h00, t]
  have hDiag : μ.real {w | w.1 = w.2} = 2 * t - 1 / 6 := by
    have h : {w : Bool × Bool | w.1 = w.2} = {(true,true)} ∪ {(false,false)} := by
      ext w
      rcases w with ⟨a,b⟩
      cases a <;> cases b <;> simp
    rw [h, measureReal_union (disjoint_singleton.mpr (by simp)) (measurableSet_singleton _), h00]
    change t + (t - 1 / 6) = _
    ring
  have hInd : IndepFun Prod.fst Prod.snd μ ↔ t = 1 / 3 := by
    have hPX : Measurable (Prod.fst : Bool × Bool → Bool) := measurable_fst
    have hPY : Measurable (Prod.snd : Bool × Bool → Bool) := measurable_snd
    have hx (a : Bool) : (μ.map Prod.fst).real {a} = 1 / 2 := by
      rw [measureReal_def, Measure.map_apply hPX (measurableSet_singleton _), ← measureReal_def]
      change μ.real {w | w.1 = a} = _
      cases a
      · have he : {w : Bool × Bool | w.1 = false} = {w | w.1 = true}ᶜ := by
          ext w
          cases w.1 <;> simp
        rw [he, measureReal_compl (measurableSet_eq_fun hPX measurable_const), probReal_univ, hX]
        norm_num
      · exact hX
    have hy (b : Bool) : (μ.map Prod.snd).real {b} = if b then 2 / 3 else 1 / 3 := by
      rw [measureReal_def, Measure.map_apply hPY (measurableSet_singleton _), ← measureReal_def]
      change μ.real {w | w.2 = b} = _
      cases b
      · have he : {w : Bool × Bool | w.2 = false} = {w | w.2 = true}ᶜ := by
          ext w
          cases w.2 <;> simp
        rw [he, measureReal_compl (measurableSet_eq_fun hPY measurable_const), probReal_univ, hY]
        norm_num
      · exact hY
    let π := (μ.map Prod.fst).prod (μ.map Prod.snd)
    have hπ (a b : Bool) : π.real {(a,b)} = (1 / 2) * (if b then 2 / 3 else 1 / 3) := by
      change ((μ.map Prod.fst).prod (μ.map Prod.snd)).real {(a,b)} = _
      rw [measureReal_def, ← singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
        ← measureReal_def, ← measureReal_def, hx, hy]
    rw [indepFun_iff_map_prod_eq_prod_map_map hPX.aemeasurable hPY.aemeasurable,
      show (fun z : Bool × Bool ↦ (z.1,z.2)) = id from rfl, Measure.map_id]
    change μ = π ↔ t = 1 / 3
    constructor
    · intro he
      change μ.real {(true,true)} = _
      rw [he, hπ]
      norm_num
    · intro ht
      refine Measure.ext_of_singleton (fun w ↦ ?_)
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top π _)).mp
      rcases w with ⟨a,b⟩
      change μ.real {(a,b)} = π.real {(a,b)}
      rw [hCells, hπ, ht]
      cases a <;> cases b <;> norm_num [fixedMarginalCell]
  change (∀ w, μ.real {w} = fixedMarginalCell t w) ∧ t ∈ Icc (1 / 6) (1 / 2) ∧
    (IndepFun Prod.fst Prod.snd μ ↔ t = 1 / 3) ∧
    μ.real {w | w.1 = w.2} = 2 * t - 1 / 6 ∧
    1 / 6 ≤ μ.real {w | w.1 = w.2} ∧ μ.real {w | w.1 = w.2} ≤ 5 / 6
  exact ⟨hCells, hBounds, hInd, hDiag, by linarith [hBounds.1], by linarith [hBounds.2]⟩

/-- The two agreement bounds are attained by concrete couplings with the prescribed margins. -/
theorem fixedMarginalCoupling_endpoints :
    let μlo := (fixedMarginalCoupling (1 / 6) (by constructor <;> norm_num)).toMeasure
    let μhi := (fixedMarginalCoupling (1 / 2) (by constructor <;> norm_num)).toMeasure
    μlo.real {w | w.1 = w.2} = 1 / 6 ∧ μhi.real {w | w.1 = w.2} = 5 / 6 := by
  dsimp only
  constructor
  · have h := fixedMarginalCoupling_realizes (1 / 6) (by constructor <;> norm_num)
    have h' := (fixedMarginalCoupling_characterization _ h.1 h.2.1).2.2.2.1
    rw [h']
    norm_num [h.2.2]
  · have h := fixedMarginalCoupling_realizes (1 / 2) (by constructor <;> norm_num)
    have h' := (fixedMarginalCoupling_characterization _ h.1 h.2.1).2.2.2.1
    rw [h']
    norm_num [h.2.2]

end MathLibrary.Probability.JointDistributions.Exercises
