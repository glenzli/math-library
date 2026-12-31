import MathLibrary.UncertaintyQuantification.UniformQuantileBrackets
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathLibrary.UncertaintyQuantification

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

/-- The four interior coordinates in the solution to Exercise 23.4. -/
def overlapWindowCenters : Fin 4 → ℝ := ![1 / 20, 1 / 10, 4 / 5, 9 / 10]

def overlapWindowBox : Set (Fin 4 → ℝ) :=
  pi univ (fun i => Ioo (overlapWindowCenters i - 1 / 100) (overlapWindowCenters i + 1 / 100))

theorem unitUniformCDF_eq_on_unit {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : unitUniformCDF t = t := by
  change min 1 (max 0 t) = t
  rw [max_eq_right h₀, min_eq_right h₁]

theorem unitUniformCDF_leftLim (t : ℝ) : Function.leftLim unitUniformCDF t = unitUniformCDF t := by
  have hCont : Continuous fun t => unitUniformCDF t :=
    continuous_const.min (continuous_const.max continuous_id)
  exact leftLim_eq_of_tendsto (NeBot.ne inferInstance) (hCont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

def fourIIDUniformLaw : Measure (Fin 4 → ℝ) := Measure.pi fun _ => unitUniformCDF.measure

theorem overlapWindowBox_open : IsOpen overlapWindowBox :=
  isOpen_set_pi finite_univ (fun _ _ => isOpen_Ioo)

theorem overlapWindowBox_positive : 0 < fourIIDUniformLaw overlapWindowBox := by
  haveI : IsProbabilityMeasure unitUniformCDF.measure := ⟨by
    rw [StieltjesFunction.measure_univ _ unitUniformCDF_atBot unitUniformCDF_atTop, sub_zero, ENNReal.ofReal_one]⟩
  have hMass (i : Fin 4) :
      unitUniformCDF.measure (Ioo (overlapWindowCenters i - 1 / 100) (overlapWindowCenters i + 1 / 100)) =
        ENNReal.ofReal (1 / 50) := by
    have h₀ : 0 ≤ overlapWindowCenters i - 1 / 100 := by fin_cases i <;> norm_num [overlapWindowCenters]
    have h₁ : overlapWindowCenters i + 1 / 100 ≤ 1 := by fin_cases i <;> norm_num [overlapWindowCenters]
    have hOrder : overlapWindowCenters i - 1 / 100 ≤ overlapWindowCenters i + 1 / 100 := by linarith
    rw [StieltjesFunction.measure_Ioo, unitUniformCDF_leftLim,
      unitUniformCDF_eq_on_unit (h₀.trans hOrder) h₁,
      unitUniformCDF_eq_on_unit h₀ (hOrder.trans h₁)]
    congr 1
    ring
  unfold fourIIDUniformLaw overlapWindowBox
  rw [Measure.pi_pi]
  simp only [hMass, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by norm_num)).ne')

/-- The sorted list defines the actual sample coordinates at the four ranks. -/
def fourUniformOrderStatistic (u : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  ((List.ofFn u).mergeSort (fun x y => decide (x ≤ y))).getD i.val 0

theorem overlapWindowBox_coordinate_bounds {u : Fin 4 → ℝ} (hu : u ∈ overlapWindowBox) :
    ((1 / 25 : ℝ) < u 0 ∧ u 0 < 3 / 50) ∧
    ((9 / 100 : ℝ) < u 1 ∧ u 1 < 11 / 100) ∧
    ((79 / 100 : ℝ) < u 2 ∧ u 2 < 81 / 100) ∧
    ((89 / 100 : ℝ) < u 3 ∧ u 3 < 91 / 100) := by
  have h0 := hu 0 (mem_univ (0 : Fin 4))
  have h1 := hu 1 (mem_univ (1 : Fin 4))
  have h2 := hu 2 (mem_univ (2 : Fin 4))
  have h3 := hu 3 (mem_univ (3 : Fin 4))
  change overlapWindowCenters 0 - 1 / 100 < u 0 ∧ u 0 < overlapWindowCenters 0 + 1 / 100 at h0
  change overlapWindowCenters 1 - 1 / 100 < u 1 ∧ u 1 < overlapWindowCenters 1 + 1 / 100 at h1
  change overlapWindowCenters 2 - 1 / 100 < u 2 ∧ u 2 < overlapWindowCenters 2 + 1 / 100 at h2
  change overlapWindowCenters 3 - 1 / 100 < u 3 ∧ u 3 < overlapWindowCenters 3 + 1 / 100 at h3
  norm_num [overlapWindowCenters, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail] at h0 h1 h2 h3
  exact ⟨h0, h1, h2, h3⟩

theorem overlapWindowBox_ordered {u : Fin 4 → ℝ} (hu : u ∈ overlapWindowBox) :
    ∀ i j : Fin 4, i < j → u i ≤ u j := by
  obtain ⟨h0, h1, h2, h3⟩ := overlapWindowBox_coordinate_bounds hu
  have h01 : u 0 ≤ u 1 := by linarith [h0.2, h1.1]
  have h12 : u 1 ≤ u 2 := by linarith [h1.2, h2.1]
  have h23 : u 2 ≤ u 3 := by linarith [h2.2, h3.1]
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij
  · exact h01
  · exact h01.trans h12
  · exact h01.trans (h12.trans h23)
  · exact h12
  · exact h12.trans h23
  · exact h23

theorem fourUniformOrderStatistic_eq_of_ordered (u : Fin 4 → ℝ)
    (hU : ∀ i j : Fin 4, i < j → u i ≤ u j) (i : Fin 4) : fourUniformOrderStatistic u i = u i := by
  have hPair : List.Pairwise (· ≤ ·) (List.ofFn u) := List.pairwise_ofFn.2 (by intro i j hij; exact hU i j hij)
  unfold fourUniformOrderStatistic
  rw [List.mergeSort_eq_self (r := (· ≤ ·)) hPair]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

def fourUniformWindowContent (u : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  unitUniformCDF.measure.real (Icc (fourUniformOrderStatistic u i) (fourUniformOrderStatistic u j))

theorem overlapWindowBox_content {u : Fin 4 → ℝ} (hu : u ∈ overlapWindowBox) :
    (73 / 100 : ℝ) < fourUniformWindowContent u 0 2 ∧ (78 / 100 : ℝ) < fourUniformWindowContent u 1 3 := by
  have hOrd := overlapWindowBox_ordered hu
  have hIn (i : Fin 4) : u i ∈ Icc (0 : ℝ) 1 := by
    have hI := hu i (mem_univ i)
    change overlapWindowCenters i - 1 / 100 < u i ∧ u i < overlapWindowCenters i + 1 / 100 at hI
    have hLeft : 0 ≤ overlapWindowCenters i - 1 / 100 := by fin_cases i <;> norm_num [overlapWindowCenters]
    have hRight : overlapWindowCenters i + 1 / 100 ≤ 1 := by fin_cases i <;> norm_num [overlapWindowCenters]
    exact ⟨hLeft.trans hI.1.le, hI.2.le.trans hRight⟩
  have hLen (i j : Fin 4) (hij : i < j) : fourUniformWindowContent u i j = u j - u i := by
    rw [fourUniformWindowContent, fourUniformOrderStatistic_eq_of_ordered u hOrd,
      fourUniformOrderStatistic_eq_of_ordered u hOrd, measureReal_def, StieltjesFunction.measure_Icc,
      unitUniformCDF_leftLim, unitUniformCDF_eq_on_unit (hIn i).1 (hIn i).2,
      unitUniformCDF_eq_on_unit (hIn j).1 (hIn j).2, ENNReal.toReal_ofReal (sub_nonneg.mpr (hOrd i j hij))]
  obtain ⟨h0, h1, h2, h3⟩ := overlapWindowBox_coordinate_bounds hu
  rw [hLen 0 2 (by decide), hLen 1 3 (by decide)]
  exact ⟨by linarith [h0.2, h2.1], by linarith [h1.2, h3.1]⟩

/-- Math Workspace anchor: h-2d43a4206600062a

Exercise 23.4. The overlapping windows can both have content above `3/5`
on a positive-probability open box of independent uniform observations. -/
theorem overlapping_uniform_windows_positive :
    IsOpen overlapWindowBox ∧ 0 < fourIIDUniformLaw overlapWindowBox ∧
    overlapWindowBox ⊆ {u | (3 / 5 : ℝ) < fourUniformWindowContent u 0 2 ∧
      (3 / 5 : ℝ) < fourUniformWindowContent u 1 3} ∧
    0 < fourIIDUniformLaw {u | (3 / 5 : ℝ) < fourUniformWindowContent u 0 2 ∧
      (3 / 5 : ℝ) < fourUniformWindowContent u 1 3} ∧
    (max (1 - (2 : ℝ) * (3 / 5)) 0) ^ (4 : ℕ) = 0 := by
  have hSubset : overlapWindowBox ⊆ {u | (3 / 5 : ℝ) < fourUniformWindowContent u 0 2 ∧
      (3 / 5 : ℝ) < fourUniformWindowContent u 1 3} := by
    intro u hu
    obtain ⟨hFirst, hSecond⟩ := overlapWindowBox_content hu
    exact ⟨(by norm_num : (3 / 5 : ℝ) ≤ 73 / 100).trans_lt hFirst,
      (by norm_num : (3 / 5 : ℝ) ≤ 78 / 100).trans_lt hSecond⟩
  exact ⟨overlapWindowBox_open, overlapWindowBox_positive, hSubset,
    overlapWindowBox_positive.trans_le (measure_mono hSubset), by norm_num [max_def]⟩

end

end MathLibrary.UncertaintyQuantification
