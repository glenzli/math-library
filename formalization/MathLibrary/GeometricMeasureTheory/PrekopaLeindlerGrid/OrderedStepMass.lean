import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Interval.Finset.Fin

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Set
open scoped ENNReal

/-- A finite ordered open-interval description of a nonnegative density. The values
on each cell are pointwise, with an almost-everywhere assertion only outside them. -/
structure OrderedStepCells (f : ℝ → ℝ) where
  size : ℕ
  left : Fin size → ℝ
  right : Fin size → ℝ
  density : Fin size → ℝ
  left_lt_right : ∀ i, left i < right i
  ordered : ∀ ⦃i j⦄, i < j → right i ≤ left j
  density_nonneg : ∀ i, 0 ≤ density i
  eq_on_cell : ∀ i ⦃x⦄, x ∈ Ioo (left i) (right i) → f x = density i
  ae_zero_outside : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ⋃ i, Ioo (left i) (right i) → f x = 0

namespace OrderedStepCells

variable {f : ℝ → ℝ} (P : OrderedStepCells f)

def cell (i : Fin P.size) : Set ℝ := Ioo (P.left i) (P.right i)

theorem cell_pairwiseDisjoint : Pairwise (Disjoint on P.cell) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hi.2.trans_le (P.ordered h)).not_ge hj.1.le
  · exact (hj.2.trans_le (P.ordered h)).not_ge hi.1.le

noncomputable def cellMass (i : Fin P.size) : ℝ :=
  P.density i * (P.right i - P.left i)

noncomputable def totalMass : ℝ := ∑ i, P.cellMass i

theorem cellMass_nonneg (i : Fin P.size) : 0 ≤ P.cellMass i :=
  mul_nonneg (P.density_nonneg i) (sub_nonneg.mpr (P.left_lt_right i).le)

theorem totalMass_nonneg : 0 ≤ P.totalMass :=
  Finset.sum_nonneg fun i _ => P.cellMass_nonneg i

private theorem integrable_cellIndicator (i : Fin P.size) :
    Integrable ((P.cell i).indicator (fun _ => P.density i)) (volume : Measure ℝ) := by
  refine IntegrableOn.integrable_indicator (integrableOn_const ?_) measurableSet_Ioo
  rw [cell, Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

private theorem ae_eq_sum_cellIndicator :
    f =ᵐ[(volume : Measure ℝ)] fun x => ∑ i, (P.cell i).indicator (fun _ => P.density i) x := by
  classical
  filter_upwards [P.ae_zero_outside] with x hx
  by_cases h : x ∈ ⋃ i, P.cell i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    rw [Finset.sum_eq_single i, indicator_of_mem hi, P.eq_on_cell i hi]
    · intro j _ hji
      exact indicator_of_notMem (fun hj => Set.disjoint_left.mp (P.cell_pairwiseDisjoint hji) hj hi) _
    · simp
  · rw [hx h]
    symm
    apply Finset.sum_eq_zero
    intro i _
    exact indicator_of_notMem (fun hi => h (mem_iUnion.mpr ⟨i, hi⟩)) _

include P in
theorem integrable : Integrable f (volume : Measure ℝ) := by
  exact (integrable_finset_sum Finset.univ (fun i _ => integrable_cellIndicator P i)).congr
    (ae_eq_sum_cellIndicator P).symm

theorem integral_eq_totalMass : ∫ x, f x = P.totalMass := by
  rw [integral_congr_ae P.ae_eq_sum_cellIndicator]
  rw [integral_finset_sum Finset.univ (fun i _ => P.integrable_cellIndicator i)]
  unfold totalMass
  apply Finset.sum_congr rfl
  intro i _
  rw [cell, integral_indicator measurableSet_Ioo, setIntegral_const, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (P.left_lt_right i).le), smul_eq_mul, cellMass, mul_comm]

noncomputable def massWidth (i : Fin P.size) : ℝ := P.cellMass i / P.totalMass

noncomputable def massLeft (i : Fin P.size) : ℝ := ∑ j ∈ Finset.Iio i, P.massWidth j

noncomputable def massRight (i : Fin P.size) : ℝ := P.massLeft i + P.massWidth i

noncomputable def massCell (i : Fin P.size) : Set ℝ := Ioo (P.massLeft i) (P.massRight i)

theorem massWidth_nonneg (i : Fin P.size) : 0 ≤ P.massWidth i :=
  div_nonneg (P.cellMass_nonneg i) P.totalMass_nonneg

theorem sum_massWidth (hP : 0 < P.totalMass) : ∑ i, P.massWidth i = 1 := by
  change ∑ i, P.cellMass i / P.totalMass = 1
  rw [← Finset.sum_div, ← totalMass, div_self hP.ne']

theorem massRight_eq_sum (i : Fin P.size) : P.massRight i = ∑ j ∈ Finset.Iic i, P.massWidth j := by
  rw [massRight, massLeft, ← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self, add_comm]

theorem massRight_le_massLeft {i j : Fin P.size} (hij : i < j) : P.massRight i ≤ P.massLeft j := by
  rw [P.massRight_eq_sum, massLeft]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by
    intro k hk
    exact Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hk).trans_lt hij)) fun k _ _ => P.massWidth_nonneg k

theorem massCell_pairwiseDisjoint : Pairwise (Disjoint on P.massCell) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro u hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hi.2.trans_le (P.massRight_le_massLeft h)).not_ge hj.1.le
  · exact (hj.2.trans_le (P.massRight_le_massLeft h)).not_ge hi.1.le

theorem massCell_subset_unitInterval (hP : 0 < P.totalMass) (i : Fin P.size) :
    P.massCell i ⊆ Ioo (0 : ℝ) 1 := by
  intro u hu
  have hL : 0 ≤ P.massLeft i := Finset.sum_nonneg fun j _ => P.massWidth_nonneg j
  have hR : P.massRight i ≤ 1 := by
    rw [P.massRight_eq_sum, ← P.sum_massWidth hP]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => P.massWidth_nonneg j
  exact ⟨hL.trans_lt hu.1, hu.2.trans_le hR⟩

theorem volume_massCell (i : Fin P.size) : volume (P.massCell i) = ENNReal.ofReal (P.massWidth i) := by
  rw [massCell, Real.volume_Ioo, massRight, add_sub_cancel_left]

theorem volume_massCells (hP : 0 < P.totalMass) : volume (⋃ i, P.massCell i) = 1 := by
  rw [measure_iUnion P.massCell_pairwiseDisjoint (fun _ => measurableSet_Ioo), tsum_fintype]
  simp_rw [P.volume_massCell]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => P.massWidth_nonneg i), P.sum_massWidth hP, ENNReal.ofReal_one]

theorem volume_missing_massCells (hP : 0 < P.totalMass) :
    volume (Ioo (0 : ℝ) 1 \ ⋃ i, P.massCell i) = 0 := by
  have hSub : (⋃ i, P.massCell i) ⊆ Ioo (0 : ℝ) 1 := iUnion_subset (P.massCell_subset_unitInterval hP)
  rw [measure_diff hSub (MeasurableSet.iUnion (fun _ => measurableSet_Ioo)).nullMeasurableSet
    (by rw [P.volume_massCells hP]; exact ENNReal.one_ne_top),
    P.volume_massCells hP, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, tsub_self]

noncomputable def massPosition (i : Fin P.size) (u : ℝ) : ℝ :=
  P.left i + (u - P.massLeft i) * (P.totalMass / P.density i)

theorem density_pos_of_mem_massCell {i : Fin P.size} {u : ℝ} (hu : u ∈ P.massCell i) :
    0 < P.density i := by
  have hwidth : 0 < P.massWidth i := by
    have hh := hu.1.trans hu.2
    change P.massLeft i < P.massLeft i + P.massWidth i at hh
    linarith
  by_contra! h
  have hzero := le_antisymm h (P.density_nonneg i)
  simp [massWidth, cellMass, hzero] at hwidth

theorem massPosition_mem_cell (hP : 0 < P.totalMass) {i : Fin P.size} {u : ℝ}
    (hu : u ∈ P.massCell i) : P.massPosition i u ∈ P.cell i := by
  have hd := P.density_pos_of_mem_massCell hu
  have hs := div_pos hP hd
  have hm : P.massWidth i * (P.totalMass / P.density i) = P.right i - P.left i := by
    unfold massWidth cellMass
    field_simp [hP.ne', hd.ne']
  have h0 : 0 < (u - P.massLeft i) * (P.totalMass / P.density i) := mul_pos (sub_pos.mpr hu.1) hs
  have h1 : u - P.massLeft i < P.massWidth i := by
    have hh := hu.2
    change u < P.massLeft i + P.massWidth i at hh
    linarith
  have h2 := mul_lt_mul_of_pos_right h1 hs
  rw [hm] at h2
  unfold cell massPosition
  exact ⟨by linarith, by linarith⟩

theorem massPosition_lt (hP : 0 < P.totalMass) {i j : Fin P.size} {u v : ℝ}
    (hu : u ∈ P.massCell i) (hv : v ∈ P.massCell j) (huv : u < v) :
    P.massPosition i u < P.massPosition j v := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (P.massPosition_mem_cell hP hu).2.trans ((P.ordered hij).trans_lt (P.massPosition_mem_cell hP hv).1)
  · unfold massPosition
    exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right huv _)
      (div_pos hP (P.density_pos_of_mem_massCell hu))) _
  · exact False.elim ((hv.2.trans_le (P.massRight_le_massLeft hji)).not_ge (hu.1.trans huv).le)

end OrderedStepCells

end MathLibrary.GeometricMeasureTheory
