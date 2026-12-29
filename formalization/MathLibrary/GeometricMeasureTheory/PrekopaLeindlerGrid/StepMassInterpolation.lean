import MathLibrary.GeometricMeasureTheory.PrekopaLeindlerGrid.OrderedStepMass
import Mathlib.Analysis.MeanInequalities

namespace MathLibrary.GeometricMeasureTheory

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace OrderedStepCells

variable {f g : ℝ → ℝ} (P : OrderedStepCells f) (Q : OrderedStepCells g)

local notation "Pairs" => Fin P.size × Fin Q.size

noncomputable def commonLeft (ij : Pairs) : ℝ := max (P.massLeft ij.1) (Q.massLeft ij.2)

noncomputable def commonRight (ij : Pairs) : ℝ := min (P.massRight ij.1) (Q.massRight ij.2)

noncomputable def commonCell (ij : Pairs) : Set ℝ := Ioo (P.commonLeft Q ij) (P.commonRight Q ij)

noncomputable def commonWidth (ij : Pairs) : ℝ := max (P.commonRight Q ij - P.commonLeft Q ij) 0

theorem mem_commonCell {ij : Pairs} {u : ℝ} :
    u ∈ P.commonCell Q ij ↔ u ∈ P.massCell ij.1 ∧ u ∈ Q.massCell ij.2 := by
  simp only [commonCell, commonLeft, commonRight, massCell, mem_Ioo, max_lt_iff, lt_min_iff]
  tauto

theorem commonCell_pairwiseDisjoint : Pairwise (Disjoint on P.commonCell Q) := by
  intro ij kl hne
  rw [Function.onFun, Set.disjoint_left]
  intro u hu hv
  have hu' := (P.mem_commonCell Q).mp hu
  have hv' := (P.mem_commonCell Q).mp hv
  apply hne
  refine Prod.ext ?_ ?_
  · by_contra h
    exact Set.disjoint_left.mp (P.massCell_pairwiseDisjoint h) hu'.1 hv'.1
  · by_contra h
    exact Set.disjoint_left.mp (Q.massCell_pairwiseDisjoint h) hu'.2 hv'.2

theorem volume_commonCells (hP : 0 < P.totalMass) (hQ : 0 < Q.totalMass) :
    volume (⋃ ij, P.commonCell Q ij) = 1 := by
  let U := ⋃ ij, P.commonCell Q ij
  let I := Ioo (0 : ℝ) 1
  let UF := ⋃ i, P.massCell i
  let UG := ⋃ j, Q.massCell j
  have hU : U ⊆ I := by
    intro u hu
    obtain ⟨ij, hij⟩ := mem_iUnion.mp hu
    exact P.massCell_subset_unitInterval hP ij.1 ((P.mem_commonCell Q).mp hij).1
  have hOutside : I \ U ⊆ (I \ UF) ∪ (I \ UG) := by
    intro u hu
    by_cases hp : u ∈ UF
    · right
      exact ⟨hu.1, fun hq => by
        obtain ⟨i, hi⟩ := mem_iUnion.mp hp
        obtain ⟨j, hj⟩ := mem_iUnion.mp hq
        exact hu.2 (mem_iUnion.mpr ⟨(i, j), (P.mem_commonCell Q).mpr ⟨hi, hj⟩⟩)⟩
    · exact Or.inl ⟨hu.1, hp⟩
  have hNull : volume (I \ U) = 0 := measure_mono_null hOutside
    (measure_union_null (P.volume_missing_massCells hP) (Q.volume_missing_massCells hQ))
  have hMeas : MeasurableSet U := MeasurableSet.iUnion (fun _ => measurableSet_Ioo)
  have hTotal := measure_diff_add_inter (μ := (volume : Measure ℝ)) I hMeas
  rw [hNull, zero_add, inter_eq_right.mpr hU] at hTotal
  simpa [I, Real.volume_Ioo] using hTotal

theorem sum_commonWidth (hP : 0 < P.totalMass) (hQ : 0 < Q.totalMass) : ∑ ij, P.commonWidth Q ij = 1 := by
  have hNonneg (ij : Pairs) : 0 ≤ P.commonWidth Q ij := le_max_right _ _
  have h : ENNReal.ofReal (∑ ij, P.commonWidth Q ij) = 1 := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun ij _ => hNonneg ij)]
    have hCell (ij : Pairs) : ENNReal.ofReal (P.commonWidth Q ij) = volume (P.commonCell Q ij) := by
      simp [commonCell, commonWidth, Real.volume_Ioo]
    simp_rw [hCell]
    have hTotal := P.volume_commonCells Q hP hQ
    rw [measure_iUnion (P.commonCell_pairwiseDisjoint Q) (fun _ => measurableSet_Ioo), tsum_fintype] at hTotal
    exact hTotal
  simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun ij _ => hNonneg ij)] using congrArg ENNReal.toReal h

noncomputable def interpolation (t : ℝ) (ij : Pairs) (u : ℝ) : ℝ :=
  (1 - t) * P.massPosition ij.1 u + t * Q.massPosition ij.2 u

noncomputable def interpolationSlope (t : ℝ) (ij : Pairs) : ℝ :=
  (1 - t) * (P.totalMass / P.density ij.1) + t * (Q.totalMass / Q.density ij.2)

theorem interpolation_rise (t : ℝ) (ij : Pairs) (u v : ℝ) :
    P.interpolation Q t ij v - P.interpolation Q t ij u = (v - u) * P.interpolationSlope Q t ij := by
  unfold interpolation interpolationSlope massPosition
  ring

theorem interpolationSlope_pos (hP : 0 < P.totalMass) (hQ : 0 < Q.totalMass) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) {ij : Pairs} (hJ : (P.commonCell Q ij).Nonempty) :
    0 < P.interpolationSlope Q t ij := by
  obtain ⟨u, hu⟩ := hJ
  obtain ⟨hFu, hGu⟩ := (P.mem_commonCell Q).mp hu
  unfold interpolationSlope
  exact add_pos (mul_pos (sub_pos.mpr ht') (div_pos hP (P.density_pos_of_mem_massCell hFu)))
    (mul_pos ht (div_pos hQ (Q.density_pos_of_mem_massCell hGu)))

noncomputable def interpolationImage (t : ℝ) (ij : Pairs) : Set ℝ :=
  P.interpolation Q t ij '' P.commonCell Q ij

theorem interpolationImage_eq_Ioo {t : ℝ} (ij : Pairs) (hs : 0 < P.interpolationSlope Q t ij) :
    P.interpolationImage Q t ij = Ioo (P.interpolation Q t ij (P.commonLeft Q ij))
      (P.interpolation Q t ij (P.commonRight Q ij)) := by
  let z := P.interpolation Q t ij
  let l := P.commonLeft Q ij
  let r := P.commonRight Q ij
  let m := P.interpolationSlope Q t ij
  have hz (x y : ℝ) : z y - z x = (y - x) * m := P.interpolation_rise Q t ij x y
  have hStrict : StrictMono z := by
    intro u v huv
    have h := mul_pos (sub_pos.mpr huv) hs
    rw [← hz] at h
    exact sub_pos.mp h
  change z '' Ioo l r = Ioo (z l) (z r)
  ext a
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hStrict hu.1, hStrict hu.2⟩
  · intro ha
    let u := l + (a - z l) / m
    have hEq : z u = a := by
      have hProd : (u - l) * m = a - z l := by
        dsimp [u]
        rw [add_sub_cancel_left, div_mul_cancel₀ _ hs.ne']
      rw [← hz] at hProd
      linarith
    have hlu : l < u := hStrict.lt_iff_lt.mp (by rw [hEq]; exact ha.1)
    have hur : u < r := hStrict.lt_iff_lt.mp (by rw [hEq]; exact ha.2)
    exact ⟨u, ⟨hlu, hur⟩, hEq⟩

theorem measurableSet_interpolationImage (hP : 0 < P.totalMass) (hQ : 0 < Q.totalMass) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) (ij : Pairs) : MeasurableSet (P.interpolationImage Q t ij) := by
  rcases (P.commonCell Q ij).eq_empty_or_nonempty with h | h
  · simp [interpolationImage, h]
  · rw [P.interpolationImage_eq_Ioo Q ij (P.interpolationSlope_pos Q hP hQ ht ht' h)]
    exact measurableSet_Ioo

theorem interpolation_lt (hP : 0 < P.totalMass) (hQ : 0 < Q.totalMass) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) {ij kl : Pairs} {u v : ℝ}
    (hu : u ∈ P.commonCell Q ij) (hv : v ∈ P.commonCell Q kl) (huv : u < v) :
    P.interpolation Q t ij u < P.interpolation Q t kl v := by
  obtain ⟨hFu, hGu⟩ := (P.mem_commonCell Q).mp hu
  obtain ⟨hFv, hGv⟩ := (P.mem_commonCell Q).mp hv
  unfold interpolation
  exact add_lt_add (mul_lt_mul_of_pos_left (P.massPosition_lt hP hFu hFv huv) (sub_pos.mpr ht'))
    (mul_lt_mul_of_pos_left (Q.massPosition_lt hQ hGu hGv huv) ht)

theorem interpolationImage_pairwiseDisjoint (hP : 0 < P.totalMass) (hQ : 0 < Q.totalMass) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) : Pairwise (Disjoint on P.interpolationImage Q t) := by
  intro ij kl hne
  rw [Function.onFun, Set.disjoint_left]
  rintro a ⟨u, hu, hzu⟩ ⟨v, hv, hzv⟩
  rcases lt_trichotomy u v with huv | rfl | hvu
  · exact (P.interpolation_lt Q hP hQ ht ht' hu hv huv).ne (hzu.trans hzv.symm)
  · exact Set.disjoint_left.mp (P.commonCell_pairwiseDisjoint Q hne) hu hv
  · exact (P.interpolation_lt Q hP hQ ht ht' hv hu hvu).ne (hzv.trans hzu.symm)

theorem ge_interpolation_cell_constant {h : ℝ → ℝ} {t : ℝ}
    (hPoint : ∀ x y : ℝ, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y))
    {ij : Pairs} {a : ℝ} (hP : 0 < P.totalMass) (hQ : 0 < Q.totalMass)
    (ha : a ∈ P.interpolationImage Q t ij) :
    P.density ij.1 ^ (1 - t) * Q.density ij.2 ^ t ≤ h a := by
  obtain ⟨u, hu, rfl⟩ := ha
  obtain ⟨hFu, hGu⟩ := (P.mem_commonCell Q).mp hu
  have hF := P.eq_on_cell ij.1 (P.massPosition_mem_cell hP hFu)
  have hG := Q.eq_on_cell ij.2 (Q.massPosition_mem_cell hQ hGu)
  simpa only [hF, hG] using hPoint (P.massPosition ij.1 u) (Q.massPosition ij.2 u)

/-- One true interpolation image contributes at least its normalized mass width
multiplied by the weighted geometric mean of the two total masses. -/
theorem integral_interpolationImage_ge {h : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hP : 0 < P.totalMass) (hQ : 0 < Q.totalMass) (hInt : Integrable h (volume : Measure ℝ))
    (hPoint : ∀ x y : ℝ, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) (ij : Pairs) :
    (P.totalMass ^ (1 - t) * Q.totalMass ^ t) * P.commonWidth Q ij ≤
      ∫ a in P.interpolationImage Q t ij, h a := by
  let l := P.commonLeft Q ij
  let r := P.commonRight Q ij
  let z := P.interpolation Q t ij
  let m := P.interpolationSlope Q t ij
  let c := P.density ij.1
  let d := Q.density ij.2
  by_cases hJ : l < r
  · have hNonempty : (P.commonCell Q ij).Nonempty := nonempty_Ioo.mpr hJ
    have hm : 0 < m := P.interpolationSlope_pos Q hP hQ ht ht' hNonempty
    obtain ⟨u, hu⟩ := hNonempty
    obtain ⟨hFu, hGu⟩ := (P.mem_commonCell Q).mp hu
    have hc : 0 < c := P.density_pos_of_mem_massCell hFu
    have hd : 0 < d := Q.density_pos_of_mem_massCell hGu
    have hLen : z r - z l = (r - l) * m := P.interpolation_rise Q t ij l r
    have hLenPos : 0 ≤ z r - z l := by rw [hLen]; exact mul_nonneg (sub_nonneg.mpr hJ.le) hm.le
    have hWidth : P.commonWidth Q ij = r - l := max_eq_left (sub_nonneg.mpr hJ.le)
    have hAMGM : (P.totalMass / c) ^ (1 - t) * (Q.totalMass / d) ^ t ≤ m :=
      Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr ht'.le) ht.le
        (div_nonneg hP.le hc.le) (div_nonneg hQ.le hd.le) (by ring)
    have hWeighted : P.totalMass ^ (1 - t) * Q.totalMass ^ t ≤ (c ^ (1 - t) * d ^ t) * m := by
      have hCancelC : c * (P.totalMass / c) = P.totalMass := by field_simp
      have hCancelD : d * (Q.totalMass / d) = Q.totalMass := by field_simp
      calc
        _ = (c * (P.totalMass / c)) ^ (1 - t) * (d * (Q.totalMass / d)) ^ t := by rw [hCancelC, hCancelD]
        _ = (c ^ (1 - t) * d ^ t) * ((P.totalMass / c) ^ (1 - t) * (Q.totalMass / d) ^ t) := by
          rw [Real.mul_rpow hc.le (div_nonneg hP.le hc.le), Real.mul_rpow hd.le (div_nonneg hQ.le hd.le)]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hAMGM
          (mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hd.le _))
    have hImg : P.interpolationImage Q t ij = Ioo (z l) (z r) := P.interpolationImage_eq_Ioo Q ij hm
    calc
      _ ≤ ((c ^ (1 - t) * d ^ t) * m) * (r - l) := by
        rw [hWidth]
        exact mul_le_mul_of_nonneg_right hWeighted (sub_nonneg.mpr hJ.le)
      _ = (z r - z l) * (c ^ (1 - t) * d ^ t) := by rw [hLen]; ring
      _ = ∫ _ in Ioo (z l) (z r), c ^ (1 - t) * d ^ t := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal hLenPos, smul_eq_mul]
      _ ≤ _ := by
        rw [hImg]
        refine setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Ioo])) hInt.integrableOn
          measurableSet_Ioo fun a ha => ?_
        exact P.ge_interpolation_cell_constant Q hPoint hP hQ (hImg.symm ▸ ha)
  · have hEmpty : P.commonCell Q ij = ∅ := Ioo_eq_empty hJ
    rw [interpolationImage, hEmpty, image_empty, setIntegral_empty]
    have hW : P.commonWidth Q ij = 0 := max_eq_right (sub_nonpos.mpr (not_lt.mp hJ))
    rw [hW, mul_zero]

include P Q in
/-- The one-dimensional mass interpolation inequality for ordered interval
representatives. Only the omitted mass cut points can be discarded.

Math Workspace anchor: h-209adae5d596b7c3
-/
theorem integral_rpow_mul_le_of_ordered_step_cells {h : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hInt : Integrable h (volume : Measure ℝ)) (hNonneg : ∀ x, 0 ≤ h x)
    (hPoint : ∀ x y : ℝ, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) :
    (∫ x, f x) ^ (1 - t) * (∫ x, g x) ^ t ≤ ∫ x, h x := by
  rw [P.integral_eq_totalMass, Q.integral_eq_totalMass]
  by_cases hP : P.totalMass = 0
  · rw [hP, Real.zero_rpow (sub_pos.mpr ht').ne', zero_mul]
    exact integral_nonneg hNonneg
  by_cases hQ : Q.totalMass = 0
  · rw [hQ, Real.zero_rpow ht.ne', mul_zero]
    exact integral_nonneg hNonneg
  have hPA : 0 < P.totalMass := lt_of_le_of_ne P.totalMass_nonneg (fun h => hP h.symm)
  have hQB : 0 < Q.totalMass := lt_of_le_of_ne Q.totalMass_nonneg (fun h => hQ h.symm)
  let k := P.totalMass ^ (1 - t) * Q.totalMass ^ t
  calc
    _ = ∑ ij, k * P.commonWidth Q ij := by rw [← Finset.mul_sum, P.sum_commonWidth Q hPA hQB, mul_one]
    _ ≤ ∑ ij, ∫ a in P.interpolationImage Q t ij, h a :=
      Finset.sum_le_sum fun ij _ => P.integral_interpolationImage_ge Q ht ht' hPA hQB hInt hPoint ij
    _ = ∫ a in ⋃ ij, P.interpolationImage Q t ij, h a :=
      (integral_iUnion_fintype (P.measurableSet_interpolationImage Q hPA hQB ht ht')
        (P.interpolationImage_pairwiseDisjoint Q hPA hQB ht ht') fun _ => hInt.integrableOn).symm
    _ ≤ _ := setIntegral_le_integral hInt (Eventually.of_forall hNonneg)

end OrderedStepCells

end MathLibrary.GeometricMeasureTheory
