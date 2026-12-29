import MathLibrary.GeometricMeasureTheory.HausdorffCore.DiameterCutoff
import Mathlib.Data.Set.Finite.Basic

namespace MathLibrary.GeometricMeasureTheory

open Set Metric MeasureTheory
open scoped ENNReal

local notation "HZero" => OuterMeasure.mkMetric'.pre
  (fun U : Set _ => ediam U ^ (0 : ℝ))

/-- At exponent zero, a nonempty singleton has unit cost even at zero cutoff. -/
theorem hausdorff_zero_content_singleton {X : Type*} [EMetricSpace X] (δ : ℝ≥0∞) (x : X) :
    HZero δ ({x} : Set X) = 1 := by
  have hDirac : OuterMeasure.dirac x ≤ HZero δ := by
    apply OuterMeasure.mkMetric'.le_pre.2
    intro U _
    by_cases h : x ∈ U <;> simp [OuterMeasure.dirac_apply, h]
  apply le_antisymm
  · simpa only [ENNReal.rpow_zero] using
      (OuterMeasure.mkMetric'.pre_le (r := δ) (m := fun U : Set X => ediam U ^ (0 : ℝ))
        (s := {x}) (by rw [ediam_singleton]; exact zero_le _))
  · simpa [OuterMeasure.dirac_apply] using hDirac ({x} : Set X)

/-- A finite family of points separated at the given cutoff costs one unit per point.

Math Workspace anchor: h-4a486f64e2a4e570
-/
theorem hausdorff_zero_content_finset_of_separated {X : Type*} [EMetricSpace X]
    (δ : ℝ≥0∞) (S : Finset X)
    (hFar : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ < edist x y) :
    HZero δ (S : Set X) = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have hPrev (u : X) (hu : u ∈ T) (v : X) (hv : v ∈ T) (hne : u ≠ v) :=
      hFar u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv) hne
    have hSep : ∀ u ∈ ({x} : Set X), ∀ v ∈ (T : Set X), δ < edist u v := by
      intro u hu v hv
      have hux := Set.mem_singleton_iff.1 hu
      subst u
      exact hFar x (Finset.mem_insert_self _ _) v (Finset.mem_insert_of_mem hv)
        (fun e => hx (e.symm ▸ hv))
    rw [Finset.coe_insert, ← Set.singleton_union,
      diameter_cutoff_union_of_separated (fun U => ediam U ^ (0 : ℝ)) hSep,
      hausdorff_zero_content_singleton, ih hPrev, Finset.card_insert_of_notMem hx]
    push_cast
    exact add_comm _ _

/-- The exact two-point cutoff exhibits the jump at the distance between the points.

Math Workspace anchor: h-4a486f64e2a4e570
-/
theorem hausdorff_zero_content_pair {X : Type*} [EMetricSpace X] (δ : ℝ≥0∞) (x y : X) :
    HZero δ ({x, y} : Set X) = if edist x y ≤ δ then 1 else 2 := by
  classical
  by_cases h : edist x y ≤ δ
  · rw [if_pos h]
    apply le_antisymm
    · have hCover : ediam ({x, y} : Set X) ≤ δ := by simpa only [ediam_pair] using h
      simpa only [ENNReal.rpow_zero] using
        (OuterMeasure.mkMetric'.pre_le (m := fun U : Set X => ediam U ^ (0 : ℝ)) hCover)
    · rw [← hausdorff_zero_content_singleton δ x]
      exact measure_mono (by simp)
  · have hSep : ∀ u ∈ ({x} : Set X), ∀ v ∈ ({y} : Set X), δ < edist u v := by
      intro u hu v hv
      rw [Set.mem_singleton_iff.1 hu, Set.mem_singleton_iff.1 hv]
      exact lt_of_not_ge h
    rw [if_neg h, ← Set.singleton_union,
      diameter_cutoff_union_of_separated (fun U => ediam U ^ (0 : ℝ)) hSep,
      hausdorff_zero_content_singleton, hausdorff_zero_content_singleton]
    norm_num

/-- Unnormalized exponent zero Hausdorff measure counts finite sets.

Math Workspace anchor: h-4a486f64e2a4e570
-/
theorem hausdorff_measure_zero_finset {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (S : Finset X) : μH[0] (S : Set X) = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,
      measure_union (Set.disjoint_singleton_left.2 (by simpa using hx)) T.finite_toSet.measurableSet,
      Measure.hausdorffMeasure_zero_singleton, ih, Finset.card_insert_of_notMem hx]
    push_cast
    exact add_comm _ _

/-- Infinite sets have infinite unnormalized exponent zero Hausdorff measure.

Math Workspace anchor: h-4a486f64e2a4e570
-/
theorem hausdorff_measure_zero_of_infinite {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {E : Set X} (hE : E.Infinite) : μH[0] E = ∞ := by
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun n => ?_
  obtain ⟨S, hSubset, hCard⟩ := hE.exists_subset_card_eq n
  rw [← hCard, ← hausdorff_measure_zero_finset S]
  exact measure_mono hSubset

end MathLibrary.GeometricMeasureTheory
