import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact

namespace MathLibrary.Analysis

open Set
open scoped ENNReal

private theorem exists_reciprocal_separation {ι : Type*} [Fintype ι] (v : ι → ℝ)
    (hv : Function.Injective v) :
    ∃ n : ℕ, ∀ i j : ι, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (v i) (v j) := by
  classical
  have pairBound (p : ι × ι) :
      ∃ n : ℕ, p.1 ≠ p.2 → 1 / ((n : ℝ) + 1) ≤ dist (v p.1) (v p.2) := by
    by_cases h : p.1 = p.2
    · exact ⟨0, fun hNe => (hNe h).elim⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.mpr (hv.ne h))
      exact ⟨n, fun _ => hn.le⟩
  choose index hIndex using pairBound
  refine ⟨Finset.univ.sup index, ?_⟩
  intro i j hNe
  have hBound : index (i, j) ≤ Finset.univ.sup index :=
    Finset.le_sup (f := index) (Finset.mem_univ (i, j))
  have denominatorPositive : 0 < (index (i, j) : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have denominatorLe : (index (i, j) : ℝ) + 1 ≤ (↑(Finset.univ.sup index) : ℝ) + 1 :=
    add_le_add (Nat.cast_le.mpr hBound) le_rfl
  exact (one_div_le_one_div_of_le denominatorPositive denominatorLe).trans
    (hIndex (i, j) hNe)

/-- A positive finite superlevel of the level-set multiplicity of a continuous
function on a closed real interval is a countable union of compact sets. -/
theorem exists_compact_union_level_multiplicity_superlevel_succ
    {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) (k : ℕ) :
    ∃ K : ℕ → Set ℝ, (∀ n, IsCompact (K n)) ∧
      {y : ℝ | ((k + 1 : ℕ) : ℕ∞) ≤ ({t ∈ Icc a b | f t = y}).encard} =
        ⋃ n : ℕ, K n := by
  classical
  let imageValue (v : Fin (k + 1) → Icc a b) : ℝ := f (v 0)
  let witnesses (n : ℕ) : Set (Fin (k + 1) → Icc a b) :=
    {v | (∀ i, f (v i) = imageValue v) ∧
      ∀ i j, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (v i) (v j)}
  have restrictedContinuous : Continuous (fun t : Icc a b => f t) := hf.restrict
  have imageContinuous : Continuous imageValue :=
    restrictedContinuous.comp (continuous_apply 0)
  have witnessCompact (n : ℕ) : IsCompact (witnesses n) := by
    have equalValues :
        IsClosed {v : Fin (k + 1) → Icc a b | ∀ i, f (v i) = imageValue v} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun i =>
        isClosed_eq (restrictedContinuous.comp (continuous_apply i)) imageContinuous
    have separatedPoints : IsClosed {v : Fin (k + 1) → Icc a b |
        ∀ i j, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (v i) (v j)} := by
      simp only [setOf_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))
    exact (equalValues.inter separatedPoints).isCompact
  have univCard : (univ : Set (Fin (k + 1))).encard = ((k + 1 : ℕ) : ℕ∞) := by
    rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  refine ⟨fun n => imageValue '' witnesses n, fun n => (witnessCompact n).image imageContinuous, ?_⟩
  ext y
  constructor
  · intro hy
    change ((k + 1 : ℕ) : ℕ∞) ≤ ({t ∈ Icc a b | f t = y}).encard at hy
    have enoughPoints : (univ : Set (Fin (k + 1))).encard ≤
        ({t ∈ Icc a b | f t = y}).encard := by simpa only [univCard] using hy
    obtain ⟨points, hPoints, hInj⟩ :=
      (finite_univ : (univ : Set (Fin (k + 1))).Finite).exists_injOn_of_encard_le enoughPoints
    have pointProperties (i : Fin (k + 1)) : points i ∈ Icc a b ∧ f (points i) = y :=
      hPoints (mem_univ i)
    let v (i : Fin (k + 1)) : Icc a b := ⟨points i, (pointProperties i).1⟩
    obtain ⟨n, hSep⟩ := exists_reciprocal_separation points (injOn_univ.mp hInj)
    have hv : v ∈ witnesses n :=
      ⟨fun i => (pointProperties i).2.trans (pointProperties 0).2.symm, hSep⟩
    exact mem_iUnion.mpr ⟨n, v, hv, (pointProperties 0).2⟩
  · intro hy
    obtain ⟨n, v, hv, hValue⟩ := mem_iUnion.mp hy
    have hMap : MapsTo (fun i : Fin (k + 1) => (v i : ℝ))
        univ {t ∈ Icc a b | f t = y} := fun i _ => ⟨(v i).property, (hv.1 i).trans hValue⟩
    have hInj : InjOn (fun i : Fin (k + 1) => (v i : ℝ)) univ := by
      intro i _ j _ hEqual
      by_contra hNe
      have hSep := hv.2 i j hNe
      have hSubtype : v i = v j := Subtype.ext hEqual
      rw [hSubtype, dist_self] at hSep
      exact (not_le.mpr (one_div_pos.mpr
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))) hSep
    change ((k + 1 : ℕ) : ℕ∞) ≤ ({t ∈ Icc a b | f t = y}).encard
    simpa only [univCard] using encard_le_encard_of_injOn hMap hInj

/-- Multiplicity counts all points of a fiber, using infinity for an infinite
fiber. Its extended nonnegative real value is measurable. -/
theorem measurable_level_multiplicity
    {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) :
    Measurable (fun y : ℝ => (({t ∈ Icc a b | f t = y}).encard).toENNReal) := by
  let count : ℝ → ℕ∞ := fun y => ({t ∈ Icc a b | f t = y}).encard
  have measurableSuperlevel (n : ℕ) : MeasurableSet {y : ℝ | (n : ℕ∞) ≤ count y} := by
    cases n with
    | zero => simpa only [Nat.cast_zero, zero_le, setOf_true] using MeasurableSet.univ
    | succ n =>
      change MeasurableSet {y : ℝ | ((n + 1 : ℕ) : ℕ∞) ≤ ({t ∈ Icc a b | f t = y}).encard}
      obtain ⟨K, hCompact, hCover⟩ := exists_compact_union_level_multiplicity_superlevel_succ hf n
      rw [hCover]
      exact MeasurableSet.iUnion fun i => (hCompact i).isClosed.measurableSet
  have measurableCount : Measurable count := by
    refine ENat.measurable_iff.2 fun n => ?_
    have singletonFiber : count ⁻¹' {(n : ℕ∞)} =
        {y : ℝ | (n : ℕ∞) ≤ count y} \ {y : ℝ | ((n + 1 : ℕ) : ℕ∞) ≤ count y} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_diff, mem_setOf_eq,
        Nat.cast_succ, ENat.add_one_le_iff (ENat.coe_ne_top n), not_lt]
      exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
    rw [singletonFiber]
    exact (measurableSuperlevel n).diff (measurableSuperlevel (n + 1))
  exact Measurable.of_discrete.comp measurableCount

end MathLibrary.Analysis
