import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Order.Compact

namespace MathLibrary.Analysis

open Set
open scoped ENNReal

/-- Each positive finite superlevel of the parameterized multiplicity is a
countable union of closed sets in the parameter-level plane. -/
theorem exists_closed_union_parameterized_level_multiplicity_superlevel_succ
    {F : ℝ × ℝ → ℝ} {a b : ℝ} (hF : ContinuousOn F (univ ×ˢ Icc a b)) (k : ℕ) :
    ∃ C : ℕ → Set (ℝ × ℝ), (∀ n, IsClosed (C n)) ∧
      {p : ℝ × ℝ | ((k + 1 : ℕ) : ℕ∞) ≤
        ({t ∈ Icc a b | F (p.1, t) = p.2}).encard} = ⋃ n : ℕ, C n := by
  classical
  let Tuple := Fin (k + 1) → Icc a b
  let witnesses (n : ℕ) : Set ((ℝ × ℝ) × Tuple) :=
    {w | (∀ i, F (w.1.1, w.2 i) = w.1.2) ∧
      ∀ i j, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (w.2 i) (w.2 j)}
  have tupleCoordinate (i : Fin (k + 1)) :
      Continuous (fun w : (ℝ × ℝ) × Tuple => w.2 i) :=
    (continuous_apply i).comp continuous_snd
  have measurement (i : Fin (k + 1)) :
      Continuous (fun w : (ℝ × ℝ) × Tuple => F (w.1.1, w.2 i)) :=
    hF.comp_continuous (continuous_fst.fst.prodMk (tupleCoordinate i).subtype_val)
      (fun w => ⟨mem_univ _, (w.2 i).property⟩)
  have witnessClosed (n : ℕ) : IsClosed (witnesses n) := by
    have hasLevel : IsClosed {w : (ℝ × ℝ) × Tuple | ∀ i, F (w.1.1, w.2 i) = w.1.2} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_eq (measurement i) continuous_fst.snd
    have separated : IsClosed {w : (ℝ × ℝ) × Tuple |
        ∀ i j, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (w.2 i) (w.2 j)} := by
      simp only [setOf_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le continuous_const ((tupleCoordinate i).dist (tupleCoordinate j))
    exact hasLevel.inter separated
  have projectionClosed : IsClosedMap (Prod.fst : (ℝ × ℝ) × Tuple → ℝ × ℝ) :=
    isClosedMap_fst_of_compactSpace
  have univCard : (univ : Set (Fin (k + 1))).encard = ((k + 1 : ℕ) : ℕ∞) := by
    rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  refine ⟨fun n => Prod.fst '' witnesses n, fun n => projectionClosed _ (witnessClosed n), ?_⟩
  ext p
  constructor
  · intro hp
    have enoughPoints : (univ : Set (Fin (k + 1))).encard ≤
        ({t ∈ Icc a b | F (p.1, t) = p.2}).encard := by
      rw [univCard]
      exact hp
    obtain ⟨points, hPoints, hInj⟩ :=
      (finite_univ : (univ : Set (Fin (k + 1))).Finite).exists_injOn_of_encard_le enoughPoints
    have pointProperties (i : Fin (k + 1)) : points i ∈ Icc a b ∧ F (p.1, points i) = p.2 :=
      hPoints (mem_univ i)
    let v (i : Fin (k + 1)) : Icc a b := ⟨points i, (pointProperties i).1⟩
    let gap (pair : Fin (k + 1) × Fin (k + 1)) : ℝ :=
      if pair.1 = pair.2 then 1 else dist (points pair.1) (points pair.2)
    have gapPositive (pair : Fin (k + 1) × Fin (k + 1)) : 0 < gap pair := by
      by_cases h : pair.1 = pair.2
      · simp [gap, h]
      · simpa only [gap, if_neg h] using dist_pos.mpr ((injOn_univ.mp hInj).ne h)
    obtain ⟨pair, _, hMin⟩ := Finset.exists_min_image Finset.univ gap Finset.univ_nonempty
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (gapPositive pair)
    refine mem_iUnion.mpr ⟨n, (p, v), ⟨fun i => (pointProperties i).2, ?_⟩, rfl⟩
    intro i j hij
    exact hn.le.trans (by simpa only [gap, if_neg hij] using hMin (i, j) (Finset.mem_univ (i, j)))
  · intro hp
    obtain ⟨n, ⟨p', v⟩, hv, heq⟩ := mem_iUnion.mp hp
    change p' = p at heq
    subst p'
    have hMap : MapsTo (fun i : Fin (k + 1) => (v i : ℝ))
        univ {t ∈ Icc a b | F (p.1, t) = p.2} := fun i _ => ⟨(v i).property, hv.1 i⟩
    have hInj : InjOn (fun i : Fin (k + 1) => (v i : ℝ)) univ := by
      intro i _ j _ hEqual
      by_contra hNe
      have hSep := hv.2 i j hNe
      change 1 / ((n : ℝ) + 1) ≤ dist (v i) (v j) at hSep
      have hSubtype : v i = v j := Subtype.ext hEqual
      rw [hSubtype, dist_self] at hSep
      exact (not_le.mpr (one_div_pos.mpr
        (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))) hSep
    change ((k + 1 : ℕ) : ℕ∞) ≤ ({t ∈ Icc a b | F (p.1, t) = p.2}).encard
    simpa only [univCard] using encard_le_encard_of_injOn hMap hInj

/-- The extended count of points in the level fiber of a continuous family
on a closed time interval is jointly measurable in parameter and level. -/
theorem measurable_parameterized_level_multiplicity
    {F : ℝ × ℝ → ℝ} {a b : ℝ} (hF : ContinuousOn F (univ ×ˢ Icc a b)) :
    Measurable (fun p : ℝ × ℝ => (({t ∈ Icc a b | F (p.1, t) = p.2}).encard).toENNReal) := by
  let count (p : ℝ × ℝ) : ℕ∞ := ({t ∈ Icc a b | F (p.1, t) = p.2}).encard
  have measurableSuperlevel (n : ℕ) : MeasurableSet {p : ℝ × ℝ | (n : ℕ∞) ≤ count p} := by
    cases n with
    | zero => simpa only [Nat.cast_zero, zero_le, setOf_true] using MeasurableSet.univ
    | succ n =>
      change MeasurableSet {p : ℝ × ℝ | ((n + 1 : ℕ) : ℕ∞) ≤
        ({t ∈ Icc a b | F (p.1, t) = p.2}).encard}
      obtain ⟨C, hClosed, hCover⟩ := exists_closed_union_parameterized_level_multiplicity_superlevel_succ hF n
      rw [hCover]
      exact MeasurableSet.iUnion fun i => (hClosed i).measurableSet
  have measurableCount : Measurable count := by
    refine ENat.measurable_iff.2 fun n => ?_
    have singletonFiber : count ⁻¹' {(n : ℕ∞)} =
        {p : ℝ × ℝ | (n : ℕ∞) ≤ count p} \
          {p : ℝ × ℝ | ((n + 1 : ℕ) : ℕ∞) ≤ count p} := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_diff, mem_setOf_eq,
        Nat.cast_succ, ENat.add_one_le_iff (ENat.coe_ne_top n), not_lt]
      exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
    rw [singletonFiber]
    exact (measurableSuperlevel n).diff (measurableSuperlevel (n + 1))
  exact Measurable.of_discrete.comp measurableCount

end MathLibrary.Analysis
