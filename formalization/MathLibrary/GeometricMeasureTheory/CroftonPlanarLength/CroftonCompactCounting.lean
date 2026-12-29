import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Maps.Proper.Basic

namespace MathLibrary.GeometricMeasureTheory

open Set
open scoped ENNReal

def compactLevelFiber {X : Type*} (F : ℝ × X → ℝ) (K : Set X) (p : ℝ × ℝ) : Set X :=
  {x ∈ K | F (p.1, x) = p.2}

/-- A finite count threshold for a continuous family on a compact metric set
is witnessed by separated tuples. Each fixed separation gives a closed
projection because the tuple space is compact. -/
theorem compact_level_count_superlevel_closed_union {X : Type*} [MetricSpace X] [Nonempty X]
    {K : Set X} (hK : IsCompact K) {F : ℝ × X → ℝ} (hF : Continuous F) (k : ℕ) :
    ∃ C : ℕ → Set (ℝ × ℝ), (∀ n, IsClosed (C n)) ∧
      {p : ℝ × ℝ | ((k + 1 : ℕ) : ℕ∞) ≤ (compactLevelFiber F K p).encard} = ⋃ n, C n := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Tuple := Fin (k + 1) → K
  let Witness (n : ℕ) : Set ((ℝ × ℝ) × Tuple) :=
    {w | (∀ i, F (w.1.1, (w.2 i : X)) = w.1.2) ∧
      ∀ i j, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (w.2 i : X) (w.2 j : X)}
  have hCoord (i : Fin (k + 1)) : Continuous (fun w : (ℝ × ℝ) × Tuple => (w.2 i : X)) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  have hClosed (n : ℕ) : IsClosed (Witness n) := by
    have hLevel : IsClosed {w : (ℝ × ℝ) × Tuple | ∀ i, F (w.1.1, (w.2 i : X)) = w.1.2} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_eq (hF.comp (continuous_fst.fst.prodMk (hCoord i)))
        continuous_fst.snd
    have hSeparated : IsClosed {w : (ℝ × ℝ) × Tuple |
        ∀ i j, i ≠ j → 1 / ((n : ℝ) + 1) ≤ dist (w.2 i : X) (w.2 j : X)} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((hCoord i).dist (hCoord j))
    exact hLevel.inter hSeparated
  have hCount : (univ : Set (Fin (k + 1))).encard = ((k + 1 : ℕ) : ℕ∞) := by
    rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  refine ⟨fun n => Prod.fst '' Witness n, fun n => isClosedMap_fst_of_compactSpace _ (hClosed n), ?_⟩
  ext p
  constructor
  · intro hp
    have hEnough : (univ : Set (Fin (k + 1))).encard ≤ (compactLevelFiber F K p).encard :=
      hCount ▸ hp
    have hFinite : (univ : Set (Fin (k + 1))).Finite := finite_univ
    obtain ⟨x, hx, hInjective⟩ := hFinite.exists_injOn_of_encard_le hEnough
    have hProperties (i : Fin (k + 1)) : x i ∈ K ∧ F (p.1, x i) = p.2 := hx (mem_univ i)
    let xs (i : Fin (k + 1)) : K := ⟨x i, (hProperties i).1⟩
    let gap (i : Fin (k + 1) × Fin (k + 1)) : ℝ :=
      if i.1 = i.2 then 1 else dist (x i.1) (x i.2)
    have hGap (i : Fin (k + 1) × Fin (k + 1)) : 0 < gap i := by
      by_cases h : i.1 = i.2
      · simp [gap, h]
      · simpa only [gap, if_neg h] using dist_pos.mpr ((injOn_univ.mp hInjective).ne h)
    obtain ⟨i, _, hMinimum⟩ := Finset.exists_min_image Finset.univ gap Finset.univ_nonempty
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hGap i)
    refine mem_iUnion.2 ⟨n, ⟨(p, xs), ⟨fun j => (hProperties j).2, ?_⟩, rfl⟩⟩
    intro l j h
    exact hn.le.trans (by simpa only [gap, if_neg h] using hMinimum (l, j) (Finset.mem_univ (l, j)))
  · intro hp
    obtain ⟨n, ⟨q, xs⟩, hx, rfl⟩ := mem_iUnion.1 hp
    have hMap : MapsTo (fun i : Fin (k + 1) => (xs i : X)) univ (compactLevelFiber F K q) :=
      fun i _ => ⟨(xs i).property, hx.1 i⟩
    have hInj : InjOn (fun i : Fin (k + 1) => (xs i : X)) univ := by
      intro i _ j _ hEqual
      by_contra hNe
      have hGap := hx.2 i j hNe
      change 1 / ((n : ℝ) + 1) ≤ dist (xs i : X) (xs j : X) at hGap
      change (xs i : X) = (xs j : X) at hEqual
      rw [hEqual, dist_self] at hGap
      exact (not_le.mpr (by positivity : 0 < 1 / ((n : ℝ) + 1))) hGap
    exact hCount ▸ encard_le_encard_of_injOn hMap hInj

/-- The actual extended count of level points in a compact metric set is
jointly Borel measurable in the parameter and level. -/
theorem measurable_compact_level_count {X : Type*} [MetricSpace X] [Nonempty X]
    {K : Set X} (hK : IsCompact K) {F : ℝ × X → ℝ} (hF : Continuous F) :
    Measurable (fun p : ℝ × ℝ => ({x ∈ K | F (p.1, x) = p.2}).encard.toENNReal) := by
  let count (p : ℝ × ℝ) : ℕ∞ := (compactLevelFiber F K p).encard
  have hSuperlevel (n : ℕ) : MeasurableSet {p : ℝ × ℝ | (n : ℕ∞) ≤ count p} := by
    cases n with
    | zero => simpa only [Nat.cast_zero, zero_le, setOf_true] using MeasurableSet.univ
    | succ n =>
      obtain ⟨C, hClosed, hUnion⟩ := compact_level_count_superlevel_closed_union hK hF n
      change MeasurableSet {p : ℝ × ℝ | ((n + 1 : ℕ) : ℕ∞) ≤ (compactLevelFiber F K p).encard}
      rw [hUnion]
      exact MeasurableSet.iUnion fun i => (hClosed i).measurableSet
  have hMeas : Measurable count := by
    refine ENat.measurable_iff.2 fun n => ?_
    have hFiber : count ⁻¹' {(n : ℕ∞)} =
        {p : ℝ × ℝ | (n : ℕ∞) ≤ count p} \
          {p : ℝ × ℝ | ((n + 1 : ℕ) : ℕ∞) ≤ count p} := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, mem_diff, mem_setOf_eq,
        Nat.cast_succ, ENat.add_one_le_iff (ENat.coe_ne_top n), not_lt]
      exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
    rw [hFiber]
    exact (hSuperlevel n).diff (hSuperlevel (n + 1))
  exact Measurable.of_discrete.comp hMeas

/-- The count of an increasing union is the supremum of the counts.
Each finite set of witnesses occurs at a common index. -/
theorem encard_iUnion_nat_of_monotone {X : Type*} [Nonempty X] (S : ℕ → Set X) (hS : Monotone S) :
    (⋃ n, S n).encard = ⨆ n, (S n).encard := by
  classical
  apply le_antisymm
  · apply ENat.forall_natCast_le_iff_le.1
    intro m hm
    have hSize : (univ : Set (Fin m)).encard = (m : ℕ∞) := by
      rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    have hFinite : (univ : Set (Fin m)).Finite := finite_univ
    have hEnough : (univ : Set (Fin m)).encard ≤ (⋃ n, S n).encard := hSize ▸ hm
    obtain ⟨x, hx, hInj⟩ := hFinite.exists_injOn_of_encard_le hEnough
    have hIndices (i : Fin m) : ∃ n : ℕ, x i ∈ S n := mem_iUnion.1 (hx (mem_univ i))
    choose indices hIndices using hIndices
    let N := Finset.univ.sup indices
    have hAtN : MapsTo x univ (S N) :=
      fun i _ => hS (Finset.le_sup (f := indices) (Finset.mem_univ i)) (hIndices i)
    have hAtMost : (m : ℕ∞) ≤ (S N).encard := hSize ▸ encard_le_encard_of_injOn hAtN hInj
    exact hAtMost.trans (le_iSup (fun j => (S j).encard) N)
  · exact iSup_le fun n => encard_mono (subset_iUnion S n)

end MathLibrary.GeometricMeasureTheory
