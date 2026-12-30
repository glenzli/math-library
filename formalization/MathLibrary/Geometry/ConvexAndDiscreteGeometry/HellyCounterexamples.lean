import MathLibrary.Geometry.ConvexAndDiscreteGeometry.ProjectionExamples

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set Filter
open scoped Topology

noncomputable section

/--
The rays [n,∞) of the first counterexample, reindexed by n + 1.
Math Workspace anchor: h-dbedd994b2dcd21c
-/
def escapingRays (n : ℕ) : Set ℝ := Ici ((n : ℝ) + 1)

/--
Every nonempty finite intersection is the ray whose endpoint
is the largest selected endpoint.
Math Workspace anchor: h-dbedd994b2dcd21c
-/
theorem escapingRays_finite_intersection {s : Finset ℕ} (hs : s.Nonempty) :
    (⋂ n ∈ s, escapingRays n) = Ici ((s.max' hs : ℝ) + 1) := by
  ext x
  rw [mem_iInter₂]
  constructor
  · intro hx
    exact hx (s.max' hs) (Finset.max'_mem s hs)
  · intro hx n hn
    have hnmax : (n : ℝ) ≤ (s.max' hs : ℝ) := by exact_mod_cast Finset.le_max' s n hn
    exact (add_le_add_left hnmax 1).trans hx

/--
The escaping rays have the finite intersection property and empty full intersection.
No finite intersection is compact.
Math Workspace anchor: h-dbedd994b2dcd21c
-/
theorem escapingRays_counterexample :
    (∀ n, IsClosed (escapingRays n) ∧ Convex ℝ (escapingRays n)) ∧
      (∀ s : Finset ℕ, (⋂ n ∈ s, escapingRays n).Nonempty ∧ ¬ IsCompact (⋂ n ∈ s, escapingRays n)) ∧
      (⋂ n, escapingRays n) = ∅ := by
  refine ⟨fun _ => ⟨isClosed_Ici, convex_Ici _⟩, ?_, ?_⟩
  · intro s
    let M := ((s.sup id : ℕ) : ℝ) + 1
    have hRay (x : ℝ) (hx : M ≤ x) : x ∈ ⋂ n ∈ s, escapingRays n := by
      apply mem_iInter₂.mpr
      intro n hn
      change (n : ℝ) + 1 ≤ x
      have hle : (n : ℝ) ≤ ((s.sup id : ℕ) : ℝ) := by
        exact_mod_cast Finset.le_sup (f := id) hn
      exact (add_le_add_left hle 1).trans hx
    refine ⟨⟨M, hRay M le_rfl⟩, ?_⟩
    intro hcompact
    obtain ⟨b, hb⟩ := hcompact.bddAbove
    let x := max b M + 1
    have hMx : M ≤ x := (le_max_right _ _).trans (le_of_lt (lt_add_one _))
    have hbx : b < x := (le_max_left _ _).trans_lt (lt_add_one _)
    exact hbx.not_ge (hb (hRay x hMx))
  · rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨n, hxn⟩ := exists_nat_gt x
    have hxle : (n : ℝ) + 1 ≤ x := mem_iInter.mp hx n
    linarith

/--
The second family in the answer has (0,1] at zero and [0,1/n] at positive n.
Math Workspace anchor: h-dbedd994b2dcd21c
-/
def shrinkingIntervals : ℕ → Set ℝ
  | 0 => Ioc 0 1
  | n + 1 => Icc 0 (1 / ((n : ℝ) + 1))

/--
All members are convex, and precisely the positive-index members are closed.
Each positive-index member is also compact.
Math Workspace anchor: h-dbedd994b2dcd21c
-/
theorem shrinkingIntervals_properties :
    (∀ n, Convex ℝ (shrinkingIntervals n)) ∧
      (∀ n, IsClosed (shrinkingIntervals n) ↔ n ≠ 0) ∧
      ∀ n, 0 < n → IsCompact (shrinkingIntervals n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    cases n
    · exact convex_Ioc _ _
    · exact convex_Icc _ _
  · intro n
    cases n
    · simpa only [ne_eq, not_true_eq_false, iff_false] using nearestPoint_open_unit_interval.2.1
    · exact ⟨fun _ => Nat.succ_ne_zero _, fun _ => isClosed_Icc⟩
  · intro n hn
    cases n
    · exact (Nat.lt_irrefl 0 hn).elim
    · exact isCompact_Icc

/--
Every finite subfamily of the shrinking intervals has a common point.
The positive-index intervals intersect at zero, and the full intersection is empty.
Math Workspace anchor: h-dbedd994b2dcd21c
-/
theorem shrinkingIntervals_counterexample :
    (∀ s : Finset ℕ, (⋂ n ∈ s, shrinkingIntervals n).Nonempty) ∧
      (⋂ n : ℕ, shrinkingIntervals (n + 1)) = {0} ∧ (⋂ n, shrinkingIntervals n) = ∅ := by
  have htail : (⋂ n : ℕ, shrinkingIntervals (n + 1)) = {0} := by
    ext x
    constructor
    · intro hx
      have hnonneg : 0 ≤ x := (mem_iInter.mp hx 0).1
      have hbound (n : ℕ) : x ≤ 1 / ((n : ℝ) + 1) := (mem_iInter.mp hx n).2
      have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact mem_singleton_iff.mpr
        (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound) hnonneg)
    · intro hx
      obtain rfl := mem_singleton_iff.mp hx
      apply mem_iInter.mpr
      intro n
      change 0 ≤ (0 : ℝ) ∧ 0 ≤ 1 / ((n : ℝ) + 1)
      exact ⟨le_rfl, by positivity⟩
  refine ⟨?_, htail, ?_⟩
  · intro s
    let N := max 1 (s.sup id)
    have hN : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left 1 (s.sup id)
    have hpos : 0 < (N : ℝ) := zero_lt_one.trans_le hN
    refine ⟨1 / (N : ℝ), mem_iInter₂.mpr ?_⟩
    intro n hn
    have hnN : (n : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := id) hn).trans (le_max_right 1 (s.sup id))
    cases n with
    | zero => exact ⟨one_div_pos.mpr hpos, (div_le_one hpos).mpr hN⟩
    | succ n =>
      change 0 ≤ 1 / (N : ℝ) ∧ 1 / (N : ℝ) ≤ 1 / ((n : ℝ) + 1)
      refine ⟨(one_div_pos.mpr hpos).le, one_div_le_one_div_of_le (by positivity) ?_⟩
      simpa only [Nat.cast_succ] using hnN
  · rw [eq_empty_iff_forall_notMem]
    intro x hx
    have hxpos : 0 < x := (mem_iInter.mp hx 0).1
    have hxTail : x ∈ ⋂ n : ℕ, shrinkingIntervals (n + 1) :=
      mem_iInter.mpr fun n => mem_iInter.mp hx (n + 1)
    rw [htail] at hxTail
    exact hxpos.ne' (mem_singleton_iff.mp hxTail)

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
