import MathLibrary.Geometry.ConvexAndDiscreteGeometry.PolyhedralDirections
import Mathlib.Tactic.Linarith

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
A nonempty finite-table polyhedron has a feasible point with a maximal number of active rows.
Math Workspace anchor: h-5fc157bda7241db8
-/
theorem exists_maximal_activeRows {rows : Finset ι} {a : ι → E} {b : ι → ℝ}
    (hne : (polyhedron rows a b).Nonempty) :
    ∃ p ∈ polyhedron rows a b, ∀ q ∈ polyhedron rows a b,
      (activeRows rows a b q).card ≤ (activeRows rows a b p).card := by
  classical
  let sizes := (Finset.range rows.card.succ).filter fun k =>
    ∃ q ∈ polyhedron rows a b, (activeRows rows a b q).card = k
  have hsize (q : E) (hq : q ∈ polyhedron rows a b) : (activeRows rows a b q).card ∈ sizes := by
    have hcard : (activeRows rows a b q).card ≤ rows.card :=
      Finset.card_le_card fun _ hi => (mem_activeRows.mp hi).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range_succ_iff.mpr hcard, q, hq, rfl⟩
  obtain ⟨q, hq⟩ := hne
  have hs : sizes.Nonempty := ⟨_, hsize q hq⟩
  obtain ⟨p, hp, heq⟩ := (Finset.mem_filter.mp (Finset.max'_mem sizes hs)).2
  refine ⟨p, hp, fun x hx => ?_⟩
  rw [heq]
  exact Finset.le_max' sizes _ (hsize x hx)

/--
Along a direction in the active kernel with a positive row evaluation, the first positive step
to a new equality is feasible and strictly increases the active rows.
Math Workspace anchor: h-5fc157bda7241db8
-/
theorem exists_feasible_step_strict_activeRows {rows : Finset ι} {a : ι → E} {b : ι → ℝ} {p d : E}
    (hp : p ∈ polyhedron rows a b) (hd : d ∈ activeKernel rows a b p)
    (hpositive : ∃ i ∈ rows, 0 < ⟪a i, d⟫) :
    ∃ t > (0 : ℝ), let q := p + t • d
      q ∈ polyhedron rows a b ∧ activeRows rows a b p ⊂ activeRows rows a b q := by
  classical
  let J := rows.filter fun i => 0 < ⟪a i, d⟫
  let ratio := fun i => (b i - ⟪a i, p⟫) / ⟪a i, d⟫
  have hJ : J.Nonempty := by
    obtain ⟨i, hi, hpos⟩ := hpositive
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hpos⟩⟩
  obtain ⟨i, hiJ, hmin⟩ := Finset.exists_min_image J ratio hJ
  obtain ⟨hi, hiPos⟩ := Finset.mem_filter.mp hiJ
  have hnotActive : i ∉ activeRows rows a b p :=
    fun h => hiPos.ne' (mem_activeKernel.mp hd i h)
  have hiSlack : 0 < b i - ⟪a i, p⟫ := sub_pos.mpr <|
    lt_of_le_of_ne (mem_polyhedron.mp hp i hi) (fun he => hnotActive (mem_activeRows.mpr ⟨hi, he⟩))
  let t := ratio i
  have ht : 0 < t := div_pos hiSlack hiPos
  have hhit : t * ⟪a i, d⟫ = b i - ⟪a i, p⟫ := div_mul_cancel₀ _ hiPos.ne'
  let q := p + t • d
  have hq : q ∈ polyhedron rows a b := by
    apply mem_polyhedron.mpr
    intro j hj
    change ⟪a j, p + t • d⟫ ≤ b j
    rw [inner_add_right, real_inner_smul_right]
    by_cases hjPos : 0 < ⟪a j, d⟫
    · have hstep := (le_div_iff₀ hjPos).mp (hmin j (Finset.mem_filter.mpr ⟨hj, hjPos⟩))
      linarith
    · linarith [mem_polyhedron.mp hp j hj, mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt hjPos)]
  have hiActive : i ∈ activeRows rows a b q := by
    refine mem_activeRows.mpr ⟨hi, ?_⟩
    change ⟪a i, p + t • d⟫ = b i
    rw [inner_add_right, real_inner_smul_right, hhit]
    ring
  have hsubset : activeRows rows a b p ⊆ activeRows rows a b q := by
    intro j hj
    refine mem_activeRows.mpr ⟨(mem_activeRows.mp hj).1, ?_⟩
    change ⟪a j, p + t • d⟫ = b j
    rw [inner_add_right, real_inner_smul_right, mem_activeKernel.mp hd j hj, mul_zero, add_zero]
    exact (mem_activeRows.mp hj).2
  exact ⟨t, ht, hq, (Finset.ssubset_iff_of_subset hsubset).mpr ⟨i, hiActive, hnotActive⟩⟩

/--
A nonempty finite-table polyhedron has an extreme point exactly when it contains no entire affine
line with nonzero direction.
Math Workspace anchor: h-5fc157bda7241db8
-/
theorem extremePoints_nonempty_iff_no_affineLine {rows : Finset ι} {a : ι → E} {b : ι → ℝ}
    (hne : (polyhedron rows a b).Nonempty) :
    ((polyhedron rows a b).extremePoints ℝ).Nonempty ↔ ¬ ContainsAffineLine (polyhedron rows a b) := by
  constructor
  · intro h hline
    rw [extremePoints_eq_empty_of_containsAffineLine hline] at h
    exact Set.not_nonempty_empty h
  · intro hno
    obtain ⟨p, hp, hmax⟩ := exists_maximal_activeRows hne
    refine ⟨p, ?_⟩
    by_contra hnot
    have hk : activeKernel rows a b p ≠ ⊥ :=
      fun h => hnot ((mem_extremePoints_iff_activeKernel_eq_bot hp).mpr h)
    have hex : ∃ d ∈ activeKernel rows a b p, d ≠ 0 := by
      by_contra! hall
      exact hk ((Submodule.eq_bot_iff _).mpr hall)
    obtain ⟨d, hdK, hd⟩ := hex
    have hnotZero : ∃ i ∈ rows, ⟪a i, d⟫ ≠ 0 := by
      by_contra! hzero
      refine hno ⟨p, d, hd, fun t => mem_polyhedron.mpr ?_⟩
      intro i hi
      rw [inner_add_right, real_inner_smul_right, hzero i hi, mul_zero, add_zero]
      exact mem_polyhedron.mp hp i hi
    obtain ⟨i, hi, hval⟩ := hnotZero
    have hsign : ∃ e ∈ activeKernel rows a b p, ∃ j ∈ rows, 0 < ⟪a j, e⟫ := by
      rcases lt_or_gt_of_ne hval with hneg | hpos
      · refine ⟨-d, (activeKernel rows a b p).neg_mem hdK, i, hi, ?_⟩
        simpa only [inner_neg_right] using neg_pos.mpr hneg
      · exact ⟨d, hdK, i, hi, hpos⟩
    obtain ⟨e, he, hpositive⟩ := hsign
    obtain ⟨t, _, hq, hstrict⟩ := exists_feasible_step_strict_activeRows hp he hpositive
    exact (Finset.card_lt_card hstrict).not_ge (hmax _ hq)

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
