import MathLibrary.Geometry.ConvexAndDiscreteGeometry.Polyhedra
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

variable {E ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
The subspace spanned by the normals of the active constraints at a point.
Math Workspace anchor: h-7f2a38078e28a885
-/
def activeNormalSpan (rows : Finset ι) (a : ι → E) (b : ι → ℝ) (p : E) : Submodule ℝ E :=
  Submodule.span ℝ (a '' ↑(activeRows rows a b p))

/--
The common kernel of the active normals, expressed as the orthogonal complement of their span.
Math Workspace anchor: h-263f3598707531bd
-/
def activeKernel (rows : Finset ι) (a : ι → E) (b : ι → ℝ) (p : E) : Submodule ℝ E :=
  (activeNormalSpan rows a b p).orthogonal

/--
The common kernel is exactly the set of directions annihilated by all active normals.
Math Workspace anchor: h-263f3598707531bd
-/
theorem mem_activeKernel {rows : Finset ι} {a : ι → E} {b : ι → ℝ} {p d : E} :
    d ∈ activeKernel rows a b p ↔ ∀ i ∈ activeRows rows a b p, ⟪a i, d⟫ = 0 := by
  rw [activeKernel, Submodule.mem_orthogonal]
  constructor
  · intro h i hi
    exact h (a i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  · intro h u hu
    have hspan : activeNormalSpan rows a b p ≤ LinearMap.ker (innerSL ℝ d).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact LinearMap.mem_ker.mpr ((real_inner_comm (a i) d).trans (h i hi))
    exact (real_inner_comm d u).trans (LinearMap.mem_ker.mp (hspan hu))

/--
The common kernel is the intersection of the kernels of the individual active rows.
Math Workspace anchor: h-263f3598707531bd
-/
theorem activeKernel_eq_iInf_ker (rows : Finset ι) (a : ι → E) (b : ι → ℝ) (p : E) :
    activeKernel rows a b p = ⨅ i ∈ activeRows rows a b p, (innerSL ℝ (a i)).toLinearMap.ker := by
  ext d
  simp only [mem_activeKernel, Submodule.mem_iInf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply]

/--
The common kernel is the whole space when no row is active.
Math Workspace anchor: h-263f3598707531bd
-/
theorem activeKernel_eq_top_of_empty {rows : Finset ι} {a : ι → E} {b : ι → ℝ} {p : E}
    (h : activeRows rows a b p = ∅) : activeKernel rows a b p = ⊤ := by
  ext d
  simp [mem_activeKernel, h]

/--
Local feasibility is equivalent to nonpositive directional evaluations of all active rows.
Math Workspace anchor: h-263f3598707531bd
-/
theorem feasibleDirection_iff_active_nonpos {rows : Finset ι} {a : ι → E} {b : ι → ℝ} {p d : E}
    (hp : p ∈ polyhedron rows a b) :
    FeasibleDirection (polyhedron rows a b) p d ↔
      ∀ i ∈ activeRows rows a b p, ⟪a i, d⟫ ≤ 0 := by
  constructor
  · rintro ⟨ε, hε, hsteps⟩ i hi
    obtain ⟨hrow, htight⟩ := mem_activeRows.mp hi
    have hbound := mem_polyhedron.mp (hsteps ε ⟨hε.le, le_rfl⟩) i hrow
    rw [inner_add_right, real_inner_smul_right, htight] at hbound
    by_contra! hpos
    linarith [mul_pos hε hpos]
  · intro h
    classical
    let δ := fun i => if 0 < ⟪a i, d⟫ then (b i - ⟪a i, p⟫) / ⟪a i, d⟫ else 1
    have hδ (i : ι) (hi : i ∈ rows) : 0 < δ i := by
      dsimp only [δ]
      split_ifs with hpos
      · have hlt : ⟪a i, p⟫ < b i := by
          refine lt_of_le_of_ne (mem_polyhedron.mp hp i hi) ?_
          intro heq
          exact hpos.not_ge (h i (mem_activeRows.mpr ⟨hi, heq⟩))
        exact div_pos (sub_pos.mpr hlt) hpos
      · exact zero_lt_one
    let caps := insert (1 : ℝ) (rows.image δ)
    let ε := caps.min' ⟨1, Finset.mem_insert_self _ _⟩
    have hε : 0 < ε := by
      apply (Finset.lt_min'_iff _ _).mpr
      intro cap hcap
      rcases Finset.mem_insert.mp hcap with rfl | himg
      · exact zero_lt_one
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp himg
        exact hδ i hi
    refine ⟨ε, hε, fun t ht => mem_polyhedron.mpr ?_⟩
    intro i hi
    rw [inner_add_right, real_inner_smul_right]
    by_cases hpos : 0 < ⟪a i, d⟫
    · have hcap : ε ≤ δ i := Finset.min'_le caps _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ hi))
      have ht' : t ≤ (b i - ⟪a i, p⟫) / ⟪a i, d⟫ := by
        simpa only [δ, if_pos hpos] using ht.2.trans hcap
      linarith [(le_div_iff₀ hpos).mp ht']
    · have hbound := mem_polyhedron.mp hp i hi
      linarith [mul_nonpos_of_nonneg_of_nonpos ht.1 (le_of_not_gt hpos)]

/--
Both signs of a direction are locally feasible exactly when the direction lies in the common kernel.
Math Workspace anchor: h-263f3598707531bd
-/
theorem feasibleDirection_pair_iff_mem_activeKernel {rows : Finset ι} {a : ι → E} {b : ι → ℝ}
    {p d : E} (hp : p ∈ polyhedron rows a b) :
    (FeasibleDirection (polyhedron rows a b) p d ∧ FeasibleDirection (polyhedron rows a b) p (-d)) ↔
      d ∈ activeKernel rows a b p := by
  rw [feasibleDirection_iff_active_nonpos hp, feasibleDirection_iff_active_nonpos hp, mem_activeKernel]
  simp only [inner_neg_right, neg_nonpos]
  exact ⟨fun ⟨h₁, h₂⟩ i hi => le_antisymm (h₁ i hi) (h₂ i hi),
    fun h => ⟨fun i hi => (h i hi).le, fun i hi => (h i hi).ge⟩⟩

/--
The common kernel is intrinsic to the feasible set and does not depend on its row table.
Math Workspace anchor: h-7f2a38078e28a885
-/
theorem activeKernel_eq_of_polyhedron_eq {rows : Finset ι} {a : ι → E} {b : ι → ℝ}
    {rows' : Finset κ} {a' : κ → E} {b' : κ → ℝ} {p : E} (hp : p ∈ polyhedron rows a b)
    (h : polyhedron rows a b = polyhedron rows' a' b') :
    activeKernel rows a b p = activeKernel rows' a' b' p := by
  have hp' : p ∈ polyhedron rows' a' b' := h ▸ hp
  ext d
  rw [← feasibleDirection_pair_iff_mem_activeKernel hp, ← feasibleDirection_pair_iff_mem_activeKernel hp', h]

/--
A feasible point is extreme exactly when its active common kernel is trivial.
Math Workspace anchor: h-7f2a38078e28a885
-/
theorem mem_extremePoints_iff_activeKernel_eq_bot {rows : Finset ι} {a : ι → E} {b : ι → ℝ} {p : E}
    (hp : p ∈ polyhedron rows a b) :
    p ∈ (polyhedron rows a b).extremePoints ℝ ↔ activeKernel rows a b p = ⊥ := by
  constructor
  · intro he
    apply (Submodule.eq_bot_iff _).mpr
    intro d hd
    obtain ⟨⟨ε₁, hε₁, hpos⟩, ⟨ε₂, hε₂, hneg⟩⟩ :=
      (feasibleDirection_pair_iff_mem_activeKernel hp).mpr hd
    let t := min ε₁ ε₂
    have ht : 0 < t := lt_min hε₁ hε₂
    have hu := hpos t ⟨ht.le, min_le_left _ _⟩
    have hv := hneg t ⟨ht.le, min_le_right _ _⟩
    have hmid : p ∈ openSegment ℝ (p + t • d) (p + t • -d) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      simp only [smul_add, smul_neg]
      rw [add_add_add_comm, ← add_smul, add_neg_cancel, add_zero]
      norm_num
    have heq := he.2 hu hv hmid
    have hz : t • d = 0 := add_left_cancel (heq.trans (add_zero p).symm)
    exact (smul_eq_zero.mp hz).resolve_left ht.ne'
  · intro hk
    refine ⟨hp, ?_⟩
    rintro u hu v hv ⟨s, t, hs, ht, hsum, hcomb⟩
    have hd : u - p ∈ activeKernel rows a b p := by
      apply mem_activeKernel.mpr
      intro i hi
      obtain ⟨hrow, hlevel⟩ := mem_activeRows.mp hi
      have hule := mem_polyhedron.mp hu i hrow
      have hvle := mem_polyhedron.mp hv i hrow
      have hread : s * ⟪a i, u⟫ + t * ⟪a i, v⟫ = b i := by
        rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb, hlevel]
      have hslack : s * (b i - ⟪a i, u⟫) + t * (b i - ⟪a i, v⟫) = 0 := by
        calc
          _ = (s + t) * b i - (s * ⟪a i, u⟫ + t * ⟪a i, v⟫) := by ring
          _ = 0 := by rw [hsum, one_mul, hread, sub_self]
      have hueq : ⟪a i, u⟫ = b i := by
        by_contra hne
        have hupos := mul_pos hs (sub_pos.mpr (lt_of_le_of_ne hule hne))
        have hvnonneg := mul_nonneg ht.le (sub_nonneg.mpr hvle)
        exact (add_pos_of_pos_of_nonneg hupos hvnonneg).ne' hslack
      rw [inner_sub_right, hueq, hlevel, sub_self]
    rw [hk, Submodule.mem_bot] at hd
    exact sub_eq_zero.mp hd

/--
In finite dimension, the common kernel is zero exactly when the active normals span the space.
Math Workspace anchor: h-7f2a38078e28a885
-/
theorem activeKernel_eq_bot_iff_activeNormalSpan_eq_top [FiniteDimensional ℝ E]
    (rows : Finset ι) (a : ι → E) (b : ι → ℝ) (p : E) :
    activeKernel rows a b p = ⊥ ↔ activeNormalSpan rows a b p = ⊤ :=
  Submodule.orthogonal_eq_bot_iff

/--
The active normals span exactly when a linearly independent family of full dimension can be
selected from them.
Math Workspace anchor: h-7f2a38078e28a885
-/
theorem activeNormalSpan_eq_top_iff_exists_independent [FiniteDimensional ℝ E]
    (rows : Finset ι) (a : ι → E) (b : ι → ℝ) (p : E) :
    activeNormalSpan rows a b p = ⊤ ↔
      ∃ f : Fin (Module.finrank ℝ E) → E,
        (∀ i, f i ∈ a '' ↑(activeRows rows a b p)) ∧ LinearIndependent ℝ f := by
  constructor
  · intro h
    have hfamily := Submodule.exists_fun_fin_finrank_span_eq ℝ (a '' ↑(activeRows rows a b p))
    rw [show Submodule.span ℝ (a '' ↑(activeRows rows a b p)) = ⊤ from h, finrank_top] at hfamily
    obtain ⟨f, hf, _, hind⟩ := hfamily
    exact ⟨f, hf, hind⟩
  · rintro ⟨f, hf, hind⟩
    have hspan := hind.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)
    apply top_unique
    rw [← hspan]
    exact Submodule.span_mono (Set.range_subset_iff.mpr hf)

/--
In finite dimension, an extreme point is characterized by its active normals spanning.
Math Workspace anchor: h-7f2a38078e28a885
-/
theorem mem_extremePoints_iff_activeNormalSpan_eq_top [FiniteDimensional ℝ E]
    {rows : Finset ι} {a : ι → E} {b : ι → ℝ} {p : E} (hp : p ∈ polyhedron rows a b) :
    p ∈ (polyhedron rows a b).extremePoints ℝ ↔ activeNormalSpan rows a b p = ⊤ :=
  (mem_extremePoints_iff_activeKernel_eq_bot hp).trans
    (activeKernel_eq_bot_iff_activeNormalSpan_eq_top rows a b p)

/--
A set contains an affine line if all real steps in some nonzero direction belong to it.
Math Workspace anchor: h-b7c58cc687ba1d77
-/
def ContainsAffineLine (P : Set E) : Prop := ∃ p d : E, d ≠ 0 ∧ ∀ t : ℝ, p + t • d ∈ P

/--
If a line in direction `d` is feasible, every row annihilates `d`.
Math Workspace anchor: h-b7c58cc687ba1d77
-/
theorem inner_eq_zero_of_feasible_line {rows : Finset ι} {a : ι → E} {b : ι → ℝ} {p d : E}
    (h : ∀ t : ℝ, p + t • d ∈ polyhedron rows a b) (i : ι) (hi : i ∈ rows) : ⟪a i, d⟫ = 0 := by
  by_contra hne
  let t := (b i - ⟪a i, p⟫ + 1) / ⟪a i, d⟫
  have hbound := mem_polyhedron.mp (h t) i hi
  have ht : t * ⟪a i, d⟫ = b i - ⟪a i, p⟫ + 1 := div_mul_cancel₀ _ hne
  rw [inner_add_right, real_inner_smul_right, ht] at hbound
  linarith

/--
If a line in direction `d` is feasible, the parallel line through every feasible point is feasible.
Math Workspace anchor: h-b7c58cc687ba1d77
-/
theorem feasible_parallel_line {rows : Finset ι} {a : ι → E} {b : ι → ℝ} {p d q : E}
    (h : ∀ t : ℝ, p + t • d ∈ polyhedron rows a b) (hq : q ∈ polyhedron rows a b) (t : ℝ) :
    q + t • d ∈ polyhedron rows a b := by
  apply mem_polyhedron.mpr
  intro i hi
  rw [inner_add_right, real_inner_smul_right, inner_eq_zero_of_feasible_line h i hi, mul_zero, add_zero]
  exact mem_polyhedron.mp hq i hi

/--
A polyhedron containing a nondegenerate affine line has no extreme point.
Math Workspace anchor: h-b7c58cc687ba1d77
-/
theorem extremePoints_eq_empty_of_containsAffineLine {rows : Finset ι} {a : ι → E} {b : ι → ℝ}
    (h : ContainsAffineLine (polyhedron rows a b)) : (polyhedron rows a b).extremePoints ℝ = ∅ := by
  obtain ⟨p, d, hd, hline⟩ := h
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  have hk := (mem_extremePoints_iff_activeKernel_eq_bot hq.1).mp hq
  have hdK : d ∈ activeKernel rows a b q :=
    mem_activeKernel.mpr fun i hi => inner_eq_zero_of_feasible_line hline i (mem_activeRows.mp hi).1
  rw [hk, Submodule.mem_bot] at hdK
  exact hd hdK

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
