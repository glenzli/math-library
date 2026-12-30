import MathLibrary.Geometry.ConvexAndDiscreteGeometry.FiniteHelly
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.HalfspaceDepthRegion

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace WeightedPointFamily

variable {ι E : Type*} [Fintype ι] (μ : WeightedPointFamily ι E)

private theorem indexWeight_union_le [DecidableEq ι] (s t : Finset ι) :
    μ.indexWeight (s ∪ t) ≤ μ.indexWeight s + μ.indexWeight t := by
  have hsum := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := μ.weight)
  have hnonneg : 0 ≤ μ.indexWeight (s ∩ t) :=
    Finset.sum_nonneg fun i _ => μ.weight_nonneg i
  change μ.indexWeight (s ∪ t) + μ.indexWeight (s ∩ t) =
    μ.indexWeight s + μ.indexWeight t at hsum
  linarith

private theorem indexWeight_biUnion_le {κ : Type*} [DecidableEq ι] (t : Finset κ)
    (A : κ → Finset ι) : μ.indexWeight (t.biUnion A) ≤ ∑ j ∈ t, μ.indexWeight (A j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [indexWeight]
  | @insert j t hj ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hj]
      exact (μ.indexWeight_union_le (A j) (t.biUnion A)).trans (add_le_add_right ih _)

private theorem exists_pos_weight_of_indexWeight_pos {s : Finset ι} (hs : 0 < μ.indexWeight s) :
    ∃ i ∈ s, 0 < μ.weight i := by
  by_contra! h
  exact hs.not_ge (Finset.sum_nonpos fun i hi => h i hi)

private theorem exists_pos_weight : ∃ i, 0 < μ.weight i := by
  obtain ⟨i, _, hi⟩ := μ.exists_pos_weight_of_indexWeight_pos
    (show 0 < μ.indexWeight Finset.univ from μ.indexWeight_univ.symm ▸ zero_lt_one)
  exact ⟨i, hi⟩

private theorem exists_pos_index_common_to_heavy (k : ℕ) (t : Finset (Finset ι))
    (ht : t.card ≤ k + 1)
    (hheavy : ∀ I ∈ t, 1 - 1 / ((k : ℝ) + 1) < μ.indexWeight I) :
    ∃ i, 0 < μ.weight i ∧ ∀ I ∈ t, i ∈ I := by
  classical
  let r : ℝ := 1 / ((k : ℝ) + 1)
  let B := t.biUnion fun I => Iᶜ
  have hB : μ.indexWeight B < 1 := by
    by_cases hne : t.Nonempty
    · have hc (I : Finset ι) (hI : I ∈ t) : μ.indexWeight Iᶜ < r := by
        have hIwidth := hheavy I hI
        change 1 - r < μ.indexWeight I at hIwidth
        linarith [μ.indexWeight_compl_add I]
      have hsmall : (∑ I ∈ t, μ.indexWeight Iᶜ) < ∑ _ ∈ t, r :=
        Finset.sum_lt_sum_of_nonempty hne hc
      have hscaled : (∑ _ ∈ t, r) ≤ 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change (t.card : ℝ) * (1 / ((k : ℝ) + 1)) ≤ 1
        rw [mul_one_div, div_le_one (by positivity : 0 < (k : ℝ) + 1)]
        exact_mod_cast ht
      exact ((μ.indexWeight_biUnion_le t fun I => Iᶜ).trans_lt hsmall).trans_le hscaled
    · have ht0 := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [B, ht0, indexWeight]
  have hremaining : 0 < μ.indexWeight Bᶜ := by
    linarith [μ.indexWeight_compl_add B]
  obtain ⟨i, hi, hw⟩ := μ.exists_pos_weight_of_indexWeight_pos hremaining
  refine ⟨i, hw, fun I hI => ?_⟩
  by_contra hiI
  exact (Finset.mem_compl.mp hi) (Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_compl.mpr hiI⟩)

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]

section FiniteDimension

variable [FiniteDimensional ℝ E]

/--
A finite weighted family inside an affine subspace has a centerpoint there
with ambient halfspace depth at least one over the chosen dimension bound plus one.
Math Workspace anchor: h-04b5e8bee763ab91
-/
theorem exists_centerpoint_in_affineSubspace {S : AffineSubspace ℝ E} {k : ℕ}
    (hpoint : ∀ i, μ.point i ∈ S) (hS : Module.finrank ℝ S.direction ≤ k) :
    ∃ x ∈ S, 1 / ((k : ℝ) + 1) ≤ μ.halfspaceDepth x := by
  classical
  let r : ℝ := 1 / ((k : ℝ) + 1)
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrle : r ≤ 1 := by
    change (1 : ℝ) / ((k : ℝ) + 1) ≤ 1
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let s := Finset.univ.filter fun I : Finset ι => 1 - r < μ.indexWeight I
  let F (I : Finset ι) : Set E := convexHull ℝ (μ.point '' (I : Set ι))
  have huniv : Finset.univ ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [μ.indexWeight_univ]
    linarith
  have hcontain (I : Finset ι) (_ : I ∈ s) : F I ⊆ S := by
    apply convexHull_min _ S.convex
    rintro _ ⟨i, _, rfl⟩
    exact hpoint i
  have hconv (I : Finset ι) (_ : I ∈ s) : Convex ℝ (F I) := convex_convexHull ℝ _
  have hsmall (t : Finset (Finset ι)) (ht : t ⊆ s) (htcard : t.card ≤ k + 1) :
      (⋂ I ∈ t, F I).Nonempty := by
    have hheavy (I : Finset ι) (hI : I ∈ t) : 1 - r < μ.indexWeight I :=
      (Finset.mem_filter.mp (ht hI)).2
    obtain ⟨i, _, hi⟩ := μ.exists_pos_index_common_to_heavy k t htcard hheavy
    exact ⟨μ.point i, mem_iInter₂.mpr fun I hI => subset_convexHull ℝ _ ⟨i, hi I hI, rfl⟩⟩
  obtain ⟨x, hx⟩ := (finite_helly_affineSubspace ⟨_, huniv⟩ hS hcontain hconv).mpr hsmall
  have hxS : x ∈ S := hcontain Finset.univ huniv (mem_iInter₂.mp hx _ huniv)
  have hxDepth : x ∈ μ.depthRegion r := by
    rw [μ.depthRegion_eq_iInter_convexHull hrle]
    exact mem_iInter.mpr fun I => mem_iInter.mpr fun hI =>
      mem_iInter₂.mp hx I (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI⟩)
  exact ⟨x, hxS, hxDepth⟩

/--
The depth bound uses the dimension of the affine span, and a point with that
depth can be chosen in the affine span itself.
Math Workspace anchor: h-04b5e8bee763ab91
-/
theorem exists_centerpoint_affineSpan :
    ∃ x ∈ affineSpan ℝ (range μ.point),
      1 / ((Module.finrank ℝ (affineSpan ℝ (range μ.point)).direction : ℝ) + 1) ≤
        μ.halfspaceDepth x :=
  μ.exists_centerpoint_in_affineSubspace
    (fun i => subset_affineSpan ℝ _ (mem_range_self i)) le_rfl

/--
A finite weighted family in ambient dimension d has a point of depth at
least one over d plus one.
Math Workspace anchor: h-04b5e8bee763ab91
-/
theorem exists_weighted_centerpoint :
    ∃ x, 1 / ((Module.finrank ℝ E : ℝ) + 1) ≤ μ.halfspaceDepth x := by
  obtain ⟨x, _, hx⟩ := μ.exists_centerpoint_in_affineSubspace
    (S := ⊤) (k := Module.finrank ℝ E) (fun i => AffineSubspace.mem_top ℝ E (μ.point i))
    (Submodule.finrank_le _)
  exact ⟨x, hx⟩

end FiniteDimension

/--
For equal weights, a depth bound of one over k plus one gives the ceiling
of n divided by k plus one as a lower bound on every containing halfspace's count.
Math Workspace anchor: h-04b5e8bee763ab91
-/
theorem uniform_card_ge_ceil_of_depth {k : ℕ} {x : E}
    (hw : ∀ i, μ.weight i = 1 / (Fintype.card ι : ℝ))
    (hx : 1 / ((k : ℝ) + 1) ≤ μ.halfspaceDepth x) {a : E} {b : ℝ}
    (ha : a ≠ 0) (hb : b ≤ ⟪a, x⟫) :
    ⌈(Fintype.card ι : ℝ) / ((k : ℝ) + 1)⌉₊ ≤ (μ.indicesIn (upperHalfspace a b)).card := by
  obtain ⟨i, _⟩ := μ.exists_pos_weight
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hmass : μ.massOf (upperHalfspace a b) =
      ((μ.indicesIn (upperHalfspace a b)).card : ℝ) / (Fintype.card ι : ℝ) := by
    simp [massOf, indexWeight, hw, nsmul_eq_mul, div_eq_mul_inv]
  have hbound := (μ.halfspaceDepth_isLeast x).2
    (show μ.massOf (upperHalfspace a b) ∈ μ.depthMasses x from ⟨a, b, ha, hb, rfl⟩)
  rw [hmass] at hbound
  exact Nat.ceil_le.mpr (by
    simpa only [one_div_mul_eq_div] using (le_div_iff₀ hn).mp (hx.trans hbound))

/--
For equal weights, a centerpoint has the asserted depth and every containing
closed halfspace has the rounded-up count.
Math Workspace anchor: h-04b5e8bee763ab91
-/
theorem exists_uniform_centerpoint [FiniteDimensional ℝ E]
    (hw : ∀ i, μ.weight i = 1 / (Fintype.card ι : ℝ)) :
    ∃ x, 1 / ((Module.finrank ℝ E : ℝ) + 1) ≤ μ.halfspaceDepth x ∧
      ∀ (a : E) (b : ℝ), a ≠ 0 → b ≤ ⟪a, x⟫ →
        ⌈(Fintype.card ι : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)⌉₊ ≤
          (μ.indicesIn (upperHalfspace a b)).card := by
  obtain ⟨x, hx⟩ := μ.exists_weighted_centerpoint
  exact ⟨x, hx, fun _ _ ha hb => μ.uniform_card_ge_ceil_of_depth hw hx ha hb⟩

/--
A zero-dimensional affine span means the entire family is at one position.
That position has depth one.
Math Workspace anchor: h-04b5e8bee763ab91
-/
theorem affineSpan_finrank_zero_depth_one [FiniteDimensional ℝ E]
    (hzero : Module.finrank ℝ (affineSpan ℝ (range μ.point)).direction = 0) :
    ∃ x, (∀ i, μ.point i = x) ∧ μ.halfspaceDepth x = 1 := by
  classical
  let S := affineSpan ℝ (range μ.point)
  have hbot : S.direction = ⊥ := Submodule.finrank_eq_zero.mp hzero
  obtain ⟨i₀, _⟩ := μ.exists_pos_weight
  let x := μ.point i₀
  have hpoint (i : ι) : μ.point i ∈ S := subset_affineSpan ℝ _ (mem_range_self i)
  have hs (i : ι) : μ.point i = x := by
    have hdiff : μ.point i - x ∈ S.direction :=
      AffineSubspace.vsub_mem_direction (hpoint i) (hpoint i₀)
    rw [hbot, Submodule.mem_bot] at hdiff
    exact sub_eq_zero.mp hdiff
  obtain ⟨a, b, _, hb, hdepth⟩ := (μ.halfspaceDepth_isLeast x).1
  have hall : μ.indicesIn (upperHalfspace a b) = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro i
    apply μ.mem_indicesIn.mpr
    rw [hs i]
    exact hb
  change μ.halfspaceDepth x = μ.indexWeight (μ.indicesIn (upperHalfspace a b)) at hdepth
  exact ⟨x, hs, hdepth.trans (hall.symm ▸ μ.indexWeight_univ)⟩

end WeightedPointFamily

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
