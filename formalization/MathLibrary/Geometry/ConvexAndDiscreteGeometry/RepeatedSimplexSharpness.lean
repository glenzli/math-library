import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SimplexFacets
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SimplexHalfspaceDepth
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.WeightedCenterpoint
import Mathlib.Order.Interval.Finset.Fin

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped BigOperators RealInnerProductSpace

noncomputable section

/--
Distribute the quotient copies to all vertices and one extra copy to each of
the first remainder vertices.
Math Workspace anchor: h-0416d7e2d5f4fef0
-/
def balancedVertexMultiplicity (n m : ℕ) (i : Fin m) : ℕ :=
  n / m + if i.val < n % m then 1 else 0

private theorem sum_balancedVertexMultiplicity (n m : ℕ) (hm : 0 < m) :
    (∑ i : Fin m, balancedVertexMultiplicity n m i) = n := by
  let r : Fin m := ⟨n % m, Nat.mod_lt n hm⟩
  have hfilter : ((Finset.univ : Finset (Fin m)).filter fun i => i.val < n % m) =
      Finset.Iio r := by
    ext i
    simp [r, Fin.lt_def]
  have hcount : (∑ i : Fin m, if i.val < n % m then (1 : ℕ) else 0) = n % m := by
    calc
      _ = ((Finset.univ : Finset (Fin m)).filter fun i => i.val < n % m).card := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = _ := by simpa only [hfilter, r] using Fin.card_Iio r
  simp only [balancedVertexMultiplicity, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hcount]
  exact Nat.div_add_mod n m

private def balancedIndexEquiv (n m : ℕ) (hm : 0 < m) :
    Fin n ≃ (Σ i : Fin m, Fin (balancedVertexMultiplicity n m i)) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_fin, Fintype.card_sigma]
    exact (sum_balancedVertexMultiplicity n m hm).symm)

/--
Place each of the n indices at the vertex of its quotient-remainder fiber.
Math Workspace anchor: h-0416d7e2d5f4fef0
-/
def balancedVertexIndex (n m : ℕ) (hm : 0 < m) (j : Fin n) : Fin m :=
  (balancedIndexEquiv n m hm j).1

/--
The number of indices assigned to a vertex is exactly its prescribed
multiplicity, including multiplicity zero.
Math Workspace anchor: h-0416d7e2d5f4fef0
-/
theorem balancedVertexIndex_fiber_card (n m : ℕ) (hm : 0 < m) (i : Fin m) :
    ((Finset.univ : Finset (Fin n)).filter fun j => balancedVertexIndex n m hm j = i).card =
      balancedVertexMultiplicity n m i := by
  let e := balancedIndexEquiv n m hm
  let f : {j : Fin n // balancedVertexIndex n m hm j = i} ≃
      Fin (balancedVertexMultiplicity n m i) :=
    (Equiv.subtypeEquivOfSubtype (p := fun z => z.1 = i) e).trans (Equiv.sigmaSubtype i)
  rw [← Fintype.card_subtype (fun j => balancedVertexIndex n m hm j = i)]
  exact (Fintype.card_congr f).trans (Fintype.card_fin _)

/--
No vertex receives more copies than the ceiling of the number of indices
divided by the number of vertices.
Math Workspace anchor: h-0416d7e2d5f4fef0
-/
theorem balancedVertexMultiplicity_le_ceil (n m : ℕ) (hm : 0 < m) (i : Fin m) :
    balancedVertexMultiplicity n m i ≤ ⌈(n : ℝ) / (m : ℝ)⌉₊ := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hdiv : (m : ℝ) * ((n / m : ℕ) : ℝ) + ((n % m : ℕ) : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.div_add_mod n m
  have hceil := Nat.le_ceil ((n : ℝ) / (m : ℝ))
  by_cases hi : i.val < n % m
  · have hrem : 0 < ((n % m : ℕ) : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hi)
    have hq : ((n / m : ℕ) : ℝ) < (n : ℝ) / (m : ℝ) := by
      apply (lt_div_iff₀ hmR).mpr
      rw [mul_comm ((n / m : ℕ) : ℝ) (m : ℝ)]
      linarith
    have hlt : n / m < ⌈(n : ℝ) / (m : ℝ)⌉₊ := by exact_mod_cast hq.trans_le hceil
    simpa only [balancedVertexMultiplicity, if_pos hi] using Nat.succ_le_iff.mpr hlt
  · have hq : ((n / m : ℕ) : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
      apply (le_div_iff₀ hmR).mpr
      rw [mul_comm ((n / m : ℕ) : ℝ) (m : ℝ)]
      linarith [Nat.cast_nonneg (α := ℝ) (n % m)]
    have hle : n / m ≤ ⌈(n : ℝ) / (m : ℝ)⌉₊ := by exact_mod_cast hq.trans hceil
    simpa only [balancedVertexMultiplicity, if_neg hi, add_zero] using hle

/--
The standard full simplex with balanced repetitions of equal-weight indices.
Math Workspace anchor: h-0416d7e2d5f4fef0
-/
def repeatedSimplexFamily (d : ℕ) {n : ℕ} (hn : 0 < n) :
    WeightedPointFamily (Fin n) (EuclideanSpace ℝ (Fin d)) where
  point j := initialSimplexVertices (r := d) (d := d) le_rfl
    (balancedVertexIndex n (d + 1) (Nat.succ_pos d) j)
  weight _ := 1 / (n : ℝ)
  weight_nonneg _ := by positivity
  weight_sum := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    exact div_self (by exact_mod_cast hn.ne')

private def fullSimplexBasis (d : ℕ) :
    AffineBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin d)) := by
  let v := initialSimplexVertices (r := d) (d := d) le_rfl
  have hind : AffineIndependent ℝ v := initialSimplex_affineIndependent le_rfl
  exact ⟨v, hind, hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)⟩

/--
An unused vertex of an affine basis has coordinate zero throughout the convex
hull of the occupied vertices.
Math Workspace anchor: h-0416d7e2d5f4fef0
-/
theorem barycentric_coord_zero_of_no_vertex_copy {ι κ E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : AffineBasis ι ℝ E) (g : κ → ι) {x : E} {i : ι}
    (hx : x ∈ convexHull ℝ (range (b ∘ g))) (hi : i ∉ range g) :
    b.coord i x = 0 := by
  let C : Set E := {y | b.coord i y = 0}
  have hconv : Convex ℝ C :=
    (convex_singleton (𝕜 := ℝ) (0 : ℝ)).affine_preimage (b.coord i)
  have hsub : range (b ∘ g) ⊆ C := by
    rintro _ ⟨j, rfl⟩
    exact b.coord_apply_ne fun h => hi ⟨j, h.symm⟩
  exact convexHull_min hsub hconv hx

/--
A point in the occupied hull has a containing boundary halfspace whose indices
are exactly the copies of a single occupied vertex.
Math Workspace anchor: h-0416d7e2d5f4fef0
-/
theorem repeated_simplex_inside_halfspace {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ convexHull ℝ (range (repeatedSimplexFamily d hn).point)) :
    ∃ i ∈ range (balancedVertexIndex n (d + 1) (Nat.succ_pos d)),
      ∃ a : EuclideanSpace ℝ (Fin d), a ≠ 0 ∧
        (repeatedSimplexFamily d hn).indicesIn (upperHalfspace a ⟪a, x⟫) =
          Finset.univ.filter (fun j => balancedVertexIndex n (d + 1) (Nat.succ_pos d) j = i) := by
  classical
  letI : Nontrivial (Fin (d + 1)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  let b := fullSimplexBasis d
  let g := balancedVertexIndex n (d + 1) (Nat.succ_pos d)
  let μ := repeatedSimplexFamily d hn
  have hx' : x ∈ convexHull ℝ (range (b ∘ g)) := hx
  have hxfull : x ∈ convexHull ℝ (range b) := by
    refine convexHull_mono ?_ hx'
    rintro _ ⟨j, rfl⟩
    exact mem_range_self (g j)
  have hpos : ∃ i, 0 < b.coord i x := by
    by_contra! h
    have hsum : (∑ i, b.coord i x) ≤ 0 := Finset.sum_nonpos fun i _ => h i
    rw [b.sum_coord_apply_eq_one x] at hsum
    norm_num at hsum
  obtain ⟨i, hi⟩ := hpos
  have hoccupied : i ∈ range g := by
    by_contra hnone
    exact hi.ne' (barycentric_coord_zero_of_no_vertex_copy b g hx' hnone)
  obtain ⟨a, ha, _, hvertices⟩ := barycentric_halfspace_single_vertex b hxfull i hi
  refine ⟨i, hoccupied, a, ha, ?_⟩
  change μ.indicesIn (upperHalfspace a ⟪a, x⟫) = Finset.univ.filter (fun j => g j = i)
  ext j
  simp only [μ.mem_indicesIn, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hvertices (g j)

/--
Every candidate point has a containing closed halfspace meeting at most the
rounded-up average number of indices.
Math Workspace anchor: h-0416d7e2d5f4fef0
-/
theorem repeated_simplex_halfspace_count {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ a : EuclideanSpace ℝ (Fin d), a ≠ 0 ∧
      x ∈ upperHalfspace a ⟪a, x⟫ ∧
      ((repeatedSimplexFamily d hn).indicesIn (upperHalfspace a ⟪a, x⟫)).card ≤
        ⌈(n : ℝ) / ((d : ℝ) + 1)⌉₊ := by
  classical
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let μ := repeatedSimplexFamily d hn
  have hcontains (a : EuclideanSpace ℝ (Fin d)) : x ∈ upperHalfspace a ⟪a, x⟫ :=
    show ⟪a, x⟫ ≤ ⟪a, x⟫ from le_rfl
  by_cases hx : x ∈ convexHull ℝ (range μ.point)
  · obtain ⟨i, _, a, ha, hindices⟩ := repeated_simplex_inside_halfspace hd hn hx
    refine ⟨a, ha, hcontains a, ?_⟩
    rw [hindices, balancedVertexIndex_fiber_card]
    simpa only [Nat.cast_add, Nat.cast_one] using
      balancedVertexMultiplicity_le_ceil n (d + 1) (Nat.succ_pos d) i
  · obtain ⟨a, ha, hsep⟩ := (μ.halfspaceDepth_zero_off_convexHull hx).2
    have hempty : μ.indicesIn (upperHalfspace a ⟪a, x⟫) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun j hj => ?_
      exact (hsep.notMem_of_mem_left (μ.mem_indicesIn.mp hj))
        (subset_convexHull ℝ _ (mem_range_self j))
    refine ⟨a, ha, hcontains a, ?_⟩
    change (μ.indicesIn (upperHalfspace a ⟪a, x⟫)).card ≤ _
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/--
The centerpoint lower bound attains the same rounded-up count for this family.
Math Workspace anchor: h-0416d7e2d5f4fef0
-/
theorem repeated_simplex_ceil_sharp {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    ∃ x : EuclideanSpace ℝ (Fin d),
      (∀ a b, a ≠ 0 → b ≤ ⟪a, x⟫ →
        ⌈(n : ℝ) / ((d : ℝ) + 1)⌉₊ ≤
          ((repeatedSimplexFamily d hn).indicesIn (upperHalfspace a b)).card) ∧
      ∃ a : EuclideanSpace ℝ (Fin d), a ≠ 0 ∧
        ((repeatedSimplexFamily d hn).indicesIn (upperHalfspace a ⟪a, x⟫)).card =
          ⌈(n : ℝ) / ((d : ℝ) + 1)⌉₊ := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let μ := repeatedSimplexFamily d hn
  have hw : ∀ i, μ.weight i = 1 / (Fintype.card (Fin n) : ℝ) := by
    intro i
    simp [μ, repeatedSimplexFamily]
  obtain ⟨x, _, hx⟩ := μ.exists_uniform_centerpoint hw
  have hbound (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) (ha : a ≠ 0) (hb : b ≤ ⟪a, x⟫) :
      ⌈(n : ℝ) / ((d : ℝ) + 1)⌉₊ ≤ (μ.indicesIn (upperHalfspace a b)).card := by
    simpa only [Fintype.card_fin, finrank_euclideanSpace_fin] using hx a b ha hb
  obtain ⟨a, ha, _, hle⟩ := repeated_simplex_halfspace_count hd hn x
  exact ⟨x, hbound, a, ha, le_antisymm hle (hbound a ⟪a, x⟫ ha le_rfl)⟩

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
