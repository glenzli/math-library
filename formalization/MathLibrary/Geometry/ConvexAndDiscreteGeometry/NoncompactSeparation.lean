import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SeparationExamples
import MathLibrary.Geometry.ConvexAndDiscreteGeometry.StrongSeparation

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set Filter
open scoped RealInnerProductSpace Topology

noncomputable section

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/--
The portion of the first quadrant on or above the positive branch of st = 1.
Math Workspace anchor: h-e0f3e7d3e37bb44e
-/
def upperHyperbolicRegion : Set Plane := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 1 ≤ x 0 * x 1}

/--
Reflection in the horizontal axis is a real linear isometry of the plane.
Math Workspace anchor: h-e0f3e7d3e37bb44e
-/
def horizontalReflection : Plane ≃ₗᵢ[ℝ] Plane where
  toLinearEquiv :=
    { toFun := fun x => planePoint (x 0) (-(x 1))
      invFun := fun x => planePoint (x 0) (-(x 1))
      left_inv := by
        intro x
        change planePoint (x 0) (-(-(x 1))) = x
        rw [neg_neg, planePoint_eta]
      right_inv := by
        intro x
        change planePoint (x 0) (-(-(x 1))) = x
        rw [neg_neg, planePoint_eta]
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        fin_cases i
        · rfl
        · change -(x 1 + y 1) = -(x 1) + -(y 1)
          ring
      map_smul' := by
        intro a x
        apply PiLp.ext
        intro i
        fin_cases i
        · rfl
        · change -(a * x 1) = a * -(x 1)
          ring }
  norm_map' := by
    intro x
    change ‖planePoint (x 0) (-(x 1))‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    calc
      ‖planePoint (x 0) (-(x 1))‖ ^ 2 = (x 0) ^ 2 + (-(x 1)) ^ 2 := planePoint_norm_sq _ _
      _ = (x 0) ^ 2 + (x 1) ^ 2 := by ring
      _ = ‖x‖ ^ 2 := by rw [← planePoint_norm_sq, planePoint_eta]

/--
The reflected region consists of the points (s,-t) for (s,t) in the upper region.
Math Workspace anchor: h-e0f3e7d3e37bb44e
-/
def lowerHyperbolicRegion : Set Plane := horizontalReflection '' upperHyperbolicRegion

private theorem continuous_plane_coord (i : Fin 2) : Continuous (fun x : Plane => x i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i

/--
The product condition and the two sign conditions define a closed set.
Math Workspace anchor: h-e0f3e7d3e37bb44e
-/
theorem isClosed_upperHyperbolicRegion : IsClosed upperHyperbolicRegion :=
  (isClosed_le continuous_const (continuous_plane_coord 0)).inter
    ((isClosed_le continuous_const (continuous_plane_coord 1)).inter
      (isClosed_le continuous_const ((continuous_plane_coord 0).mul (continuous_plane_coord 1))))

/--
A convex combination of points in the upper region again has coordinate product at least one.
Math Workspace anchor: h-e0f3e7d3e37bb44e
-/
theorem convex_upperHyperbolicRegion : Convex ℝ upperHyperbolicRegion := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx₀, hx₁, hxprod⟩
  rcases hy with ⟨hy₀, hy₁, hyprod⟩
  change 0 ≤ a * x 0 + b * y 0 ∧ 0 ≤ a * x 1 + b * y 1 ∧
    1 ≤ (a * x 0 + b * y 0) * (a * x 1 + b * y 1)
  refine ⟨add_nonneg (mul_nonneg ha hx₀) (mul_nonneg hb hy₀),
    add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hy₁), ?_⟩
  have hcrossProduct : 1 ≤ (x 0 * y 1) * (y 0 * x 1) := calc
    _ ≤ (x 0 * x 1) * (y 0 * y 1) := one_le_mul_of_one_le_of_one_le hxprod hyprod
    _ = _ := by ring
  have hcrossNonneg : 0 ≤ x 0 * y 1 + y 0 * x 1 :=
    add_nonneg (mul_nonneg hx₀ hy₁) (mul_nonneg hy₀ hx₁)
  have hcross : 2 ≤ x 0 * y 1 + y 0 * x 1 := by
    apply (sq_le_sq₀ (by norm_num) hcrossNonneg).mp
    nlinarith only [hcrossProduct, sq_nonneg (x 0 * y 1 - y 0 * x 1)]
  have hdiag₁ := mul_le_mul_of_nonneg_left hxprod (sq_nonneg a)
  have hdiag₂ := mul_le_mul_of_nonneg_left hyprod (sq_nonneg b)
  have hbetween := mul_le_mul_of_nonneg_left hcross (mul_nonneg ha hb)
  have hweighted : (a + b) ^ 2 ≤ (a * x 0 + b * y 0) * (a * x 1 + b * y 1) := by
    nlinarith only [hdiag₁, hdiag₂, hbetween]
  simpa only [hab, one_pow] using hweighted

/--
The reflected region is closed and convex by the linear isometry.
Math Workspace anchor: h-e0f3e7d3e37bb44e
-/
theorem lowerHyperbolicRegion_closed_convex : IsClosed lowerHyperbolicRegion ∧ Convex ℝ lowerHyperbolicRegion :=
  ⟨horizontalReflection.toHomeomorph.isClosedMap _ isClosed_upperHyperbolicRegion,
    convex_upperHyperbolicRegion.linear_image horizontalReflection.toLinearEquiv.toLinearMap⟩

private theorem upperHyperbolicRegion_height_pos {x : Plane} (hx : x ∈ upperHyperbolicRegion) : 0 < x 1 := by
  obtain ⟨_, hx₁, hxprod⟩ := hx
  refine lt_of_le_of_ne hx₁ ?_
  intro hzero
  rw [← hzero, mul_zero] at hxprod
  exact one_ne_zero (le_antisymm hxprod zero_le_one)

/--
The line t = 0 puts the two regions in opposite open halfplanes, so they are disjoint.
Math Workspace anchor: h-e0f3e7d3e37bb44e
-/
theorem hyperbolicRegions_opposite_sides :
    (∀ x ∈ upperHyperbolicRegion, 0 < x 1) ∧
      (∀ x ∈ lowerHyperbolicRegion, x 1 < 0) ∧ Disjoint upperHyperbolicRegion lowerHyperbolicRegion := by
  have hLower (x : Plane) (hx : x ∈ lowerHyperbolicRegion) : x 1 < 0 := by
    obtain ⟨y, hy, rfl⟩ := hx
    change -(y 1) < 0
    exact neg_neg_of_pos (upperHyperbolicRegion_height_pos hy)
  exact ⟨fun _ hx => upperHyperbolicRegion_height_pos hx, hLower,
    disjoint_left.mpr fun _ hx hy => (upperHyperbolicRegion_height_pos hx).not_gt (hLower _ hy)⟩

/--
The displayed reciprocal pair belongs to the two regions and has distance 2/k.
Math Workspace anchor: h-e0f3e7d3e37bb44e
-/
theorem hyperbolicRegions_reciprocal_pair {k : ℝ} (hk : 0 < k) :
    planePoint k (1 / k) ∈ upperHyperbolicRegion ∧ planePoint k (-(1 / k)) ∈ lowerHyperbolicRegion ∧
      ‖planePoint k (-(1 / k)) - planePoint k (1 / k)‖ = 2 / k := by
  have hupper : planePoint k (1 / k) ∈ upperHyperbolicRegion := by
    change 0 ≤ k ∧ 0 ≤ 1 / k ∧ 1 ≤ k * (1 / k)
    refine ⟨hk.le, by positivity, ?_⟩
    rw [one_div, mul_inv_cancel₀ hk.ne']
  refine ⟨hupper, ⟨planePoint k (1 / k), hupper, rfl⟩, ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [planePoint_sub, planePoint_norm_sq]
  ring

/--
The distance of the two reciprocal sequences tends to zero.
Math Workspace anchor: h-e0f3e7d3e37bb44e
-/
theorem hyperbolicRegions_dist_tendsto_zero :
    let k (n : ℕ) := (n : ℝ) + 1
    Tendsto (fun n => ‖planePoint (k n) (-(1 / k n)) - planePoint (k n) (1 / k n)‖)
      atTop (𝓝 0) := by
  let k (n : ℕ) := (n : ℝ) + 1
  have hdist :
      (fun n => ‖planePoint (k n) (-(1 / k n)) - planePoint (k n) (1 / k n)‖) =
        fun n => 2 / k n := funext fun n =>
    (hyperbolicRegions_reciprocal_pair (show 0 < k n by dsimp only [k]; positivity)).2.2
  change Tendsto (fun n => ‖planePoint (k n) (-(1 / k n)) - planePoint (k n) (1 / k n)‖) atTop (𝓝 0)
  rw [hdist]
  have h₁ : Tendsto (fun n => 1 / k n) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [zero_add, ← add_div, one_add_one_eq_two] using h₁.add h₁

/--
Both hyperbolic regions contain points of arbitrarily large first coordinate.
Math Workspace anchor: h-e0f3e7d3e37bb44e
-/
theorem hyperbolicRegions_unbounded (M : ℝ) :
    (∃ x ∈ upperHyperbolicRegion, M < x 0) ∧ (∃ y ∈ lowerHyperbolicRegion, M < y 0) := by
  let k := max M 0 + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hM : M < k := (le_max_left M 0).trans_lt (lt_add_one _)
  obtain ⟨hupper, hlower, _⟩ := hyperbolicRegions_reciprocal_pair hk
  exact ⟨⟨planePoint k (1 / k), hupper, hM⟩, ⟨planePoint k (-(1 / k)), hlower, hM⟩⟩

private theorem not_isCompact_of_unbounded_first_coord {C : Set Plane}
    (h : ∀ M : ℝ, ∃ x ∈ C, M < x 0) : ¬ IsCompact C := by
  intro hc
  obtain ⟨M, hM⟩ := (hc.image (continuous_plane_coord 0)).bddAbove
  obtain ⟨x, hx, hlt⟩ := h M
  exact hlt.not_ge (hM ⟨x, hx, rfl⟩)

/--
The nonempty closed convex regions are noncompact and have no common strong separation.
Math Workspace anchor: h-e0f3e7d3e37bb44e
-/
theorem hyperbolicRegions_not_strongly_separated :
    upperHyperbolicRegion.Nonempty ∧ lowerHyperbolicRegion.Nonempty ∧
      ¬ IsCompact upperHyperbolicRegion ∧ ¬ IsCompact lowerHyperbolicRegion ∧
      ¬ StronglySeparated upperHyperbolicRegion lowerHyperbolicRegion := by
  obtain ⟨⟨x, hx, _⟩, ⟨y, hy, _⟩⟩ := hyperbolicRegions_unbounded 0
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, not_isCompact_of_unbounded_first_coord
    (fun M => (hyperbolicRegions_unbounded M).1), not_isCompact_of_unbounded_first_coord
    (fun M => (hyperbolicRegions_unbounded M).2), ?_⟩
  intro hstrong
  obtain ⟨δ, hδ, hgap⟩ := hstrong.exists_pos_le_norm_sub
  refine hδ.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds hyperbolicRegions_dist_tendsto_zero ?_)
  intro n
  obtain ⟨hupper, hlower, _⟩ :=
    hyperbolicRegions_reciprocal_pair (show 0 < (n : ℝ) + 1 by positivity)
  exact hgap _ hupper _ hlower

/--
The downward directional support value of the upper region is zero and has no contact point.
Math Workspace anchor: h-e0f3e7d3e37bb44e
-/
theorem upperHyperbolicRegion_downward_support :
    let u := planePoint 0 (-1)
    innerSupportValue upperHyperbolicRegion u = (0 : EReal) ∧
      (∀ x ∈ upperHyperbolicRegion, ⟪u, x⟫ < 0) ∧
      (∀ s t : ℝ, planePoint s t ∈ normalHyperplane u 0 ↔ t = 0) ∧
      ¬ ∃ p, SupportsAt upperHyperbolicRegion p u 0 := by
  let u := planePoint 0 (-1)
  let σ := innerSupportValue upperHyperbolicRegion u
  have hlt (x : Plane) (hx : x ∈ upperHyperbolicRegion) : ⟪u, x⟫ < 0 := by
    simpa only [u, inner_plane_coordinates, zero_mul, zero_add, neg_one_mul] using
      neg_neg_of_pos (upperHyperbolicRegion_height_pos hx)
  have hupper : σ ≤ (0 : EReal) := supportValue_le_coe_iff.mpr fun x hx => (hlt x hx).le
  have hcoe : (σ.toReal : EReal) = σ :=
    EReal.coe_toReal (hupper.trans_lt (EReal.coe_lt_top 0)).ne
      (supportValue_ne_bot hyperbolicRegions_not_strongly_separated.1 _)
  have hbound (n : ℕ) : -(1 / ((n : ℝ) + 1)) ≤ σ.toReal := by
    obtain ⟨hx, _, _⟩ := hyperbolicRegions_reciprocal_pair (show 0 < (n : ℝ) + 1 by positivity)
    have hval : ⟪u, planePoint ((n : ℝ) + 1) (1 / ((n : ℝ) + 1))⟫ ≤ σ.toReal :=
      EReal.coe_le_coe_iff.mp ((le_supportValue (innerSL ℝ u).toLinearMap hx).trans_eq hcoe.symm)
    simpa only [u, inner_planePoint, zero_mul, zero_add, neg_one_mul] using hval
  have hlim : Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hlower : 0 ≤ σ.toReal := le_of_tendsto' hlim hbound
  refine ⟨le_antisymm hupper ((EReal.coe_le_coe hlower).trans_eq hcoe), hlt, ?_, ?_⟩
  · intro s t
    simp [mem_normalHyperplane, inner_planePoint]
  · rintro ⟨p, hp⟩
    exact (hlt p hp.1).ne hp.2.2.1

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
