import MathLibrary.Geometry.ConvexAndDiscreteGeometry.SupportingSeparation

namespace MathLibrary.Geometry.ConvexAndDiscreteGeometry

open Set
open scoped RealInnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/--
Two nonempty sets are strongly separated when they lie beyond two distinct levels
of the same unit normal.
Math Workspace anchor: h-0624f6bacf834df5
-/
def StronglySeparated (A B : Set E) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧
    ∃ (u : E) (α β : ℝ), ‖u‖ = 1 ∧ α < β ∧
      (∀ a ∈ A, ⟪u, a⟫ ≤ α) ∧ (∀ b ∈ B, β ≤ ⟪u, b⟫)

/--
The separation levels give a positive lower bound for every pairwise distance.
Math Workspace anchor: h-0624f6bacf834df5
-/
theorem StronglySeparated.exists_pos_le_norm_sub {A B : Set E} (h : StronglySeparated A B) :
    ∃ δ > 0, ∀ a ∈ A, ∀ b ∈ B, δ ≤ ‖b - a‖ := by
  obtain ⟨_, _, u, α, β, hu, hlevels, hA, hB⟩ := h
  refine ⟨β - α, sub_pos.mpr hlevels, ?_⟩
  intro a ha b hb
  calc
    β - α ≤ ⟪u, b - a⟫ := by
      rw [inner_sub_right]
      exact sub_le_sub (hB b hb) (hA a ha)
    _ ≤ ‖b - a‖ := by simpa only [hu, one_mul] using real_inner_le_norm u (b - a)

/--
Disjoint nonempty closed convex sets, with the first compact, attain their positive
pairwise distance. The normalized displacement between the nearest pair gives
separation levels whose difference is that distance.
Math Workspace anchor: h-d5f29fa86b192196
-/
theorem exists_closest_pair_strong_separation [ProperSpace E] {A B : Set E}
    (hA : A.Nonempty) (hB : B.Nonempty) (hcompact : IsCompact A) (hBclosed : IsClosed B)
    (hAconv : Convex ℝ A) (hBconv : Convex ℝ B) (hdisj : Disjoint A B) :
    ∃ a₀ ∈ A, ∃ b₀ ∈ B,
      let δ := ‖a₀ - b₀‖
      let u := δ⁻¹ • (b₀ - a₀)
      let α := ⟪u, a₀⟫
      let β := ⟪u, b₀⟫
      δ = (⨅ a : A, ⨅ b : B, ‖(a : E) - (b : E)‖) ∧
        0 < δ ∧ ‖u‖ = 1 ∧ β - α = δ ∧ α < β ∧
        (∀ a ∈ A, ⟪u, a⟫ ≤ α) ∧ (∀ b ∈ B, β ≤ ⟪u, b⟫) ∧
        convexProjection hA hcompact.isClosed hAconv b₀ = a₀ ∧
        convexProjection hB hBclosed hBconv a₀ = b₀ := by
  obtain ⟨a₀, ha₀, hmin⟩ := hcompact.exists_isMinOn hA
    (Metric.continuous_infDist_pt (s := B)).continuousOn
  let b₀ := convexProjection hB hBclosed hBconv a₀
  have hb₀ := convexProjection_isNearest hB hBclosed hBconv a₀
  let δ := ‖a₀ - b₀‖
  let u := δ⁻¹ • (b₀ - a₀)
  have hbound (a : E) (ha : a ∈ A) (b : E) (hb : b ∈ B) : δ ≤ ‖a - b‖ := calc
    δ = Metric.infDist a₀ B := hb₀.2
    _ ≤ Metric.infDist a B := hmin ha
    _ ≤ ‖a - b‖ := by simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hb
  letI : Nonempty A := ⟨⟨a₀, ha₀⟩⟩
  letI : Nonempty B := ⟨⟨b₀, hb₀.1⟩⟩
  have hbdd (a : A) : BddBelow (range fun b : B => ‖(a : E) - (b : E)‖) :=
    ⟨0, by rintro _ ⟨b, rfl⟩; exact norm_nonneg _⟩
  have habdd : BddBelow (range fun a : A => ⨅ b : B, ‖(a : E) - (b : E)‖) :=
    ⟨0, by rintro _ ⟨a, rfl⟩; exact le_ciInf fun b => norm_nonneg _⟩
  have hinf : δ = ⨅ a : A, ⨅ b : B, ‖(a : E) - (b : E)‖ := by
    refine le_antisymm (le_ciInf fun a => le_ciInf fun b => hbound a a.2 b b.2) ?_
    exact (ciInf_le habdd ⟨a₀, ha₀⟩).trans (ciInf_le (hbdd ⟨a₀, ha₀⟩) ⟨b₀, hb₀.1⟩)
  have hab : a₀ ≠ b₀ := fun heq => (disjoint_left.mp hdisj ha₀) (heq.symm ▸ hb₀.1)
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hnorm : ‖b₀ - a₀‖ = δ := norm_sub_rev _ _
  have hu : ‖u‖ = 1 := by
    change ‖δ⁻¹ • (b₀ - a₀)‖ = 1
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hδ.le), hnorm, inv_mul_cancel₀ hδ.ne']
  have hwidth : ⟪u, b₀⟫ - ⟪u, a₀⟫ = δ := by
    rw [← inner_sub_right]
    change ⟪δ⁻¹ • (b₀ - a₀), b₀ - a₀⟫ = δ
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, pow_two, ← mul_assoc,
      inv_mul_cancel₀ hδ.ne', one_mul]
  have hnearA : IsNearestPoint A b₀ a₀ := isNearestPoint_iff_norm_le.mpr ⟨ha₀, by
    intro a ha
    rw [hnorm, norm_sub_rev b₀ a]
    exact hbound a ha b₀ hb₀.1⟩
  have hsideA := (isNearestPoint_iff_inner_nonpos hAconv).mp hnearA
  have hsideB := (isNearestPoint_iff_inner_nonpos hBconv).mp hb₀
  refine ⟨a₀, ha₀, b₀, hb₀.1, hinf, hδ, hu, hwidth, by linarith, ?_, ?_, ?_, rfl⟩
  · intro a ha
    change ⟪u, a⟫ ≤ ⟪u, a₀⟫
    rw [← sub_nonpos, ← inner_sub_right]
    change ⟪δ⁻¹ • (b₀ - a₀), a - a₀⟫ ≤ 0
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hδ.le) (hsideA.2 a ha)
  · intro b hb
    change ⟪u, b₀⟫ ≤ ⟪u, b⟫
    rw [← sub_nonneg, ← inner_sub_right]
    change 0 ≤ ⟪δ⁻¹ • (b₀ - a₀), b - b₀⟫
    rw [real_inner_smul_left, show b₀ - a₀ = -(a₀ - b₀) by abel, inner_neg_left]
    exact mul_nonneg (inv_nonneg.mpr hδ.le) (neg_nonneg.mpr (hsideB.2 b hb))
  · exact (convexProjection_eq_iff_inner_nonpos hA hcompact.isClosed hAconv).mpr hsideA

end

end MathLibrary.Geometry.ConvexAndDiscreteGeometry
