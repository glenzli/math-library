import MathLibrary.GeometricMeasureTheory.ShortNormalTubeVolume.ShortNormalEmbeddedShape

/-! # Reversing the orientation of actual normal coordinates -/

open Filter Set
open scoped Topology

namespace MathLibrary.GeometricMeasureTheory

section Sides

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Set E}

/-- Reversing the normal exchanges the image of the open positive strip
with the image of the actual open negative strip. -/
theorem short_normal_positive_image_neg_eq_negative_image (ν : M → E) (ε : ℝ) :
    shortNormalMap (-ν) '' ((univ : Set M) ×ˢ Ioo (0 : ℝ) ε) =
      shortNormalMap ν '' ((univ : Set M) ×ˢ Ioo (-ε) 0) := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩
    refine ⟨(x, -t), ⟨mem_univ x, ⟨neg_lt_neg ht.2, neg_lt_zero.mpr ht.1⟩⟩, ?_⟩
    simp only [shortNormalMap, Pi.neg_apply, neg_smul, smul_neg]
  · rintro ⟨⟨x, t⟩, ⟨_, ht⟩, rfl⟩
    refine ⟨(x, -t), ⟨mem_univ x, ⟨neg_pos.mpr ht.2, ?_⟩⟩, ?_⟩
    · simpa only [neg_neg] using neg_lt_neg ht.1
    · simp only [shortNormalMap, Pi.neg_apply, neg_smul_neg]

/-- Reversing the normal also sends the open negative strip to the
original open positive side. -/
theorem short_normal_negative_image_neg_eq_positive_image (ν : M → E) (ε : ℝ) :
    shortNormalMap (-ν) '' ((univ : Set M) ×ˢ Ioo (-ε) 0) =
      shortNormalMap ν '' ((univ : Set M) ×ˢ Ioo (0 : ℝ) ε) := by
  simpa only [neg_neg] using (short_normal_positive_image_neg_eq_negative_image (-ν) ε).symm

end Sides

local notation "E[" m "]" => EuclideanSpace ℝ (Fin (m + 1))

variable {m : ℕ} {M : Set E[m]} {ν : M → E[m]} {x : M}

/-- With the normal reversed, the original embedded position chart and
its open source still satisfy the full chart conditions. -/
def ShortNormalEmbeddedChart.reverseNormal (c : ShortNormalEmbeddedChart m M ν x) :
    ShortNormalEmbeddedChart m M (-ν) x where
  coordinates := c.coordinates
  center := c.center
  center_mem := c.center_mem
  center_eq := c.center_eq
  smoothOn := c.smoothOn
  regularOn := c.regularOn
  orthogonalOn := fun u hu v => by
    rw [Pi.neg_apply, inner_neg_left, c.orthogonalOn u hu v, neg_zero]

private theorem reverse_unit (hunit : ∀ x, ‖ν x‖ = 1) (y : M) : ‖(-ν) y‖ = 1 := by
  simpa only [Pi.neg_apply, norm_neg] using hunit y

/-- On the same actual tangent space, reversing the normal negates the
shape operator, by uniqueness of the operator representing the normal derivative. -/
theorem ShortNormalEmbeddedChart.reverseNormal_shape (c : ShortNormalEmbeddedChart m M ν x)
    (hν : Continuous ν) (hunit : ∀ y, ‖ν y‖ = 1) :
    c.reverseNormal.shape hν.neg (reverse_unit hunit) = -c.shape hν hunit := by
  let d := c.reverseNormal
  have hDiff : DifferentiableAt ℝ d.normal d.center :=
    (d.normal_contDiffAt hν.neg (reverse_unit hunit)).differentiableAt one_ne_zero
  have hUniqueShape := existsUnique_normal_tube_chart_shape d.regular hDiff
    (Eventually.of_forall fun q => reverse_unit hunit (d.coordinates q)) d.orthogonal.self_of_nhds
  have hNeg : NormalTubeChartShapeCompatible d.position d.normal d.center (-c.shape hν hunit) := by
    intro u
    have h := c.shape_compatible hν hunit u
    change -(↑(c.shape hν hunit (normalTubeTangentLift c.position c.center u)) : E[m]) =
      fderiv ℝ (fun q => -c.normal q) c.center u
    simpa only [fderiv_fun_neg, ContinuousLinearMap.neg_apply] using congrArg Neg.neg h
  exact hUniqueShape.unique (d.shape_compatible hν.neg (reverse_unit hunit)) hNeg

/-- The degree-`j` intrinsic curvature coefficient acquires the sign
`(-1)^j` under a reversal of the actual unit normal.

Math Workspace anchor: h-dc437b01d994ade0
-/
theorem ShortNormalEmbeddedChart.reverseNormal_sigma (c : ShortNormalEmbeddedChart m M ν x)
    (hν : Continuous ν) (hunit : ∀ y, ‖ν y‖ = 1) (j : ℕ) :
    tubeCurvatureSigma (c.reverseNormal.shape hν.neg (reverse_unit hunit)) j =
      (-1 : ℝ) ^ j * tubeCurvatureSigma (c.shape hν hunit) j := by
  rw [c.reverseNormal_shape hν hunit, ← neg_one_smul ℝ (c.shape hν hunit)]
  exact tube_curvature_sigma_smul (c.shape_symmetric hν hunit) (-1) j

end MathLibrary.GeometricMeasureTheory
