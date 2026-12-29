import MathLibrary.GeometricMeasureTheory.SaddleDiskArea.SaddleDiskRadialIntegral
import MathLibrary.GeometricMeasureTheory.SmoothGraph.ScalarGraphArea

open MathLibrary.Analysis MeasureTheory Metric Set
open scoped ENNReal Gradient InnerProductSpace Real

namespace MathLibrary.GeometricMeasureTheory

private abbrev SaddlePlane := EuclideanSpace ℝ (Fin 2)
private abbrev SaddleSpace := EuclideanSpace ℝ (Fin 3)

/-- The scalar saddle height in the actual standard Euclidean coordinates. -/
def saddleHeight (p : SaddlePlane) : ℝ := (p 0)^2 - (p 1)^2

/-- The graph in source coordinates, including the circle at radius (R). -/
def saddleGraphDisk (R : ℝ) : Set SaddleSpace :=
  {w | (w 0)^2 + (w 1)^2 ≤ R^2 ∧ w 2 = (w 0)^2 - (w 1)^2}

private noncomputable def saddleDerivative (p : SaddlePlane) : SaddlePlane →L[ℝ] ℝ :=
  (2 * p 0) • EuclideanSpace.proj 0 - (2 * p 1) • EuclideanSpace.proj 1

private theorem hasFDerivAt_saddleHeight (p : SaddlePlane) :
    HasFDerivAt saddleHeight (saddleDerivative p) p := by
  have hx := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := p)).pow 2
  have hy := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := p)).pow 2
  convert hx.sub hy using 1
  simp [saddleDerivative,nsmul_eq_mul]

private theorem saddleHeight_contDiff : ContDiff ℝ 1 saddleHeight := by
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).sub
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))

/-- The gradient is exactly ((2x,-2y)) in the standard Euclidean coordinates.

Math Workspace anchor: h-eba7465fb6f072bc
-/
theorem saddleHeight_gradient (p : SaddlePlane) :
    ∇ saddleHeight p = WithLp.toLp 2 ![2*p 0,-(2*p 1)] := by
  let v : SaddlePlane := WithLp.toLp 2 ![2*p 0,-(2*p 1)]
  have hDual : InnerProductSpace.toDual ℝ SaddlePlane v = saddleDerivative p := by
    ext q
    rw [InnerProductSpace.toDual_apply_apply,PiLp.inner_apply,Fin.sum_univ_two]
    change q 0 * (2*p 0) + q 1 * (-(2*p 1)) = (2*p 0)*q 0 - (2*p 1)*q 1
    ring
  have hGrad : HasGradientAt saddleHeight v p := by
    rw [hasGradientAt_iff_hasFDerivAt,hDual]
    exact hasFDerivAt_saddleHeight p
  exact hGrad.gradient

private theorem saddleHeight_gradient_norm_sq (p : SaddlePlane) :
    ‖∇ saddleHeight p‖^2 = 4*‖p‖^2 := by
  simp only [saddleHeight_gradient,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
  change (2*p 0)^2 + (-(2*p 1))^2 = 4*((p 0)^2 + (p 1)^2)
  ring

/-- The Gram Jacobian is the actual Euclidean area density of the saddle graph.

Math Workspace anchor: h-eba7465fb6f072bc
-/
theorem saddleGraph_gramJacobian (p : SaddlePlane) :
    rectangular_gram_jacobian (fderiv ℝ (scalarEuclideanGraph saddleHeight) p) = saddleAreaDensity p := by
  rw [scalarEuclideanGraph_gramJacobian (hasFDerivAt_saddleHeight p).differentiableAt,
    saddleHeight_gradient_norm_sq,saddleAreaDensity]

private theorem saddleGraph_coordinates (p : SaddlePlane) :
    scalarEuclideanGraph saddleHeight p = WithLp.toLp 2 ![p 0,p 1,saddleHeight p] := by
  apply (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := 2) (m := 1)).injective
  apply Prod.ext
  · rw [scalarEuclideanGraph,euclideanGraph_coordinates]
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  · apply PiLp.ext
    intro i
    fin_cases i
    exact scalarEuclideanGraph_height saddleHeight p

private theorem mem_saddleDisk_iff {R : ℝ} (hR : 0 ≤ R) (p : SaddlePlane) :
    p ∈ saddleDisk R ↔ (p 0)^2 + (p 1)^2 ≤ R^2 := by
  rw [saddleDisk,mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg p) hR,
    EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

/-- The scalar graph parameterization gives the literal coordinate set in the exercise.

Math Workspace anchor: h-eba7465fb6f072bc
-/
theorem saddleGraphDisk_eq_image {R : ℝ} (hR : 0 ≤ R) :
    scalarEuclideanGraph saddleHeight '' saddleDisk R = saddleGraphDisk R := by
  ext w
  constructor
  · rintro ⟨p,hp,rfl⟩
    rw [saddleGraph_coordinates]
    exact ⟨(mem_saddleDisk_iff hR p).mp hp,rfl⟩
  · rintro ⟨hDisk,hHeight⟩
    let p : SaddlePlane := WithLp.toLp 2 ![w 0,w 1]
    refine ⟨p,(mem_saddleDisk_iff hR p).mpr hDisk,?_⟩
    rw [saddleGraph_coordinates]
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · rfl
    · exact hHeight.symm

/-- The first two coordinates of the actual graph image recover the entire
closed Euclidean disk.

Math Workspace anchor: h-eba7465fb6f072bc
-/
theorem saddleGraphDisk_projection {R : ℝ} (hR : 0 ≤ R) :
    (fun w : SaddleSpace => WithLp.toLp 2 ![w 0,w 1]) '' saddleGraphDisk R = saddleDisk R := by
  rw [← saddleGraphDisk_eq_image hR, image_image]
  have hComp : (fun w : SaddleSpace => WithLp.toLp 2 ![w 0,w 1]) ∘
      scalarEuclideanGraph saddleHeight = id := by
    funext p
    rw [Function.comp_apply,saddleGraph_coordinates]
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  change ((fun w : SaddleSpace => WithLp.toLp 2 ![w 0, w 1]) ∘
    scalarEuclideanGraph saddleHeight) '' saddleDisk R = saddleDisk R
  rw [hComp,image_id]

/-- The ordinary integral of the radial density equals the normalized measure
of the actual closed-disk graph.

Math Workspace anchor: h-eba7465fb6f072bc
-/
theorem saddleGraphDisk_area_eq_integral {R : ℝ} (hR : 0 ≤ R) :
    normalizedHausdorffMeasure 2 (saddleGraphDisk R) =
      ENNReal.ofReal (∫ p in saddleDisk R, saddleAreaDensity p) := by
  have hS : MeasurableSet (saddleDisk R) := measurableSet_closedBall
  have hInt : IntegrableOn saddleAreaDensity (saddleDisk R) :=
    continuous_saddleAreaDensity.continuousOn.integrableOn_compact (isCompact_closedBall (0 : SaddlePlane) R)
  let ha := (smoothScalarGraph_area (U := univ) (S := saddleDisk R) isOpen_univ hS
    (subset_univ _) saddleHeight_contDiff.contDiffOn).2
  rw [saddleGraphDisk_eq_image hR] at ha
  calc
    _ = ∫⁻ p in saddleDisk R, ENNReal.ofReal (saddleAreaDensity p) := by
      simpa only [saddleHeight_gradient_norm_sq,saddleAreaDensity] using ha
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (fun _ => Real.sqrt_nonneg _))).symm

/-- The exact closed-disk saddle area and the strict comparison to the
area of its planar projection.

Math Workspace anchor: h-e51f42ab27f8a702
-/
theorem saddleGraphDisk_area {R : ℝ} (hR : 0 < R) :
    normalizedHausdorffMeasure 2 (saddleGraphDisk R) =
      ENNReal.ofReal ((π/6)*((1+4*R^2)^(3/2 : ℝ)-1)) ∧
    (volume : Measure SaddlePlane) (saddleDisk R) = ENNReal.ofReal (π*R^2) ∧
    (volume : Measure SaddlePlane) (saddleDisk R) < normalizedHausdorffMeasure 2 (saddleGraphDisk R) := by
  refine ⟨?_,volume_saddleDisk hR.le,?_⟩
  · rw [saddleGraphDisk_area_eq_integral hR.le,saddleDisk_integral_closed_form hR]
  · rw [volume_saddleDisk hR.le,saddleGraphDisk_area_eq_integral hR.le]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr (saddleDisk_integral_gt_projection_area hR)

end MathLibrary.GeometricMeasureTheory
