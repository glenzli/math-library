import MathLibrary.Analysis.CoareaFormula.ScalarChartSliceTransport
import MathLibrary.Analysis.SmoothSard.SardEuclideanCoordinateTransport
import MathLibrary.GeometricMeasureTheory.SquaredRadiusBallLaw.SquaredRadiusFibers
import MathLibrary.GeometricMeasureTheory.ThreeHalfCircle.ThreeHalfCircleArcLengths
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp

namespace MathLibrary.GeometricMeasureTheory

open Function MathLibrary.Analysis MeasureTheory MeasureTheory.Measure Metric Set WithLp
open scoped ENNReal Matrix

local notation "𝔼[" n "]" => EuclideanSpace ℝ (Fin n)

noncomputable section

/-- The true open cylinder and its ordinary orthonormal Euclidean coordinates. -/
def vectorCylinderDomain (H : ℝ) : Set 𝔼[3] :=
  {p | p 0 ^ 2 + p 1 ^ 2 < 1 ∧ p 2 ∈ Ioo 0 H}

/-- The smooth map on the cylinder imposes squared radius and height. -/
def vectorCylinderMap (p : 𝔼[3]) : 𝔼[2] := toLp 2 ![p 0 ^ 2 + p 1 ^ 2, p 2]

/-- The physical fiber keeps all and only the points in the original open cylinder. -/
def vectorCylinderFiber (H : ℝ) (y : 𝔼[2]) : Set 𝔼[3] :=
  vectorCylinderDomain H ∩ vectorCylinderMap ⁻¹' {y}

private abbrev coordinate (i : Fin 3) : 𝔼[3] →L[ℝ] ℝ := PiLp.proj 2 (fun _ => ℝ) i

theorem vectorCylinderMap_contDiff : ContDiff ℝ 1 vectorCylinderMap := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · exact ((coordinate 0).contDiff.pow _).add ((coordinate 1).contDiff.pow _)
  · exact (coordinate 2).contDiff

private def cylinderDerivative (p : 𝔼[3]) : 𝔼[3] →L[ℝ] 𝔼[2] :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![(2 * p 0) • coordinate 0 + (2 * p 1) • coordinate 1, coordinate 2])

private theorem vectorCylinderMap_hasFDerivAt (p : 𝔼[3]) :
    HasFDerivAt vectorCylinderMap (cylinderDerivative p) p := by
  have h : HasFDerivAt (fun x : 𝔼[3] => ![x 0 ^ 2 + x 1 ^ 2, x 2])
      (ContinuousLinearMap.pi ![(2 * p 0) • coordinate 0 + (2 * p 1) • coordinate 1, coordinate 2]) p := by
    apply hasFDerivAt_pi.2
    intro i
    fin_cases i
    · change HasFDerivAt (fun x : 𝔼[3] => x 0 ^ 2 + x 1 ^ 2)
        ((2 * p 0) • coordinate 0 + (2 * p 1) • coordinate 1) p
      simpa only [Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by decide, pow_one, nsmul_eq_mul, Pi.add_def] using
        (((coordinate 0).hasFDerivAt (x := p)).pow 2).add (((coordinate 1).hasFDerivAt (x := p)).pow 2)
    · exact (coordinate 2).hasFDerivAt
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp p h

private theorem vectorCylinder_fderiv_apply (p v : 𝔼[3]) :
    fderiv ℝ vectorCylinderMap p v = toLp 2 ![2 * p 0 * v 0 + 2 * p 1 * v 1, v 2] := by
  rw [(vectorCylinderMap_hasFDerivAt p).fderiv]
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- The actual derivative has the orthogonal Cartesian rows in the solution.

Math Workspace anchor: h-e53b04c92443dc0f
-/
theorem vectorCylinder_derivative_matrix (p : 𝔼[3]) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (fderiv ℝ vectorCylinderMap p).toLinearMap = !![2 * p 0, 2 * p 1, 0; 0, 0, 1] := by
  ext i j
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  change (fderiv ℝ vectorCylinderMap p (EuclideanSpace.basisFun (Fin 3) ℝ j)) i = _
  rw [EuclideanSpace.basisFun_apply, vectorCylinder_fderiv_apply]
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single, Matrix.cons_val_two]

/-- The chapter's row Gram determinant for the actual derivative. -/
def vectorCylinderJacobian (p : 𝔼[3]) : ℝ :=
  let D := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (fderiv ℝ vectorCylinderMap p).toLinearMap
  Real.sqrt (D * D.transpose).det

/-- The genuine vector coarea Jacobian equals twice the physical radius.

Math Workspace anchor: h-e53b04c92443dc0f
-/
theorem vectorCylinderJacobian_eq (p : 𝔼[3]) :
    vectorCylinderJacobian p = 2 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  let D : Matrix (Fin 2) (Fin 3) ℝ := !![2 * p 0, 2 * p 1, 0; 0, 0, 1]
  have hGram : D * D.transpose = !![4 * (p 0 ^ 2 + p 1 ^ 2), 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_two]
    all_goals ring
  unfold vectorCylinderJacobian
  rw [vectorCylinder_derivative_matrix]
  change Real.sqrt (D * D.transpose).det = _
  rw [hGram, Matrix.det_fin_two]
  change Real.sqrt (4 * (p 0 ^ 2 + p 1 ^ 2) * 1 - 0 * 0) = _
  rw [mul_one, mul_zero, sub_zero, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

private theorem vectorCylinder_derivative_surjective (p : 𝔼[3]) :
    Surjective (fderiv ℝ vectorCylinderMap p) ↔ p 0 ≠ 0 ∨ p 1 ≠ 0 := by
  constructor
  · intro h
    by_contra! hZero
    obtain ⟨v, hv⟩ := h (toLp 2 ![1, 0])
    have h0 := congrArg (fun w : 𝔼[2] => w 0) hv
    rw [vectorCylinder_fderiv_apply] at h0
    change 2 * p 0 * v 0 + 2 * p 1 * v 1 = 1 at h0
    simp [hZero.1, hZero.2] at h0
  · rintro (h0 | h1) w
    · refine ⟨toLp 2 ![w 0 / (2 * p 0), 0, w 1], ?_⟩
      rw [vectorCylinder_fderiv_apply]
      apply PiLp.ext
      intro i
      fin_cases i
      · change 2 * p 0 * (w 0 / (2 * p 0)) + 2 * p 1 * 0 = w 0
        field_simp [h0]
        ring
      · rfl
    · refine ⟨toLp 2 ![0, w 0 / (2 * p 1), w 1], ?_⟩
      rw [vectorCylinder_fderiv_apply]
      apply PiLp.ext
      intro i
      fin_cases i
      · change 2 * p 0 * 0 + 2 * p 1 * (w 0 / (2 * p 1)) = w 0
        field_simp [h1]
        ring
      · rfl

/-- The critical set in the physical domain is precisely the open axis segment.

Math Workspace anchor: h-e53b04c92443dc0f
-/
theorem vectorCylinder_critical_set (H : ℝ) :
    {p ∈ vectorCylinderDomain H | ¬ Surjective (fderiv ℝ vectorCylinderMap p)} =
      {p : 𝔼[3] | p 0 = 0 ∧ p 1 = 0 ∧ p 2 ∈ Ioo 0 H} := by
  ext p
  change ((_ ∧ _) ∧ _) ↔ _
  rw [vectorCylinder_derivative_surjective, not_or]
  constructor
  · rintro ⟨⟨_, hp⟩, h₀, h₁⟩
    exact ⟨not_not.mp h₀, not_not.mp h₁, hp⟩
  · rintro ⟨h₀, h₁, hp⟩
    exact ⟨⟨by simp [h₀, h₁], hp⟩, ⟨not_not.mpr h₀, not_not.mpr h₁⟩⟩

/-- Removing the actual last coordinate gives the Euclidean base point. -/
def vectorCylinderBase (p : 𝔼[3]) : 𝔼[2] := (euclidean_pivot_prod (Fin.last 2) p).2

theorem vectorCylinderBase_sq (p : 𝔼[3]) :
    ‖vectorCylinderBase p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- Inserting the fixed height in the Euclidean plane is an actual isometry. -/
def vectorCylinderSlice (s : ℝ) : 𝔼[2] → 𝔼[3] := scalar_chart_parameter (Fin.last 2) s

private theorem vectorCylinderSlice_isometry (s : ℝ) : Isometry (vectorCylinderSlice s) :=
  isometry_scalar_chart_parameter (Fin.last 2) s

private theorem vectorCylinderSlice_base (s : ℝ) (z : 𝔼[2]) :
    vectorCylinderBase (vectorCylinderSlice s z) = z :=
  congrArg Prod.snd ((euclidean_pivot_prod (Fin.last 2)).apply_symm_apply (s, z))

private theorem vectorCylinderSlice_height (s : ℝ) (z : 𝔼[2]) :
    vectorCylinderSlice s z 2 = s := scalar_chart_parameter_height (Fin.last 2) s z

private theorem vectorCylinder_fiber_mem {H : ℝ} {y : 𝔼[2]} {p : 𝔼[3]} :
    p ∈ vectorCylinderFiber H y ↔
      (p 0 ^ 2 + p 1 ^ 2 < 1 ∧ p 2 ∈ Ioo 0 H) ∧
        p 0 ^ 2 + p 1 ^ 2 = y 0 ∧ p 2 = y 1 := by
  change ((_ ∧ _) ∧ vectorCylinderMap p = y) ↔ _
  constructor
  · rintro ⟨hp, hy⟩
    exact ⟨hp, congrArg (fun w : 𝔼[2] => w 0) hy, congrArg (fun w : 𝔼[2] => w 1) hy⟩
  · rintro ⟨hp, ht, hs⟩
    refine ⟨hp, PiLp.ext fun i => ?_⟩
    fin_cases i
    · exact ht
    · exact hs

/-- A regular fiber is the real Euclidean circle in its own horizontal plane.

Math Workspace anchor: h-e53b04c92443dc0f
-/
theorem vectorCylinder_fiber_circle {H : ℝ} {y : 𝔼[2]} (ht : y 0 ∈ Ioo 0 1)
    (hs : y 1 ∈ Ioo 0 H) :
    vectorCylinderFiber H y = vectorCylinderSlice (y 1) '' sphere 0 (Real.sqrt (y 0)) := by
  ext p
  rw [vectorCylinder_fiber_mem]
  constructor
  · rintro ⟨_, hRadial, hHeight⟩
    refine ⟨vectorCylinderBase p, ?_, ?_⟩
    · rw [mem_sphere, dist_zero_right, ← Real.sqrt_sq (norm_nonneg (vectorCylinderBase p)),
        vectorCylinderBase_sq, hRadial]
    · change (euclidean_pivot_prod (Fin.last 2)).symm (y 1, vectorCylinderBase p) = p
      rw [← hHeight]
      exact (euclidean_pivot_prod (Fin.last 2)).symm_apply_apply p
  · rintro ⟨z, hz, rfl⟩
    have hNorm : ‖z‖ = Real.sqrt (y 0) := by
      simpa only [mem_sphere, dist_zero_right] using hz
    have hRadius : vectorCylinderSlice (y 1) z 0 ^ 2 + vectorCylinderSlice (y 1) z 1 ^ 2 = y 0 := by
      rw [← vectorCylinderBase_sq, vectorCylinderSlice_base, hNorm, Real.sq_sqrt ht.1.le]
    have hHeight := vectorCylinderSlice_height (y 1) z
    exact ⟨⟨hRadius ▸ ht.2, hHeight ▸ hs⟩, hRadius, hHeight⟩

/-- The fiber over a critical value in the height interval is a singleton. -/
theorem vectorCylinder_zero_fiber {H : ℝ} {y : 𝔼[2]} (ht : y 0 = 0) (hs : y 1 ∈ Ioo 0 H) :
    vectorCylinderFiber H y = ({toLp 2 ![0, 0, y 1]} : Set 𝔼[3]) := by
  ext p
  rw [vectorCylinder_fiber_mem, mem_singleton_iff]
  constructor
  · rintro ⟨_, hRadial, hHeight⟩
    rw [ht] at hRadial
    have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 1)]
    have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0)]
    apply PiLp.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact hHeight
  · rintro rfl
    simp [ht, hs]

private theorem vectorCylinder_fiber_empty {H : ℝ} {y : 𝔼[2]}
    (hy : ¬ (y 0 ∈ Ico 0 1 ∧ y 1 ∈ Ioo 0 H)) :
    vectorCylinderFiber H y = ∅ := by
  apply eq_empty_iff_forall_notMem.2
  intro p hp
  obtain ⟨⟨hRadius, hHeight⟩, hR, hH⟩ := vectorCylinder_fiber_mem.1 hp
  exact hy ⟨⟨hR ▸ add_nonneg (sq_nonneg _) (sq_nonneg _), hR ▸ hRadius⟩, hH ▸ hHeight⟩

/-- Length of the unit circle obtained from the already verified arc-area computation. -/
private theorem vectorCylinder_unitCircle_measure :
    normalizedHausdorffMeasure 1 (sphere (0 : 𝔼[2]) 1) = ENNReal.ofReal (2 * Real.pi) := by
  have h := threeHalfCircle_image_area
  rw [threeHalfCircle_image] at h
  simpa only [sphere, dist_zero_right] using h

/-- Actual normalized one-dimensional Hausdorff mass for every physical fiber.
This includes the critical singletons and all empty fibers.

Math Workspace anchor: h-e53b04c92443dc0f
-/
theorem vectorCylinder_fiber_measure (H : ℝ) (y : 𝔼[2]) :
    normalizedHausdorffMeasure 1 (vectorCylinderFiber H y) =
      if y 0 ∈ Ioo 0 1 ∧ y 1 ∈ Ioo 0 H then ENNReal.ofReal (2 * Real.pi * Real.sqrt (y 0))
      else 0 := by
  by_cases hRegular : y 0 ∈ Ioo 0 1 ∧ y 1 ∈ Ioo 0 H
  · have hSlice :
        normalizedHausdorffMeasure 1 (vectorCylinderSlice (y 1) '' sphere 0 (Real.sqrt (y 0))) =
          normalizedHausdorffMeasure 1 (sphere (0 : 𝔼[2]) (Real.sqrt (y 0))) := by
      simp only [normalizedHausdorffMeasure_one_eq_hausdorffMeasure]
      exact (vectorCylinderSlice_isometry (y 1)).hausdorffMeasure_image (Or.inl zero_le_one) _
    rw [if_pos hRegular, vectorCylinder_fiber_circle hRegular.1 hRegular.2, hSlice,
      normalizedHausdorffMeasure_sphere_scale 1 (Real.sqrt_pos.2 hRegular.1.1),
      pow_one, vectorCylinder_unitCircle_measure,
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm (Real.sqrt (y 0))]
  · rw [if_neg hRegular]
    by_cases hCritical : y 0 = 0 ∧ y 1 ∈ Ioo 0 H
    · rw [vectorCylinder_zero_fiber hCritical.1 hCritical.2,
        normalizedHausdorffMeasure_one_eq_hausdorffMeasure]
      exact (noAtoms_hausdorff 𝔼[3] zero_lt_one).measure_singleton _
    · have hEmpty : ¬ (y 0 ∈ Ico 0 1 ∧ y 1 ∈ Ioo 0 H) := by
        rintro ⟨⟨h₀, h₁⟩, hZ⟩
        rcases h₀.eq_or_lt with hSame | hPos
        · exact hCritical ⟨hSame.symm, hZ⟩
        · exact hRegular ⟨⟨hPos, h₁⟩, hZ⟩
      rw [vectorCylinder_fiber_empty hEmpty, measure_empty]

end

end MathLibrary.GeometricMeasureTheory
