import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Complex

open Set
open scoped Matrix

namespace MathLibrary.GeometricMeasureTheory

/-- The actual complex unit disk with the Euclidean metric, and with its boundary excluded. -/
def complexSquareDisk : Set ℂ := Metric.ball 0 1

/-- The fiber of the complex square map restricted to the open unit disk. -/
def complexSquareDiskFiber (t : ℂ) : Set ℂ := complexSquareDisk ∩ (fun z : ℂ => z ^ 2) ⁻¹' {t}

theorem mem_complex_square_disk_fiber_iff {z t : ℂ} :
    z ∈ complexSquareDiskFiber t ↔ ‖z‖ < 1 ∧ z ^ 2 = t := by
  simp [complexSquareDiskFiber, complexSquareDisk, Metric.mem_ball, dist_zero_right]

set_option backward.isDefEq.respectTransparency false in
/-- The derivative on the actual real plane is multiplication by the complex number twice the base point.

Math Workspace anchor: h-7a949655e525b828
-/
theorem complex_square_real_fderiv_apply (z w : ℂ) :
    fderiv ℝ (fun u : ℂ => u ^ 2) z w = (2 * z) * w := by
  rw [(hasFDerivAt_pow (𝕜 := ℝ) (x := z) 2).fderiv]
  change ((2 : ℕ) • z ^ (2 - 1)) * w = _
  simp [nsmul_eq_mul]

private theorem complex_square_real_fderiv_linear (z : ℂ) :
    (fderiv ℝ (fun u : ℂ => u ^ 2) z).toLinearMap = Algebra.lmul ℝ ℂ (2 * z) := by
  ext w
  exact complex_square_real_fderiv_apply z w

theorem complex_square_real_determinant (z : ℂ) :
    LinearMap.det (fderiv ℝ (fun u : ℂ => u ^ 2) z).toLinearMap = 4 * ‖z‖ ^ 2 := by
  calc
    _ = Algebra.norm ℝ (2 * z : ℂ) := by
      rw [complex_square_real_fderiv_linear]
      exact (Algebra.norm_apply ℝ (2 * z : ℂ)).symm
    _ = Complex.normSq (2 * z) := Algebra.norm_complex_apply _
    _ = _ := by
      rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_two]
      ring

/-- The real two-dimensional Jacobian of the complex square is its absolute real determinant. -/
noncomputable def complexSquareRealJacobian (z : ℂ) : ℝ :=
  |LinearMap.det (fderiv ℝ (fun u : ℂ => u ^ 2) z).toLinearMap|

theorem complex_square_real_jacobian (z : ℂ) : complexSquareRealJacobian z = 4 * ‖z‖ ^ 2 := by
  rw [complexSquareRealJacobian, complex_square_real_determinant, abs_of_nonneg (by positivity)]

/-- The absolute determinant agrees with the row Gram formula in the actual Cartesian orthonormal basis.

Math Workspace anchor: h-7a949655e525b828
-/
theorem complex_square_row_gram_jacobian (z : ℂ) :
    let D := LinearMap.toMatrix Complex.orthonormalBasisOneI.toBasis
      Complex.orthonormalBasisOneI.toBasis (fderiv ℝ (fun u : ℂ => u ^ 2) z).toLinearMap
    Real.sqrt (D * D.transpose).det = complexSquareRealJacobian z := by
  dsimp only
  rw [Matrix.det_mul, Matrix.det_transpose, LinearMap.det_toMatrix, ← sq,
    Real.sqrt_sq_eq_abs]
  rfl

theorem complex_square_disk_fiber_zero : complexSquareDiskFiber 0 = {0} := by
  ext z
  rw [mem_complex_square_disk_fiber_iff, mem_singleton_iff, sq_eq_zero_iff]
  refine ⟨And.right, ?_⟩
  rintro rfl
  simp

theorem complex_square_disk_fiber_outside {t : ℂ} (ht : 1 ≤ ‖t‖) : complexSquareDiskFiber t = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨hzD, hz⟩ := mem_complex_square_disk_fiber_iff.mp hz
  have hsq : ‖z‖ ^ 2 < 1 := by
    simpa using (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr hzD
  exact (not_lt_of_ge ht) (by simpa only [← norm_pow, hz] using hsq)

/-- Every nonzero target of norm less than one has exactly the two distinct opposite square roots. -/
theorem complex_square_disk_fiber_pair {t : ℂ} (ht : t ≠ 0) (hD : ‖t‖ < 1) :
    ∃ w : ℂ, w ≠ -w ∧ w ^ 2 = t ∧ complexSquareDiskFiber t = {w, -w} := by
  let w := t ^ ((2 : ℂ)⁻¹)
  have hw : w ^ 2 = t := Complex.cpow_nat_inv_pow t (by decide : (2 : ℕ) ≠ 0)
  have hw0 : w ≠ 0 := fun h => ht (by simpa [h] using hw.symm)
  have hne : w ≠ -w := fun he => hw0 (CharZero.neg_eq_self_iff.mp he.symm)
  have hnorm : ‖w‖ < 1 := by
    apply (sq_lt_sq₀ (norm_nonneg w) zero_le_one).mp
    simpa only [← norm_pow, hw, one_pow] using hD
  refine ⟨w, hne, hw, ?_⟩
  ext z
  constructor
  · intro hz
    have hsq : z ^ 2 = w ^ 2 := (mem_complex_square_disk_fiber_iff.mp hz).2.trans hw.symm
    simpa only [mem_insert_iff, mem_singleton_iff] using sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · intro hz
    rcases (show z = w ∨ z = -w by simpa only [mem_insert_iff, mem_singleton_iff] using hz) with rfl | rfl
    · exact mem_complex_square_disk_fiber_iff.mpr ⟨hnorm, hw⟩
    · exact mem_complex_square_disk_fiber_iff.mpr (by simpa using And.intro hnorm hw)

theorem complex_square_disk_fiber_finite (t : ℂ) : (complexSquareDiskFiber t).Finite := by
  by_cases ht : t = 0
  · subst t
    rw [complex_square_disk_fiber_zero]
    exact finite_singleton _
  · by_cases hD : ‖t‖ < 1
    · obtain ⟨w, _, _, he⟩ := complex_square_disk_fiber_pair ht hD
      rw [he]
      exact (finite_singleton _).insert _
    · rw [complex_square_disk_fiber_outside (not_lt.mp hD)]
      exact finite_empty

/-- The number of actual preimages in the open disk. -/
noncomputable def complexSquareDiskMultiplicity (t : ℂ) : ℕ := (complexSquareDiskFiber t).ncard

/-- Math Workspace anchor: h-7a949655e525b828
-/
theorem complex_square_disk_multiplicity (t : ℂ) :
    complexSquareDiskMultiplicity t = if t = 0 then 1 else if ‖t‖ < 1 then 2 else 0 := by
  classical
  unfold complexSquareDiskMultiplicity
  by_cases ht : t = 0
  · subst t
    rw [if_pos rfl, complex_square_disk_fiber_zero, ncard_singleton]
  · rw [if_neg ht]
    by_cases hD : ‖t‖ < 1
    · obtain ⟨w, hne, _, he⟩ := complex_square_disk_fiber_pair ht hD
      rw [if_pos hD, he, ncard_pair hne]
    · rw [if_neg hD, complex_square_disk_fiber_outside (not_lt.mp hD), ncard_empty]

end MathLibrary.GeometricMeasureTheory
