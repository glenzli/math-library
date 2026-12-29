import MathLibrary.GeometricMeasureTheory.BoxCovers.EuclideanBoxDimension
import MathLibrary.GeometricMeasureTheory.HalfOpenGrids.GridDiameterComparison
import MathLibrary.GeometricMeasureTheory.HalfOpenGrids.UnitCubeGridCount

/-!
# The actual box dimension of the closed unit square
-/

namespace MathLibrary.GeometricMeasureTheory

open Bornology Filter Set
open scoped Topology

/-- The lower and upper exponents of the true least diameter covering number
both equal two for the closed unit square.

Math Workspace anchor: h-26eead03660e10de
-/
theorem hasBoxDimension_closedUnitSquare : HasBoxDimension (closedEuclideanUnitCube 2) 2 := by
  let S := closedEuclideanUnitCube 2
  have hBound := closedEuclideanUnitCube_isBounded 2
  have hne := closedEuclideanUnitCube_nonempty 2
  obtain ⟨R, hR, _, hUpper⟩ := euclidean_diameterCoveringNumber_estimate (by decide) hBound hne
  let C : ℝ := (2 * R * Real.sqrt 2 + 1)^2
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hFilterEq : boxScaleFilter = 𝓝[>] (0 : ℝ) := nhdsWithin_Ioo_eq_nhdsGT zero_lt_one
  letI : NeBot boxScaleFilter := by
    rw [hFilterEq]
    infer_instance
  have hLogT : Tendsto (fun r : ℝ => Real.log (1 / r)) boxScaleFilter atTop := by
    rw [hFilterEq]
    simpa only [Function.comp_def, one_div] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hLogSmall (K : ℝ) : Tendsto (fun r : ℝ => K / Real.log (1 / r)) boxScaleFilter (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hLogT.inv_tendsto_atTop.const_mul K
  have hRatios : ∀ᶠ r in boxScaleFilter,
      2 - Real.log 4 / Real.log (1 / r) ≤ boxCoveringExponent S r ∧
      boxCoveringExponent S r ≤ 2 + Real.log C / Real.log (1 / r) := by
    filter_upwards [hScales] with r hr
    have hrpos := hr.1
    have hrlog : 0 < Real.log (1 / r) :=
      Real.log_pos ((lt_div_iff₀ hr.1).2 (by simpa only [one_mul] using hr.2))
    have hNpos : 0 < (diameterCoveringNumber r S : ℝ) := by
      exact_mod_cast (hUpper r hr).1
    have hCountComp : (gridCoverCount r S : ℝ) ≤ 4 * (diameterCoveringNumber r S : ℝ) := by
      have h := gridCoverCount_le_two_pow_mul_diameterCoveringNumber hr.1 hBound
      norm_num at h
      exact_mod_cast h
    have hLower : (1 / r)^2 ≤ 4 * (diameterCoveringNumber r S : ℝ) :=
      (gridCoverCount_closedUnitSquare_bounds hr.1 hr.2.le).1.trans hCountComp
    have hNUpper : (diameterCoveringNumber r S : ℝ) ≤ C * (1 / r)^2 :=
      (Nat.cast_le.2 (hUpper r hr).2.1).trans (hUpper r hr).2.2
    unfold boxCoveringExponent
    constructor
    · have h := Real.log_le_log (by positivity : 0 < (1 / r)^2) hLower
      rw [Real.log_pow, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hNpos.ne'] at h
      apply (le_div_iff₀ hrlog).2
      rw [sub_mul, div_mul_cancel₀ _ hrlog.ne', sub_le_iff_le_add]
      simpa only [Nat.cast_ofNat, add_comm] using h
    · have h := Real.log_le_log hNpos hNUpper
      rw [Real.log_mul hC.ne' (by positivity : (1 / r)^2 ≠ 0), Real.log_pow (1 / r) 2] at h
      apply (div_le_iff₀ hrlog).2
      rw [add_mul, div_mul_cancel₀ _ hrlog.ne']
      simpa only [Nat.cast_ofNat, add_comm] using h
  have hLimBelow : Tendsto (fun r : ℝ => 2 - Real.log 4 / Real.log (1 / r)) boxScaleFilter (𝓝 2) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub (hLogSmall (Real.log 4))
  have hLimAbove : Tendsto (fun r : ℝ => 2 + Real.log C / Real.log (1 / r)) boxScaleFilter (𝓝 2) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add (hLogSmall (Real.log C))
  have hT : Tendsto (boxCoveringExponent S) boxScaleFilter (𝓝 2) :=
    hLimBelow.squeeze' hLimAbove (hRatios.mono fun _ h => h.1) (hRatios.mono fun _ h => h.2)
  exact ⟨hT.liminf_eq, hT.limsup_eq⟩

end MathLibrary.GeometricMeasureTheory
