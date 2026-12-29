import MathLibrary.GeometricMeasureTheory.CantorBoxDimension.CantorBoxDimension
import MathLibrary.GeometricMeasureTheory.GeometricScales.GridGeometricScales
import MathLibrary.GeometricMeasureTheory.GridProductDimensions.GridProductStableDimension
import MathLibrary.GeometricMeasureTheory.GridProducts.GridBoundaryExample
import MathLibrary.GeometricMeasureTheory.LipschitzBoxDimensions.LipschitzBoxCover
import MathLibrary.GeometricMeasureTheory.HalfOpenGrids.UnitCubeGridCount
import Mathlib.Topology.Order.LiminfLimsup

namespace MathLibrary.GeometricMeasureTheory

open Set Metric Bornology Filter
open scoped Topology

private def realEuclideanLine : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) where
  toEquiv :=
    { toFun := fun x => WithLp.toLp 2 (fun _ : Fin 1 => x)
      invFun := fun x => x 0
      left_inv := fun _ => rfl
      right_inv := fun x => by
        apply WithLp.ofLp_injective
        funext i
        exact congrArg (fun j => x j) (Subsingleton.elim 0 i) }
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [EuclideanSpace.dist_eq,Fintype.sum_unique]
    exact Real.sqrt_sq dist_nonneg

private theorem realGridSet_image (S : Set ℝ) : realGridSet S = realEuclideanLine '' S := rfl

private theorem realGridSet_isBounded {S : Set ℝ} (hS : IsBounded S) :
    IsBounded (realGridSet S) :=
  realEuclideanLine.isometry.lipschitz.isBounded_image hS

private theorem realGridSet_coveringNumber_eq {S : Set ℝ} (hS : IsBounded S) (hne : S.Nonempty)
    {r : ℝ} (hr : 0 < r) :
    diameterCoveringNumber r (realGridSet S) = diameterCoveringNumber r S := by
  let e := realEuclideanLine
  have hT : TotallyBounded S := hS.isCompact_closure.totallyBounded.subset subset_closure
  have hForward : ∀ x ∈ S, ∀ y ∈ S, dist (e x) (e y) ≤ 1 * dist x y := by
    intro x _ y _
    rw [e.isometry.dist_eq,one_mul]
  have hUp := diameterCoveringNumber_image_le_of_lipschitzOn e hT hne zero_le_one hr hForward
  rw [one_mul] at hUp
  rw [realGridSet_image]
  apply le_antisymm hUp
  have hB : IsBounded (e '' S) := e.isometry.lipschitz.isBounded_image hS
  have hTI : TotallyBounded (e '' S) :=
    hB.isCompact_closure.totallyBounded.subset subset_closure
  have hReverse : ∀ x ∈ e '' S, ∀ y ∈ e '' S, dist (e.symm x) (e.symm y) ≤ 1 * dist x y := by
    intro x _ y _
    rw [e.symm.isometry.dist_eq,one_mul]
  have hBack := diameterCoveringNumber_image_le_of_lipschitzOn e.symm hTI (hne.image e)
    zero_le_one hr hReverse
  have hSymm : e.symm '' (e '' S) = S := e.toEquiv.symm_image_image S
  rw [one_mul,hSymm] at hBack
  exact hBack

private theorem realGridSet_hasBoxDimension {S : Set ℝ} (hS : IsBounded S) (hne : S.Nonempty)
    {d : ℝ} (h : HasBoxDimension S d) : HasBoxDimension (realGridSet S) d := by
  have hEventually : boxCoveringExponent (realGridSet S) =ᶠ[boxScaleFilter] boxCoveringExponent S := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    change r ∈ Ioo (0 : ℝ) 1 at hr
    simp only [boxCoveringExponent,realGridSet_coveringNumber_eq hS hne hr.1]
  exact ⟨(liminf_congr hEventually).trans h.1,(limsup_congr hEventually).trans h.2⟩

private theorem realGridSet_unitInterval_eq :
    realGridSet (Icc (0 : ℝ) 1) = closedEuclideanUnitCube 1 := by
  rw [realGridSet_image]
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩ _
    exact ht
  · intro hx
    exact ⟨realEuclideanLine.symm x,hx 0,realEuclideanLine.apply_symm_apply x⟩

private theorem axialCube_boxDimension : HasBoxDimension (closedEuclideanUnitCube 1) 1 := by
  apply euclidean_hasBoxDimension_of_geometric_grid_power_bounds (by decide)
    (closedEuclideanUnitCube_isBounded 1) (closedEuclideanUnitCube_nonempty 1)
    (a := 2) (c₁ := 1) (c₂ := 2) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards with n
  have hr : 0 < geometricBoxScale 2 n := by
    dsimp [geometricBoxScale]
    positivity
  rw [gridCoverCount_closedEuclideanUnitCube hr,pow_one,mul_one,Real.rpow_natCast]
  have hRec : 1 / geometricBoxScale 2 n = ((2 ^ n : ℕ) : ℝ) := by
    rw [geometricBoxScale,one_div,← inv_pow,inv_inv]
    norm_cast
  have hCount : ((⌊1 / geometricBoxScale 2 n⌋+1 : ℤ).toNat : ℝ) = (2 : ℝ)^n+1 := by
    rw [hRec,Int.floor_natCast]
    norm_cast
  rw [hCount]
  have hTwo : (1 : ℝ) ≤ (2 : ℝ)^n := one_le_pow₀ (by norm_num)
  constructor <;> linarith only [hTwo]

/-- The literal Cantor set crossed with the closed unit interval, placed in
the aligned Euclidean coordinate plane.

Math Workspace anchor: h-b8874723f4ba9e76
-/
theorem cantor_unitInterval_strip_boxDimension :
    HasBoxDimension (alignedEuclideanProduct (realGridSet cantorSet) (realGridSet (Icc 0 1)))
      (Real.log 2 / Real.log 3 + 1) := by
  have hC : IsBounded cantorSet := isCompact_cantorSet.isBounded
  have hCne : cantorSet.Nonempty := ⟨_,(cantor_cylinder_endpoints_mem []).1.1⟩
  have hCd := realGridSet_hasBoxDimension hC hCne hasBoxDimension_cantor
  have hI : IsBounded (Icc (0 : ℝ) 1) := isBounded_Icc _ _
  have hIne : (Icc (0 : ℝ) 1).Nonempty := ⟨0,by norm_num⟩
  have hId : HasBoxDimension (realGridSet (Icc 0 1)) 1 :=
    realGridSet_unitInterval_eq ▸ axialCube_boxDimension
  exact (hasBoxDimension_alignedEuclideanProduct_iff_right (by decide) (by decide)
      (realGridSet_isBounded hC) (realGridSet_isBounded hI)
      (hCne.image _) (hIne.image _) hId).2 hCd

end MathLibrary.GeometricMeasureTheory
