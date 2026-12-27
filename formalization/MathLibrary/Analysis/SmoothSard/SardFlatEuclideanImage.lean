import MathLibrary.Analysis.SmoothSard.SardFlatHigherTaylor
import MathLibrary.Analysis.SmoothSard.SardLowerDimensionalImage
import Mathlib.LinearAlgebra.Multilinear.Basis

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MathLibrary.Analysis

/-- Vanishing of an actual Euclidean Fréchet jet is equivalent to vanishing of every
output coordinate of each derivative on tuples of standard input coordinate directions.

Math Workspace anchor: h-bee0aa4bd3ed1214
-/
theorem mem_sardFlatSet_iff_coordinate_jets {m n k : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ sardFlatSet F U k ↔
      x ∈ U ∧ ∀ j : ℕ, 0 < j → j ≤ k → ∀ v : Fin j → Fin m, ∀ i : Fin n,
        iteratedFDeriv ℝ j F x (fun p ↦ EuclideanSpace.single (v p) 1) i = 0 := by
  constructor
  · rintro ⟨hx, hFlat⟩
    exact ⟨hx, fun j hj hjk v i ↦ by rw [hFlat j hj hjk]; rfl⟩
  · rintro ⟨hx, hFlat⟩
    refine ⟨hx, fun j hj hjk ↦ ?_⟩
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ ↦ (EuclideanSpace.basisFun (Fin m) ℝ).toBasis)
    intro v
    ext1 i
    change iteratedFDeriv ℝ j F x (fun p ↦ ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis) (v p)) i = 0
    simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using hFlat j hj hjk v i

/-- A closed coordinate cube whose lower corner is `a` and side length is `δ`. -/
def sardAxisCube {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + δ}

/-- The local Taylor estimate gives the radius of the actual image ball for any flat part of
a closed coordinate cube contained in the neighborhood. -/
theorem sard_flat_image_axisCube_subset_closedBall {m n k : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U K : Set (EuclideanSpace ℝ (Fin m))} {C : ℝ≥0}
    {a : EuclideanSpace ℝ (Fin m)} {δ : ℝ} (hδ : 0 ≤ δ)
    (hCube : sardAxisCube a δ ⊆ K)
    (hTaylor : ∀ x ∈ sardFlatSet F U k ∩ K, ∀ y ∈ K,
      dist (F y) (F x) ≤ C * dist y x ^ (k + 1))
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ sardAxisCube a δ ∩ sardFlatSet F U k) :
    F '' (sardAxisCube a δ ∩ sardFlatSet F U k) ⊆
      closedBall (F x) (C * (Real.sqrt (m : ℝ) * δ) ^ (k + 1)) := by
  apply sard_flat_image_inter_subset_closedBall hCube hTaylor hx
  intro y hy
  have hCoord : ∀ i : Fin m, dist (y i) (x i) ≤ δ := by
    intro i
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(hy i).1, (hx.1 i).2], by linarith [(hy i).2, (hx.1 i).1]⟩
  rw [EuclideanSpace.dist_eq]
  calc
    _ ≤ Real.sqrt (∑ _i : Fin m, δ ^ 2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg (hCoord i) 2)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hδ]

/-- The image of the flat stratum has Hausdorff dimension at most `m / (k+1)`. The local
Hölder estimates are assembled through the countable-neighborhood cover for Hausdorff dimension. -/
theorem dimH_image_sardFlatSet_le {m n k : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F U) :
    dimH (F '' sardFlatSet F U k) ≤ (m : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞) := by
  have hexponent : 0 < ((k + 1 : ℕ) : ℝ≥0) := by positivity
  have hLocal (x : EuclideanSpace ℝ (Fin m)) (hx : x ∈ sardFlatSet F U k) :
      ∃ C : ℝ≥0, ∃ t ∈ 𝓝[sardFlatSet F U k] x, HolderOnWith C (k + 1 : ℕ) F t := by
    obtain ⟨r, hr, _, C, hTaylor⟩ := sard_flat_taylor_local hU hF hx.1
    refine ⟨C, sardFlatSet F U k ∩ closedBall x r,
      inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds x hr), ?_⟩
    intro y hy z hz
    calc
      _ = ENNReal.ofReal (dist (F y) (F z)) := edist_dist _ _
      _ ≤ ENNReal.ofReal (C * dist y z ^ (k + 1)) :=
        ENNReal.ofReal_le_ofReal (hTaylor z hz y hy.2)
      _ = (C : ℝ≥0∞) * edist y z ^ (k + 1 : ℕ) := by
        rw [edist_dist]
        simpa only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow dist_nonneg] using
          ENNReal.ofReal_mul (p := (C : ℝ)) (q := dist y z ^ (k + 1 : ℕ)) C.2
      _ = _ := by rw [NNReal.coe_natCast, ENNReal.rpow_natCast]
  calc
    dimH (F '' sardFlatSet F U k)
        ≤ dimH (sardFlatSet F U k) / ((k + 1 : ℕ) : ℝ≥0∞) := by
          simpa only [ENNReal.coe_natCast] using dimH_image_le_of_locally_holder_on hexponent hLocal
    _ ≤ dimH (univ : Set (EuclideanSpace ℝ (Fin m))) / ((k + 1 : ℕ) : ℝ≥0∞) :=
      ENNReal.div_le_div_right (dimH_mono (subset_univ _)) _
    _ = _ := by rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]

/-- The flat-stratum measure-zero conclusion in Proposition 36.4, with the sufficient finite
regularity `C^(k+1)`. It applies to the ordinary volume of the actual image as a set.

Math Workspace anchor: h-bee0aa4bd3ed1214
-/
theorem volume_image_sardFlatSet_eq_zero {m n k : ℕ}
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F U)
    (hDim : m < (k + 1) * n) :
    volume (F '' sardFlatSet F U k) = 0 := by
  apply volume_eq_zero_of_dimH_lt_euclidean
  refine (dimH_image_sardFlatSet_le hU hF).trans_lt ?_
  rw [ENNReal.div_lt_iff (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top (k + 1)))]
  exact_mod_cast (show m < n * (k + 1) by simpa only [Nat.mul_comm] using hDim)

end MathLibrary.Analysis
