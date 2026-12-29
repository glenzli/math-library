import MathLibrary.GeometricMeasureTheory.GridProducts.GridBoundaryExample
import MathLibrary.GeometricMeasureTheory.GridProductDimensions.GridProductStableDimension

/-!
# Finite parallel copies and their occupied grid cells
-/

namespace MathLibrary.GeometricMeasureTheory

open Bornology Filter Set
open scoped Topology

/-- The actual finite union of parallel copies at the specified real levels.

Math Workspace anchor: h-5a0b5b466b93de63
-/
def finiteParallelCopies {k n : ℕ} (t : Fin k → ℝ) (B : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (1 + n))) :=
  ⋃ i, alignedEuclideanProduct (realGridSet {t i}) B

/-- The union of the levels with the same second factor is the actual
aligned Cartesian product of the level set with that factor.

Math Workspace anchor: h-5a0b5b466b93de63
-/
theorem finiteParallelCopies_eq_product {k n : ℕ} (t : Fin k → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    finiteParallelCopies t B = alignedEuclideanProduct (realGridSet (range t)) B := by
  ext z
  simp only [finiteParallelCopies, mem_iUnion, alignedEuclideanProduct, mem_setOf_eq, realGridSet,
    image_singleton, mem_singleton_iff, mem_image, mem_range]
  constructor
  · rintro ⟨i, hz, hB⟩
    exact ⟨⟨t i, ⟨i, rfl⟩, hz.symm⟩, hB⟩
  · rintro ⟨⟨_, ⟨i, rfl⟩, hz⟩, hB⟩
    exact ⟨i, hz.symm, hB⟩

private theorem dist_lt_of_same_halfOpen_real_index {r x y : ℝ} (hr : 0 < r)
    (hxy : ⌊x / r⌋ = ⌊y / r⌋) : dist x y < r := by
  have h := Int.floor_eq_iff.1 hxy
  have hloX := (le_div_iff₀ hr).1 h.1
  have hhiX := (div_lt_iff₀ hr).1 h.2
  have hloY := (le_div_iff₀ hr).1 (Int.floor_le (y / r))
  have hhiY := (div_lt_iff₀ hr).1 (Int.lt_floor_add_one (y / r))
  rw [add_mul, one_mul] at hhiX hhiY
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [hloX, hhiY], by linarith only [hloY, hhiX]⟩

/-- An interval at most as long as the spacing cannot contain two of
the specified levels. Equality of scale and spacing is allowed.

Math Workspace anchor: h-5a0b5b466b93de63
-/
theorem gridCoverCount_realGridSet_range_of_separated {k : ℕ} {r : ℝ} (hr : 0 < r)
    (t : Fin k → ℝ) (hGap : ∀ i j, i ≠ j → r ≤ dist (t i) (t j)) :
    gridCoverCount r (realGridSet (range t)) = k := by
  have hIndex : Function.Injective (fun i => ⌊t i / r⌋) := by
    intro i j hij
    by_contra hne
    exact (not_lt_of_ge (hGap i j hne)) (dist_lt_of_same_halfOpen_real_index hr hij)
  rw [gridCoverCount_realGridSet hr, ← range_comp', ncard_range_of_injective hIndex, Nat.card_fin]

/-- Every sufficiently separated level contributes exactly the grid count
of the common second factor.

Math Workspace anchor: h-5a0b5b466b93de63
-/
theorem gridCoverCount_finiteParallelCopies_of_separated {k n : ℕ} {r : ℝ} (hr : 0 < r)
    (t : Fin k → ℝ) (B : Set (EuclideanSpace ℝ (Fin n)))
    (hGap : ∀ i j, i ≠ j → r ≤ dist (t i) (t j)) :
    gridCoverCount r (finiteParallelCopies t B) = k * gridCoverCount r B := by
  rw [finiteParallelCopies_eq_product, gridCoverCount_alignedEuclideanProduct hr,
    gridCoverCount_realGridSet_range_of_separated hr t hGap]

/-- A single level contributes the factor count at every positive scale.

Math Workspace anchor: h-5a0b5b466b93de63
-/
theorem gridCoverCount_finiteParallelCopies_single {n : ℕ} {r : ℝ} (hr : 0 < r)
    (t : Fin 1 → ℝ) (B : Set (EuclideanSpace ℝ (Fin n))) :
    gridCoverCount r (finiteParallelCopies t B) = gridCoverCount r B := by
  rw [gridCoverCount_finiteParallelCopies_of_separated hr t B
      (fun i j hne => (hne (Subsingleton.elim i j)).elim), one_mul]

/-- A finite family of distinct levels has a positive spacing. When it has
at least two levels, the spacing is the minimum of the actual pairwise distances.

Math Workspace anchor: h-5a0b5b466b93de63
-/
theorem exists_parallel_level_separation {k : ℕ} {t : Fin k → ℝ} (ht : Function.Injective t) :
    ∃ s : ℝ, 0 < s ∧ (∀ i j, i ≠ j → s ≤ dist (t i) (t j)) ∧
      (1 < k → ∃ i j, i ≠ j ∧ dist (t i) (t j) = s) := by
  by_cases hk : 1 < k
  · let pairs := {p : Fin k × Fin k | p.1 ≠ p.2}
    let i : Fin k := ⟨0, Nat.zero_lt_of_lt hk⟩
    let j : Fin k := ⟨1, hk⟩
    have hij : i ≠ j := by
      intro h
      have hv := congrArg Fin.val h
      norm_num [i, j] at hv
    have hne : pairs.Nonempty := ⟨(i, j), hij⟩
    obtain ⟨p, hp, hpMin⟩ := exists_min_image pairs
      (fun p => dist (t p.1) (t p.2)) (Set.toFinite pairs) hne
    have htNe : t p.1 ≠ t p.2 := fun h => hp (ht h)
    exact ⟨dist (t p.1) (t p.2), dist_pos.2 htNe,
      fun i j h => hpMin (i, j) h, fun _ => ⟨p.1, p.2, hp, rfl⟩⟩
  · refine ⟨1, zero_lt_one, ?_, fun h => (hk h).elim⟩
    intro i j hne
    exfalso
    apply hne
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega

/-- The count holds at every scale up to and including the minimum spacing.

Math Workspace anchor: h-5a0b5b466b93de63
-/
theorem exists_finiteParallelCopies_grid_threshold {k n : ℕ} {t : Fin k → ℝ}
    (ht : Function.Injective t) (B : Set (EuclideanSpace ℝ (Fin n))) :
    ∃ s : ℝ, 0 < s ∧ (∀ i j, i ≠ j → s ≤ dist (t i) (t j)) ∧
      (1 < k → ∃ i j, i ≠ j ∧ dist (t i) (t j) = s) ∧
      ∀ r ∈ Ioc 0 s, gridCoverCount r (finiteParallelCopies t B) = k * gridCoverCount r B := by
  obtain ⟨s, hs, hGap, hAttained⟩ := exists_parallel_level_separation ht
  exact ⟨s, hs, hGap, hAttained, fun _ hr =>
    gridCoverCount_finiteParallelCopies_of_separated hr.1 t B (fun i j h => hr.2.trans (hGap i j h))⟩

/-- At small scales the level-set exponent is the constant logarithm of
the number of levels divided by the diverging scale logarithm.

Math Workspace anchor: h-5a0b5b466b93de63
-/
theorem tendsto_gridCoveringExponent_finiteLevels {k : ℕ} {t : Fin k → ℝ}
    (ht : Function.Injective t) :
    Tendsto (gridCoveringExponent (realGridSet (range t))) boxScaleFilter (𝓝 0) := by
  obtain ⟨s, hs, hGap, _⟩ := exists_parallel_level_separation ht
  have hScales : ∀ᶠ r in boxScaleFilter, r ∈ Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have hNear : ∀ᶠ r in boxScaleFilter, r < s := nhdsWithin_le_nhds (Iio_mem_nhds hs)
  have hEq : gridCoveringExponent (realGridSet (range t)) =ᶠ[boxScaleFilter]
      fun r => Real.log (k : ℝ) / Real.log (1 / r) := by
    filter_upwards [hScales, hNear] with r hr hs'
    rw [gridCoveringExponent, gridCoverCount_realGridSet_range_of_separated hr.1 t
      (fun i j h => hs'.le.trans (hGap i j h))]
  have hLog : Tendsto (fun r : ℝ => Real.log (1 / r)) boxScaleFilter atTop := by
    rw [show boxScaleFilter = 𝓝[>] (0 : ℝ) from nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    simpa only [Function.comp_def, one_div] using Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hT : Tendsto (fun r => Real.log (k : ℝ) / Real.log (1 / r)) boxScaleFilter (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hLog.inv_tendsto_atTop.const_mul (Real.log (k : ℝ))
  exact hT.congr' hEq.symm

/-- Each actual box dimension of the parallel union equals the corresponding
dimension of the common factor, whether or not the two values coincide.

Math Workspace anchor: h-5a0b5b466b93de63
-/
theorem boxDimensions_finiteParallelCopies {k n : ℕ} (hk : 0 < k) (t : Fin k → ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsBounded B) (hneB : B.Nonempty) :
    lowerBoxDimension (finiteParallelCopies t B) = lowerBoxDimension B ∧
      upperBoxDimension (finiteParallelCopies t B) = upperBoxDimension B := by
  let F := realGridSet (range t)
  have hF : F.Finite := (finite_range t).image _
  let i : Fin k := ⟨0, hk⟩
  have hneF : F.Nonempty := (show (range t).Nonempty from ⟨t i, mem_range_self i⟩).image _
  have hDimF : HasBoxDimension F 0 := hasBoxDimension_zero_of_finite hF hneF
  rw [finiteParallelCopies_eq_product]
  change lowerBoxDimension (alignedEuclideanProduct F B) = lowerBoxDimension B ∧
    upperBoxDimension (alignedEuclideanProduct F B) = upperBoxDimension B
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    letI : Subsingleton (EuclideanSpace ℝ (Fin 0)) :=
      ⟨fun _ _ => by apply WithLp.ofLp_injective; funext i; exact Fin.elim0 i⟩
    obtain ⟨y, hy⟩ := hneB
    have hAny : ∀ z : EuclideanSpace ℝ (Fin 0), z ∈ B := fun z => Subsingleton.elim y z ▸ hy
    have hE : alignedEuclideanProduct F B = F := by
      ext x
      change (WithLp.toLp 2 (fun i : Fin 1 => x (Fin.castAdd 0 i)) ∈ F ∧
        WithLp.toLp 2 (fun i : Fin 0 => x (Fin.natAdd 1 i)) ∈ B) ↔ x ∈ F
      have hx : WithLp.toLp 2 (fun i : Fin 1 => x (Fin.castAdd 0 i)) = x := by
        apply WithLp.ofLp_injective
        funext i
        exact congrArg (fun j : Fin 1 => x j) (Fin.ext rfl)
      simp only [hx, hAny, and_true]
    have hDimB : HasBoxDimension B 0 := hasBoxDimension_zero_of_finite (Set.toFinite B) ⟨y, hy⟩
    rw [hE]
    exact ⟨hDimF.1.trans hDimB.1.symm, hDimF.2.trans hDimB.2.symm⟩
  · simpa only [zero_add] using
      boxDimensions_alignedEuclideanProduct_of_left (by decide : 0 < (1 : ℕ)) hn
        hF.isBounded hB hneF hneB hDimF

end MathLibrary.GeometricMeasureTheory
